# Key-value dictionaries inherit the Yingchareonthawornchai–Zuzic lower bounds

Cyrus White (whiteshade15) · December 15, 2026

## Summary

The cell-probe lower bounds of [Yingchareonthawornchai and Zuzic](https://arxiv.org/abs/2612.15100) (Theorems 1.1, 1.2 and 1.3(a)) also hold for deterministic key-value dictionaries, with the same parameters and the same constants. The proof is an elementary reduction: store a fixed value and test whether the lookup returns anything.

The paper lists key-value dictionaries among the variants it does not treat (Section 7). This note covers that case and nothing more: it is a simple observation, not progress on the main question. Its only contribution is a Lean 4 check, in conditional form, because the authors' formalization is not public as of December 15, 2026.

## Model and statement

We use the Yao cell-probe model of the paper: S cells of w bits; each operation is a deterministic decision tree that reads and writes cells, and its cost is the number of accesses along the path taken. Preprocessing the empty structure is free, and lookups may write.

A key-value dictionary D supports `insert(x, v)` and `lookup(x)`, which returns the last value inserted for x, or ⊥. Values range over an arbitrary nonempty set V.

**Result.** Let D be a deterministic key-value dictionary on S = O(N) cells, correct on every sequence with at most N insertions, all distinct. The hard sequences below also stay within this capacity. Then:

1. with w = 2⌈log₂ N⌉, some sequence of at most 2N insertions and lookups, starting from the empty structure, costs Ω(N log log log N) accesses (Theorem 1.1);
2. if every lookup makes at most d accesses, some sequence of at most N insertions changes cells at least N^{1+ε_d} times, with ε_d = 2^{−O(2^d)} (Theorem 1.2);
3. if the headroom Φ = log_w min(N, 2^w/N) exceeds a suitable constant, some sequence of at most 2N operations costs Ω(N log log Φ) accesses (Theorem 1.3(a)).

The hidden constants are those of the membership theorems, and the hard sequences insert the same value every time.

**Corollary.** A dictionary that also supports deletions is subject to the same bounds, since the hard sequences contain none.

## Proof by reduction

Fix v₀ ∈ V and build a membership structure M:

- `M.insert(x)` runs the tree of `D.insert(x, v₀)`;
- `M.lookup(x)` runs the tree of `D.lookup(x)` and returns true if the answer is not ⊥.

M uses the same cells and the same initial state as D, and its trees differ from D's only in the labels of the leaves. On every sequence, M and D therefore make the same reads and writes and change the same cells. M is deterministic, its lookups make at most d accesses whenever D's do, and its insertions change as many cells.

M is correct: after insertions with value v₀, the correct answer of D to `lookup(x)` is v₀ if x was inserted and ⊥ otherwise. A sequence for M is admissible if and only if its translation for D is, since only the values change.

If D beat one of the three bounds, M would beat it too, with the same memory and on the same sequences, contradicting the corresponding theorem. For the corollary, forget the `delete` operation; no cost changes on sequences without deletions. ∎

## Lean formalization

`KVReduction.lean` (513 lines) compiles with Lean 4.37.0-rc2 and no Mathlib: `lean KVReduction.lean`. It contains no `sorry`, and `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`.

| Lean name | Content |
| --- | --- |
| `Prog`, `Prog.run` | Read/write decision trees; counts of accesses |
| `Mem.changed` | Number of cells that differ before and after an operation |
| `CapN`, `Hard2N`, `HardIns` | Capacity (at most N distinct insertions) and the hard sequences, which respect it |
| `KVStruct.toMem` | The structure M built from D |
| `toMem_runSeq` | Same memory, same accesses, same changes on every sequence |
| `toMem_correct`, `toMem_lookupDepth` | Correctness and lookup depth are preserved |
| `Thm11`, `Thm12`, `Thm13a` | The paper's three theorems, stated as propositions |
| `thm11_kv`, `thm12_kv`, `thm13a_kv` | Each theorem implies its key-value version, constants included |
| `kvDel_probeLB` | The corollary for structures with deletions |
| `direct_correctOn` | Non-vacuity: a direct-address dictionary is correct |

The statements are concrete: w = 2⌈log₂ N⌉, sequences of at most 2N operations, ε_d = 1/2^(a·2^d) written without reals (N^(q+1) ≤ t^q), ⌊Φ⌋ computed with an integer logarithm, and rational Ω constants p/q > 0. As in Section 2.1 of the paper, structures must be correct on every sequence of at most N distinct insertions, with no bound on the number of lookups; reads and writes each count as one access; and a cell counts as changed by an insertion only if its content differs before and after it. Lookup depth is bounded from every memory. The transfer from membership to key-value loses nothing in the constants.

### Two-probe lookups

`TwoProbe.lean` (968 lines, same toolchain, no Mathlib, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`) formalizes the core of the two-probe argument of [notes/kv-two-probes.md](notes/kv-two-probes.md).

| Lean name | Content |
| --- | --- |
| `Scheme`, `Scheme.lookup` | Static two-probe key-value schemes: first cell `a x`, second cell `b x c`, answer `ans x c d` |
| `Scheme.code` | Header contents of the present keys and contents of the second cells they read |
| `decode_code` | The decoder recovers the set and the values from the code alone |
| `code_injective` | Two correct memories with the same code have the same set and values |
| `length_le_of_injOn` | Pigeonhole on lists |
| `no_two_probe_dictionary` | If a family of inputs is larger than the list of admissible codes, some input has no correct memory |
| `Cnt.P`, `Cnt.enc_lt`, `Cnt.enc_inj` | Exact count of the partial maps from `S` cells to `b` values with at most `k` defined entries, by an explicit numbering |
| `no_two_probe_count` | A family whose members have at most `n` keys in at most `h` buckets has more than `P(2^w, S, h) · P(2^w, S, n)` members only if some member has no correct memory |
| `Fam.family`, `Fam.length_family` | The hard family (choose `g` chunks, `m` keys in each, any values) has exactly `C(#chunks, g) · C(t, m)^g · 2^{w·g·m}` members |
| `Fam.no_two_probe_chunks` | If `P(2^w, S, g) · P(2^w, S, g·m) < C(#chunks, g) · C(t, m)^g · 2^{w·g·m}`, some set of `g·m` keys with some values has no correct two-probe memory |

The counting is exact and formal. Two steps remain on paper: cutting the buckets into chunks of `t` keys, and the binomial estimates that turn the inequality above into the threshold u < 90·w·S²/N.

## Limits and open questions

The formal result is conditional: the paper's three theorems are hypotheses. The authors' formalization is not public as of December 15, 2026: commit 50d84f40 of cslib-frontier, which the paper names, is the public base commit it builds on (an unrelated UC-signature change), and the proof files are not in the repository; once it is, their definitions must be connected to ours.

**Correction (December 22, 2026).** Earlier versions of `KVReduction.lean` stated the bounds too loosely in three places: the hard sequences of Theorems 1.1 and 1.3(a) could exceed N insertions; cell changes counted every changing write instead of comparing memory before and after each insertion; and correctness was required only on sequences of at most 2N operations. The first two were reported by skishore23 in [cslib-frontier#17581](https://github.com/cslib-community/cslib-frontier/issues/17581). The reduction itself is unchanged, and both reported examples are now checked in the file.

Open questions on which the reduction says nothing:

- Short keys: with w ≤ log₂ N + O(log log N), is a constant-time key-value dictionary in O(N) cells still possible? The reduction goes the wrong way here, since storing values may cost more than membership.
- Exponent: the log log log N factor comes from an exponent squared at each level of the recursion; growth 2^{O(L)} would give Ω(log log N) per operation, as the authors point out.

## Follow-up note: one level of the induction for free

[notes/kv-one-level.md](notes/kv-one-level.md) (December 16, 2026) goes slightly beyond the reduction. For key-value dictionaries, the induction of Theorem 5.1 can start at depth 1 instead of depth 0, because two keys whose lookups read the same single cell cannot both find their w-bit values there. This gives the trade-off of Theorem 1.2 with ε′₂ = 1/19 360 instead of about 1/65 500 000 for lookups with two probes. The asymptotic form 2^{−O(2^d)} does not change. The note is a pen-and-paper argument, not formalized in Lean, and has not been independently reviewed.

**Update (same day).** [notes/kv-two-probes.md](notes/kv-two-probes.md) supersedes the d = 2 figure above: in linear space, no key-value dictionary answers in two probes when w = 2⌈log₂ N⌉, so ε′₂ is moot. The same encoding argument gives a depth-2 base case for the induction (A″₂ = 22, hence A″₃ = 19 360), under a hypothesis on |U| strengthened by a factor 2^{w/3}, which shrinks the headroom to min(N, 2^{2w/3}/N). Also pen-and-paper and not independently reviewed.

## Follow-up note: space for two probes

[notes/kv-two-probes-space.md](notes/kv-two-probes-space.md) gives a matching construction: static two-probe key-value dictionaries need and can achieve Θ(√(uN/w)) cells when w = log₂u and u ≥ N^{1+ε} (for u = N², Θ(N^{1.5}/√log N)). The construction uses per-bucket regions and an isolating hash index that doubles as a mask; `sim/two_probe_construction.py` checks it on small instances. Pen-and-paper, not independently reviewed.

## Follow-up note: updates

[notes/kv-two-probes-dynamic.md](notes/kv-two-probes-dynamic.md) treats insertions and deletions. Against an oblivious adversary, with buckets formed through a secret random permutation, a two-probe key-value dictionary keeps the static space Θ(√(uN/w)) with O(1) expected amortized cell probes per update; with contiguous buckets the same construction only gives update time O(t) for space O(√(uN/t)). An adaptive adversary that sees the hash index forces a rebuild on every update, so the deterministic case stays open. Simulators: `sim/dynamic_two_probe.py`, `sim/dynamic_tests.py`, `sim/random_buckets.py`, `sim/adaptive_adversary.py`. Pen-and-paper, not independently reviewed.

## Sources

- S. Yingchareonthawornchai and G. Zuzic, [Constant-Time Dynamic Dictionaries Need Randomness](https://arxiv.org/html/2612.15100v1), arXiv 2612.15100v1, December 2026.
- [cslib-community/cslib-frontier](https://github.com/cslib-community/cslib-frontier), the Lean 4 library targeted by the formalization.
