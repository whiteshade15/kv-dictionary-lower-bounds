# Key-value dictionaries: two probes are impossible, and the induction can start at depth 2

Cyrus White (whiteshade15) · December 16, 2026 · draft, not yet independently reviewed

## Summary

This note supersedes the depth-2 claim of [kv-one-level.md](kv-one-level.md). It has two parts.

1. **No key-value dictionary answers in two probes in linear space.** Let w = 2⌈log₂ N⌉ and C ≤ N^{1/12}. No key-value dictionary with w-bit values, static or dynamic, on CN cells of w bits, answers every lookup in at most 2 probes for every set of N keys and every choice of values, once N is large. So for key-value dictionaries the trade-off of Theorem 1.2 of arXiv 2612.15100 is empty at d = 2, and the exponent ε′₂ = 1/19 360 of the previous note is moot.
2. **The same encoding argument gives a depth-2 base case for the induction of Theorem 5.1**, with A″₂ = 22, provided the second part of (H3) is strengthened by a factor 2^{w/3}. Then A″₃ = 40·22² = 19 360 (instead of about 9.4·10⁸ from the previous note and about 1.1·10¹⁶ for membership), at the price of a smaller headroom N̂₃ = min(N, 2^{2w/3}/N). For w = 2⌈log₂ N⌉ this is about N^{1/3}.

Neither part changes the asymptotic form 2^{−O(2^d)} of the exponent. Part 1 is a simple encoding argument, very likely known in some form; it is close to the two-probe membership lower bounds of Yao (1981) and Pagh (STOC 2001, Corollary 4), which need a larger universe and do not use values.

## Part 1: two probes in linear space

The first probe of Lookup(x) reads a cell a(x) that depends only on x, so cells partition the universe into CN buckets. Depending on the content c of a(x), the second probe reads b_c(x), and the answer is a function of x and both contents.

*Hard family.* Cut every bucket into chunks of t = ⌊N/(4C)⌋ keys (at least CN chunks remain). Choose N/3 chunks, 3 keys in each, and a uniform w-bit value per key. Entropy: at least N·log₂(t/3) + N·w bits.

*Encoding.* For a memory M that answers correctly, let O be the set of cells read in the second probe by the present keys (|O| ≤ N). Write the nonempty buckets (at most N/3 of CN), the content of their first cells, the set O and the content of O: at most (N/3)·w + N·w + N·log₂(eC) + (N/3)·log₂(3eC) + O(1) bits.

*Decoding.* For every key x in a nonempty bucket, the header gives b_c(x). If b_c(x) ∉ O, x is absent. Otherwise simulate the lookup. This recovers the set and the values.

*Counting.* N·log₂(t/3) ≤ (N/3)·w + N·log₂(eC) + (N/3)·log₂(3eC) + O(1). The left side is N log₂ N − O(N log C), the right side (2/3)·N log₂ N + O(N log C): a contradiction for large N when C ≤ N^{1/12}. ∎

With membership, the second cell can hold a fingerprint that rejects absent keys. With a w-bit value it has no room left, which is the only place where values are used.

## Part 1b: arbitrary space

Taking m = w keys per header instead of 3 gives a threshold for any number S of cells. **Theorem.** A static key-value dictionary on a universe of u keys, with S cells of w bits and w-bit values, that answers every lookup with at most 2 adaptive probes for every set of N keys, satisfies u < 90·w·S²/N (for large N and u ≥ 8S).

*Proof sketch.* Cut buckets into chunks of t = ⌊u/(8S)⌋ ≥ u/(16S) keys (at least 3S chunks remain), choose N/m chunks and m keys in each, with uniform values. Encode the nonempty buckets, their headers, the set O of second cells and its contents. Dividing by N, log₂(t/m) − log₂(eS/N) ≤ (w + log₂(e/3))/m + o(1); with m = w this gives u ≤ 32e·w·S²/N·(1 + o(1)).

Consequences: for u = N², two probes need S = Ω(N^{1.5}/√log N) cells; in linear space S = CN they are impossible as soon as w ≥ log₂N + 2log₂C + log₂w + 7. Between N^{1.5} and N² cells (for u = N²) the question is open. The injectivity of the encoding is formalized in `TwoProbe.lean`.

## Part 2: a depth-2 base case

Notation and model are those of Sections 2–5 of the paper, with the key-value schemes, validity and spoiled keys E of [kv-one-level.md](kv-one-level.md).

**Modified hypothesis.** (H3₃): N ≥ β^{2A s} and |U| ≥ 2^{w/3}·β^{2A s}·ΛN.

The induction step (Sections 5.2–5.5) uses |U| only through lower bounds that are linear in |U|: u = εq|U|/(Sw) in (N1), |U°| ≥ u/c₀ in (N2), and |U| ≥ β^{2A(s+1)}Λ′N in (N4). The factor 2^{w/3} therefore passes through every step unchanged. The upper bound 2^w ≥ |U| is used only for S, r ≤ 2^w in (N3).

**Lemma C.** Let S be a key-value scheme of depth at most 2 on U with B bits of advice and density ρ, on S = CN cells. Assume (H1), B ≤ N/β^{22s}, N ≥ β^{44s}, |U| ≥ 2^{w/3}β^{44s}ΛN and β ≥ max(β₀, C). Then there is a batch Y of at most N′ keys with values such that no state is Λ-valid for X₀ ∪ Y.

*Proof.* Pad every tree to depth exactly 2. Draw y₁, …, y_{N′} independently and uniformly from U* = U \ (X₀ ∪ E), and a uniform w-bit value for each distinct key. Fix an advice string v. For a cell c, let K_c be the active keys of Y whose tree first reads c, and K₃ the union of the K_c with |K_c| ≥ 3.

- *Expectation.* With p_c the probability that one draw lands in K_c, Σ p_c ≥ ρ/2. For Z ~ Bin(n, p) and λ = np, E[Z·1{Z ≥ 3}] ≥ h(λ), with the convex h(λ) = λ³/7 for λ ≤ 1 and (3λ − 2)/7 beyond (checked numerically with margin at least 1.66). Jensen over the S cells and the bound on repeated draws give E|K₃| ≥ μ := N·β^{−6s−4}/2.
- *Concentration.* One draw changes |K₃| by at most 6, so by McDiarmid P[|K₃| ≤ μ/2] ≤ exp(−μ²/(72N′)) ≤ exp(−N/β^{12s+9}).
- *Encoding.* Suppose (M, v) is Λ-valid for X₀ ∪ Y and k := |K₃| ≥ μ/2. Encode (Y, φ) by: Y \ K₃ and its values in plain; the set H of first cells of K₃ (|H| ≤ k/3) and their contents; the set O of second cells read by K₃ (|O| ≤ k) and their contents; and K₃ as a subset of P″ (below).
- *Decoding.* For every active x whose first cell lies in H, the header gives its second cell; if that cell is in O, simulate the tree. Let P″ be the keys read this way whose answer is not ⊥. By validity (i), K₃ ⊆ P″ and the answers are the values; by (ii), |P″| ≤ ΛN.
- *Counting.* The contents of O cost kw bits, exactly the entropy of the values of K₃. Per key of K₃ the saving is at least log₂(|U|/(ΛN)) − w/3 − log₂(N′S/k²) − (1/3)·log₂(3eS/k) − O(1) ≥ 44s·log β − (12s + 11)·log β − (2s + 2)·log β − 6 ≥ log β. The total saving is t ≥ k·log β − O(log N) ≥ N/β^{6s+5} ≥ B + 2.
- *Union bound.* 2^B·(exp(−N/β^{12s+9}) + 2^{1−t}) < 1 since B ≤ N/β^{22s}. ∎

False positives cost only log₂(ΛN) bits per key and are paid for by the room |U| ≥ β^{44s}ΛN. The real obstacle is the w-bit header, which costs w/3 per key when three keys share it: hence the factor 2^{w/3}.

**The factor is needed.** Without it the lemma fails: if w is much larger than log₂|U|, a header cell can list several full keys with pointers to their values, and the rare overflowing buckets fit in the advice. This gives depth-2 schemes that are valid for every batch.

**Consequence.** With A″₂ = 22 and A″_L = 40·A″_{L−1}² for L ≥ 3, Theorem 5.1 holds for key-value schemes under (H1), (H2) and (H3₃). In Section 6, (H3₃) at the top level asks for β^{2A_d} ≤ 2^{2w/3}/N, so β = ⌊N̂₃^{1/(2A″_d)}⌋ with N̂₃ = min(N, 2^{2w/3}/N). For d = 3 this gives the trade-off with ε″₃ = 1/77 440 applied to N̂₃. It is useful only when w > 1.5·log₂ N.

## Limits

- Part 1 is for linear space (C ≤ N^{1/12}); polynomial space is untouched.
- The gain is in constants (two levels of the recursion), not in the 2^{O(2^d)} growth.

## Status

Drafted with the help of an AI assistant (Claude) and checked against the text of arXiv 2612.15100v1; not yet reviewed by an independent expert. Comments and corrections welcome.

— Cyrus White (whiteshade15)
