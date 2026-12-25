# Two-probe key-value dictionaries: the space is Θ(√(uN/w))

Cyrus White (whiteshade15) · December 16, 2026 · draft, not yet independently reviewed

## Summary

For static key-value dictionaries on a universe of u keys, with N keys, cells of w bits and w-bit values, and lookups of at most 2 adaptive probes, the number of cells S needed is

**S = Θ(√(uN/w))**, whenever w = log₂u and u ≥ N^{1+ε} (more generally, whenever λ below is Θ(w)).

For u = N² and w = 2⌈log₂ N⌉ this is Θ(N^{1.5}/√log N). The lower bound is the encoding argument of [kv-two-probes.md](kv-two-probes.md) (Part 1b): S ≥ √(uN/(90w)). The upper bound is the construction below. Both are elementary and very likely known in some form (two-level perfect hashing in the style of Fredman–Komlós–Szemerédi; Pagh's two-probe schemes for membership). I have not found this exact statement.

## Construction

Let w_h := w − ⌈log₂(14N)⌉ − ⌈log₂log₂(14N)⌉ − 2, let β be the bucket size and λ := 2 ln 2·(w_h − log₂β − 3) ≥ 1.

1. **Buckets.** The first probe reads the header cell of bucket ⌊x/β⌋ (⌈u/β⌉ cells).
2. **Isolating family.** For every region size r, fix a family of 2^{w_h} functions h_j : [β] → [r]. A function isolates a set P of keys of the bucket if it is injective on P and no other key of the bucket lands on h(P).
3. **Regions.** A bucket with k ≥ 1 present keys gets a private region of r ≥ 4kβ/λ cells, allocated in blocks of g = ⌈β/λ⌉ cells, with a power-of-two number of blocks. At most 14N blocks are used, so the header stores the block address in ⌈log₂(14N)⌉ bits, the size exponent in ⌈log₂log₂(14N)⌉ bits, and an index j with h_j isolating the present keys and j different from all their values. An empty bucket has a reserved header.
4. **Contents.** Present key y stores v_y ⊕ j in cell base + h_j(y); the other region cells hold 0. Since j ∉ {v_y}, no occupied cell holds 0.
5. **Lookup.** Read the header, then cell base + h_j(x). Content 0 means absent; otherwise the value is d ⊕ j. An absent key never lands on an occupied cell, because h_j isolates the present keys.

**Existence of the family.** For a random h and k/r ≤ 1/2, P[h isolates P] ≥ (1 − k/r)^β ≥ e^{−2kβ/r} ≥ e^{−λ/2}, so the expected number of isolating indices is μ = 2^{w_h}e^{−λ/2} = 8β. By Chernoff, fewer than μ/2 = 4β ≥ k + 1 isolating indices occur with probability at most e^{−μ/8} = e^{−β}, and a union bound over the at most 2^β sets P succeeds. With k + 1 isolating indices, the k values block at most k of them, so a valid j exists.

**Space.** S ≤ u/β + 11Nβ/λ + 3N + 2. With β ≈ √(uλ/N), S ≤ 12√(uN/λ) + 3N + 2. For w = log₂u and u ≥ N^{1+ε}, λ ≈ ln 2·log₂(u/N) = Θ(w). For u = N², w = 2⌈log₂ N⌉, λ ≈ 0.69·log₂ N.

**Check.** `sim/two_probe_construction.py` builds the structure for u = 2^16 to 2^20, with random and clustered key sets, and checks all present keys and 20 000 absent keys. All answers are correct, the header fits in w bits, and S is 3 to 3.5·√(uN). At these small sizes the words must be somewhat wider than log₂u, because the log log terms are not yet negligible.

## Limits

- The family exists by the probabilistic method; the construction is not explicit.
- Static only.
- Not formalized in Lean (only the injectivity behind the lower bound is, in `TwoProbe.lean`).

## Status

Drafted with the help of an AI assistant (Claude); not yet reviewed by an independent expert. Comments and corrections welcome.

— Cyrus White (whiteshade15)
