# Key-value dictionaries: one level of the induction for free

Cyrus White (whiteshade15) · December 16, 2026 · draft, not yet independently reviewed

> **Update.** For d = 2 this note is superseded by [kv-two-probes.md](kv-two-probes.md): two-probe key-value dictionaries do not exist in linear space for w = 2⌈log₂ N⌉, and the induction can start at depth 2.

## Summary

Section 7 of Yingchareonthawornchai and Zuzic, *Constant-Time Dynamic Dictionaries Need Randomness* (arXiv 2612.15100), remarks that for dictionaries storing a w-bit value with each key, "collisions of two keys are already an obstacle, and one can hope for better exponents". This note makes a small step in that direction. For key-value dictionaries, the induction of Theorem 5.1 can start at depth 1 instead of depth 0, with A′₁ = 11 in place of A₁ = 640. With A′_L = 40·A′_{L−1}² afterwards, the trade-off of Theorem 1.2 holds for key-value dictionaries with ε′_d = 1/(4A′_d). For d = 2 this gives ε′₂ = 1/19 360 instead of ε₂ ≈ 1/65 500 000.

This saves one level of the recursion. It does not change the asymptotic form 2^{−O(2^d)} of the exponent, nor the Ω(N log log log N) bound beyond constants. It is a modest observation, not progress on the 2^{O(L)} question.

## Key-value schemes

Leaves of the read-only trees carry answers in V ∪ {⊥}, V = {0,1}^w. A batch is a set of new keys with values φ. A state (M, v) is Λ-valid for (X, φ) if (i) every active key x ∈ X gets φ(x), and (ii) at most ΛN active keys get an answer other than ⊥.

Spoiled keys. The player also outputs, for each history H, a set E_H of keys, growing along prefixes, with |X_H ∪ E_H| ≤ |X_0| + N′; the next batch must avoid X_H ∪ E_H. The player of Lemma 2.6 has E = ∅. This replaces the step of Section 5.4 that removes from an outer batch the keys already inserted by inner chases: with values, such a key may carry a different value, so the replayed player sets E′ := E ∪ (keys inserted by chases) and the outer adversary never offers them.

## Lemma B (depth 1 base case)

Let S be a key-value scheme of depth at most 1 on U with B bits of advice and density ρ, on S = CN cells. Assume ρ ≥ β^{−s}, N′ ≥ N/β^s, B ≤ N/β^{11s}, N ≥ β^{22s}, |U| ≥ β^{22s}ΛN and β ≥ max(2^{19}, w, C). Then there is one batch Y of at most N′ keys with values such that no state is Λ-valid for X_0 ∪ Y.

Proof. Draw y_1, …, y_{N′} independently and uniformly from U* = U \ (X_0 ∪ E), and an independent uniform value for each key drawn. Fix an admissible advice v and let K_c be the active keys of Y whose tree first reads cell c (keys whose tree reads nothing go to a pseudo-cell with fixed content). One w-bit content can serve all of K_c with probability at most 2^w·2^{−w|K_c|} over the values, and the K_c are disjoint, so

P[some M makes (M, v) valid] ≤ 2^{−w·f_v},  f_v := Σ_c (|K_c| − 1)^+.

Let p_c be the probability that one draw lands in K_c; then Σ_c p_c ≥ ρ/2. For Z ~ Bin(n, p) and λ = np, E[(Z − 1)^+] ≥ h(λ) with the convex function h(λ) = λ²/8 for λ ≤ 2 and λ/2 − 1/2 for λ ≥ 2 (Bonferroni for λ ≤ 1, monotonicity in p beyond). Jensen over the S + 1 classes gives E[f_v] ≥ μ − (expected repeated draws) ≥ 3μ/4 with μ := min(N′²ρ²/(32(S+1)), N′ρ/8) ≥ N/(64β^{4s+1}), since repeats cost at most 2N²/|U| ≤ μ/4. Changing one draw changes f_v by at most 2, so by McDiarmid P[f_v ≤ μ/2] ≤ exp(−μ²/(32N′)) ≤ exp(−N/(2^{17}β^{8s+2})). A union bound over the 2^B advice strings bounds the probability that some state is valid by 2^B·(exp(−μ²/(32N′)) + 2^{−wμ/2}) < 1, using B ≤ N/β^{11s} and β^{3s−2} ≥ 2^{19}. ∎

For membership the analogous statement is false (Figure 2 of the paper): this is the only place where values are used.

## Transfer of the induction

The induction step from depth L − 1 to L uses the answers only through validity. Lemma 4.2 (pinning) looks only at first cells. In Lemma 4.3 (replay), the replayed state answers each key like snapshot j(x); keys present at the start of the chase have the same value in every snapshot, because hard histories insert each key once with a fixed value, so (i) holds, and non-⊥ answers are charged to snapshots, so (ii) holds with (r + 1)Λ. Claims 5.2–5.4 are unchanged, with the spoiled sets above. The bookkeeping (N1)–(N5) of Section 5.5 uses only A ≥ 4 and s ≥ 1, so it holds with A = A′_{L−1} ≥ 11. Section 6 uses A_d only through β = ⌊N̂^{1/(2A_d)}⌋, so Theorems 6.1(a), 6.1(b) and 1.2 transfer with A′_d.

## Status

Drafted with the help of an AI assistant (Claude) and checked against the text of arXiv 2612.15100v1; not yet reviewed by an independent expert. Comments and corrections welcome.

— Cyrus White (whiteshade15)
