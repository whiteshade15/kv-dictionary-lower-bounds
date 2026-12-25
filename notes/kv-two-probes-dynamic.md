# Dynamic two-probe key-value dictionaries: the static space bound with O(1) expected updates

*Cyrus White (whiteshade15), with AI assistance (Claude). Working note, not peer-reviewed. December 2026.*

## Setting

Cell-probe model, cells of `w` bits, universe `[u]`, values in `[2^w]` (full words), `N` = current number of keys.
A query reads the header cell of its bucket, then at most one more cell (2 probes, worst case, always correct).
Static picture (previous notes in this repository): `S = Θ(√(uN/w))` cells for `w = Θ(log u)`, `u ≥ N^{1+ε}`.
The static lower bound applies verbatim to dynamic structures. The question here is what updates cost.

## Result (randomized, oblivious adversary)

**Claim (main).** With random buckets (below), there is a dynamic key-value dictionary with 2-probe queries (worst case, never wrong), expected amortized `O(1)` cell probes per update against an oblivious adversary, and space `O(√(uN/λ) + N)` with `λ = Θ(log(u/N))` the largest admissible `t`. For `w = Θ(log u)` and `u ≥ N^{1+ε}` this is the static optimum `Θ(√(uN/w))`: against an oblivious adversary, updates are free up to constants.

**Random buckets.** Pass every key through a secret random permutation `π` of `[u]` and cut `π([u])` into buckets of `β` consecutive keys. An oblivious adversary cannot concentrate keys: the expected number of other present keys in the bucket of an inserted key is at most `Nβ/u = O(√(Nλ/u)) ≤ 1`. A failed insertion costs `O(c) = O(1 + k)`, so its expected cost is `O(1)` whatever the failure probability. Failures create `O(β/t)` garbage cells per insertion, so the arena (size `Θ(N₀β/t)`) fills after `Ω(N₀)` operations and global rebuilds stay `O(1)` amortized. Simulation (`sim/random_buckets.py`): with `t = 1, 4, 8, 12`, cost per update stays at 3.3 to 15.3 probes for random buckets, while contiguous buckets climb to 25.3 on sorted dense keys at `t = 12`; all answers correct.

**First version (contiguous buckets), kept for reference.** An earlier version of this note claimed only a trade-off, because with contiguous buckets an oblivious adversary can still put many keys in one bucket.

**Claim (contiguous buckets).** For every `1 ≤ t ≤ c·w_h` (where `w_h ≈ w − log S − log log N` is the number of header bits left for the hash index, so `t` can reach `Θ(log(u/N))` when `w = log u`), there is a dynamic key-value dictionary with

- 2-probe queries (worst case, never wrong),
- expected amortized `O(t)` cell probes per insertion, deletion or value change, against an oblivious adversary,
- space `O(√(uN/t) + N)` cells.

At `t = Θ(log(u/N))` this matches the static optimum `Θ(√(uN/w))`; at `t = O(1)` the space is `O(√(uN))`. So the construction gives `S·√t = O(√(uN))`.

The randomness is a random hash family `h_j : [β] → [r]`, `j < 2^{w_h}`, fixed in advance and not counted in space (public randomness, free computation: standard in the cell-probe model).

## Construction

- Buckets: `[u]` is cut into buckets of `β = ½√(ut/N₀)` consecutive keys (`N₀` = size at the last global rebuild). One header cell per bucket: `(base, r, j, capacity class)`, or 0 if the bucket is empty.
- Region of a bucket with `k` keys: capacity `c = 2^{⌈log k⌉}`, `r = max(4, ⌈2cβ/t⌉)` data cells, then a count cell and a key log of `4c` cells (the log is used only by updates, never by queries).
- Invariant (isolation): `j` maps the present keys of the bucket to distinct slots, and maps every absent key of the bucket to a slot holding 0. Present key `x` with value `v` stores `v XOR j` at slot `h_j(x)`, and `j ≠ v` for every stored value, so that slot is non-zero.
- Query: read the header; if 0, answer "absent"; else read slot `h_j(x)`: 0 means absent, otherwise the value is `content XOR j`.
- Deletion: zero the slot, decrement the count. Isolation is preserved (fewer occupied slots). O(1) probes.
- Insertion of an absent `y`: its slot is 0 by isolation. If no other key of the bucket universe hashes to that slot and `v ≠ j` (both checks need no probe), write the slot, append `y` to the log, update the count: O(1) probes. Otherwise ("failure"), rebuild the bucket: read the log, keep the entries whose slot is non-zero (these are exactly the present keys, by isolation), zero the old region, pick a fresh `j` uniformly among the indices that isolate the new set and avoid its values, and write a new region. Cost `O(c)`.
- Capacity class change (`k > c` or `k < c/4`) and log overflow also trigger a bucket rebuild: `O(c)` cost every `Ω(c)` operations.
- Global rebuild when `N` doubles or quarters, or when the region arena is full: move every non-empty bucket to a fresh header zone and a fresh arena. Old cells are zeroed as they are left, so fresh zones are always all-zero and a global rebuild touches only `O(N)` cells.

## Why `O(t)` amortized

Fix the bucket and the sets `P₁, P₂, …` it held since its last rebuild. The index `j` is uniform among the indices that isolate every `Pᵢ`. For a truly random family this is the law of a random function conditioned on that event. Given the values on `∪Pᵢ`, the event only asks each other key to avoid the occupied set `T = h(∪Pᵢ)`, independently. So for a new key `y ∉ ∪Pᵢ`, the slots of `y` and of every other outside key are independent and uniform on `[r] \ T`, and

`P(failure at y) ≤ β/(r − |T|) + 1/#(good indices) ≤ (1+o(1))·t/(2c)`, since `|T| ≤ 4c` (log length).

A key `y ∈ ∪Pᵢ` that comes back never fails (its slot was isolated). A failure costs `O(c)`, so its expected cost per insertion is `O(t)`. Rebuilds for capacity, log and size changes cost `O(1)` amortized. Failures create about `β` garbage arena cells per insertion in expectation, so the arena (size `Θ(N₀β/t)`) fills after `Ω(N₀/t)` operations, and the resulting `O(N)` global rebuild costs `O(t)` amortized.

Space: `u/β = 2√(uN₀/t)` headers, `Σ r ≤ 4N + 4N·2β/t = O(N + √(uN₀/t))` region cells, `O(N)` log cells, times two zones and a factor 2 of garbage.

Existence of an isolating index: a random `h` isolates a set of `k ≤ c` keys with probability at least about `e^{−k²/r − kβ/(r−k)} ≥ e^{−t/2 − o(1)}`, so `2^{w_h}` indices suffice when `t ≤ (2 ln 2 − o(1))·w_h` (this is where `t = O(w)` comes from, as in the static construction).

## Simulation

`sim/dynamic_two_probe.py` implements the structure with probe counting; `sim/dynamic_tests.py` checks every answer against a reference map on seven workloads (random mix, concentrated keys, sorted dense keys, all values equal to 1, churn on 32 keys, sliding window, grow then shrink), `u = 2^20`, `N = 2^10`, `w = 32`, `t ∈ {1, 2, 4, 8}`. All answers were correct. Amortized cost per update: 3.4 to 21.5 probes, flat in `t` at this size (global rebuilds and capacity doublings dominate the constant). Space roughly scales as `1/√t`, for example 332 k, 242 k, 176 k, 132 k cells on the random workload for `t = 1, 2, 4, 8`, which is 8.5 to 9.4 times `√(uN/t)` (two zones and garbage).

## Limits and open questions

1. **Adaptive adversary.** The guarantee needs an oblivious adversary. `sim/adaptive_adversary.py` reads `j` and inserts an absent key whose slot is shared with another absent key (or gives an existing key the value `j`). Every such insertion forces a rebuild: cost per update about `2k` (21.6, 69.7, 260, 515 probes for bucket loads `k = 8, 32, 128, 256`), against about 6 for the same pattern with random keys. A deterministic structure with `O(t)` amortized updates and `O(√(uN/t))` space is open.
2. **Lower bound.** Against an oblivious adversary there is nothing to prove: the static bound is matched with `O(1)` expected updates (main claim). For deterministic structures the question is open. Every header state must leave at least one value undecodable for each key of its bucket (a cell has `2^w` contents and must also say "absent"), so an adaptive adversary can always force a header change by a value update. The simple deterministic scheme (direct addressing in buckets of `t` keys, one mask per bucket) uses `O(u/t + Nt)` cells with `O(t)` amortized updates. Whether deterministic structures need far more than `√(uN/w)` cells (for example `u^{1−o(1)}` when `u = N²` and `t = O(1)`) is open.
3. **Worst-case updates** (de-amortization) are not treated.
4. **Prior art.** Dynamic perfect hashing (Dietzfelbinger et al., 1994) and cuckoo hashing give constant-probe queries in linear space, but with keys stored next to values, which needs `w ≥ log u + (value bits)`. With full-word values that is not possible, which is why the isolation trick is used. We have not found this trade-off in the literature, but it is an elementary construction and may be known.
