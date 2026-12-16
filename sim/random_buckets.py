"""Same structure, but buckets are a random partition of [u] (keys go through a secret random
permutation pi before bucketing). Against an oblivious adversary every bucket then holds O(1)
keys in expectation, so a failed insertion costs O(1) and the t trade-off disappears."""
import sys, random, math, time; sys.path.insert(0, '.')
from dynamic_two_probe import Dyn
from dynamic_tests import workloads

class DynPerm:
    def __init__(s, u, w, t, seed=0):
        s.D = Dyn(u, w, t, seed); p = list(range(u)); random.Random(seed + 99).shuffle(p); s.pi = p
    def insert(s, x, v): s.D.insert(s.pi[x], v)
    def delete(s, x): s.D.delete(s.pi[x])
    def query(s, x): return s.D.query(s.pi[x])

def run(cls, u, w, t, ops, seed):
    D = cls(u, w, t, seed); ref = {}; peak = 0
    for (op, x, v) in ops:
        if op == "ins": D.insert(x, v); ref[x] = v
        else: D.delete(x); ref.pop(x, None)
        peak = max(peak, len(ref))
    for y in ref: assert D.query(y) == ref[y]
    r = random.Random(seed)
    for _ in range(5000):
        y = r.randrange(u); assert D.query(y) == ref.get(y)
    return (D.D if cls is DynPerm else D), peak

if __name__ == "__main__":
    u, N, w = 2 ** 20, 2 ** 10, 32
    for t in [1, 4, 8, 12]:
        rnd = random.Random(5)
        for name, ops in workloads(u, N, w, rnd).items():
            if name not in ("random+mix", "concentrated", "sorted-dense", "churn"): continue
            out = []
            for cls in (Dyn, DynPerm):
                D, peak = run(cls, u, w, t, ops, seed=t)
                out.append(f"{D.cost/len(ops):6.2f} fail={D.rebuilds['fail']:4d}")
            print(f"t={t:2d} {name:13s} contiguous: {out[0]} | random buckets: {out[1]}  (correct)", flush=True)
