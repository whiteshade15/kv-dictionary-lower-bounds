"""An adaptive adversary that sees the current hash index j can force a bucket rebuild
on every insertion: it inserts an absent key whose slot is shared with another absent key,
then deletes it. Cost per update then grows with the bucket load k (no O(1) amortized bound)."""
import sys, random; sys.path.insert(0, '.')
from dynamic_two_probe import Dyn
u, w, t = 2 ** 24, 32, 4
for k in [8, 32, 128, 256]:
    D = Dyn(u, w, t, seed=3); rnd = random.Random(1)
    for x in range(k): D.insert(x, rnd.randrange(1, 2 ** w))   # k keys in bucket 0 (k < beta)
    D.insert(10**7, 5); D.delete(10**7)   # settle the global size class first
    beta = D.beta; assert k < beta
    D.cost = 0; nupd = 0; f0 = D.rebuilds['fail']
    for _ in range(200):
        beta = D.beta; base, r, j, c = D.mem[("H", D.hz, 0)]
        slots = {}
        for o in range(beta): slots.setdefault(D.h(j, r, o), []).append(o)
        bad = [o for o in range(k, beta) if len(slots[D.h(j, r, o)]) > 1]
        if bad:   # key attack: absent key whose slot is shared
            x = bad[0]; D.insert(x, rnd.randrange(1, 2 ** w)); D.delete(x)
        else:     # value attack: give an existing key the value j (the mask)
            D.insert(0, j); D.insert(0, 1)
        nupd += 2
    print(f"k={k:4d} beta={beta} adaptive: cost/update={D.cost/nupd:6.1f}  forced rebuilds={D.rebuilds['fail']-f0}/200")
    D2 = Dyn(u, w, t, seed=3)
    for x in range(k): D2.insert(x, rnd.randrange(1, 2 ** w))
    D2.insert(10**7, 5); D2.delete(10**7)
    D2.cost = 0; beta = D2.beta
    for _ in range(200):
        x = rnd.randrange(k, beta); D2.insert(x, rnd.randrange(1, 2 ** w)); D2.delete(x)
    print(f"k={k:4d} oblivious (random keys, same pattern): cost/update={D2.cost/400:6.1f}")
