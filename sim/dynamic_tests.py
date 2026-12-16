import random, math, sys, time
sys.path.insert(0, '.')
from dynamic_two_probe import run, Dyn

def workloads(u, N, w, rnd):
    V = lambda: rnd.randrange(1, 1 << w)
    W = {}
    keys = rnd.sample(range(u), N); ops = [("ins", x, V()) for x in keys]
    for _ in range(3 * N):
        if rnd.random() < .5: x = rnd.choice(keys); ops.append(("del", x, 0))
        else: x = rnd.randrange(u); keys.append(x); ops.append(("ins", x, V()))
    W["random+mix"] = ops
    st = rnd.randrange(u - 4 * N); ks = rnd.sample(range(st, st + 2 * N), N)
    W["concentrated"] = [("ins", x, V()) for x in ks] + [("del", x, 0) for x in ks[: N // 2]]
    W["sorted-dense"] = [("ins", x, V()) for x in range(st, st + N)]
    W["values=1"] = [("ins", x, 1) for x in rnd.sample(range(u), N)]
    S = rnd.sample(range(st, st + 64), 32); ops = []
    for _ in range(N):
        x = rnd.choice(S); ops.append(("ins", x, V())); ops.append(("del", rnd.choice(S), 0))
    W["churn"] = ops
    ops = []; win = []
    for i in range(4 * N):
        x = rnd.randrange(u); win.append(x); ops.append(("ins", x, V()))
        if len(win) > N: ops.append(("del", win.pop(0), 0))
    W["sliding window"] = ops
    ops = [("ins", x, V()) for x in rnd.sample(range(u), 4 * N)]
    ops += [("del", x, 0) for (_, x, _) in ops[: 4 * N - N // 8]]
    W["grow then shrink"] = ops
    return W

if __name__ == "__main__":
    rnd = random.Random(7)
    u, N, w = 2 ** 20, 2 ** 10, 32
    for t in [1, 2, 4, 8]:
        for name, ops in workloads(u, N, w, rnd).items():
            t0 = time.time()
            D, peak = run(u, w, t, ops, seed=t, check_every=7)
            nupd = len(ops)
            S = D.space(); ref = math.sqrt(u * peak / t)
            print(f"t={t} {name:16s} correct=True upd={nupd:5d} cost/upd={D.cost/nupd:6.2f} "
                  f"S={S:7d} S/sqrt(uN/t)={S/ref:5.2f} rebuilds={D.rebuilds} ({time.time()-t0:.0f}s)", flush=True)
