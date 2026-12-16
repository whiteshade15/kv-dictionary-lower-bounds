"""Simulator of the two-probe key-value construction (per-bucket regions, isolating hash,
mask taken from the hash index). Checks correctness and counts cells and header bits."""
import math, random, sys

def build(u, N, w, keys, vals, seed=1):
    lg = lambda x: max(1, math.ceil(math.log2(x)))
    w_h = w - lg(14*N) - lg(lg(14*N)) - 2
    beta = 2
    for _ in range(30):  # fixed point beta <-> lambda
        lam = max(1.0, 2*math.log(2)*(w_h - math.log2(beta) - 3))
        beta = max(2, math.ceil(math.sqrt(u*lam/N)))
    g = max(1, math.ceil(beta/lam))
    rnd = random.Random(seed)
    fam = {}
    def h(rsize, j, x):
        key = (rsize, j)
        if key not in fam:
            r2 = random.Random(hash((seed, rsize, j)))
            fam[key] = [r2.randrange(rsize) for _ in range(beta)]
        return fam[key][x % beta]
    buckets = {}
    for x in keys: buckets.setdefault(x//beta, []).append(x)
    nb = math.ceil(u/beta)
    header = [None]*nb
    region = []
    for bkt, P in buckets.items():
        k = len(P)
        need = max(g, math.ceil(4*k*beta/lam))
        blocks = 1
        while blocks*g < need: blocks *= 2
        r = blocks*g
        Pset = set(x % beta for x in P)
        vs = set(vals[x] for x in P)
        found = None
        for j in range(1, 2**w_h):
            hp = [h(r, j, x) for x in Pset]
            if len(set(hp)) < k: continue
            s = set(hp)
            if any(h(r, j, y) in s for y in range(beta) if y not in Pset): continue
            if j in vs: continue  # mask m_j = j must avoid the values
            found = j; break
        assert found is not None, "no isolating function"
        base = len(region)
        region.extend([0]*r)
        for x in P: region[base + h(r, found, x % beta)] = vals[x] ^ found
        header[bkt] = (base, r, found)
    def lookup(x):
        c = header[x//beta]
        if c is None: return None
        base, r, j = c
        d = region[base + h(r, j, x % beta)]
        return None if d == 0 else d ^ j
    S = nb + len(region)
    hdr_bits = lg(len(region)//g + 1) + lg(lg(14*N)) + w_h + 1
    return lookup, S, beta, lam, w_h, hdr_bits

if __name__ == "__main__":
    random.seed(0)
    for (u, N, w) in [(2**16, 2**8, 28), (2**18, 2**9, 30), (2**20, 2**10, 32)]:
        for mode in ["random", "clustered"]:
            if mode == "random": keys = random.sample(range(u), N)
            else:
                start = random.randrange(u - 4*N); keys = random.sample(range(start, start + 2*N), N)
            vals = {x: random.randrange(2**w) for x in keys}
            lookup, S, beta, lam, w_h, hb = build(u, N, w, keys, vals)
            ok = all(lookup(x) == vals[x] for x in keys)
            ks = set(keys)
            ok2 = all(lookup(x) is None for x in random.sample(range(u), 20000) if x not in ks)
            print(f"u=2^{int(math.log2(u))} N={N} w={w} {mode}: correct={ok and ok2} S={S} "
                  f"sqrt(uN)={int(math.sqrt(u*N))} beta={beta} lambda={lam:.1f} bits_entete={hb}<=w:{hb<=w}")
