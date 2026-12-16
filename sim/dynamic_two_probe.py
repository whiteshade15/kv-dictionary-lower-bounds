"""Dynamic 2-probe key-value dictionary (cell-probe simulator).
Query = read header of bucket x//beta, then one data cell; 0 means empty, else value XOR j.
Updates: rebuild a bucket (fresh random isolating hash j) only when an insertion breaks
isolation, when the capacity class changes, or when the bucket's key log overflows.
Global rebuild when n doubles/quarters or the arena is full. Counts distinct cells touched."""
import math, random, sys

MASK64 = (1 << 64) - 1
def mix(z):
    z = (z + 0x9E3779B97F4A7C15) & MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return z ^ (z >> 31)

class Dyn:
    def __init__(s, u, w, t, seed=0, wh=24):
        s.u, s.w, s.t, s.wh = u, w, t, wh
        s.rng = random.Random(seed); s.seed = s.rng.getrandbits(62)
        s.mem = {}; s.ext = {}          # zone -> max index used (space accounting)
        s.n = 0; s.touched = None; s.cost = 0
        s.rebuilds = {"fail": 0, "cap": 0, "log": 0, "global": 0}
        s.hz = 0; s.az = 0; s.nonempty = set()
        s._setup(16)
    # ---- memory with probe counting -------------------------------------------------
    def rd(s, a):
        s.touched.add(a); return s.mem.get(a, 0)
    def wr(s, a, v):
        s.touched.add(a)
        if v == 0: s.mem.pop(a, None)
        else: s.mem[a] = v
        z, i = a[:-1], a[-1]; s.ext[z] = max(s.ext.get(z, -1), i)
    # ---- parameters ----------------------------------------------------------------
    def _setup(s, N0):
        s.N0 = max(16, N0)
        s.beta = max(2, math.ceil(math.sqrt(s.u * s.t / s.N0) / 2))   # r ~ 2 c beta / t
        s.nb = math.ceil(s.u / s.beta)
        s.arena_cap = 8 * s.N0 * max(4, math.ceil(2 * s.beta / s.t)) + 64
        s.bump = 0
    def h(s, j, r, o):
        return mix(s.seed ^ (j * 0x100000001B3) ^ (r << 40) ^ (o * 0x2545F4914F6CDD1D)) % r
    def rsize(s, c):
        return max(4, math.ceil(2 * c * s.beta / s.t))
    # ---- bucket rebuild --------------------------------------------------------------
    def _collect(s, b, hdr):
        base, r, j, c = hdr
        cnt = s.rd(("A", s.az, base + r))
        live, ln = cnt if cnt else (0, 0)
        P = {}
        for i in range(ln):
            x = s.rd(("A", s.az, base + r + 1 + i)) - 1
            if x in P: continue
            d = s.rd(("A", s.az, base + s.h(j, r, x % s.beta)))
            if d: P[x] = d ^ j
        return P
    def _free(s, b, hdr, P):
        base, r, j, c = hdr
        for x in P: s.wr(("A", s.az, base + s.h(j, r, x % s.beta)), 0)
        live, ln = s.mem.get(("A", s.az, base + r), (0, 0))
        for i in range(ln): s.wr(("A", s.az, base + r + 1 + i), 0)
        s.wr(("A", s.az, base + r), 0)
    def _place(s, b, P):
        """Allocate a region for bucket b holding P (dict x->v); returns False if arena full."""
        if not P:
            s.wr(("H", s.hz, b), 0); s.nonempty.discard(b); return True
        c = 1
        while c < len(P): c *= 2
        r = s.rsize(c)
        if s.bump + r + 1 + 4 * c > s.arena_cap: return False
        offs = {x % s.beta: v for x, v in P.items()}; vals = set(P.values())
        while True:   # uniform random isolating j (computation is free in the cell-probe model)
            j = s.rng.randrange(1, 1 << s.wh)
            if j in vals: continue
            occ = set(); ok = True
            for o in offs:
                p = s.h(j, r, o)
                if p in occ: ok = False; break
                occ.add(p)
            if not ok: continue
            if any(s.h(j, r, o) in occ for o in range(s.beta) if o not in offs): continue
            break
        base = s.bump; s.bump += r + 1 + 4 * c
        for x, v in P.items(): s.wr(("A", s.az, base + s.h(j, r, x % s.beta)), v ^ j)
        s.wr(("A", s.az, base + r), (len(P), len(P)))
        for i, x in enumerate(P): s.wr(("A", s.az, base + r + 1 + i), x + 1)
        s.wr(("H", s.hz, b), (base, r, j, c)); s.nonempty.add(b)
        return True
    def _rebuild_bucket(s, b, hdr, P, why):
        s.rebuilds[why] += 1
        if hdr: s._free(b, hdr, s._collect(b, hdr))
        if not s._place(b, P): s._global(extra=(b, P))
    def _global(s, extra=None, newN=None):
        s.rebuilds["global"] += 1
        allP = {}
        for b in list(s.nonempty):
            hdr = s.rd(("H", s.hz, b)); s.rd(("L", 0, b))   # aux list of nonempty buckets
            P = s._collect(b, hdr); s._free(b, hdr, P); s.wr(("H", s.hz, b), 0)
            allP.update(P)
        if extra:
            b, P = extra
            for x in list(allP):
                if x // s.beta == b: del allP[x]
            allP.update(P)
        s.nonempty = set()
        s.hz ^= 1; s.az ^= 1
        s._setup(newN if newN else max(len(allP), s.N0))
        groups = {}
        for x, v in allP.items(): groups.setdefault(x // s.beta, {})[x] = v
        for b, P in groups.items():
            ok = s._place(b, P)
            assert ok
            s.wr(("L", 0, b), 1)
    # ---- operations ------------------------------------------------------------------
    def query(s, x):
        s.touched = set()
        hdr = s.rd(("H", s.hz, x // s.beta))
        if not hdr: res = None
        else:
            base, r, j, c = hdr
            d = s.rd(("A", s.az, base + s.h(j, r, x % s.beta)))
            res = None if d == 0 else d ^ j
        assert len(s.touched) <= 2
        return res
    def _op(s, f):
        s.touched = set(); f(); s.cost += len(s.touched)
    def insert(s, x, v):
        assert 0 < v < (1 << s.w)
        s._op(lambda: s._insert(x, v))
    def _insert(s, x, v):
        b, o = divmod(x, s.beta)
        hdr = s.rd(("H", s.hz, b))
        if not hdr:
            s.n += 1
            if not s._place(b, {x: v}): s._global(extra=(b, {x: v}))
            else: s.wr(("L", 0, b), 1)
            return s._maybe_resize()
        base, r, j, c = hdr
        p = base + s.h(j, r, o)
        d = s.rd(("A", s.az, p))
        if d:                                   # present: overwrite value
            if v == j:
                P = s._collect(b, hdr); P[x] = v; s._rebuild_bucket(b, hdr, P, "fail")
            else: s.wr(("A", s.az, p), v ^ j)
            return
        s.n += 1
        live, ln = s.rd(("A", s.az, base + r))
        clash = v == j or any(s.h(j, r, z) == s.h(j, r, o) for z in range(s.beta) if z != o)
        if clash or live + 1 > c or ln + 1 > 4 * c:
            why = "fail" if clash else ("cap" if live + 1 > c else "log")
            P = s._collect(b, hdr); P[x] = v; s._rebuild_bucket(b, hdr, P, why)
        else:
            s.wr(("A", s.az, p), v ^ j)
            s.wr(("A", s.az, base + r + 1 + ln), x + 1)
            s.wr(("A", s.az, base + r), (live + 1, ln + 1))
        s._maybe_resize()
    def delete(s, x):
        s._op(lambda: s._delete(x))
    def _delete(s, x):
        b, o = divmod(x, s.beta)
        hdr = s.rd(("H", s.hz, b))
        if not hdr: return
        base, r, j, c = hdr
        p = base + s.h(j, r, o)
        if not s.rd(("A", s.az, p)): return
        s.n -= 1
        s.wr(("A", s.az, p), 0)
        live, ln = s.rd(("A", s.az, base + r))
        s.wr(("A", s.az, base + r), (live - 1, ln))
        if live - 1 == 0 or (c > 1 and 4 * (live - 1) < c):
            P = s._collect(b, hdr); s._rebuild_bucket(b, hdr, P, "cap")
        s._maybe_resize()
    def _maybe_resize(s):
        if s.n > 2 * s.N0 or (s.N0 > 16 and 4 * s.n < s.N0):
            s._global(newN=s.n)
    def space(s):
        return sum(i + 1 for i in s.ext.values())

def run(u, w, t, ops, seed=0, check_every=1):
    D = Dyn(u, w, t, seed)
    ref = {}
    peakN = 0
    for k, (op, x, v) in enumerate(ops):
        if op == "ins": D.insert(x, v); ref[x] = v
        else: D.delete(x); ref.pop(x, None)
        peakN = max(peakN, len(ref))
        if k % check_every == 0:
            for y in list(ref)[:3] + [x]: assert D.query(y) == ref.get(y), (k, y)
    for y in ref: assert D.query(y) == ref[y]
    rnd = random.Random(seed + 1)
    for _ in range(5000):
        y = rnd.randrange(u); assert D.query(y) == ref.get(y)
    return D, peakN
