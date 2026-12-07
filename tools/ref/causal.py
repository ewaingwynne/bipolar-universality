#!/usr/bin/env python3
"""Reference checks for Section 8 (gamma = 0, causal maps): Lemmas 8.1, 8.2 and the Donsker step of Prop 1.14.

The KMSW machine `Light` is imported by path from tools/ref/prop43_mc.py (a re-implementation validated against
/home/ewain/bipolar-busemann/tools/ref/kmsw.py by audit S1; prop114_diam.py reuses it too).  Maps are built from
walks with steps in {(1,-1)} u {(-h,h): h>=0} (law nu^0 of (1.25), only the support matters here), missing edges are NOT
edges (Def 3.1).  Checks, exhaustive over all step words of length <= N over a small alphabet, for every prefix n:

 C1  Lemma 8.1 on M^0_{0,n}: for all vertices x,y the min and max lengths of directed paths x->y coincide.
 C2  Lemma 8.1 also on the completed map Mbar (missing edges made non-missing, oriented as drawn): Mbar is
     bipolar (one source s, one sink) and has the same path-length property (proof of Lemma 8.2 uses this).
 C3  Lemma 8.2: diam_L = diam_S = 1 + D_n  (diam_S = sup over pairs with SDP < infinity, x=y allowed).
 C4  length of the upper-left boundary = L(n) - min_{[0,n]} L + 1   (the proof of Lemma 8.2 says "exactly L - min",
     citing [BGW26a, Lemma 2.7(1)], which carries the +1); recursion (8.2) is false as printed (needs 1 + ...).
 C5  proof structure of Lemma 8.2: M_{n+1} has exactly one more non-missing edge, terminal vertex y of lambda_{n+1}
     has no outgoing non-missing edge, max_x LDP(x,y) = |UL(M_{n+1})|, and s = initial vertex of UL is the source of Mbar.
 C6  necessity of gamma = 0: with a face of type (a,b), a != b, Lemma 8.1 fails (explicit witness).
 C7  Donsker step: E[sup_t (B_t - inf_{s<=1} B_s)] (range) vs E[max drawup] by Monte Carlo on random walks:
     the functional printed in the proof of Prop 1.14 (inf over s in [0,1]) is the range, not the drawup.

 C8  Corollary 1.13 proof (time reversal): the KMSW map of the reversed walk
     (R(n-.)-R(n), L(n-.)-L(n)) is, as a rooted planar map with missing-edge flags, M_{0,n} with all edge orientations reversed
     (root dart: the reversed lambda_n), and the step law of the reversed walk is nu~(-x,y) = nu(-y,x).

Usage: python3 -I tools/ref/causal.py selftest      (fast)   |  python3 -I tools/ref/causal.py full  (N=9, slower)
"""
import importlib.util
import itertools
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("prop43_mc", os.path.join(HERE, "prop43_mc.py"))
p43 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(p43)


def edges_of(M, completed):
    return [(M.Et[e], M.Eh[e]) for e in range(len(M.Et)) if completed or not M.Emiss[e]]


def topo(nv, E):
    out = [[] for _ in range(nv)]
    indeg = [0] * nv
    for a, b in E:
        out[a].append(b)
        indeg[b] += 1
    order, st = [], [v for v in range(nv) if indeg[v] == 0]
    deg = indeg[:]
    while st:
        v = st.pop()
        order.append(v)
        for w in out[v]:
            deg[w] -= 1
            if deg[w] == 0:
                st.append(w)
    assert len(order) == nv, "cycle"
    return out, indeg, order


def path_ranges(nv, E):
    """lo[x][y], hi[x][y] = min / max number of edges of a directed path x->y (None if none); multi-edges allowed."""
    out, indeg, order = topo(nv, E)
    lo = [dict() for _ in range(nv)]
    hi = [dict() for _ in range(nv)]
    for s in range(nv):
        l, h = {s: 0}, {s: 0}
        for v in order:
            if v not in l:
                continue
            for w in out[v]:
                c = l[v] + 1
                l[w] = c if w not in l else min(l[w], c)
                c = h[v] + 1
                h[w] = c if w not in h else max(h[w], c)
        lo[s], hi[s] = l, h
    return lo, hi, indeg, out


def drawup(Ls):
    mn, dr = Ls[0], 0
    for v in Ls:
        mn = min(mn, v)
        dr = max(dr, v - mn)
    return dr


def check_walk(steps, strict81=True, verbose=False):
    """Run all of C1-C5 for every prefix of `steps`.  Returns the first failing check name or None."""
    M = p43.Light()
    Ls = [0]
    prev_ne = 1
    res = {"C1": True, "C2": True, "C3": True, "C4": True, "C5": True, "(8.2)printed": True}
    prev_diam = None
    for n in range(0, len(steps) + 1):
        if n > 0:
            M.step(steps[n - 1])
            Ls.append(Ls[-1] + steps[n - 1][0])
        nv = M.nv
        E = edges_of(M, False)
        lo, hi, indeg, out = path_ranges(nv, E)
        # C1
        if any(lo[x][y] != hi[x][y] for x in range(nv) for y in lo[x]):
            res["C1"] = False
        # C2
        Ec = edges_of(M, True)
        loc, hic, indc, outc = path_ranges(nv, Ec)
        srcs = [v for v in range(nv) if indc[v] == 0]
        snks = [v for v in range(nv) if not outc[v]]
        if len(srcs) != 1 or len(snks) != 1 or any(loc[x][y] != hic[x][y] for x in range(nv) for y in loc[x]):
            res["C2"] = False
        if len(srcs) == 1 and any(v not in hic[srcs[0]] for v in range(nv)):
            res["C2"] = False
        # C3
        dl = max(max(hi[x].values()) for x in range(nv))
        ds = max(max(lo[x].values()) for x in range(nv))
        Dn = drawup(Ls)
        if not (dl == ds == 1 + Dn):
            res["C3"] = False
        # C4
        ul = len(M.UL)
        if ul != Ls[-1] - min(Ls) + 1:
            res["C4"] = False
        # printed (8.2): diam(n+1) = max(diam(n), L(n+1) - min L)  -- should FAIL as soon as the first step is (1,-1)
        if prev_diam is not None:
            if dl != max(prev_diam, Ls[-1] - min(Ls)):
                res["(8.2)printed"] = False
        # C5
        ne = len(E)
        if n > 0:
            lam = M.UL[-1]
            y = M.Eh[lam]
            if ne != prev_ne + 1 or out[y] != [] and any(not M.Emiss[e] and M.Et[e] == y for e in range(len(M.Et))):
                res["C5"] = False
            best = max(hi[x][y] for x in range(nv) if y in hi[x])
            if best != ul:
                res["C5"] = False
            s0 = M.Et[M.UL[0]]
            if len(srcs) == 1 and srcs[0] != s0:
                res["C5"] = False
        prev_ne, prev_diam = ne, dl
    return res


def exhaustive(N, alphabet, quiet=False):
    agg = {}
    cnt = 0
    for n in range(1, N + 1):
        for w in itertools.product(alphabet, repeat=n):
            r = check_walk(list(w))
            for k, v in r.items():
                agg[k] = agg.get(k, True) and v
            cnt += 1
    if not quiet:
        print("exhaustive N<=%d, alphabet %s: %d words; results %s" % (N, alphabet, cnt, agg))
    return agg


A0 = [(1, -1), (0, 0), (-1, 1), (-2, 2)]


def c6_witness():
    """gamma != 0: a (3,2)-face breaks Lemma 8.1 on M_{0,n}.  Search small words over (1,-1),(-1,2),(-2,1),(0,0)."""
    alph = [(1, -1), (-1, 2), (-2, 1), (0, 0), (-1, 1)]
    for n in range(1, 7):
        for w in itertools.product(alph, repeat=n):
            M = p43.Light()
            for s in w:
                M.step(s)
            lo, hi, _, _ = path_ranges(M.nv, edges_of(M, False))
            if any(lo[x][y] != hi[x][y] for x in range(M.nv) for y in lo[x]):
                return w
    return None


def c7(trials=4000, n=400, seed=5):
    rng = random.Random(seed)
    law = {(1, -1): 0.5, (-1, 1): 0.5}   # simple RW suffices for the L-marginal comparison
    rg = du = 0.0
    for _ in range(trials):
        L, Ls = 0, [0]
        for _ in range(n):
            L += 1 if rng.random() < 0.5 else -1
            Ls.append(L)
        rg += max(Ls) - min(Ls)
        du += drawup(Ls)
    return rg / trials / n ** 0.5, du / trials / n ** 0.5


def rev_walk(steps):
    """steps (dL,dR) = (-x,y) of Z|[0,n]; the reversed walk (R(n-j)-R(n), L(n-j)-L(n)) has step j equal to (-dR, -dL) of step n-j+1."""
    return [(-s[1], -s[0]) for s in reversed(steps)]


def rooted_iso(M1, root1, M2, root2, flip):
    """Is there a dart bijection M1 -> M2 commuting with phi and alpha (d <-> d^1), root1 -> root2, preserving missing
    flags, and with parity flip (d -> d' with d%2 != d'%2 if flip)?"""
    p1, p2 = M1.phi(), M2.phi()
    f = {root1: root2}
    st = [root1]
    while st:
        d = st.pop()
        e = f[d]
        for a, b in ((p1[d], p2[e]), (d ^ 1, e ^ 1)):
            if a in f:
                if f[a] != b:
                    return None
            else:
                f[a] = b
                st.append(a)
    if len(f) != len(p1) or len(set(f.values())) != len(p2):
        return None
    for d, e in f.items():
        if M1.Emiss[d // 2] != M2.Emiss[e // 2]:
            return None
        if ((d ^ e) & 1) != (1 if flip else 0):
            return None
    return f


def check_reversal(steps):
    M = p43.Light()
    for s in steps:
        M.step(s)
    Mr = p43.Light()
    for s in rev_walk(steps):
        Mr.step(s)
    lam_n = M.UL[-1]
    lamr_n = Mr.UL[-1]
    f = rooted_iso(Mr, 0, M, 2 * lam_n + 1, True)
    # the reversed map's last active edge corresponds to the reversed lambda_0 = backward dart of edge 0
    return f is not None and f[2 * lamr_n] == 1


def selftest():
    r = exhaustive(6, A0)
    assert all(r.values() if False else [r[k] for k in ("C1", "C2", "C3", "C4", "C5")]), r
    assert r["(8.2)printed"] is False   # printed recursion (8.2) is off by one
    w = c6_witness()
    assert w is not None
    print("C6 witness (Lemma 8.1 fails for a != b face):", w)
    rg, du = c7(1500, 200)
    print("C7 E[range]/sqrt(n) ~ %.3f (theory 2*sqrt(2/pi) = 1.596);  E[max drawup]/sqrt(n) ~ %.3f (theory sqrt(pi/2) = 1.253)" % (rg, du))
    assert rg > 1.4 and 1.1 < du < 1.4
    rng = random.Random(11)
    law = p43.__dict__.get("law0")
    for _ in range(40):  # random longer words, heavier alphabet
        n = rng.randint(7, 25)
        w = [rng.choice([(1, -1), (1, -1), (0, 0), (-1, 1), (-2, 2), (-3, 3)]) for _ in range(n)]
        r = check_walk(w)
        assert all(r[k] for k in ("C1", "C2", "C3", "C4", "C5")), (w, r)
    nrev = 0
    for n in range(1, 8):
        for w in itertools.product([(1, -1), (0, 0), (-1, 1), (-2, 2), (-1, 2), (-2, 1), (0, 2), (-3, 0)], repeat=min(n, 5)):
            assert check_reversal(list(w)), w
            nrev += 1
    print("C8 reversal: M~_{0,n} = (M_{0,n} reversed), rooted iso with missing flags, %d general words (incl. non-gamma=0 steps) OK" % nrev)
    print("causal selftest OK")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "full":
        print(exhaustive(9, [(1, -1), (0, 0), (-1, 1)]))
        print(exhaustive(7, [(1, -1), (0, 0), (-1, 1), (-2, 2), (-3, 3)]))
    else:
        selftest()
