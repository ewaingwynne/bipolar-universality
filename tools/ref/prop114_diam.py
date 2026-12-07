#!/usr/bin/env python3
"""Reference check of the combinatorial core of Proposition 1.14 / Lemma 8.2 (gamma = 0 case, weights Omega^0):

   diam_L(M^0_{0,n}) = diam_S(M^0_{0,n}) = 1 + max_{0<=s<=t<=n} (L(t) - L(s))      (empirical identity, random walks)

where M^0_{0,n} is the KMSW map (Def 3.3) of a walk with steps (1,-1) and (-h,h), h >= 0, missing edges NOT edges.
This is a numerical test, not a proof; the +1 is irrelevant after division by n^{1/2}.
The KMSW machine is imported by path from tools/ref/prop43_mc.py (a re-implementation validated against
/home/ewain/bipolar-busemann/tools/ref/kmsw.py).

Usage: python3 -I tools/ref/prop114_diam.py selftest
"""
import importlib.util
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("prop43_mc", os.path.join(HERE, "prop43_mc.py"))
p43 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(p43)


def diameter(M, kind):
    nv = M.nv
    out = [[] for _ in range(nv)]
    indeg = [0] * nv
    for e in range(len(M.Et)):
        if M.Emiss[e]:
            continue
        out[M.Et[e]].append(M.Eh[e])
        indeg[M.Eh[e]] += 1
    order, st = [], [v for v in range(nv) if indeg[v] == 0]
    while st:
        v = st.pop()
        order.append(v)
        for w in out[v]:
            indeg[w] -= 1
            if indeg[w] == 0:
                st.append(w)
    assert len(order) == nv
    best = None
    pick = max if kind == "ldp" else min
    for s in range(nv):
        d = {s: 0}
        for v in order:
            if v not in d:
                continue
            for w in out[v]:
                c = d[v] + 1
                d[w] = c if w not in d else pick(d[w], c)
        m = max(d.values())
        best = m if best is None else max(best, m)
    return best


def law0(r=0.5, hmax=30):
    A = (1 - r) ** 2 / r ** 2
    w = {h: A * r ** h for h in range(1, hmax)}
    c = 1 / (1 + sum(w.values()))
    law = {(1, -1): c}
    for h in range(1, hmax):
        law[(-(h - 1), h - 1)] = c * w[h]
    t = sum(law.values())
    return {k: v / t for k, v in law.items()}


def selftest(trials=80):
    rng = random.Random(3)
    draw = p43.sampler(law0())
    for _ in range(trials):
        n = rng.randint(3, 90)
        steps = [draw(rng) for _ in range(n)]
        M = p43.Light()
        for s in steps:
            M.step(s)
        dl, ds = diameter(M, "ldp"), diameter(M, "sdp")
        L, Ls = 0, [0]
        for s in steps:
            L += s[0]
            Ls.append(L)
        mn, dr = 0, 0
        for v in Ls:
            mn = min(mn, v)
            dr = max(dr, v - mn)
        assert dl == ds == dr + 1, (steps, dl, ds, dr)
    print("prop114_diam selftest OK (diam_L = diam_S = 1 + max drawup of L in %d random walks)" % trials)


if __name__ == "__main__":
    selftest()
