#!/usr/bin/env python3
"""Monte Carlo oracle for Prop 4.5 and the un-divided functional equation shape (design spike D-A).

Checks, for the uniform-type law of funceq_locality.law_unif:
  (a) P(E^k_ij) = nu(-i,j)/nu(1,-1) for the walk Z = (L,R), tau = inf{n>=1: L(n)<0}, step_tau = (-i,j), L(tau) = -k;
  (b) sum_{i>=k>=1,j} P(E^k_ij) = 1 (tau finite a.s. as nu mean of L-step is 0 here), i.e. sum nu(face)=nu(east).
Usage: python3 -I tools/ref/funceq_indep.py [N] [seed]
"""
import importlib.util, random, sys
spec = importlib.util.spec_from_file_location("fl", "/home/ewain/bipolar-universality/tools/ref/funceq_locality.py")
F = importlib.util.module_from_spec(spec); sys.modules["fl"] = F; spec.loader.exec_module(F)

def main(N=200000, seed=1):
    law = F.law_unif(3)
    items = list(law.items()); ks = [k for k, _ in items]; ws = [w for _, w in items]
    rnd = random.Random(seed)
    cnt = {}; done = 0; capped = 0
    for _ in range(N):
        L = 0; n = 0
        while True:
            (dl, dr) = rnd.choices(ks, ws)[0]; n += 1
            L += dl
            if L < 0:
                cnt[(-L, -dl, dr)] = cnt.get((-L, -dl, dr), 0) + 1; done += 1; break
            if n > 5000: capped += 1; break
    nu_e = law[(1, -1)]
    worst = 0.0
    for (k, i, j), c in sorted(cnt.items()):
        pred = law[(-i, j)] / nu_e
        p = c / N
        sd = (pred * (1 - pred) / N) ** .5
        worst = max(worst, abs(p - pred) / max(sd, 1e-12))
    print(f"N={N} stopped={done} capped={capped} sum_hat={done/N:.4f} #(k,i,j)={len(cnt)} max z-score={worst:.2f}")
    assert worst < 5.0, "Prop 4.5 mismatch"
    print("funceq_indep OK")

if __name__ == "__main__":
    main(*(int(a) for a in sys.argv[1:]))
