# Review of `review/plans/funceq-design.md` (Route X for Props 4.3, 4.5, 4.6, Cor 4.8)

Reviewer: fresh refute-first review. Sources checked: PDF pp. 26-29 read as images ((4.1), (4.2), (4.5), (4.6) as printed),
`source/paper.txt` L1553-2373 (proofs of 4.5, 4.6, 4.3, Cor 4.8), `review/source-audit/S1.md` (T1, P6, P8, G1-G8, 3.3),
`review/M0-survey-busemann-api.md`, and the Lean sources under `.lake/packages/bipolarbusemann/BipolarBusemann/` (grep and read).
Oracles rerun by me. Two probe files were elaborated under `.lake/probes/review-da/` and deleted afterwards.

## Verdict: ACCEPT-WITH-CHANGES

The mathematics of Route X (section 1, steps 1-10) is correct as far as I can verify. Every identity checks against the paper:

- B = X'(j+1), C = -Y'(1).
- A = XDP(x_0,w) - XDP(y_J,w) = opt_s[c_s + X'(j+1+s) - X'(j+1)].
- A + B = X(0) - X(-1).
- The un-divided identity PQ = nu(east) + sum nu(face x y) P^{y+1} Q^{x+1}, with (P,Q) = (conj G, H) for LDP and (G, conj H) for SDP, is the correct conjugation-aware form of the paper's identity.
- It implies (4.5) and (4.6) exactly as printed in the PDF.
- The route proves Prop 4.6 and Cor 4.8 as stated, provided (L-A3) is done.

The Lean-facing parts need changes before any packet is briefed:

- One stub is false (`prop_4_3_divided`).
- The "QEmb" tool named for locality and first-step comparisons does not fit.
- `exists_ring_dart` has the wrong dart orientation for the entry lemma.
- Three stubs are `True` placeholders (one with an off-by-one index).
- The size and risk of the packets that contain real planar work are under-estimated.
- The oracle claims in section 6 contain an error (the laws used are not centered).

## Convention check (task item 1, sign and conjugation)

PDF p.27: LDP G(s) = sum_{k<=-1} g(k) e^{-isk}, H(t) = sum_{k<=-1} h(k) e^{-itk}. SDP: e^{+isk}, k >= -1.

PDF p.29: (4.5) is sum_{(i,j) in I} nu(i,j) conj(G)(t)^j H(t)^{-i} = 1, and (4.6) is sum nu(i,j) G(t)^j conj(H)(t)^{-i} = 1.

Here (i,j) = Step.vec, so face x y = (-x,y) and east = (1,-1).

Derivation for LDP, with real t:

- E e^{itX(1)} = conj G, because G(t) = E e^{-itX(1)}.
- E e^{-itY(1)} = H.
- So E e^{it(X(1)-Y(1))} = conj(G) H = P Q with (P,Q) = (conj G, H).

Derivation for SDP:

- E e^{itX(1)} = G.
- E e^{-itY(1)} = conj H.
- So the product is G conj(H).

The design's `sgn`, `Gf`, `Hf`, `PQ` match this. The printed (4.15) in the transcript (`G H`, no bar) is the T1 typo. The design's section 3 "Open: confirm sign of H" is therefore **resolved: no discrepancy**.

Dividing PQ = nu_e + sum_face by PQ gives nu_e/(PQ) + sum_face nu P^y Q^x = 1. Here nu_e/(PQ) is the east term nu(1,-1) P^{-1} Q^{-1} of the printed sum. This is exactly (4.5)/(4.6).

I also rechecked the case bookkeeping of the paper's proof against the design:

- E~0 gives nu(-i,j) P(X(j+1) - Y(i+1) = m), using that A, B, C have laws -Y(i), X(j+1), -Y(1) and Y has i.i.d. increments.
- Case 3 and E~{<0} give mass 1_{m=0} (nu(1,-1) - sum_{i>=1} nu(-i,j)) + 1_{m=0} sum_{i>=1} nu(-i,j) = 1_{m=0} nu(1,-1).
- The first step (0,j) gives i = 0, i.e. Y(1). Everything combines to the design's formula (step 9).

## Findings

### F1 (HIGH) `prop_4_3_divided` stub is false (design section 5)

Locator: the stub `prop_4_3_divided`, whose last conjunct is `nu_e = faceSum/(P*Q) * nu_e`.

Problem:

- The stub equates nu_e with (faceSum/(PQ)) nu_e.
- The true consequence of the un-divided identity is faceSum/(PQ) = 1 - nu_e/(PQ).
- At s = 0 (P = Q = 1) the stub says nu_e = (1 - nu_e) nu_e. This is false for 0 < nu_e < 1.
- So the stub cannot be proved and does not state (4.5) or (4.6).

Fix: state the printed equation literally with `zpow` and `Step.vec`:

```lean
theorem prop_4_3_divided (W : Weights) (xdp : XDPKind) :
    ∃ r > 0, ∀ s : ℝ, |s| < r →
      (PQ W xdp s).1 ≠ 0 ∧ (PQ W xdp s).2 ≠ 0 ∧
      Summable (fun st : Step => ((W.nuMass st).toReal : ℂ)
          * (PQ W xdp s).1 ^ (st.vec.2) * (PQ W xdp s).2 ^ (-st.vec.1)) ∧
      ∑' st : Step, ((W.nuMass st).toReal : ℂ)
          * (PQ W xdp s).1 ^ (st.vec.2) * (PQ W xdp s).2 ^ (-st.vec.1) = 1
```

Here `st.vec = (i,j)` is the paper's pair, `P^j Q^{-i}` is (4.5) with P = conj G and Q = H, and (4.6) is the SDP branch. Both are covered by the `PQ` selector.

The `Summable` and nonvanishing conjuncts are strengthenings (allowed). Without them the `tsum` and `zpow 0` junk values make the literal statement vacuous at points where G = 0.

Also use `Step.vec` in the un-divided `faceSum` or state the equivalence once. The anchor should be the divided form (as S1 P6 recommends). The un-divided identity is a graph node.

### F2 (HIGH) `QEmb` is not the right tool for locality (steps 4, 5, 8)

Locator: design section 1 step 4 ("B = X'(j+1) and C = -Y'(1) via `busAlong_eq_of_isBusemann` + `QEmb`"), step 8 ("distances from v != x_0 agree in M_0 and M_1 (QEmb)"), packets P2 and P7.

Evidence: `Internal/Section4/QEmb.lean:27`. `QEmb V W` requires

- `hom : forall a b, (a ⟶ b) ≃ (f a ⟶ f b)` (fully faithful), and
- `surj_inc` (the image contains every non-isolated vertex of W).

Neither holds for the two inclusions the design needs:

- **Future into full** (`PlaneSubV xi {t >= tau}` into `PlaneSubV xi {t >= 0}`): arrows of time < tau between image vertices exist (violates `hom`), and vertices incident only to past arrows are not in the image (violates `surj_inc`).
- **M_1 into M_0**: the arrow lambda_0 joins two image vertices, so it is not fully faithful.

`halfToPlane_dist_eq` (`ContainQEmb.lean:72`) only compares `HalfPlane (shiftSeq xi n)` with `PlaneSubV xi {t >= n}` for the same n. It is the right bridge at fixed n, but it does not relate M_0 and M_tau.

What the proofs actually need is a one-sided, reach-closed comparison lemma. Roughly:

- Let f : V -> W be an injective, arrow-faithful quiver map.
- Suppose every arrow of W leaving a vertex reachable from f(a) lies in the image.
- Then dist, `fin?` and the Busemann limits from f(a) agree.

The source is `contain_arrows` (`ContainPath.lean:139`, stated for k, n, v with tauK = n and xk = v, i.e. paths from x_{-1} only).

Further consequences:

- The M_0 east-vertex sequence `eastVtx (shiftSeq xi 0)` must be shown admissible in the M' quiver. This is hidden in P4's "east-boundary admissible sequence transport".
- The contain statement is only for paths from x_{-1}. For y_J and x'_m, reachability from x_{-1} through the new face's left boundary (future arrows) must be proved first.
- `IsBusemann` quantifies over all admissible sequences in the quiver, so uniqueness (`busAlong_eq_of_isBusemann`) only needs "w admissible in M' for the family". A literal transport of `IsBusemann` between the two quivers is not needed and should be avoided.

Fix:

- Add an explicit generic lemma `dist_eq_of_reachClosed` and `isBusemann_of_reachClosed` as the first deliverable of P2, and a separate small version for P7.
- Re-size P2 to 1500-2500 lines (design says 800-1200).

### F3 (HIGH) (L-A3) and the P6b estimate

Locator: section 1 step 7 (L-A3), P6b "700-1000 lines, Fable candidate", section 7 risk (1).

Problem:

- Prop 4.1 is the only available independence. `prop_4_1` is stated for `hatMap (shiftSeq xi n)` and `hatMap' (shiftSeq xi n)` with the Borel sigma-algebra on `LocalMap` (`Frozen/Local/instMeasurableSpaceLocalMap.lean`).
- E must therefore be shown to be a measurable function of `hatMap' zeta`. Y(J) must be shown to be a measurable function of `hatMap zeta`.
- (L-A2) for Y(J) is cheap and available: `ae_Y_eq_bdPhi` gives `Y = bdPhi X (Zhat (shiftSeq xi 0))` a.e.; `ae_phiHalf_hatMap` and `measurable_PhiHT` recover Zhat from hatMap.
- (L-A3) has no analogue in the dependency. In the Lean convention `hatMap'` flags the edges of beta^V as **missing** (docstring of `hatMap'`, Frozen/Quadrant/hatMap_prime.lean). The paper's wording "i+1-k non-missing edges along beta^V" therefore cannot be read off the flags.
- k must be read from the position of the root x_0 on the right boundary of hatMap'. The design notes "k = number of right-boundary edges before x_0", but the packet does not budget the decoder.
- The dependency's own analogous packages are large: `HatPrime*`, `BallDet*`, `Prop41*`, `Indep41*` total 14.8k lines. `Contain*` (all of BG25 Lemma 5.2 including the plane level) is 991 lines. The sizes of 700-1000 lines for a hatMap' ball decoder are optimistic by a factor of 2-4.

Fix:

- Split P6b into (i) a stage-level statement of E at tau (face type, k, J from `stageN` and `UL`/`LL` lengths; `Quadrant/Len.lean` has `UL.length = L - min + 1`), (ii) bridge to `hatMap'` via `bh_hatMap'`, (iii) ball decoder and measurability, (iv) apply `prop_4_1` at n = 0.
- Budget 2000-4000 lines.
- Keep the Fable option.
- Worth examining as a cheaper alternative: a walk-level proof that E is independent of Zhat. From `zl_zhat_lt` and `zl_zhat_eq`, Zhat zeta agrees with zeta up to index NLk zeta 0 - 2 and has an east step at NLk - 1 (this is the first time L < 0, i.e. tau when NLk zeta 0 = tau). This suggests an excursion decomposition at the walk level that avoids planar objects. I did not verify this.

### F4 (MED) `exists_ring_dart` has the wrong dart orientation for the entry lemma

Locator: section 1 step 5; P3.

Signature (`ContainPlane.lean:83`):

```lean
theorem exists_ring_dart (hV) (h : Sub213 xi n) {s t' σ' w} (hs : s < n)
    (hsw : Quot.mk (Glue xi) (s,false) = w) (ht' : n ≤ t') (htw : Quot.mk (Glue xi) (t',σ') = w) :
    ∃ r ∈ pathTimes xi n, ∃ b, Quot.mk (Glue xi) (r,b) = w
```

Problem:

- `(s,false)` is the tail of the past edge lambda_s (compare `tauK_spec`: `endId zeta n false = lambda_n^-`).
- The statement is about a vertex that is the **tail** of a past edge and touches a future edge.
- The entry formula needs the vertex that is the **head** of a past arrow and the tail of a future arrow, i.e. `(s,true)`.
- `hat_no_past_out` is exactly the tail version, and it says no such vertex exists besides x'_0 for vertices reachable from x'_0. This is the reason future paths cannot return, not the entry set.

What is needed: a head-version `exists_ring_dart_head`. The proof of `exists_ring_dart` goes through `ring_const` (Lemma42Ring.lean:52), which is generic in the dart z. The head dart's right face is `faceLeftOf s` (past side by `offRing_past`). So the lemma should be about 50 lines, not a new theory.

Beyond that, the exclusion of the ring vertices x'_0..x'_j and of beta^L from the past reachable set is not covered by any existing lemma. Oracle F4 tests it, but F4 is a finite statement. P3 should list this explicitly ("Reach_past(x_0) misses {x'_0..x'_j}").

### F5 (MED) Placeholders in section 5 and the exact statements for Prop 4.6 and Cor 4.8

Stubs that are `True` placeholders: `firstStep_case3`, `prop_4_6_indep`, `cor_4_8`. Prop 4.6 and Cor 4.8 are numbered results to be frozen, so they need exact statements now. Proposed statements are in the last section (both elaborate with `lake env lean`, only `sorry`).

`firstStep_case3` also has an off-by-one: it uses `xi 0 = Step.east`. The first step of the paper (zeta 0 with zeta = shiftSeq xi 0) is `xi 1`, since `shiftSeq xi a i = xi (a+i+1)`.

All other stubs (`EEvent`, `prop_4_5`, `stepS`, `Gf`, `Hf`, `faceSum`, `PQ`, `prop_4_3_undivided`) are faithful. I re-elaborated the extracted stub block as a file: it compiles with six `sorry` warnings. The probe file the design cites (`.lake/probes/funceq/Stubs.lean`) no longer exists.

Smaller points:

- `prop_4_5` is stated on `W.lawN` while Props 4.6, 4.3 and all Busemann anchors are on `W.lawZ` with `shiftSeq xi 0`. State the lawN version as the provider and the lawZ version as the anchor (`zl_map_shift0` transfers).
- `Gf` and `Hf` are defined by integrals, not by the paper's sums `sum g(k) e^{-isk}`. The two agree by `thm_1_7_iii` and `prop_1_8_iii` (supports). The design should record one lemma proving it, since the anchor will be audited against (4.1) and (4.2) literally.

### F6 (MED) Description of the proof of Prop 4.5 is wrong; packet P1 is incomplete

Locator: section 1 step 1; P1.

Problem:

- Step 1 claims "Strong Markov at tau (`map_shiftSeq_tau`, `strongMarkov_inter`) plus S_0 = 1 + (1-nu(east)) S_0".
- Strong Markov at tau is not what proves P(E) = nu S_0. The proof in the paper uses:
  1. Step 1: independence of the (n+1)-th step from the first n steps (fixed-time).
  2. Step 2: time-space reversal of the first n increments, in the dependency as `Fluct/Reversal.lean` (`revSeq`, `measurePreserving_revSeq`; one-dimensional ℤ-valued, which suffices because only L matters).
  3. Step 3: the occupation count before the up-crossing time of level i-k.
  4. Step 4: strong Markov at the **upward hitting time** tau_{i-k} of L. This is a different stopping time from tau. The dependency has `hitTime`, `ladderT`, and `SkipFreeStepLaw`; check what exists for upward hits of L.
- S1 G1's "simpler replacement" only replaces Step 5, and also gives S_0 = 1/nu_e without summing P(E).
- **S_0 < infty must be proved separately** (geometric bound). The recursion S_0 = 1 + (1-nu_e) S_0 has the solution S_0 = infty in ENNReal.
- a.s. finiteness of tau: use `ae_tauStop_ne_top W (-1)` (ContainTau.lean:80, no extra hypotheses, `westTime 1 = tauStop (-1)`). The design's open question (d) and its reference to `ae_oscZ` are unnecessary.

Fix: rewrite P1 with these sub-steps. The 800-1200 line estimate is plausible once `Fluct/Reversal.lean` is used.

### F7 (MED) Oracle section 6: the laws used are not centered; the "critical" explanation is wrong

Locator: section 6; `tools/ref/funceq_indep.py` and the `unif` and `sch` laws in `tools/ref/funceq_locality.py`.

Checked values (E[L-step] of each law): unif(3) = 0.189, unif(4) = 0.110, sch = 0.0039, tri = 0. Only `tri` has E[L] = 0 (requirement (1.7)).

Consequences:

- `funceq_indep.py` simulates a walk with positive drift. The 36% censoring at 5000 steps is real P(tau = infinity), not criticality. Its own output `sum_hat = 0.643` shows the sum of P(E) is not 1. The docstring claim (b) "sum P(E) = 1 (tau finite a.s. as nu mean of L-step is 0 here)" is false for this law.
- Part (a) (frequencies equal nu/nu_e) is still tested correctly. The formula S_0 = 1/nu_e holds for any upward skip-free walk that returns to 0 from below. This is a weaker check than the paper's statement because step 5 is untested.
- `funceq_locality.py` F1-F8 are deterministic statements about finite KMSW maps. They are valid for any step law, so the drift does not invalidate them. But the "mean-zero" framing in the docstring should be dropped.

What I ran:

- `python3 -I tools/ref/funceq_locality.py selftest` -> `funceq_locality selftest OK`.
- `python3 -I tools/ref/funceq_locality.py run 400 7` -> OK with the counts in the design.
- `python3 -I tools/ref/funceq_indep.py 100000 2` -> `N=100000 stopped=64291 capped=35709 sum_hat=0.6429 #(k,i,j)=24 max z-score=1.57`, `funceq_indep OK`. The z = 3.02 of seed 1 is not repeated.
- My own check with the exactly centered law nu(-x,y) = 2^{-x-y-3}, nu_e = 1/2 (geometric x and y, 150000 samples, cap 20000): done fraction 0.992, `P(E^1_{1,0})` = 0.1243 vs predicted 0.125, max z = 3.4 over about 100 cells. This agrees with Prop 4.5 including the sum 1.

Fix: replace `law_unif`/`law_sch` truncations by exactly centered laws in `funceq_indep.py` (use geometric sampling), or `law_tri`. Remove the "critical" remark.

What the oracles do not test, which should be said clearly in the design:

- **Conditional independence of (A,B,C) given E, and the law of A given E.** Not tested. The design admits this ("Not done"). F5/F6 only test the deterministic formula for A. `prop43_mc.py` tests the aggregate identity (TV about 0.003) but not the A, B, C structure.
- F4-F7 are on finite maps with target T = east tip (finite). They test deterministic identities for any far target, not the infinite Busemann increments. They are fine for what they claim.
- Claim "the z-path equals the leftmost path of M'" (F1/F2 in section 6) is only tested through z_1 = leftmost out-head of x_{-1} in the full map (F7). It is not tested against M' (only z_1 is needed for C, and it is plausible: all out-edges of x_{-1} are future and the rotation is the same). The identification across Glue is still a proof obligation (P4).
- F8 does not assert y_1 = z^1_1 in Case 1 with L(eta) = 0, nor y_1 = y^1_1 in Case 2. It checks the boundary structure and distance locality only.

A cheap test of the law of A given E that I recommend: simulate long windows from a centered law, compute the finite-target increments A = XDP(x_0,T) - XDP(y_J,T) and Y(J) = XDP(y_J,T) - XDP(x_0,T) (same T), and compare the empirical law of A on E^k_ij with that of -Y(J) over all samples, using T far from the root (e.g. 3000 steps after tau, still finite-window biased for heavy tails, so compare only small values).

### F8 (MED) Missing or under-sized packets

- No packet owns the stage-level structure at tau (F1/F2, S1 G2/G3): L(n) = |UL| - 1 - |LL|, the face at tau has type (j+1,i+1), x_{-1} = tail(lambda_tau), x'_{j+1} = y_J, UL(m_{tau-1}) is an initial segment of beta^V. Partial tools exist in `Quadrant/Len.lean`, but E-defs in P1 do not include this. Assign it to P2 or a new P2a (about 1000 lines).
- P2 (locality) per F2: 1500-2500, and it must include the generic reach-closed lemma and the admissibility of the M_0 east sequence in M'.
- P3 (entry set): 1500-2500, because of F4 and the reachability exclusions.
- P4 (vertex identification across Glue, x'_m, z-path, east admissible transport): 1500-2500.
- P6b: 2000-4000 (F3).
- P7 (first step): plausible at 1000-1500 only after the reach-closed lemma exists. The Case 1 with L(eta) = 0 identification (x^1_{-1} = x_0, y_1 = z^1_1) needs the same planar identification as P3-P4. Also shift invariance of `lawZ` under shifts by 1 and the independence of the first step from `shiftSeq xi 1`.
- Missing small packet: a.s. definedness and AEMeasurability of A, B, C, S and normalisation lemmas `busLim .. 0 = 0`, `busLimY .. 0 = 0`, `busLimZ .. 0 = 0`; this belongs to P5 (the measure-theoretic side of strong Markov at a random time: `strongMarkov_inter` needs `DepsBelow n (A inter {tau = n})`, and A involves countable-valued F_tau data; the conditional law is then computed event-wise).
- Overall estimate: about 12-20k lines, not 7-11k. The hidden difficulty is concentrated in F2, F4 (P2-P4), F3 (P6b) and the Case 1 identification of P7. P1, P5, P8, P9 are as described.

### F9 (LOW) Section 2 list of consumed declarations: mismatches and omissions

All names exist (grep). Under `Internal/Section4/` unless noted: `map_shiftSeq_tau` (ContainTau:99), `ae_shiftSeq_tauZ`, `isCoordStoppingTime_tauStop`, `ae_zero_of_ae_tauK`, `lemma_4_3_stopping`, `contain_paths`/`contain_arrows` (ContainPath:108,139), `hat_no_past_out`/`exists_ring_dart` (ContainPlane), `halfToPlaneAt` (HalfPlaneEdge:178), `halfToPlane_dist_eq`, `QEmb` (structure), `PlaneSubV`, `bh_endId`, `bh_beta_ae`, `busLim`/`busLimY`/`busLimZ`, `busAlong_eq_of_isBusemann`, `measurable_busLim_shift`, `Zhat`, `ae_phiHalf_hatMap` (RecoverFinal:40), `bdPhi` (BdDictLaw:27), `ae_Y_eq_bdPhi`, `measurable_bdPhi`, `source_no_in` (Quadrant/StructureMap:138), `strongMarkov_inter` (Infrastructure/Walk/StrongMarkov:92); frozen `prop_4_1`, `thm_1_7_i`, `prop_1_8_v`, `prop_1_8_law_z`.

Do not fit as listed:

- `QEmb`, see F2.
- `exists_ring_dart`, see F4.
- `map_shiftSeq_tau` gives only the law of `shiftSeq xi (tauZ xi k)` (lawN). Independence from F_tau comes from `strongMarkov_inter` (iid on `ℕ -> alpha`, stopping time tau, `hA : forall n, DepsBelow n (A inter {tau = n})`). Transfer from lawZ to lawN by `zl_map_shift0`.
- `qb_xdp_add`, `qb_admissible` (QBusCut) take `QbGood zeta` (quadrant walks with cut vertices). They are not applicable to the half-plane maps M_0, M'. Admissibility for the east sequence comes from `Thm16East.lean:86` / `Prop18YCore.lean:75` (`Admissible .. (seqOf (shiftSeq xi 0) (eastVtx ..))`).
- The slice family (`slices_determined`, `ae_increment_eq_slice`, `exists_measurable_factor_ae`, `ae_busX_right_fn`, `indepFun_of_sides`) is the machinery of Lemma 4.5 / Prop 4.7 (`RestS1*`, `SliceFactor*`). Section 1 step 6 says Route X uses no lemma45 sides. Drop them from the list unless a specific use is identified.

Missing from the list and needed: `ae_thm16`, `ae_prop18_y`, `prop18_z_unconditional` (the a.e. BusemannAlong for the canonical versions `busLim`, `busLimY`, `busLimZ`, needed as hypotheses of `thm_1_7_i` and `prop_1_8_v`); `measurable_busLimY_shift`, `measurable_busLimZ_shift`; `tauK_spec`, `ae_optE_tauK`, `ae_tauStop_ne_top`; `zl_map_shift0`; `Fluct/Reversal.lean`; `Quadrant/Len.lean`; `bh_hatMap'` and `Indep41Law.law_pair_tau1`.

### F10 (LOW) Independence and hypotheses (steps 5-7): sound, with these conditions

- tau a.s. finite: `ae_tauStop_ne_top` (unconditional, F6).
- E has positive probability exactly when nu(face i j) > 0 (Prop 4.5). In Lean `cond` of a null set is the zero measure and all the IndepFun/IdentDistrib statements hold trivially, so no hypothesis is required; keep `hnu` for source fidelity.
- Conditional independence given E: E in F_tau and all other data are functions of (F_tau-data c, theta_tau zeta). `strongMarkov_inter` is applied to events of the form E inter {c = c_0} (c countable-valued) against measurable sets of the shifted walk. The sets are measurable by `measurable_busLim`, `measurable_busLimY`, `measurable_busLimZ`.
- The three groups c, (X' increments, split at index j+1 vs j+2), and Y' are independent: iid increments (`thm_1_7_i`, transported from lawZ to the shifted law by `map_shiftSeq_tau` and `zl_map_shift0`), and `prop_1_8_v`. A is a function of c and the X'-increments of index >= j+2, B of increments <= j+1, C of Y'. This gives mutual independence given E, as in section 1 step 6.
- The law of A given E comes only from (L-A2)+(L-A3)+Prop 4.1 (F3). The entry formula is used only for independence, not for the law. This is correct and economical; note that Remark 4.4's "no comparison needed" is not contradicted: the opt only appears internally.
- c_s may be undefined (unreachable in the past): the opt ranges over the reachable entry vertices, as the oracle F5 does. y_J is always reachable (via beta^V), so the family is nonempty.

### F11 (LOW) Typos and clarity in the design

- Step 8 labels: "Case 2 (face at eta consumes lambda_0, tail(lambda_eta) = x_0): S = X^1(j+1) - Y^1(1)" is garbled. The description "face at eta consumes lambda_0" is Case 1 with L(eta) = 0 (where S = A+B+C ~ X(j+1) - Y(i+1)); the paper's Case 2 is the first step (0,j) with S = X^1(j+1) - Y^1(1) (this is what the oracle's `case2` counts). Fix before it goes into a worker brief.
- Section 3 says (4.5)/(4.6) "carry complex-conjugate bars" and leaves the H sign open; resolved above.
- Section 4 dependencies line: P8 also needs the first-step independence from `shiftSeq xi 1` and `lawZ` shift-invariance, not only P5 and P7.

## Proposed exact Lean statements (elaborated, `sorry` only)

Elaborated in a probe against `public import BipolarBusemann.Internal.Section4.QBusLim`, `...ContainTau`, `Frozen.Anchors.prop_4_1`, with the design's `EEvent`. Here `busLimY`, `busLimZ` are X, Y, Y_{-1}-type Busemann functions of M_{0,infty}, each normalised to 0 at index 0 (`busLim X zeta k = busAlong .. (xk k) (xk 0)` etc.).

```lean
/-- Prop 4.6.  Under `cond lawZ E^k_ij` the three increments are independent, and each has the law of the
corresponding unconditional increment of an independent copy (Y', X', Y'' independent of the events). -/
theorem prop_4_6 (W : Weights) (xdp : XDPKind) (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i)
    (hν : 0 < W.nuMass (Step.face i j)) :
    let μE : Measure (ℤ → Step) := ProbabilityTheory.cond W.lawZ {ξ | EEvent k i j (shiftSeq ξ 0)}
    -- I_{x_0,y_{i+1-k}} = Y(0) - Y(i+1-k), I_{y_{i+1-k},x_{-1}} = Y(i+1-k) - X(-1), I_{z_0,z_1} = Y_{-1}(0) - Y_{-1}(1)
    let Ix : (ℤ → Step) → ℤ := fun ξ =>
      busLimY xdp (shiftSeq ξ 0) 0 - busLimY xdp (shiftSeq ξ 0) (i + 1 - k)
    let Iy : (ℤ → Step) → ℤ := fun ξ =>
      busLimY xdp (shiftSeq ξ 0) (i + 1 - k) - busLim xdp (shiftSeq ξ 0) (-1)
    let Iz : (ℤ → Step) → ℤ := fun ξ =>
      busLimZ xdp (shiftSeq ξ 0) 0 - busLimZ xdp (shiftSeq ξ 0) 1
    iIndepFun ![Ix, Iy, Iz] μE ∧
    IdentDistrib Ix (fun ξ => busLimY xdp (shiftSeq ξ 0) 0 - busLimY xdp (shiftSeq ξ 0) (i + 1 - k)) μE W.lawZ ∧
    IdentDistrib Iy (fun ξ => busLim xdp (shiftSeq ξ 0) (j + 1) - busLim xdp (shiftSeq ξ 0) 0) μE W.lawZ ∧
    IdentDistrib Iz (fun ξ => busLimY xdp (shiftSeq ξ 0) 0 - busLimY xdp (shiftSeq ξ 0) 1) μE W.lawZ
```

The right-hand sides under `W.lawZ` are the laws of Y'(0) - Y'(i+1-k), X'(j+1) - X'(0), Y''(0) - Y''(1) for independent copies (Prop 1.8(ii)(i) and `prop_1_8_law_z` identify Y'' with Y). The "independent copies" part of the paper's sentence is exactly the joint independence plus these marginal identifications, because the three coordinates are independent under `μE` and each marginal equals the corresponding unconditional law. Independence of the events is the statement that the marginals are unconditional laws.

```lean
/-- (A,B) of Cor 4.8 as functions of the one-sided walk: A = i+1-k, B = j+1 on E^k_ij (junk (0,0) off the a.s. event). -/
def τW (ζ : ℕ → Step) : ℕ := (westTime 1 ζ).toNat

def pairAB (ζ : ℕ → Step) : ℕ × ℕ :=
  match ζ (τW ζ - 1) with
  | .east => (0, 0)
  | .face i j => (i + 1 - (-(ZwalkN ζ (τW ζ)).1).toNat, j + 1)

/-- Cor 4.8, conditional on `(A,B) = (a,b)`; `Y'`, `X'` are the first and second coordinate of the product space. -/
theorem cor_4_8 (W : Weights) (xdp : XDPKind) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hP : 0 < W.lawZ {ξ | pairAB (shiftSeq ξ 0) = (a, b)}) :
    (ProbabilityTheory.cond W.lawZ {ξ | pairAB (shiftSeq ξ 0) = (a, b)}).map
        (fun ξ => busLim xdp (shiftSeq ξ 0) 0 - busLim xdp (shiftSeq ξ 0) (-1)) =
      (W.lawZ.prod W.lawZ).map (fun p : (ℤ → Step) × (ℤ → Step) =>
        (busLimY xdp (shiftSeq p.1 0) 0 - busLimY xdp (shiftSeq p.1 0) a) +
        (busLim xdp (shiftSeq p.2 0) b - busLim xdp (shiftSeq p.2 0) 0))
```

Notes on `cor_4_8`:

- The paper's "conditional on all events E^k_ij and on the pair (A,B)": E is finer than (A,B), and on E^k_ij the pair is the constant (i+1-k, j+1). The atom form is the faithful formalisation of "X(0)-X(-1) =d -Y'(A) + X'(B), (Y',X') independent copies independent of the events and (A,B)".
- Add the per-event version as the primary statement, which is what the paper's proof actually shows (a one-line consequence of `prop_4_6` plus telescoping):

```lean
theorem cor_4_8_event (W : Weights) (xdp : XDPKind) (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i)
    (hν : 0 < W.nuMass (Step.face i j)) :
    (ProbabilityTheory.cond W.lawZ {ξ | EEvent k i j (shiftSeq ξ 0)}).map
        (fun ξ => busLim xdp (shiftSeq ξ 0) 0 - busLim xdp (shiftSeq ξ 0) (-1)) =
      (W.lawZ.prod W.lawZ).map (fun p : (ℤ → Step) × (ℤ → Step) =>
        (busLimY xdp (shiftSeq p.1 0) 0 - busLimY xdp (shiftSeq p.1 0) (i + 1 - k)) +
        (busLim xdp (shiftSeq p.2 0) (j + 1) - busLim xdp (shiftSeq p.2 0) 0))
```

- The telescoping step Y(0)-Y(J) + Y(J)-X(-1) = X(0)-X(-1) needs both Busemann limits to exist along the same east sequence a.s. (`ae_thm16`, `ae_prop18_y`) and `busLim .. 0 = 0 = busLimY .. 0`.
- Hypotheses `ha`, `hb` and `hP` can be dropped (the statement is trivial when the conditioning set is null); keep them for source fidelity.

For Prop 4.5, keep the design's stub but also state it on `lawZ`, with `EEvent k i j (shiftSeq ξ 0)`, as the anchor.

## Summary (10 lines)

1. Verdict: ACCEPT-WITH-CHANGES. The mathematics of Route X is correct, and it proves Prop 4.6 and Cor 4.8 as stated, given (L-A3).
2. Conventions: the stub (P,Q) = (conj G, H) for LDP and (G, conj H) for SDP matches (4.1), (4.2), (4.5), (4.6) in the PDF. The open question on the sign of H is resolved.
3. F1 HIGH: `prop_4_3_divided` is false (nu_e = (faceSum/PQ) nu_e). A literal replacement with `zpow`, `Step.vec`, and `Summable` is given.
4. F2 HIGH: `QEmb` (fully faithful, full image) does not apply to future-in-full or M_1-in-M_0. A reach-closed comparison lemma is needed, and P2 and P7 must be re-sized (1500-2500).
5. F3 HIGH: (L-A3) has no analogue in the dependency; hatMap' flags beta^V edges as missing. P6b is 2000-4000 lines, to be split. A walk-level alternative via `Zhat` is suggested.
6. F4 MED: `exists_ring_dart` is the past-tail version; the entry set needs a head version (about 50 lines via `ring_const`) and exclusions of x'_0..x'_j and beta^L.
7. F5 MED: `firstStep_case3`, `prop_4_6_indep`, `cor_4_8` are `True` placeholders; `firstStep_case3` uses `xi 0` instead of `xi 1`. Exact Prop 4.6 and Cor 4.8 statements are proposed (both elaborate).
8. F6 MED: the Prop 4.5 plan misstates the proof (needs time reversal and the upward hitting time, S_0 < infinity, and `ae_tauStop_ne_top` instead of `ae_oscZ`).
9. F7 MED: `law_unif`/`law_sch` are not centered (E[L] = 0.19, 0.11, 0.004), so the "critical" explanation and sum P(E) = 1 are false for them. My centered-law check passes (sum 0.992, z = 3.4). Conditional independence and the law of A are untested.
10. Packets: estimated total 12-20k lines, not 7-11k; missing stage-structure packet (F1/F2 of the oracle); section 2 omits `ae_thm16`, `ae_prop18_y`, `prop18_z_unconditional` and lists non-fitting declarations (`qb_*`, slice family).
