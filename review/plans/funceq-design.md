# Design: functional equations (Prop 4.3), Prop 4.5, Prop 4.6, Cor 4.8 (spike D-A)

Status: design only, no production Lean. Probe stubs elaborate (section 5). Oracles pass (section 6).

## 1. Route (Route X, entry-vertex formula; replaces the paper's submap route)

Notation: Z=(L,R); tau = inf{n>=1 : L(n)<0} = `westTime 1` = `tauK (shiftSeq xi 0) (-1)`; E^k_ij = {L(tau)=-k, step_tau=face i j}, i>=k>=1, j>=0.
M' = M_{tau,infty} is built from zeta' = shiftN tau zeta (fresh walk, independent of F_tau, same law); X', Y' its Busemann functions.

1. Prop 4.5: P(E^k_ij) = nu(face i j)/nu(east). Strong Markov at tau (`map_shiftSeq_tau`, `strongMarkov_inter`) plus
   S_0 = 1 + (1-nu(east)) S_0 (S1's replacement for Steps 4-5), so no summation of P(E) is needed; a.s. finiteness of tau from the fluctuation library (`ae_oscZ`).
2. On E: x'_0 = x_{-1}, x'_{j+1} = y_J (J = i+1-k = |UL(m_{tau-1})|), and the z-path equals the leftmost path of M' (oracle F1, F2).
3. Increments: A = X(0)... precisely A = XDP(x_0,w)-XDP(y_J,w), B = XDP(y_J,w)-XDP(x_{-1},w), C = Y_{-1}(0)-Y_{-1}(1); A+B = X(0)-X(-1).
4. Locality (Claim R = BG25 Lemma 5.2 = Lean `contain_paths`): everything reachable from x_{-1} uses only edges of time >= tau (oracle F3, F7).
   Hence B = X'(j+1) and C = -Y'(1) via `busAlong_eq_of_isBusemann` + `QEmb` (distance-preserving quiver embedding, `halfToPlane_dist_eq`).
5. Entry formula (the new idea): paths from x_0 enter the future region only through {x'_m : m >= j+1} (`exists_ring_dart`, oracle F4), so
   A = opt_{0<=s<=ell}[ c_s + X'(j+1+s) - X'(j+1) ], opt = max (LDP) / min (SDP), c_s = past-subquiver distance x_0 -> s-th vertex of old UR path; c_s is F_tau-measurable (oracle F5, F6).
6. Joint independence given E: A is a function of F_tau-data and increments of X' with index >= j+2; B of increments with index <= j+1; C of Y'(1).
   `thm_1_7_i` (iid increments of X') and `prop_1_8_v` (Y' independent of X'|N) + strong Markov give A, B, C independent. No `lemma45` sides, no Jordan arguments.
7. Laws: B ~ X(j+1), C ~ -Y(1) by shift invariance (`map_shiftSeq_tau`). Law of A given E = law of -Y(J): needs Y(J) independent of E via `prop_4_1`
   (hatMap indep of hatMap') with bridges (L-A2) Y(J) is a measurable function of hatMap (W1 recovery `ae_phiHalf_hatMap` + `bdPhi`, `ae_Y_eq_bdPhi`, small) and
   (L-A3) 1_E is a ball event of hatMap' (the yellow face left of the root edge has type (j+1,i+1), k = number of its right-boundary edges before x_0; RISKIEST).
8. First-step analysis (S = X(1)-Y(1) = XDP(x_1,w)-XDP(y_1,w), S1 P8). x_0 has no incoming edge (`source_no_in`) and lambda_0 is the only edge of time <1, so distances from v != x_0 agree in M_0 and M_1 (QEmb).
   Case 1 (step 1 east) with k=1 at eta: S = A+B+C (telescopes); with L(eta)<0, and Case 3 (step 1 a face): x_1 = y_1, S = 0; Case 2 (face at eta consumes lambda_0, tail(lambda_eta)=x_0): S = X^1(j+1)-Y^1(1) (oracle F8).
9. Sum: P(X(1)-Y(1)=m) = 1_{m=0} nu(east) + sum_{i,j} nu(face i j) P(X'(j+1)-Y'(i+1)=m); multiply by e^{itm} and independence (Prop 1.8(v)) gives the un-divided identity
   PQ = nu(east) + sum_{x,y} nu(face x y) P^{y+1} Q^{x+1} for all real t, with (P,Q)=(conj G,H) (LDP) or (G,conj H) (SDP), G(s)=E e^{-+isX(1)}.
10. Divided forms (4.5)/(4.6): choose r>0 with G,H != 0 on (-r,r) (continuity at 0, G(0)=H(0)=1), divide by GH. Cor 4.8: telescoping A+B plus Prop 4.6 laws.

## 2. Busemann theorems and internals consumed

Frozen: `thm_1_7_i`, `thm_1_7_ii`, `thm_1_7_iii`, `prop_1_8_i`, `prop_1_8_ii`, `prop_1_8_iii`, `prop_1_8_v`, `prop_1_8_law_z`, `prop_3_7`, `prop_4_1`, `lemma_2_13_*`, `lemma_4_7`, `lemma_4_12`.
Internal: `map_shiftSeq_tau`, `ae_shiftSeq_tauZ`, `isCoordStoppingTime_tauStop`, `ae_zero_of_ae_tauK`, `strongMarkov_inter`, `lemma_4_3_stopping`, `lemma_4_3_left`;
`contain_paths`/`contain_arrows` (ContainPath.lean), `hat_no_past_out`, `exists_ring_dart` (ContainPlane.lean); `halfToPlaneAt`, `halfToPlane_dist_eq`, `QEmb`, `PlaneSubV`, `bh_endId`, `bh_beta_ae`;
`busLim`, `busLimY`, `busAlong_eq_of_isBusemann`, `measurable_busLim_shift`; `Zhat`, `ae_phiHalf_hatMap`, `bdPhi`, `ae_Y_eq_bdPhi`, `measurable_bdPhi`, `ae_busX_right_fn`, `indepFun_of_sides`;
`slices_determined`, `ae_increment_eq_slice`, `exists_measurable_factor_ae`, `qb_xdp_add`, `qb_admissible`, `lemma42_ae`, `source_no_in`.
Pitfalls: quiver trap F7 (always name the carrier `HalfPlane zeta` / `UsedHP`); `BallDet` is false (AUTO-31); never route through `sliceG` on quadrant walks; prefer reachability to Jordan arguments.

## 3. Key conventions checked

Face x y = paper's nu(-x,y); face type (y+1,x+1); `shiftSeq xi a i = xi (a+i+1)`; step n is `zeta (n-1)`.
Lean's `xWest` skips LL-chain interior vertices (AUTO-3), so the face source is the paper's x_{-1}.
(4.5)/(4.6) carry complex-conjugate bars (S1 T1). Open: confirm the sign of H (Y(1)) convention in the printed statement against PDF page of (4.5) before freezing `PQ`.

## 4. Packet list (order, size, risk)

| # | Packet | Owned files (new) | Size | Risk | Fable? |
|---|---|---|---|---|---|
| P1 | E-defs, tau identification, Prop 4.5 (strong Markov, S_0 recursion) | Internal/FuncEq/EEvent.lean, Prop45.lean | 800-1200 | medium | no |
| P2 | locality: plane/half-plane distance equality (`QEmb` + `contain_paths`) for v in {x_{-1}, y_J, z_1} | Internal/FuncEq/Locality.lean | 800-1200 | high | maybe |
| P3 | entry-set lemma + A formula (`exists_ring_dart`, past subquiver, c_s) | Internal/FuncEq/EntrySet.lean | 1000-1500 | high | maybe |
| P4 | identification of B, C with X', Y' (vertex ids x'_m, z-path, east-boundary admissible sequence transport) | Internal/FuncEq/BCIdent.lean | 1000-1500 | high | maybe |
| P5 | independence assembly via strong Markov (A,B,C given E; laws of B, C) | Internal/FuncEq/Indep.lean | 700-1000 | medium | no |
| P6a | (L-A2) Y(J) function of hatMap | Internal/FuncEq/YHat.lean | 300-500 | low | no |
| P6b | (L-A3) E as ball event of hatMap', Y(J) independent of E, law of A | Internal/FuncEq/EBall.lean | 700-1000 | highest | Fable candidate (after a failed Sonnet attempt) |
| P7 | first-step stage facts (x_1, y_1, leftOut under shift, Cases 1-3) | Internal/FuncEq/FirstStep.lean | 1000-1500 | high | no |
| P8 | assembly: un-divided and divided (4.5)/(4.6) | Internal/FuncEq/Assemble.lean | 600-900 | low-medium | no |
| P9 | Prop 4.6 and Cor 4.8 statements | Internal/FuncEq/Cor48.lean | 300-500 | low | no |

Dependencies: P1 -> P5; P2 -> P3 -> P4 -> P5; P6a, P6b -> P5(law of A); P7 independent of P2-P6; P8 needs P5, P7; P9 needs P5, P8. Estimated total about 7-11k lines.

## 5. Lean interface (probe `.lake/probes/funceq/Stubs.lean`, elaborated with `lake env lean`, only `sorry` warnings)

Caveat: the last three statements (`firstStep_case3`, `prop_4_6_indep`, `cor_4_8`) are placeholders (`True`); their exact shapes are fixed by packets P7, P5, P9 after P2-P4 decide the carrier of A, B, C.

```lean
module

public import BipolarBusemann.Internal.Section4.QBusLim
public import BipolarBusemann.Internal.Section4.ContainTau
public import BipolarBusemann.Frozen.Anchors.prop_4_1
public import BipolarBusemann.Frozen.Anchors.thm_1_7_i
public import BipolarBusemann.Frozen.Anchors.prop_1_8_v

open BipolarBusemann BipolarBusemann.Internal.Section4 MeasureTheory ProbabilityTheory
open scoped ENNReal

public section
noncomputable section

namespace BipolarUniversality.FuncEq

/-- E^k_ij : tau = n >= 1 is the first time L < 0, L(tau) = -k, step_tau = face i j (the paper's (-i,j)). -/
def EEvent (k i j : ℕ) (ζ : ℕ → Step) : Prop :=
  ∃ n : ℕ, westTime 1 ζ = (n + 1 : ℕ) ∧ ζ n = Step.face i j ∧ (ZwalkN ζ (n + 1)).1 = -(k : ℤ)

/-- sign of the exponent: LDP G(s)=E e^{-isX(1)}, SDP e^{+isX(1)} -/
def sgn : XDPKind → ℝ
  | .ldp => -1
  | .sdp => 1

/-- characteristic function of an integer-valued variable under W.lawZ -/
def charFun' (W : Weights) (f : (ℤ → Step) → ℤ) (s : ℝ) : ℂ :=
  ∫ ξ, Complex.exp (Complex.I * (s * (f ξ : ℝ))) ∂W.lawZ

-- Prop 4.5
theorem prop_4_5 (W : Weights) (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i) :
    W.lawN {ζ | EEvent k i j ζ} = W.nuMass (Step.face i j) / W.nuMass Step.east := by sorry

/-- first-step statistic S = X(1) - Y(1) of the plane maps, canonical versions -/
def stepS (xdp : XDPKind) (ξ : ℤ → Step) : ℤ := busLim xdp (shiftSeq ξ 0) 1 - busLimY xdp (shiftSeq ξ 0) 1

/-- G(s) = E exp(i s X(1)), H(s) = E exp(i s Y(1)) (sign convention folded into s by `sgn`) -/
def Gf (W : Weights) (xdp : XDPKind) (s : ℝ) : ℂ := charFun' W (fun ξ => busLim xdp (shiftSeq ξ 0) 1) (sgn xdp * s)
def Hf (W : Weights) (xdp : XDPKind) (s : ℝ) : ℂ := charFun' W (fun ξ => busLimY xdp (shiftSeq ξ 0) 1) (sgn xdp * s)

/-- face weight sum with P, Q the (conjugated, per kind) transforms -/
def faceSum (W : Weights) (P Q : ℂ) : ℂ :=
  ∑' st : Step, match st with
    | .east => 0
    | .face x y => ((W.nuMass (Step.face x y)).toReal : ℂ) * P ^ (y + 1) * Q ^ (x + 1)

/-- P, Q: LDP (conj G, H), SDP (G, conj H) -/
def PQ (W : Weights) : XDPKind → ℝ → ℂ × ℂ
  | .ldp, s => (starRingEnd ℂ (Gf W .ldp s), Hf W .ldp s)
  | .sdp, s => (Gf W .sdp s, starRingEnd ℂ (Hf W .sdp s))

-- Prop 4.3, un-divided form (all real s)
theorem prop_4_3_undivided (W : Weights) (xdp : XDPKind) (s : ℝ) :
    (PQ W xdp s).1 * (PQ W xdp s).2
      = ((W.nuMass Step.east).toReal : ℂ) + faceSum W (PQ W xdp s).1 (PQ W xdp s).2 := by sorry

-- Prop 4.3, divided form (4.5)/(4.6): exists r > 0, G, H nonzero on (-r, r), sum nu(face x y) P^y Q^(-x) / nu(east) = 1
theorem prop_4_3_divided (W : Weights) (xdp : XDPKind) :
    ∃ r > 0, ∀ s : ℝ, |s| < r → (PQ W xdp s).1 ≠ 0 ∧ (PQ W xdp s).2 ≠ 0 ∧
      ((W.nuMass Step.east).toReal : ℂ) = faceSum W (PQ W xdp s).1 (PQ W xdp s).2 /
        ((PQ W xdp s).1 * (PQ W xdp s).2) * ((W.nuMass Step.east).toReal : ℂ) := by sorry

-- first-step case split: S = A + B + C on E^1_{ij}; S = X^1(j+1) - Y^1(1) in Case 2; S = 0 in Case 3
theorem firstStep_case3 (W : Weights) (xdp : XDPKind) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k i j : ℕ, 1 ≤ k → k ≤ i → ξ 0 = Step.east →
      True := by sorry

-- Prop 4.6: given E^k_ij the three increments are independent with laws of -Y(J), X(j+1), -Y(1) (stated via mapped measures)
theorem prop_4_6_indep (W : Weights) (xdp : XDPKind) (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i) :
    True := by sorry

-- Cor 4.8 (telescoping A + B = X(0) - X(-1) and Prop 4.6)
theorem cor_4_8 (W : Weights) (xdp : XDPKind) : True := by sorry

end BipolarUniversality.FuncEq
end
end
```

## 6. Finite oracles (commands and outputs)

`python3 -I tools/ref/funceq_locality.py selftest` -> `funceq_locality selftest OK`.
`python3 -I tools/ref/funceq_locality.py run 400 7` -> `funceq_locality run OK`; per law x kind (ldp/sdp x tri/unif/sch) F1-F7 each held on all 400 windows
(e.g. ldp unif: F1 605 windows, F4 F5F6 F7 F1v 400, case1neg 96, case1zero 107, case2 112, case3 85; sch has no case2 / case1neg because its step set lacks them).
Checked: F1 structure at tau, F2 boundary of M', F3 containment, F4 entry set, F5/F6 entry formula and A formula, F7 locality of B, C, F8 first-step cases.
Fix recorded: in M_0 the face at eta consumes the whole UL boundary (LL stays empty), the source x_0 has leftmost out-edge = latest created.
`python3 -I tools/ref/funceq_indep.py 100000 1` -> `N=100000 stopped=64431 capped=35569 ... max z-score=3.02`, OK (Prop 4.5 frequencies; the cap at 5000 steps censors 36% of windows because the walk is critical, so only conditional agreement is tested, and the largest z-score 3.02 is mildly high; rerun with another seed before relying on it).
Not done: Monte Carlo of mutual independence of (A,B,C) given E and of Y(J) independent of E (relies on the Lean-proved Prop 4.1 anyway).

## 7. Risks and open questions

Riskiest: (1) L-A3 ball-event bridge (P6b); (2) vertex identification x'_m <-> old UR path across Glue (P3/P4), where literal comparison of M' and the M_0 stage is invalid; (3) first-step stage facts under shift (P7); (4) strong-Markov plumbing at random tau with measurability of A (opt over a random-length family).
Open: (a) sign convention of H and exact (4.5)/(4.6) printed form (section 3); (b) whether a direct A-law via symmetry avoids L-A3 (not found); (c) whether the entry formula needs finiteness of ell for tau finite only a.s.; (d) a.s. finiteness of tau when mean of L-step is 0 requires the oscillation library, check `ae_oscZ` hypotheses for general nu.

## 8. Orchestrator adjudication (2026-12-07, after `funceq-design-review.md`, verdict ACCEPT-WITH-CHANGES)

Route X is adopted (AUTO-10: a re-route that keeps Props 4.3, 4.5, 4.6 and Cor 4.8 as stated). All 11 review
findings are accepted:
- F1: the divided stub is replaced by the review's literal `zpow` form. The frozen text of Prop 4.3 is fixed in
  M2 from the PDF (conjugates as printed).
- F2: a new reach-closed comparison lemma replaces `QEmb` for non-full inclusions. P2 is re-estimated at
  1.5–2.5k lines and split if needed.
- F3: P6b (E as a function of `hatMap'`, k read from the root position) is split into P6b-1 (root position
  and k), P6b-2 (ball-event measurability) and P6b-3 (Y(J) ⊥ E, law of A). The total is 2–4k lines. Fable is a
  candidate only after a Sonnet stall.
- F4: a head variant of `exists_ring_dart` (about 50 lines) goes into P3.
- F5: the exact Prop 4.6 / Cor 4.8 statements are taken from the review as M2 drafts. `firstStep_case3` uses
  `ξ 1`.
- F6: the Prop 4.5 packet follows the paper's proof (time reversal, strong Markov at the upward hitting time,
  finiteness of S₀), with `ae_tauStop_ne_top` for a.s. finiteness of τ.
- Oracles: `law_unif`/`law_sch` in `funceq_*.py` are truncated and have drift. Worker briefs must use exactly
  centered finite-support laws for any quantitative check. Conditional-independence and law-of-A oracles are
  still to be written (packet P5/P6b precondition).
- Missing packet P0 is added: stage-level structure at τ (oracle F1/F2).
- Revised total: about 12–20k lines. Order: P0, P1 → P2 → P3/P4 → P6a, P6b-1..3 → P5 → P7 → P8 → P9.
