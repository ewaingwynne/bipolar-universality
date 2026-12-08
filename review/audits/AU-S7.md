# Audit AU-S7 (post-seal): cor_7_3, cor_1_11, cor_1_12, cor_1_13

Auditor: fresh Sonnet. Commands run: `git diff 8a87e41 -- <anchor>`, manifest inspection (python), `python3 -I tools/leanprobe.py abi|axioms|regions`,
`python3 -I tools/quiver_scan.py` (0 suspicious), a pp.explicit instance probe (deleted), reading of `source/paper.txt` L567-580, L632-654, L4783-4797 and the PDF text (exponents 2/dL, 2/dS, 1/dL, 1/dS), and of the frozen defs and providers.

Common findings
- Binder table (all four): W : Weights = STANDING (the (1.3)-(1.5) weights, bipolar-busemann frozen structure); delta, hdelta (0<delta), hdelta1 (delta<1) = SOURCE; inside the statement C, `1<C`, r/n >= 1 = SOURCE. Counts: SOURCE 3 (+W standing 1), STANDING 1, TYPING 0, RULED 0, EXCESS 0. No hidden bundle/Prop alias binder.
- Event sets are measurable (discrete sigma-algebra on MRight/MRightMarked; `measurableSet_stage_event` for `lawZ`), so `.real` is the true probability and the lower bound is not weakened by outer measure.
- Quiver/instance elaboration (pp.explicit probe): Cors 1.12/1.13 use `instQuiverStageVtx` (present edges of the KMSW state), Cors 1.11/7.3 use `PlanarMap.mapQuiver`. No mis-elaboration.
- gammaOf = sqrt((4/pi) arccos(-rho)) inverts (1.10) rho = -cos(gamma^2 pi/4) on gamma^2 in (0,2); dL = 2 - gamma^2/2, dS = 2 + gamma^2/2 match (1.13).
- Non-vacuity: `Weights` inhabited (sealed `example_baxter`: rho=-1/2, gamma^2=4/3, plus the six other families); delta in (0,1) non-empty; `IsQuadrantLaw W 0 mu` inhabited by `isQuadrantLaw_Phat` (used explicitly in `cor_7_3_of_lemma_7_8`); lemma 7.1 total mass finite/positive is sealed, so the laws are probability measures (`def_7_2_prob_proof`).
- Provider conditional helpers (`cor_7_3_of_lemma_7_8`, `cor_1_11_of_cor_7_3`, `cor_1_13_of_cellSdpUpper1`, `lemma_7_8_of_step1`, `cellSdpUpper1_of_dict`) are each applied to a proved theorem in the `*_proof` final term (`lemma_7_8`, `cor_7_3_proof`, `cellSdpUpper1`/`ae_sdpDict`, `hat_sdp_step1`). No `sorry/axiom/native_decide/admit` in Internal/Infrastructure/Frozen. `Frozen.Anchors` imports from Section7 are only sealed anchors (prop_1_5, cor_1_12) as intended; no DRAFT anchors remain.
- ERRATA AUTO-18 noted: affects only the proof of Lemma 7.8 (the proof uses the stronger `cellSdpUpper1_tail` future-arrow witness); the frozen statement of Cor 1.13 is the literal paper statement. Not a declaration issue.

## cor_7_3 (thm.cor_7_3.v1, paper.txt:L4783-4797)
SEAL: OK. Diff vs 8a87e41 is only `by sorry` -> `by exact BipolarUniversality.Internal.cor_7_3 W δ hδ hδ1`; state SEALED; prefix/suffix hashes match (`regions`); ABI sha 52785e50...d094 equals manifest.
DECLARATION_FIDELITY: PASS.
| Item | Source | Lean | Bin |
|---|---|---|---|
| law | Def 7.2 (M(r), z(r)) | `uTiltedLaw W r` on `MRightMarked r` | EXACT |
| delta in (0,1), C = C(delta) > 1, all r >= 1 | stated | `∃ C, 1<C ∧ ∀ r ≥ 1`, C after delta before r | EXACT |
| bullet 1 LDP(Source,Sink) in [C^-1 r^{2/dL}, C r^{2/dL}] | stated | `geodLen? ldp m.2.2.1 = some h`, real bounds | EXACT (geodLen? = XDP length of source-sink geodesic; also asserts existence) |
| bullet 2 SDP(Source,Sink) <= C r^{2/dS} | stated | `geodLen? sdp = some h`, `h <= C r^{2/dS}` | EXACT |
| bullet 3 y on right boundary, SDP(Source,y) >= C^-1 r^{2/dS} | stated | for every representative: source `IsSourceV` (unique, bipolar), `IsRightBdyVtx y`, `ceil(..) <= sdp.dist s y` | CONVENTION (rep-quantified, iso invariant; ceil equivalent since SDP in N ∪ {inf}; AUTO-12) |
| one C for the conjunction | "there exists C = C(delta)" for the list | joint C | CONVENTION (AUTO-12, literal reading) |
| right boundary vertex | Def 3.2 / 2.2 right boundary | present outer backward dart endpoints; same predicate as busemann `rightLen` | EXACT |
Counts: EXACT 5, CONVENTION 2, SAFE-STRONGER 0, WEAKER 0, EXCESS 0.
INHABITATION: OK (see common).
AXIOMS: propext, Classical.choice, Quot.sound (both `cor_7_3` and `Internal.cor_7_3`).
PROVIDER: OK (`cor_7_3_proof` = `cor_7_3_of_lemma_7_8 lemma_7_8`; lemmas 7.5-7.7 proved, 7.8 proved).
STATUS: PROVED

## cor_1_11 (thm.cor_1_11.v1, paper.txt:L567-580)
SEAL: OK. Diff is only the proof body (`by sorry` -> `by exact Internal.cor_1_11 ...`); SEALED; regions hashes match; ABI matches manifest.
DECLARATION_FIDELITY: PASS.
| Item | Source | Lean | Bin |
|---|---|---|---|
| law | Def 1.10 left-tilted | `leftTiltedLaw W r` on `MRight r` (mass (l+1) c^s prod omega^f) | EXACT |
| quantifiers, C > 1, r >= 1 | stated | same as cor_7_3 | EXACT |
| bullets 1, 2 | stated | `geodLen?` form, exponents 2/dL, 2/dS | EXACT |
| bullet 3 | stated | rep-quantified, ceil, `IsSourceV`, `IsRightBdyVtx` | CONVENTION (AUTO-12) |
| joint C | literal | joint | CONVENTION (AUTO-12) |
| edge-count remark L594-599 | excluded | absent | ruled out by R2 |
Counts: EXACT 3, CONVENTION 2, SAFE-STRONGER 0, WEAKER 0, EXCESS 0.
INHABITATION: OK. AXIOMS: standard three only.
PROVIDER: OK (`cor_1_11_proof` = `cor_1_11_of_cor_7_3 cor_7_3_proof`; the comparison `leftTilted_le_uTilted` with renewal constant `uConst` in (0,1], i.e. factor K = c_U^-1 rather than M^2 per the brief; the conditional helper is discharged by the proved `cor_7_3_proof`).
STATUS: PROVED

## cor_1_12 (thm.cor_1_12.v1, paper.txt:L632-637)
SEAL: OK. Proof body only; SEALED; regions and ABI match.
DECLARATION_FIDELITY: PASS.
| Item | Source | Lean | Bin |
|---|---|---|---|
| law | walk Z, i.i.d. steps (1.6) | `W.lawZ` on `ℤ → Step` | EXACT |
| M_{0,n} | KMSW on Z|[0,n] | `stage ξ 0 n`, `StageVtx` (ids < nv), quiver of present edges | EXACT (convention R4 P2) |
| C = C(delta) > 1, n >= 1 | stated | `∃ C, 1<C ∧ ∀ n ≥ 1` | EXACT |
| lower: C^-1 n^{1/dL} <= sup LDP | stated | `∃ x y, ceil(C^-1 n^{1/dL}) <= LDP x y` | CONVENTION (LDP integer/±inf; sup >= a iff some pair >= ceil a) |
| upper: sup LDP <= C n^{1/dL} | stated | `∀ x y, LDP x y <= floor(C n^{1/dL})`, WithBot (LDP = bot without path) | CONVENTION (equivalent) |
| exponent 1/dL | PDF | `1 / dL (gammaOf W)` | EXACT |
Counts: EXACT 3, CONVENTION 2, SAFE-STRONGER 0, WEAKER 0, EXCESS 0. Note: if LDP were `⊤` (unbounded) the upper bound excludes it, which matches "sup <= Cn^{1/dL}".
INHABITATION: OK (events measurable; lower bound uses non-trivial pair). AXIOMS: standard three.
PROVIDER: OK (`Cor112.lean`: `cor_1_12_proof`; `cellLdpLower`, `cellLdpUpper` proved; imports sealed prop_1_5).
STATUS: PROVED

## cor_1_13 (thm.cor_1_13.v1, paper.txt:L644-654)
SEAL: OK. Proof body only; SEALED; regions and ABI match.
DECLARATION_FIDELITY: PASS.
| Item | Source | Lean | Bin |
|---|---|---|---|
| law, M_{0,n}, C, n | as cor_1_12 | same | EXACT |
| lower/upper boundary | Def 3.2 (lower = LL ∪ LR, upper = UL ∪ UR) | `IsLowerBdyVtx`/`IsUpperBdyVtx`: endpoints of `LL++LR` / `UL++UR` | CONVENTION (R4 P2, Def 3.2 reading) |
| bullet 1: x lower, outgoing non-missing edge => y upper with SDP <= C n^{1/dS} | stated | `HasOutEdge` (present), `∃ y upper, sdp.dist <= floor(..)` | EXACT (SDP = inf without path is excluded by `<= floor`) |
| bullet 2: y upper, incoming non-missing => x lower | stated | `HasInEdge`, symmetric | EXACT |
| bullet 3: y lower, right of lambda_0 = (x_0 -> x_1), SDP(x_0,y) >= C^-1 n^{1/dS} | stated | `x.1 = (edge 0).tail`, `IsLRHeadVtx y` (head of an LR edge), ceil bound | CONVENTION (x_1 counted as right of lambda_0, R4 P2). I checked `KState.stepEast/stepFace`: LR starts as [0] and is only appended on east steps, so every LR head is x_1 or east of it; no vertex left of x_0 is admitted (no weakening) |
| joint C | literal | joint | CONVENTION (AUTO-12) |
Counts: EXACT 4, CONVENTION 3, SAFE-STRONGER 0, WEAKER 0, EXCESS 0.
INHABITATION: OK. AXIOMS: standard three.
PROVIDER: OK (`cor_1_13_proof` = `cor_1_13_of_cellSdpUpper1 cellSdpUpper1`; `cellSdpUpper1 = cellSdpUpper1_of_dict W δ hδ (ae_sdpDict W)`, all discharged; bullet 3 by `cellSdpLower`). Per ERRATA AUTO-18 the proof of bullet 1 uses the stronger future-tail witness; no statement change.
STATUS: PROVED

## Verdicts
cor_7_3: PROVED
cor_1_11: PROVED
cor_1_12: PROVED
cor_1_13: PROVED
