# RESULTS — paper → Lean

Borga–Gwynne–Wang, *Universality of directed distances in bipolar-oriented planar maps* (91 pp., PDF dated 7 Dec 2026;
source pin: `source/SHA256SUMS`, `paper.txt` sha256 `692e4fe4…`; result numbers follow the compiled PDF
`source/universality.pdf`; locators `paper.txt:Lx-Ly`). Lean 4 `v4.36.0-rc2`, Mathlib `9d581dff` (`lake-manifest.json`).
Dependencies (read-only): `bipolarbusemann` = the sealed and audited formalization of the companion paper [BGW26a]
(`ewaingwynne/bipolar-busemann` @ `ca90e81`, private), and DLQG1 (`jacopoborga/DLQG1-bipolar-triangulations-Lean` @
`5c4602b`, Apache-2.0) over a closure-checked import set (`BipolarUniversality/Infrastructure/DLQG1Imports.lean`).
Secondary source used for proofs: [BG25] v2 (arXiv 2510.26123), whose §7 the paper's §7 adapts.

**Status: all 48 theorem anchors are sealed and audited PROVED.** Each anchor has no `sorry` and uses only the standard
axioms (`propext`, `Classical.choice`, `Quot.sound`). Each was checked after sealing by a fresh Sonnet statement audit
(`lean-statement-audit`: seal diff against the freeze, ABI pin, five-bin fidelity table against the source with EXCESS 0,
elaboration and quiver scan, inhabitation, axioms, provider sanity).

## 1. The results

Each anchor is one declaration in `BipolarUniversality/Frozen/Anchors/<file>.lean`, bound by
`frozen-anchor-manifest.json` (state `SEALED`, id `thm.<file>.v1`). The statements were frozen at `8a87e41` (tag
`surface-v1`) after two fresh reviews and the author's packet M1-M2 (ruling R4); since then the only change to an anchor
file is its proof body `by exact BipolarUniversality.Internal.<name> …` (provider under `Internal/Anchors/`). "Seal" is
the commit that sealed the anchor; anchors sealed at the freeze (re-exports of [BGW26a] and Prop 5.7) show `8a87e41` or
the re-export seal.

| Paper result | Lean anchor | Source locator | Status | Audit file |
|---|---|---|---|---|
| Thm 1.6, LDP | `BipolarUniversality.thm_1_6_ldp` | L406-424 | PROVED (seal d1a42b3) | `review/audits/AU-S45.md` |
| Thm 1.6, SDP | `BipolarUniversality.thm_1_6_sdp` | L406-424 | PROVED (seal fb158e4) | `review/audits/AU-S68.md` |
| Prop 1.5 (= BGW26a Thm 1.6) | `BipolarUniversality.prop_1_5` | L389-403 | PROVED (seal 8a87e41) | `review/audits/AU-RE.md` |
| Prop 1.7(i) | `BipolarUniversality.prop_1_7_i` | L434-447 | PROVED (seal 8a87e41) | `review/audits/AU-RE.md` |
| Prop 1.7(ii) | `BipolarUniversality.prop_1_7_ii` | L434-447 | PROVED (seal 8a87e41) | `review/audits/AU-RE.md` |
| Prop 1.7(iii) | `BipolarUniversality.prop_1_7_iii` | L434-447 | PROVED (seal 8a87e41) | `review/audits/AU-RE.md` |
| Prop 1.7(iv) | `BipolarUniversality.prop_1_7_iv` | L434-447 | PROVED (seal 8a87e41) | `review/audits/AU-RE.md` |
| Thm 1.9(va), (1.14)-(1.17) | `BipolarUniversality.thm_1_9_va` | L473-513 | PROVED (seal d1a42b3) | `review/audits/AU-S45.md` |
| Thm 1.9(vb), (1.18)-(1.21) | `BipolarUniversality.thm_1_9_vb` | L473-513 | PROVED (seal fb158e4) | `review/audits/AU-S68.md` |
| Thm 1.9(vb), last sentence (centered) | `BipolarUniversality.thm_1_9_vb_centered` | L509-513 | PROVED (seal fb158e4) | `review/audits/AU-S68.md` |
| Def 1.10 well-defined | `BipolarUniversality.def_1_10_wellDefined` | L556-564 | PROVED (seal aac8ecd) | `review/audits/AU-RE.md` |
| Def 1.10 probability law | `BipolarUniversality.def_1_10_prob` | L540-564 | PROVED (seal aac8ecd) | `review/audits/AU-RE.md` |
| Cor 1.11 | `BipolarUniversality.cor_1_11` | L567-580 | PROVED (seal 0bdd402) | `review/audits/AU-S7.md` |
| Cor 1.12 | `BipolarUniversality.cor_1_12` | L632-637 | PROVED (seal 25d8aaa) | `review/audits/AU-S7.md` |
| Cor 1.13 | `BipolarUniversality.cor_1_13` | L644-654 | PROVED (seal 4fe620d) | `review/audits/AU-S7.md` |
| Prop 1.14 | `BipolarUniversality.prop_1_14` | L911-942 | PROVED (seal 11ccf52) | `review/audits/AU-S68.md` |
| §1.4 uniform bipolar triangulations | `BipolarUniversality.example_triangulation` | L664-690 | PROVED (seal 5ec130d) | `review/audits/AU-RE.md` |
| §1.4 Baxter permutations / plane bipolar orientations | `BipolarUniversality.example_baxter` | L691-712 | PROVED (seal 5ec130d) | `review/audits/AU-RE.md` |
| §1.4 k-angulations | `BipolarUniversality.example_kangulation` | L713-728 | PROVED (seal 5ec130d) | `review/audits/AU-RE.md` |
| §1.4 Schnyder woods | `BipolarUniversality.example_schnyder` | L729-748 | PROVED (seal 5ec130d) | `review/audits/AU-RE.md` |
| §1.4 strong Baxter permutations | `BipolarUniversality.example_strong_baxter` | L749-777 | PROVED (seal 5ec130d) | `review/audits/AU-RE.md` |
| §1.4 posets / edges | `BipolarUniversality.example_poset_edges` | L795-815 | PROVED (seal 5ec130d) | `review/audits/AU-RE.md` |
| §1.4 posets / vertices | `BipolarUniversality.example_poset_vertices` | L816-877 | PROVED (seal 5ec130d) | `review/audits/AU-RE.md` |
| Prop 2.1 | `BipolarUniversality.prop_2_1` | L1081-1090 | PROVED (seal a4f43b1) | `review/audits/AU-S45.md` |
| Prop 2.3 | `BipolarUniversality.prop_2_3` | L1120-1129 | PROVED (seal a631197) | `review/audits/AU-S68.md` |
| Lemma 3.5 | `BipolarUniversality.lemma_3_5` | L1526-1553 | PROVED (seal 7e422aa) | `review/audits/AU-RE.md` |
| Prop 4.2, existence of Y | `BipolarUniversality.prop_4_2_exists_y` | L1615-1676 | PROVED (seal 8a87e41) | `review/audits/AU-RE.md` |
| Prop 4.2, existence of Y_{-1} | `BipolarUniversality.prop_4_2_exists_z` | L1615-1676 | PROVED (seal 8a87e41) | `review/audits/AU-RE.md` |
| Prop 4.2(i) | `BipolarUniversality.prop_4_2_i` | L1615-1676 | PROVED (seal 8a87e41) | `review/audits/AU-RE.md` |
| Prop 4.2(ii) | `BipolarUniversality.prop_4_2_ii` | L1615-1676 | PROVED (seal 8a87e41) | `review/audits/AU-RE.md` |
| Prop 4.2(iii) | `BipolarUniversality.prop_4_2_iii` | L1615-1676 | PROVED (seal 8a87e41) | `review/audits/AU-RE.md` |
| Prop 4.2(iv) | `BipolarUniversality.prop_4_2_iv` | L1615-1676 | PROVED (seal 8a87e41) | `review/audits/AU-RE.md` |
| Prop 4.2(v) | `BipolarUniversality.prop_4_2_v` | L1615-1676 | PROVED (seal 8a87e41) | `review/audits/AU-RE.md` |
| Prop 4.2, Y_{-1} =d Y | `BipolarUniversality.prop_4_2_law_z` | L1615-1676 | PROVED (seal 8a87e41) | `review/audits/AU-RE.md` |
| Prop 4.3, LDP | `BipolarUniversality.prop_4_3_ldp` | L1677-1696 | PROVED (seal a8f8178) | `review/audits/AU-S45.md` |
| Prop 4.3, SDP | `BipolarUniversality.prop_4_3_sdp` | L1677-1696 | PROVED (seal a8f8178) | `review/audits/AU-S45.md` |
| Prop 4.5 | `BipolarUniversality.prop_4_5` | L1719-1722 | PROVED (seal 79574df) | `review/audits/AU-S45.md` |
| Prop 4.6 | `BipolarUniversality.prop_4_6` | L1875-1906 | PROVED (seal 580e864) | `review/audits/AU-S45.md` |
| Prop 4.7 | `BipolarUniversality.prop_4_7` | L1907-1911 | PROVED (seal 8a87e41) | `review/audits/AU-RE.md` |
| Cor 4.8 | `BipolarUniversality.cor_4_8` | L2316-2336 | PROVED (seal 580e864) | `review/audits/AU-S45.md` |
| Prop 5.7(a) | `BipolarUniversality.prop_5_7_extension` | L3004-L3028 | PROVED (seal 8a87e41) | `review/audits/AU-S45.md` |
| Prop 5.7(b) | `BipolarUniversality.prop_5_7_gradient` | L3004-L3028 | PROVED (seal 8a87e41) | `review/audits/AU-S45.md` |
| Lemma 7.1, (7.4) | `BipolarUniversality.lemma_7_1_integrable` | L4646-4674 | PROVED (seal aac8ecd) | `review/audits/AU-S68.md` |
| Def 7.2 well-defined | `BipolarUniversality.def_7_2_wellDefined` | L4752-4764 | PROVED (seal aac8ecd) | `review/audits/AU-RE.md` |
| Def 7.2 probability law | `BipolarUniversality.def_7_2_prob` | L4739-4764 | PROVED (seal aac8ecd) | `review/audits/AU-RE.md` |
| Cor 7.3 | `BipolarUniversality.cor_7_3` | L4783-4797 | PROVED (seal 0bdd402) | `review/audits/AU-S7.md` |
| Lemma 8.1 | `BipolarUniversality.lemma_8_1` | L5034-5037 | PROVED (seal f544d45) | `review/audits/AU-S68.md` |
| Lemma 8.2 | `BipolarUniversality.lemma_8_2` | L5058-5066 | PROVED (seal f544d45) | `review/audits/AU-S68.md` |

The 54 frozen definitions (`frozen-anchor-manifest.json`, kind `def`, all `SEALED`) are the paper's objects: the weights
and step law, `dL`, `dS`, `gammaOf`, the Busemann scaling paths, the stable laws with skewness, the Boltzmann laws of
Defs 1.10 and 7.2 (`leftTiltedLaw`, `uTiltedLaw`, `uTiltedMass`, `uJump`, `MRight`, `MRightMarked`), the stage-level
boundary predicates (`IsLowerBdyVtx`, `IsUpperBdyVtx`, `IsLRHeadVtx`, `IsRightBdyVtx`), `StageVtx` and its quiver, and
the §8 objects (`DiagWeights`, `maxDrawup`, `wienerMeasure`). Objects already defined in [BGW26a] (`Weights`, `KState`,
`stageN`, `Mnlr`, `Rep`, `KReps`, `geodLen?`, `XDPKind.dist`, `Weights.U`, …) are reused, never redefined.

## 2. Rulings, errata and conventions (`ERRATA.md`)

- **R1** §1.4 examples in scope (the seven `example_*` anchors). **R2** default exclusions (conjectures, §1.6,
  remarks other than 2.2, 2.4, 3.4, which are graph nodes). **R3** PDF only. **R4** packet M1-M2: all defaults accepted
  (Thm 1.6 conventions P1, boundary reading P2, measurable versions P3).
- **E-1** (Lemma 8.2, (8.2)) and **E-2** (proof of Prop 1.14: the functional is the maximal draw-up
  `sup_t (f(t) − inf_{s≤t} f(s))`) are proof-level errata; the frozen statements are the corrected readings.
  **E-3** (a table reference) and **E-4** (complex-conjugate bars dropped by the text transcript; the PDF is
  authoritative) do not affect statements.
- **AUTO-18 (note for the author).** Lemma 7.8 Step 1 ("P must intersect J_r by planarity") needs the endpoint of the
  short path to be the tail of a *future* edge; the statement of Cor 1.13 bullet 1 only gives a vertex of `UL ∪ UR`,
  which can be the junction vertex in `I_r`. The formalization uses the stronger witness from the proof of Cor 1.13
  bullet 1 (`cellSdpUpper1_tail`). No statement changed.
- Statements that are safe-stronger than the paper (recorded in the audits): Prop 4.3 also concludes `G ≠ 0`, `H ≠ 0`
  and summability; Prop 5.7's extension needs no shrinking; Thm 1.9(vb) centred adds integrability; the Busemann
  statements hold for every measurable version. Conventions: the joint constant `C` and "every representative" in
  Cors 1.11/7.3 bullet 3 (AUTO-12); ceilings/floors for the bounds; `IsStrictStableLaw` admits `β ∈ [−1,1]`.

## 3. Notable routes (internal; nothing frozen changed)

- **Cor 1.11 from Cor 7.3** with comparison factor `K = c_U⁻¹` (the renewal sandwich `(ℓ+1) ≤ K·U(ℓ)` and
  `U(ℓ) ≤ ℓ+1` for the normalisations), sharper than the paper's `M²`.
- **Lemma 7.6** (hat LDP lower bound): restart inside the hat walk at a deterministic time `⌊(a/2) r²⌋` (Markov property
  of `P̂` and the Cauchy–Schwarz comparison with the free walk from [BGW26a]); since `L̂ ≥ 0` every record vertex lies on
  the hat cell's upper-left chain.
- **Lemma 7.8**: Step 2 without an explicit coupling. Reversal + reflection of the marked hat cell (`revReflClass`, an
  involution on `M_{n,ℓ,r}` preserving face weights) exchanges "short path from the source" and "short path to the sink"
  and changes only the mark law; with the renewal inequality `U(ℓ) ≤ U(p) + U(ℓ−p−1)` (`U_nat_le_add`) the bad classes
  have at most twice the Step-1 failure mass. Planar separation (`planarSep_path`) is proved by induction over KMSW steps
  on the upper-boundary vertex list, without a Jordan curve argument.
- **Cor 1.13 bullet 2** from bullet 1 for the dual weights (`bullet2_of_bullet1_dual`, map reversal = reversed walk with
  dual weights); bullet 1 via an exit decomposition and a boundary dictionary (`ae_sdpDict`).
- **Lemma 5.3, Prop 6.3, Thm 1.9**: see `STATUS.md` (Fable-assisted window lemma for Lemma 5.3; cut-vertex/SLLN route for
  Lemma 6.3; Tauberian theorems from DLQG1, AUTO-17).

## 4. Reuse and provenance

`PROVENANCE.md` lists files copied or adapted (Apache-2.0 headers for DLQG1-derived code). DLQG1 is imported only through
`Infrastructure/DLQG1Imports.lean` (closure-checked; AUTO-17 added the compiled Tauberian modules). [BGW26a] frozen
definitions, sealed anchors and selected `Internal`/`Infrastructure` theorems are imported from `bipolarbusemann`.

## 5. Size

448 Lean modules under `BipolarUniversality/`, about 60,000 lines (no file over 1500 lines).

## 6. How to check

```bash
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
lake build                              # every module under BipolarUniversality/ (glob)
tools/check.sh                          # gate: build, forbidden constructs, frozen-anchor guard, quiver scan, joint import
python3 -I tools/check_results.py       # every declaration named here exists and uses only the standard axioms
python3 -I tools/leanprobe.py verify-abi
```
