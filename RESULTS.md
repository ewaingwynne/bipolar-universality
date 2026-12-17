# Results of arXiv:2612.18916v1 in Lean

Jacopo Borga, Ewain Gwynne and Yuanzheng Wang,
*[Universality of directed distances in bipolar-oriented planar maps](https://arxiv.org/abs/2612.18916v1)*
(11 December 2026, 91 pages). The [v1 PDF](source/universality.pdf) is authoritative.
The links below use the [line-stable transcript](source/paper.txt) pinned in [SHA256SUMS](source/SHA256SUMS).
See the [page-by-page comparison](review/source-audit/arxiv-v1.md) for the changes from the draft
and their consequences for Lean.

Lean 4 `v4.36.0-rc2`, Mathlib `9d581dff` (`lake-manifest.json`).
Dependencies (read-only): `bipolarbusemann` = the sealed and audited formalization of the companion paper [BGW26a]
(`ewaingwynne/bipolar-busemann` @ `ca90e81`), and DLQG1 (`jacopoborga/DLQG1-bipolar-triangulations-Lean` @
`5c4602b`, Apache-2.0) over a closure-checked import set (`BipolarUniversality/Infrastructure/DLQG1Imports.lean`).
Secondary source used for proofs: [BG25] v2 (arXiv 2510.26123), whose §7 the paper's §7 adapts.

**Status: all 48 theorem anchors are sealed and audited PROVED.** Each anchor has no `sorry` and uses only the standard
axioms (`propext`, `Classical.choice`, `Quot.sound`). The original statements were checked after sealing against the December 7 source by a fresh Sonnet statement audit
(`lean-statement-audit`: seal diff against the freeze, ABI pin, five-bin fidelity table against the source with EXCESS 0,
elaboration and quiver scan, inhabitation, axioms, provider sanity).

## 1. The results

The audit files are historical records. The [v1 comparison](review/source-audit/arxiv-v1.md) supplements them.

Each anchor is one declaration in `BipolarUniversality/Frozen/Anchors/<file>.lean`, bound by
`frozen-anchor-manifest.json` (state `SEALED`, id `thm.<file>.v1`). The statements were frozen at `8a87e41` (tag
`surface-v1`) after two fresh reviews and the author's packet M1-M2 (ruling R4); since then the only change to an anchor
file is its proof body `by exact BipolarUniversality.Internal.<name> …` (provider under `Internal/Anchors/`). "Seal" is
the commit that sealed the anchor; anchors sealed at the freeze (re-exports of [BGW26a] and Prop 5.7) show `8a87e41` or
the re-export seal.

| Paper result | Lean anchor | v1 transcript | Status | Original audit |
|---|---|---|---|---|
| Thm 1.6, LDP | [`BipolarUniversality.thm_1_6_ldp`](BipolarUniversality/Frozen/Anchors/thm_1_6_ldp.lean) | [L407-426](source/paper.txt#L407-L426) | PROVED (seal d1a42b3) | [AU-S45](review/audits/AU-S45.md) |
| Thm 1.6, SDP | [`BipolarUniversality.thm_1_6_sdp`](BipolarUniversality/Frozen/Anchors/thm_1_6_sdp.lean) | [L407-426](source/paper.txt#L407-L426) | PROVED (seal fb158e4) | [AU-S68](review/audits/AU-S68.md) |
| Prop 1.5 (= BGW26a Thm 1.6) | [`BipolarUniversality.prop_1_5`](BipolarUniversality/Frozen/Anchors/prop_1_5.lean) | [L389-403](source/paper.txt#L389-L403) | PROVED (seal 8a87e41) | [AU-RE](review/audits/AU-RE.md) |
| Prop 1.7(i) | [`BipolarUniversality.prop_1_7_i`](BipolarUniversality/Frozen/Anchors/prop_1_7_i.lean) | [L434-459](source/paper.txt#L434-L459) | PROVED (seal 8a87e41) | [AU-RE](review/audits/AU-RE.md) |
| Prop 1.7(ii) | [`BipolarUniversality.prop_1_7_ii`](BipolarUniversality/Frozen/Anchors/prop_1_7_ii.lean) | [L434-459](source/paper.txt#L434-L459) | PROVED (seal 8a87e41) | [AU-RE](review/audits/AU-RE.md) |
| Prop 1.7(iii) | [`BipolarUniversality.prop_1_7_iii`](BipolarUniversality/Frozen/Anchors/prop_1_7_iii.lean) | [L434-459](source/paper.txt#L434-L459) | PROVED (seal 8a87e41) | [AU-RE](review/audits/AU-RE.md) |
| Prop 1.7(iv) | [`BipolarUniversality.prop_1_7_iv`](BipolarUniversality/Frozen/Anchors/prop_1_7_iv.lean) | [L434-459](source/paper.txt#L434-L459) | PROVED (seal 8a87e41) | [AU-RE](review/audits/AU-RE.md) |
| Thm 1.9(va), (1.14)-(1.17) | [`BipolarUniversality.thm_1_9_va`](BipolarUniversality/Frozen/Anchors/thm_1_9_va.lean) | [L473-491](source/paper.txt#L473-L491) | PROVED (seal d1a42b3) | [AU-S45](review/audits/AU-S45.md) |
| Thm 1.9(vb), (1.18)-(1.21) | [`BipolarUniversality.thm_1_9_vb`](BipolarUniversality/Frozen/Anchors/thm_1_9_vb.lean) | [L473-513](source/paper.txt#L473-L513) | PROVED (seal fb158e4) | [AU-S68](review/audits/AU-S68.md) |
| Thm 1.9(vb), last sentence (centered) | [`BipolarUniversality.thm_1_9_vb_centered`](BipolarUniversality/Frozen/Anchors/thm_1_9_vb_centered.lean) | [L493-513](source/paper.txt#L493-L513) | PROVED (seal fb158e4) | [AU-S68](review/audits/AU-S68.md) |
| Def 1.10 well-defined | [`BipolarUniversality.def_1_10_wellDefined`](BipolarUniversality/Frozen/Anchors/def_1_10_wellDefined.lean) | [L558-564](source/paper.txt#L558-L564) | PROVED (seal aac8ecd) | [AU-RE](review/audits/AU-RE.md) |
| Def 1.10 probability law | [`BipolarUniversality.def_1_10_prob`](BipolarUniversality/Frozen/Anchors/def_1_10_prob.lean) | [L540-564](source/paper.txt#L540-L564) | PROVED (seal aac8ecd) | [AU-RE](review/audits/AU-RE.md) |
| Cor 1.11 | [`BipolarUniversality.cor_1_11`](BipolarUniversality/Frozen/Anchors/cor_1_11.lean) | [L567-591](source/paper.txt#L567-L591) | PROVED (seal 0bdd402) | [AU-S7](review/audits/AU-S7.md) |
| Cor 1.12 | [`BipolarUniversality.cor_1_12`](BipolarUniversality/Frozen/Anchors/cor_1_12.lean) | [L632-637](source/paper.txt#L632-L637) | PROVED (seal 25d8aaa) | [AU-S7](review/audits/AU-S7.md) |
| Cor 1.13 | [`BipolarUniversality.cor_1_13`](BipolarUniversality/Frozen/Anchors/cor_1_13.lean) | [L644-655](source/paper.txt#L644-L655) | PROVED (seal 4fe620d) | [AU-S7](review/audits/AU-S7.md) |
| Prop 1.14 | [`BipolarUniversality.prop_1_14`](BipolarUniversality/Frozen/Anchors/prop_1_14.lean) | [L911-942](source/paper.txt#L911-L942) | PROVED (seal 11ccf52) | [AU-S68](review/audits/AU-S68.md) |
| §1.4 uniform bipolar triangulations | [`BipolarUniversality.example_triangulation`](BipolarUniversality/Frozen/Anchors/example_triangulation.lean) | [L665-675](source/paper.txt#L665-L675) | PROVED (seal 5ec130d) | [AU-RE](review/audits/AU-RE.md) |
| §1.4 Baxter permutations / plane bipolar orientations | [`BipolarUniversality.example_baxter`](BipolarUniversality/Frozen/Anchors/example_baxter.lean) | [L676-690](source/paper.txt#L676-L690) | PROVED (seal 5ec130d) | [AU-RE](review/audits/AU-RE.md) |
| §1.4 k-angulations | [`BipolarUniversality.example_kangulation`](BipolarUniversality/Frozen/Anchors/example_kangulation.lean) | [L703-713](source/paper.txt#L703-L713) | PROVED (seal 5ec130d) | [AU-RE](review/audits/AU-RE.md) |
| §1.4 Schnyder woods | [`BipolarUniversality.example_schnyder`](BipolarUniversality/Frozen/Anchors/example_schnyder.lean) | [L715-728](source/paper.txt#L715-L728) | PROVED (seal 5ec130d) | [AU-RE](review/audits/AU-RE.md) |
| §1.4 strong Baxter permutations | [`BipolarUniversality.example_strong_baxter`](BipolarUniversality/Frozen/Anchors/example_strong_baxter.lean) | [L744-760](source/paper.txt#L744-L760) | PROVED (seal 5ec130d) | [AU-RE](review/audits/AU-RE.md) |
| §1.4 posets / edges | [`BipolarUniversality.example_poset_edges`](BipolarUniversality/Frozen/Anchors/example_poset_edges.lean) | [L791-813](source/paper.txt#L791-L813) | PROVED (seal 5ec130d) | [AU-RE](review/audits/AU-RE.md) |
| §1.4 posets / vertices | [`BipolarUniversality.example_poset_vertices`](BipolarUniversality/Frozen/Anchors/example_poset_vertices.lean) | [L824-869](source/paper.txt#L824-L869) | PROVED (seal 5ec130d) | [AU-RE](review/audits/AU-RE.md) |
| Prop 2.1 | [`BipolarUniversality.prop_2_1`](BipolarUniversality/Frozen/Anchors/prop_2_1.lean) | [L1081-1089](source/paper.txt#L1081-L1089) | PROVED (seal a4f43b1) | [AU-S45](review/audits/AU-S45.md) |
| Prop 2.3 | [`BipolarUniversality.prop_2_3`](BipolarUniversality/Frozen/Anchors/prop_2_3.lean) | [L1120-1128](source/paper.txt#L1120-L1128) | PROVED (seal a631197) | [AU-S68](review/audits/AU-S68.md) |
| Lemma 3.5 | [`BipolarUniversality.lemma_3_5`](BipolarUniversality/Frozen/Anchors/lemma_3_5.lean) | [L1526-1550](source/paper.txt#L1526-L1550) | PROVED (seal 7e422aa) | [AU-RE](review/audits/AU-RE.md) |
| Prop 4.2, existence of Y | [`BipolarUniversality.prop_4_2_exists_y`](BipolarUniversality/Frozen/Anchors/prop_4_2_exists_y.lean) | [L1615-1658](source/paper.txt#L1615-L1658) | PROVED (seal 8a87e41) | [AU-RE](review/audits/AU-RE.md) |
| Prop 4.2, existence of Y_{-1} | [`BipolarUniversality.prop_4_2_exists_z`](BipolarUniversality/Frozen/Anchors/prop_4_2_exists_z.lean) | [L1615-1658](source/paper.txt#L1615-L1658) | PROVED (seal 8a87e41) | [AU-RE](review/audits/AU-RE.md) |
| Prop 4.2(i) | [`BipolarUniversality.prop_4_2_i`](BipolarUniversality/Frozen/Anchors/prop_4_2_i.lean) | [L1615-1658](source/paper.txt#L1615-L1658) | PROVED (seal 8a87e41) | [AU-RE](review/audits/AU-RE.md) |
| Prop 4.2(ii) | [`BipolarUniversality.prop_4_2_ii`](BipolarUniversality/Frozen/Anchors/prop_4_2_ii.lean) | [L1615-1658](source/paper.txt#L1615-L1658) | PROVED (seal 8a87e41) | [AU-RE](review/audits/AU-RE.md) |
| Prop 4.2(iii) | [`BipolarUniversality.prop_4_2_iii`](BipolarUniversality/Frozen/Anchors/prop_4_2_iii.lean) | [L1615-1658](source/paper.txt#L1615-L1658) | PROVED (seal 8a87e41) | [AU-RE](review/audits/AU-RE.md) |
| Prop 4.2(iv) | [`BipolarUniversality.prop_4_2_iv`](BipolarUniversality/Frozen/Anchors/prop_4_2_iv.lean) | [L1615-1658](source/paper.txt#L1615-L1658) | PROVED (seal 8a87e41) | [AU-RE](review/audits/AU-RE.md) |
| Prop 4.2(v) | [`BipolarUniversality.prop_4_2_v`](BipolarUniversality/Frozen/Anchors/prop_4_2_v.lean) | [L1615-1658](source/paper.txt#L1615-L1658) | PROVED (seal 8a87e41) | [AU-RE](review/audits/AU-RE.md) |
| Prop 4.2, Y_{-1} =d Y | [`BipolarUniversality.prop_4_2_law_z`](BipolarUniversality/Frozen/Anchors/prop_4_2_law_z.lean) | [L1615-1658](source/paper.txt#L1615-L1658) | PROVED (seal 8a87e41) | [AU-RE](review/audits/AU-RE.md) |
| Prop 4.3, LDP | [`BipolarUniversality.prop_4_3_ldp`](BipolarUniversality/Frozen/Anchors/prop_4_3_ldp.lean) | [L1677-1695](source/paper.txt#L1677-L1695) | PROVED (seal a8f8178) | [AU-S45](review/audits/AU-S45.md) |
| Prop 4.3, SDP | [`BipolarUniversality.prop_4_3_sdp`](BipolarUniversality/Frozen/Anchors/prop_4_3_sdp.lean) | [L1677-1695](source/paper.txt#L1677-L1695) | PROVED (seal a8f8178) | [AU-S45](review/audits/AU-S45.md) |
| Prop 4.5 | [`BipolarUniversality.prop_4_5`](BipolarUniversality/Frozen/Anchors/prop_4_5.lean) | [L1719-1722](source/paper.txt#L1719-L1722) | PROVED (seal 79574df) | [AU-S45](review/audits/AU-S45.md) |
| Prop 4.6 | [`BipolarUniversality.prop_4_6`](BipolarUniversality/Frozen/Anchors/prop_4_6.lean) | [L1875-1902](source/paper.txt#L1875-L1902) | PROVED (seal 580e864) | [AU-S45](review/audits/AU-S45.md) |
| Prop 4.7 | [`BipolarUniversality.prop_4_7`](BipolarUniversality/Frozen/Anchors/prop_4_7.lean) | [L1907-1910](source/paper.txt#L1907-L1910) | PROVED (seal 8a87e41) | [AU-RE](review/audits/AU-RE.md) |
| Cor 4.8 | [`BipolarUniversality.cor_4_8`](BipolarUniversality/Frozen/Anchors/cor_4_8.lean) | [L2315-2331](source/paper.txt#L2315-L2331) | PROVED (seal 580e864) | [AU-S45](review/audits/AU-S45.md) |
| Prop 5.7(a) | [`BipolarUniversality.prop_5_7_extension`](BipolarUniversality/Frozen/Anchors/prop_5_7_extension.lean) | [L3004-3024](source/paper.txt#L3004-L3024) | PROVED (seal 8a87e41) | [AU-S45](review/audits/AU-S45.md) |
| Prop 5.7(b) | [`BipolarUniversality.prop_5_7_gradient`](BipolarUniversality/Frozen/Anchors/prop_5_7_gradient.lean) | [L3004-3024](source/paper.txt#L3004-L3024) | PROVED (seal 8a87e41) | [AU-S45](review/audits/AU-S45.md) |
| Lemma 7.1, (7.4) | [`BipolarUniversality.lemma_7_1_integrable`](BipolarUniversality/Frozen/Anchors/lemma_7_1_integrable.lean) | [L4646-4666](source/paper.txt#L4646-L4666) | PROVED (seal aac8ecd) | [AU-S68](review/audits/AU-S68.md) |
| Def 7.2 well-defined | [`BipolarUniversality.def_7_2_wellDefined`](BipolarUniversality/Frozen/Anchors/def_7_2_wellDefined.lean) | [L4752-4764](source/paper.txt#L4752-L4764) | PROVED (seal aac8ecd) | [AU-RE](review/audits/AU-RE.md) |
| Def 7.2 probability law | [`BipolarUniversality.def_7_2_prob`](BipolarUniversality/Frozen/Anchors/def_7_2_prob.lean) | [L4739-4764](source/paper.txt#L4739-L4764) | PROVED (seal aac8ecd) | [AU-RE](review/audits/AU-RE.md) |
| Cor 7.3 | [`BipolarUniversality.cor_7_3`](BipolarUniversality/Frozen/Anchors/cor_7_3.lean) | [L4783-4797](source/paper.txt#L4783-L4797) | PROVED (seal 0bdd402) | [AU-S7](review/audits/AU-S7.md) |
| Lemma 8.1 | [`BipolarUniversality.lemma_8_1`](BipolarUniversality/Frozen/Anchors/lemma_8_1.lean) | [L5033-5035](source/paper.txt#L5033-L5035) | PROVED (seal f544d45) | [AU-S68](review/audits/AU-S68.md) |
| Lemma 8.2 | [`BipolarUniversality.lemma_8_2`](BipolarUniversality/Frozen/Anchors/lemma_8_2.lean) | [L5058-5068](source/paper.txt#L5058-L5068) | PROVED (seal f544d45) | [AU-S68](review/audits/AU-S68.md) |

The 54 frozen definitions (`frozen-anchor-manifest.json`, kind `definition`, all `SEALED`) are the paper's objects: the weights
and step law, `dL`, `dS`, `gammaOf`, the Busemann scaling paths, the stable laws with skewness, the Boltzmann laws of
Defs 1.10 and 7.2 (`leftTiltedLaw`, `uTiltedLaw`, `uTiltedMass`, `uJump`, `MRight`, `MRightMarked`), the stage-level
boundary predicates (`IsLowerBdyVtx`, `IsUpperBdyVtx`, `IsLRHeadVtx`, `IsRightBdyVtx`), `StageVtx` and its quiver, and
the §8 objects (`DiagWeights`, `maxDrawup`, `wienerMeasure`). Objects already defined in [BGW26a] (`Weights`, `KState`,
`stageN`, `Mnlr`, `Rep`, `KReps`, `geodLen?`, `XDPKind.dist`, `Weights.U`, …) are reused, never redefined.

## 2. Rulings, errata and conventions (`ERRATA.md`)

- **R1** §1.4 examples in scope (the seven `example_*` anchors). **R2** default exclusions (conjectures, §1.6,
  remarks other than 2.2, 2.4, 3.4, which are graph nodes). **R3** PDF only. **R4** packet M1-M2: all defaults accepted
  (Thm 1.6 conventions P1, boundary reading P2, measurable versions P3).
- **Resolved in v1.** The proof of Lemma 8.2 includes the initial edge in (8.2) (E-1), the proof
  of Proposition 1.14 uses the running infimum over `[0,t]` (E-2), and Table 1 cites [BGW26a, Lemma 2.13]
  (E-3). The PDF remains authoritative for conjugation bars (E-4). In (8.1) both diameters are of the
  same diagonal cell, as in (1.26).
- **Corollary 1.13, third bullet.** The v1 wording “weakly to the right” includes the head of the root
  edge. This agrees with `IsLRHeadVtx` and ruling R4.
- **Lemma 7.8 (AUTO-18).** Both intervals in v1 include their endpoints. The proof in Lean uses a stronger
  witness from the proof of Corollary 1.13, first bullet. The vertex is the tail of a future edge
  (`cellSdpUpper1_tail`). The distinction matters at the junction of the two upper boundary chains.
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
- **Lemma 5.3, Lemma 6.3, Thm 1.9**: see `STATUS.md` (Fable-assisted window lemma for Lemma 5.3; cut-vertex/SLLN route for
  Lemma 6.3; Tauberian theorems from DLQG1, AUTO-17).

## 4. Reuse and provenance

`PROVENANCE.md` lists files copied or adapted (Apache-2.0 headers for DLQG1-derived code). DLQG1 is imported only through
`Infrastructure/DLQG1Imports.lean` (closure-checked; AUTO-17 added the compiled Tauberian modules). [BGW26a] frozen
definitions, sealed anchors and selected `Internal`/`Infrastructure` theorems are imported from `bipolarbusemann`.

## 5. Size

447 Lean modules under `BipolarUniversality/`, about 60,000 lines (no file over 1500 lines).

## 6. How to check

```bash
python3 -I tools/check_source.py
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
lake build                              # every module under BipolarUniversality/ (glob)
tools/check.sh                          # gate: build, forbidden constructs, frozen-anchor guard, quiver scan, joint import
python3 -I tools/check_results.py       # every declaration named here exists and uses only the standard axioms
python3 -I tools/leanprobe.py verify-abi frozen-anchor-manifest.json
```
