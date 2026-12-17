# Launch plan: Lean formalization of *Universality of directed distances in bipolar-oriented planar maps*

Status: **ACCEPTED 2026-12-07.** The author answered Q1–Q3 (§11): §1.4 examples in scope as a final
batch (R1), default exclusions (R2), PDF only (R3); recorded in `ERRATA.md`. Everything else is an
orchestrator default under the approval policy of §10.
Repository: `https://github.com/ewaingwynne/bipolar-universality`, local `~/bipolar-universality`,
default branch `master`.

## 1. Goal and pinned sources

Formalize every numbered definition and result of Borga–Gwynne–Wang, *Universality of directed
distances in bipolar-oriented planar maps* ([arXiv:2612.18916v1](https://arxiv.org/abs/2612.18916v1), 11 Dec 2026, 91 pp.), together with the displayed
claims its proofs use and the [BG25] passages its §7 proofs invoke as "the same as [BG25, …]". The
release must compile with **no `sorry`, no `admit`, no custom axioms**. `#print axioms` may show only
`propext`, `Classical.choice` and `Quot.sound`. The only hypotheses allowed are the definitions of the
objects, the standing assumptions (1.3)–(1.5) on Ω (or the §1.5/§8 assumptions on Ω⁰), the stated
premises, and author rulings.

| File (`source/`, hashes in `source/SHA256SUMS`) | Role |
|---|---|
| `universality.pdf` (`dd00286a…487f`) | Exact [arXiv v1 PDF](https://arxiv.org/pdf/2612.18916v1). Result numbers follow it. |
| `paper.txt` (line-stable v1 transcript, 5910 LF breaks) | line locators `paper.txt:Lx-Ly`. It garbles formulas, so the PDF is authoritative. |
| `busemann.pdf`, `busemann.txt` (`ea31970c…fb74`) | [BGW26a], the companion paper. Byte-identical to the source pinned in `~/bipolar-busemann`. |
| `secondary/bg25-arxiv-2510.26123v2/` | [BG25] v2: PDF, transcript, TeX. §7 of our paper says "same as [BG25, §7]" for Cor 1.11–1.13 and Lemmas 7.4–7.8. Appendix B maps the [BG25] numbers to ours. |

The PDF controls under R3. See the [v1 comparison](review/source-audit/arxiv-v1.md) for the source update.
The milestone estimates below are historical. [RESULTS.md](RESULTS.md) gives the final coverage.

## 2. Inventory (`paper.txt` lines)

| § | Items | Disposition |
|---|---|---|
| 1.1 | Def 1.1 L140, Def 1.2 L150, Def 1.3 + (1.1)–(1.2) L210, standing assumptions (1.3)–(1.5) L233–248, ν (1.6) L251–264, σ_L, σ_R (1.7)–(1.8), ρ (1.9) L275, γ (1.10) L287, M_{−∞,∞}, β_0^L/β_0^R, Def 1.4 M_{0,∞} L326, x_k L375, **Prop 1.5** = [BGW26a, Thm 1.6] L389 | Definitions **reused** from the frozen surface of `bipolar-busemann` (§3). Prop 1.5 is an **imported proved result** (re-export anchor). New definition: γ from ρ (1.10). |
| 1.2 | d_L, d_S, sk_L, sk_S (1.13) L411, **Thm 1.6** (scaling limit, local Skorokhod on ℝ) L408, **Prop 1.7** = [BGW26a, Thm 1.7] (i)–(iv) L434, **Thm 1.9** (va) (1.14)–(1.17), (vb) (1.18)–(1.21) + E = 0, L473–513, proof of Thm 1.6 via the heavy-tailed FCLT [Whi02] L516 | Thm 1.6 and 1.9 are **main anchors**. Prop 1.7 is imported (re-export). |
| 1.3 | Def 1.10 (left-tilted map M̃(r), (1.22)) L540, **Cor 1.11** L567, size remark L594, M_{0,n} cells L617, **Cor 1.12** (1.23) L632, upper/lower boundary L639, **Cor 1.13** L644 | Anchors. The edge-count remark at L594 is out of scope (Q2). |
| 1.4 | Examples: triangulations, Baxter, k-angulations, Schnyder, strong Baxter, plane bipolar posets (edges/vertices) L664–877 | **In scope as a final low-priority batch (R1)**: weights satisfy (1.3)–(1.5), stated ν, ρ, γ. The triangulation example doubles as the non-vacuity example (§5). [BGSP26] claims out. |
| 1.5 | Ω⁰ (only a = b), ν⁰ (1.25) L881–900, **Prop 1.14** (1.26) L911 | Anchor. Needs a separate weights structure without (1.5). |
| 1.6 | Conjectures 1.15–1.17, directed LQG discussion L945–1032 | Out of scope. |
| 2 | Ψ, Φ (2.1), (2.5), **Prop 2.1** (2.2)–(2.3) L1081, Remark 2.2 L1091, **Prop 2.3** (2.6)–(2.7) L1120, Remark 2.4 L1130, the heuristic §2.3 L1137–1336 | Props 2.1 and 2.3 are anchors (proved in §5.4 and §6.3). The content of Remarks 2.2/2.4 (c_L = c_ℓ/Γ(1−d_L/2), c_S = …) is a graph node inside the proof of Thm 1.9. §2.3 is exposition. |
| 3 | Conventions for √, arg, Log (3.1)–(3.3) L1342–1367, Defs 3.1–3.3 (KMSW procedure) L1377–1503, Remark 3.4 L1508, **Lemma 3.5** = [KMSW19, Thm 2], [BGW26a, Thm 2.5, Cor 2.6] with a step subset J ⊆ I, L1526 | The KMSW definitions are reused. Lemma 3.5 is derived from the Busemann `thm_2_5` and `cor_2_6`; the J-restriction is new (§6, front A0). |
| 4 | Def 4.1 (Busemann function along {u_k}) L1580, y_k, z_k, β_0^V, β_{−1}^V L1605–1612, **Prop 4.2** = [BGW26a, Prop 1.8] L1615, G, H (4.1)–(4.2), **Prop 4.3** (functional equations (4.5)–(4.6)) L1677, Remark 4.4, τ (4.7), E^k_{ij} (4.8), **Prop 4.5** L1719 (5-step proof), **Prop 4.6** (conditional independence of three increments (4.9)) L1875, **Prop 4.7** = [BGW26a, Prop 3.7 and Lemma 4.5] L1907, proof of Prop 4.6 L1912, **Cor 4.8** L2316, proof of Prop 4.3 L2082, Remark 4.9 L2350 | Def 4.1 reused (Busemann `BusemannAlong`). Prop 4.2 imported. Prop 4.7 is imported from the Busemann `prop_3_7` plus its *internal* Lemma 4.5 theorem, with an audit that the internal statement matches. Props 4.3, 4.5 and 4.6 and Cor 4.8 are new and form the **map-side core**. |
| 5 | ε, δ, (5.4), **Lemma 5.1** (5.5) L2417, **Prop 5.2** (λ_±, the limit of ε/δ) L2510, **Lemma 5.3** (|ε(t)| ≤ C√|t|, geometric) L2652, Log branch, T_1, T_2, **Lemma 5.4** L2930, **Props 5.5–5.7** (harmonic extension, Poisson integral) L2989–3004, **Lemma 5.8** L3277, proof of Prop 2.1 L3309, **Lemma 5.9** (Tauberian below one [Fel71]/[BGT87 8.1.7]) L3361, proof of Thm 1.9 (va) L3355–3536 | All are graph nodes. Prop 5.7 (a general harmonic-function result) is a candidate anchor. |
| 6 | **Lemma 6.1** L3582, **Prop 6.2** L3589, **Lemma 6.3** (zero means) L3622, Remark 6.4, §6.2 abstract logarithms L_ε, L_δ L3676, **Lemmas 6.5–6.7** L3728–3972, **Props 6.8–6.9** L4028–4057, **Lemma 6.10** L4077, proof of Prop 2.3 L4111, **Lemma 6.11** (Tauberian above one [BGT87 8.1.6]) L4203, **Lemma 6.12** (tail bound for sums of i.i.d. variables bounded below) L4230, proof of Thm 1.9 (vb) | Graph nodes. |
| 7 | Ladder process (7.1), τ_k (7.2) L4580–4610, proofs of Cor 1.12/1.13 "same as [BG25, §7.1–7.2]" with stated changes L4611–4645, **Lemma 7.1** L4646, **Def 7.2** (U-left-tilted map (7.7)) L4739, **Cor 7.3** L4783, proof of Cor 1.11 from Cor 7.3 L4799, **Lemmas 7.4–7.8** (analogues of [BG25, Lemmas 7.9–7.13]) L4858–4946, proof of Cor 7.3 L5016 | Def 7.2 and Cor 7.3 are anchors. The lemmas are graph nodes whose proof sources are [BG25 §7] (pinned v2) plus the stated modifications. Many will be `SOURCE_GAP` routes. |
| 8 | **Lemma 8.1** L5034, **Lemma 8.2** (diam = D_n) L5058, proof of Prop 1.14 (Donsker) L5165, Remark 8.3 L5198 | Graph nodes. Remark 8.3 is out of scope. |
| A | Q (A.1), **Lemmas A.1–A.8** (holomorphic extension of characteristic functions, lattice span, sine bound, Abel/Riemann-type limits, local holomorphic logarithm) L5223–5733 | Graph nodes, mostly generic infrastructure. |
| B | Table 1 ([BG25] → present counterparts) L5734 | Not a result. Used as a routing map for §7. |

Counts: about 15 new definitions (on top of the reused surface) and about 60 numbered results. Of
these, 6 are imported from [BGW26a] (Prop 1.5, Prop 1.7, Prop 4.2, Lemma 3.5, Prop 4.7, and the
Tauberians where DLQG1 already proves them). About 54 must be proved here.

## 3. Base libraries and toolchain

- **Pins:** `leanprover/lean4:v4.36.0-rc2`, Mathlib `9d581dff` (tag `v4.36.0-rc2`). These are the pins of
  DLQG1 and of `bipolar-busemann`. This is a **Lean module project**: every file starts with `module`.
- **Lake dependency `bipolarbusemann`**: `github.com/ewaingwynne/bipolar-busemann` @ `ca90e81` (the
  commit after tag `verified-full-build`). It carries the author-approved, sealed and audited
  formalization of [BGW26a]: 35 theorem anchors and 269 frozen definitions. It also brings DLQG1 and
  Mathlib transitively, with identical pins. Locally, `.lake/packages/*` are hard-link copies (`cp -al`)
  of `~/bipolar-busemann`'s already built tree. Wiring was tested on 2026-12-07: importing
  `BipolarBusemann.Frozen.Anchors.thm_1_6` builds with no recompilation and no extra disk.
- **What we reuse (to be confirmed by the M0 surveys):**
  - From `bipolar-busemann`, as imports: the frozen definitions `Weights` (= (1.3)–(1.5)), `Step` (= I),
    ν, `lawZ`, the KMSW procedure (finite / one-sided / bi-infinite), M_{0,∞}, x_k, y_k, z_k, β paths,
    `BusemannAlong` (= Def 4.1), the XDP distances. The sealed theorems `thm_1_6`, `thm_1_7_*`,
    `prop_1_8_*`, `thm_2_5`, `cor_2_6`, `prop_3_7`, `lemma_2_18`, `lemma_2_19_*`, `prop_4_1` and the
    internal Lemma 4.5 / `lemma45`. The renewal function U and ladder process (fluctuation library),
    the vendored Brownian motion / Donsker-in-C library, and the general-face KMSW library.
  - From DLQG1 (closure-checked imports only, as in `bipolar-busemann`): the Tauberian lemmas
    `real_tauberian_below_one` / `real_tauberian_above_one` (= our Lemmas 5.9, 6.11), the
    characteristic-function lemmas of its Appendix A, `CadlagLocalZero` / `wholeLineGlueZero` / local
    Skorokhod conventions for Thm 1.6, and its triangulation §7 (Thm 1.11–1.13, Lemmas 7.1–7.13) as
    the **template** (read, not imported) for our §7.
  - From `~/directed-distance-ust`: the generic heavy-tailed FCLT library
    (`Infrastructure/LimitTheory/HeavyTail/*`, `StablePartitionChar`), vendored with provenance if
    its closure is Mathlib-only. Otherwise we port it.
- **Not available, to build here:** Poisson-integral representation and gradient bounds for harmonic
  functions on a half-disk (Prop 5.7, [ABR01]). Harmonic conjugates / Cauchy–Riemann gradient identity
  on H⁺. Continuous ("abstract") logarithms of non-vanishing continuous functions on H⁺ ∪ ℝ\{0}
  (§6.2). A one-sided Fuk–Nagaev-type bound (Lemma 6.12). A stable FCLT with a skewness parameter, if
  the UST library is only one-sided or symmetric. The M0 survey checks Mathlib for `HarmonicOn`,
  Poisson kernels and the Cauchy–Riemann API at this pin.

## 4. Repository layout

```
BipolarUniversality/
  Frozen/            author-approved anchors and definitions, one public declaration per file
    Anchors/         theorem anchors (DRAFT_SORRY until sealed)
    Defs/            new source-facing definitions (γ, d_L, d_S, sk, G, H, Ψ, Φ, Def 1.10, Def 7.2, Ω⁰, …)
  Internal/          providers, one folder per front
  Infrastructure/    source-independent mathematics (harmonic analysis on H⁺, abstract logs,
                     stable FCLT, Tauberian wrappers, KMSW step-subset restriction, …)
tools/               adapted from bipolar-busemann: check.sh, check_frozen_anchors.py, seal.py,
                     leanprobe.py, freeze_from_probe.py, manifest_*.py, proof_depgraph.py, graph_*.py,
                     name_clash.py, quiver_scan.py, closure/clos.py, check_results.py
briefs/  review/{approvals,audits,plans,source-audit}/  graph/
frozen-anchor-manifest.json  DEPGRAPH.md  DEPGRAPH_COVERAGE.md  STATUS.md  ERRATA.md  PROVENANCE.md
RESULTS.md (at closure)  README.md
```

No root aggregator module (it would import DRAFT anchors). The lake glob builds everything.

## 5. Statement-surface strategy

- **Reuse first.** Every object that [BGW26a] already defines is used through its frozen Busemann
  definition, never redefined. The paper's own words, "exactly parallel to [BG25]" and "[BGW26a, …]",
  justify this. The reused definitions were already author-approved (Busemann R4), so they need no new
  approval. Their list goes into the M2 packet as an FYI.
- **Imported results as re-export anchors.** Prop 1.5, Prop 1.7 (i)–(iv), Prop 4.2 and Prop 4.7 get a
  frozen anchor whose statement is the paper's wording over the reused definitions. Each is sealed at
  once by `by exact BipolarBusemann.<thm>` (or a short assembly), so RESULTS.md maps every numbered
  result of this paper. These are mechanical companions (AUTO), but each still gets a fresh audit.
- **New anchors, proposed for the M2 packet:** Thm 1.6 (LDP, SDP), Thm 1.9 (va), (vb), Props 2.1 and
  2.3, Prop 4.3 (LDP, SDP), Props 4.5 and 4.6, Cor 4.8, Lemma 3.5, Cor 1.11, Cor 1.12, Cor 1.13,
  Def 1.10 well-definedness (Lemma 7.1), Cor 7.3, Prop 1.14, Prop 5.7 (generic), Lemma 6.12 (generic).
  Expect about 25 anchors after LDP/SDP splits. Lemmas of §§5–6, 7, 8 and App. A are graph nodes,
  not anchors, unless the author wants more (default: no).
- **Non-vacuity:** one sealed example showing `Weights` is inhabited (the triangulation weights
  ω₁,₂ = ω₂,₁ = 1, ρ = −1/2) and the analogue for Ω⁰. Reuse the Busemann example if one exists.
- **Thm 1.6 formulation:** convergence in law of `t ↦ k^{−2/d} X(⌊kt⌋)` in the local Skorokhod
  topology on D(ℝ), to the law of a two-sided process glued at 0 from independent halves. The halves
  are a d/2-stable subordinator (negated) or a spectrally positive d/2-stable process, and a
  d/2-stable process with skewness −sk. We follow DLQG1's `CadlagLocalZero` / `wholeLineGlueZero`
  conventions and its recorded erratum on the reversal X(−t) vs X((−t)−) (a design spike in M1 decides).
  Stable laws are specified by their characteristic exponent with the exact skewness parameter, not
  by an existential "some stable law".

## 6. Proof fronts and main risks

| Front | Content | Sources | Risk |
|---|---|---|---|
| A0 | Lemma 3.5 with step subset J (restrict Busemann `thm_2_5`/`cor_2_6`) | L1526–1550 | low |
| A | Map side: Prop 4.5 (time-space reversal, 5 steps), Prop 4.6 (decomposition into the pieces M_I…M_V of Fig. 5, conditional independence; uses Prop 4.7, Busemann Lemma 2.19 / Prop 3.7 / Lemma 4.5 machinery), Cor 4.8, Prop 4.3 (first-step analysis ⇒ (4.5)/(4.6)) | L1708–2373 | **high**: the Prop 4.6 decomposition is the analogue of the hardest Busemann packets (slices, cut/glue). Plan a design spike with a probed interface before any worker. |
| B1 | Characteristic-function toolkit: App. A Lemmas A.1–A.8, Lemma 5.1 / 6.1 (Taylor + (2+η) moments), Props 5.2 / 6.2 (ε/δ → λ_±) | L2417–2651, L3582–3621, L5223–5733 | medium |
| B2 | Harmonic analysis: Prop 5.7 (Poisson integral on the half-disk, boundary continuity, gradient bound), Cauchy–Riemann gradient identity, Props 5.5/5.6, Lemma 5.8 | L2930–3308 | **high** (Mathlib gap). Generic and off-frontier, so it can start before the freeze. |
| B3 | LDP assembly: Lemma 5.3 (geometric bound |ε| ≤ C√|t|, needs the map side), Lemma 5.4, Prop 2.1, Tauberian ⇒ (1.14), then (1.15)–(1.17) | L2652–2929, L3309–3536 | medium |
| B4 | SDP: Lemma 6.3 (zero means; uses Busemann Prop 3.3), abstract logarithms §6.2, Lemmas 6.5–6.7 (winding / branch bookkeeping), Props 6.8–6.10, Prop 2.3, Lemma 6.11, Lemma 6.12, (1.18)–(1.21) | L3537–4569 | **high** (abstract-log winding argument) |
| C | Thm 1.6: heavy-tailed FCLT with skewness on local Skorokhod D(ℝ), two independent halves (Prop 1.7(i)) | L516–522 | medium (reuse UST + DLQG1) |
| D | §7: Lemma 7.1 (= Busemann Lemma 2.18 + U-tilt), Def 7.2, Lemmas 7.4–7.8, Cor 7.3, Cor 1.11, Cor 1.12, Cor 1.13 (KMSW time reversal ν̃(−x,y) = ν(−y,x), dual weights) | L4570–5019 + [BG25 §7] | **high volume**: port the DLQG1 triangulation §7 (13 lemmas) to general faces and to the Busemann API. Hoeffding is replaced by a second-moment bound (stated in the paper). |
| E | §8: Ω⁰ weights, Lemma 8.1 (all directed paths have equal length), Lemma 8.2 (diam = D_n), Donsker ⇒ Prop 1.14 via the continuous functional sup_t (B_t − inf_{s≤t} B_s) | L5020–5222 | medium. Needs the KMSW library to accept weights violating (1.5), and Donsker in C (Busemann vendored lib). |

Critical path: A (→ functional equation) → B3/B4 → Thm 1.9 → C (Thm 1.6) → D (§7 needs Thm 1.6 and
Thm 1.9). B1, B2 and E are independent of A and start first. This gives natural pairs for the
two-Sonnet cap: (A-design ∥ B2), (A ∥ B1), (B3 ∥ E), (B4 ∥ C), (D ∥ D′).

## 7. Milestones

Milestones roll over automatically (no "start M<k>?" questions).

- **M0 — setup (orchestrator plus 2 Sonnet surveys, read-only).** Adapt the tools from
  `bipolar-busemann` (namespace, paths, manifest schema, `check.sh` gates: no sorry outside DRAFT
  anchors, draft-import quarantine, module headers, ≤1500 lines, axiom probe, `quiver_scan`,
  name-clash). Write `briefs/_hard_rules.md`, `PROVENANCE.md`, `DLQG1Imports.lean`.
  Survey S-A: the Busemann frozen surface and internal API for every object of our §§1, 3, 4, 7, 8,
  i.e. which names give M_{0,∞}, X, Y, Y_{−1}, τ, E^k_{ij}, U, the ladder process, M_{0,n}, and the
  boundaries of cells. Survey S-B: DLQG1 App. A / §6 / §7 / Thm 1.6 conventions, the UST heavy-tail
  library, and Mathlib's harmonic / complex-analysis API at this pin. Output: `review/M0-survey-*.md`.
- **M1 — source audit and design (Sonnet).** Slice audits S1 (§§1–4), S2 (§5 + App. A), S3 (§6),
  S4 (§§7–8 against [BG25 §7]). Each lists false or ambiguous statements, missing premises and errata
  candidates (`review/source-audit/`). Design spikes, each reviewed by a fresh agent: (a) map-side
  decomposition for Prop 4.6 with a probed Lean interface; (b) harmonic-analysis toolkit (Poisson on
  the half-disk); (c) Thm 1.6 statement and FCLT reuse; (d) §7 port plan (DLQG1 → general faces);
  (e) §6.2 abstract-log design. Generic infrastructure for (b) may start off-frontier, with a recorded
  reason.
- **M2 — statement surface.** Write the exact definitions and anchors (transient probes, then two fresh
  Sonnet reviews against the PDF). **One author packet for M1 + M2 together** (`review/approvals/M1-M2.md`):
  the complete Lean declarations, errata needing a ruling, and any scope or modeling choice. Freeze
  (DRAFT_SORRY anchors, sealed re-export anchors), tag `surface-v1`, push.
- **M3 — dependency graph** (build-proof-dependency-graph skill). Slice extraction by Sonnet (§4, §5,
  §6, §7–8, App. A, §1/2 assemblies), one writer (me), slice reviews by fresh agents, and a global
  adversarial review by an agent who was neither extractor nor slice reviewer. Linter gates as in the
  skill, then tag `depgraph-v1`, push.
- **M4–M10 — proofs** by fronts (§6), from the dependency-ready frontier. Each packet is a bounded brief
  (worker template of the orchestrator skill plus hard rules verbatim). Seal flow for each anchor:
  provider proof → `tools/seal.py` → `check.sh` → commit → fresh Sonnet audit (lean-statement-audit) →
  STATUS `PROVED`. Push after each milestone commit.
- **M10b — §1.4 examples (R1).** Seven weight families: (1.3)–(1.5), ν, ρ, γ (Sonnet, low priority).
- **M11 — closure.** All anchors sealed and audited, closure audit, RESULTS.md (paper → Lean, with
  deviations), README, a clean in-place rebuild of this project, full gate, tag `verified-full-build`,
  push. A fresh-clone build of the whole stack needs about 15 GB; it is run only if disk allows.

## 8. Agents and budget

- At most **two subagents at once** (Fable counts toward the cap). Writers, extractors, reviewers and
  auditors are **Sonnet**. **Fable** is used only for a particularly hard packet, normally after a
  Sonnet attempt stalled, and never two at once. Likely candidates: the Prop 4.6 decomposition, the
  §6.2 abstract-log winding lemmas, the Poisson-integral gradient bound.
- Workers get "use the full budget; land pieces as you go; don't stop early". Stalled workers are
  resumed with SendMessage before relaunching. Fresh agents are preferred over very long-context resumes.
- Before hard packets: a probed interface spec plus finite oracles (Python, `tools/ref/`) where a
  combinatorial claim can be tested. This was the most effective lesson of the Busemann project.

## 9. Gates and hard rules

As in `bipolar-busemann` (copied into `CLAUDE.md`): no sorry/admit/axiom/native_decide/heartbeat
overrides in tracked files; one public declaration per frozen file; draft quarantine; module headers;
≤1500 lines per file; never add hypotheses to source-facing statements; conditional helpers under
distinct names; `Prop` packages need a non-vacuity lemma; audits check elaboration (e.g. the quiver
instance trap of Busemann F7), not text; commits with explicit paths.

## 10. Approval policy (proposed default, from earlier campaigns)

- **AUTO** (logged `AUTO-n` in `ERRATA.md`, retroactive veto): literal transcriptions or convention
  choices with two fresh ACCEPT reviews; reuse of approved Busemann definitions; re-export anchors of
  [BGW26a] results; mechanical companions (LDP/SDP twins, split parts, characterizations); local errata
  with one unambiguous fix; re-routes that keep the statement; infrastructure choices.
- **One packet per phase** for the rest: the statement surface (M1 + M2 together), then at most one
  packet per later milestone, only if something needs a ruling. While a packet is pending, work
  continues on the independent frontier.
- Never AUTO: externals, anything weaker than the literal source, scope changes.
- Push after each milestone commit. Keep the repository visibility unchanged.

## 11. Questions for the author (answered 2026-12-07: Q1 include at the end; Q2 defaults; Q3 PDF only)

- **Q1 — Scope of §1.4 (examples).** Default: out of scope. The one non-vacuity example (§5) is kept.
  Alternative: also formalize, for each of the seven example families, that the weights satisfy
  (1.3)–(1.5) and give the stated ν, ρ, γ. This is mostly real-algebraic computation (e.g. q³ = (1−q)², ρ = −((1−q)/2)^{1/2}).
  The [BGSP26] forward references are out of scope either way.
- **Q2 — Other exclusions.** Default: exclude Conjectures 1.15–1.17 and §1.6, Remarks 1.8, 4.4, 4.9,
  6.4 (unless a proof uses it), 8.3, footnotes, and the edge-count remark after Cor 1.11 (L594–599,
  "using the same proof of [BG25, Lemma 7.9]"). Keep as graph nodes the content of Remarks 2.2 and 2.4
  and Remark 3.4, which proofs use.
- **Q3 — TeX source.** Default: PDF only (as for [BGW26a]). If the TeX of this paper exists, please drop
  it into `source/` and we will pin it as authoritative for formulas.

Decisions taken by default (veto any): reuse of the Busemann surface and sealed results through the
Lake dependency; no externals (every cited input such as the [Whi02] FCLT, the [BGT87]/[Fel71]
Tauberians, [ABR01] harmonic-function facts, [Fel71] ladder tails and Donsker is proved in-project
or reused from DLQG1/Busemann/UST); the approval policy of §10.
