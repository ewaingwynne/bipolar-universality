# Dependency-graph extraction specification (frozen before extraction)

Writer (single merger and adjudicator): `orchestrator/opus-5.5/session-87d54917`.
Workflow: `~/.claude/skills/build-proof-dependency-graph/SKILL.md` and `references/agent-packets.md`.
Node schema: `~/.claude/skills/build-proof-dependency-graph/assets/DEPGRAPH.template.md`.

STATUS: FROZEN 2026-12-07 (after the M2 freeze, commit 8a87e41, tag `surface-v1`; manifest `frozen-anchor-manifest.json`).

## 1. Roots (frozen theorem anchors; IDs in `graph/anchor-table.md`)

The 48 theorem anchors of `graph/anchor-table.md` (kind `theorem`). Every graph root is one of these; every other node must
feed at least one root. A source result feeding no root is `EXCLUDED` in coverage with the reason "feeds no current root".

## 2. Corpus

Primary: `source/paper.txt` (sha256 `bf1ce6989096c3f72e9ee489f7c234c29aacf1a17796f1d8a84d805c0b8b942b`), lines L104–L5764 (the
references start at L5765). It is the line-stable transcript of [arXiv:2612.18916v1](https://arxiv.org/abs/2612.18916v1), `source/universality.pdf` — **read formulas in the PDF**
(Read tool with `pages`; the transcript garbles fractions, hats, tildes and drops complex-conjugate bars, ERRATA E-4).
Locators: `source/paper.txt#<stable-anchor>@Lx-Ly`.

Secondary (line-addressable; read and cite where the paper says "the same as [BG25, …]" or adapts a proof):
- [BG25] v2: `source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt` (PDF `bg25-v2.pdf` alongside). In particular §7
  L5205–6109 (Thms 1.11–1.13, Lemmas 7.1–7.11: the template of our §7) and wherever our §4–§6 say "as in [BG25, …]". BG25
  items that our proofs use as adapted proofs become nodes with ID form `bg25:<item>` / `bg25:<item>#<slug>`, with the
  modifications our paper lists recorded in NOTE.
- [BGW26a] (the companion paper, `source/busemann.txt` / `source/busemann.pdf`): it is formalized in the sealed dependency.
  Results of [BGW26a] that our proofs cite are `KIND: external` leaves `ext:bgw26a-<item>` (e.g. `ext:bgw26a-lem2.18`,
  `ext:bgw26a-thm1.6`); do not extract their proofs. The re-export roots (Props 1.5, 1.7, 4.2, 4.7) depend on those leaves.

External results: `external:<KEY>#<result>` with the paper's citation keys; unnamed standard results
`external:standard#<name>`.

## 3. Conventions and rulings to track (`ERRATA.md`)

- R1 (§1.4 examples are roots), R2 (exclusions, §7 below), R3 (PDF authoritative), R4 (the frozen surface, with its modeling:
  Thm 1.6 conventions; `StageVtx`; Cor 1.13 Def 3.2 boundary reading; `DiagWeights`; Prop 1.14 form).
- AUTO-1 … AUTO-13 (read them). Joint/split anchors: AUTO-2 (Prop 5.7), AUTO-7 (Thm 1.9 va/vb/vb_centered), AUTO-12 (Cors 1.11,
  1.13, 7.3 joint; Lemmas 7.4–7.8 are graph nodes, not anchors). AUTO-9 ("w.p. → 1 uniformly" = ∀ε ∃A ∀r).
- **Adopted re-routes are additional `KIND: route` nodes beside the source's own route**, never replacements; model a re-route by
  its top-level inputs only, citing the ERRATA entry in NOTE (the design documents `review/plans/*.md` are NOT sources):
  - AUTO-10: §4 map side by Route X (entry-vertex formula) beside the paper's M_I…M_V submap route, for Props 4.3, 4.5, 4.6 and
    Cor 4.8 (`<target>#route-paper`, `<target>#route-x`).
  - AUTO-3 / AUTO-5: the Tauberian steps (Lemmas 5.9 and 6.11, whatever their source route) beside a route through the DLQG1
    Laplace–Tauberian chain (`ext:dlqg1-tauberian`).
  - AUTO-6: §6.2's abstract logarithms beside an explicit branch L_ε = 2 Log z + Log(ε/z²).
  - Cor 1.13 bullet 3 SDP lower bound (the BG25 Lemma 7.6 regularity input, S4 §2.2 item 2 / G7): beside the paper's route, a skip-free
    downward first-passage route (`cor:1.13#route-skipfree`; ERRATA AUTO-16; `review/plans/section7-design.md` is
    not a source — cite S4 G7 and model it by its inputs Prop 1.7(iii) and Thm 1.9(vb)).
- Errata: E-1 (Lemma 8.2 proof off by one), E-2 (Prop 1.14 proof functional = maximal drawup), E-3 (BG25 index identities use
  live vertices; Table 1 row), E-4 (transcript drops conjugate bars). Read typos as corrected; mention them in NOTE.
- Source-audit findings `review/source-audit/S1–S4.md`: where the source asserts a bridge without proof, model it as a
  `step`/`application` node with `NOTE: SOURCE_GAP: <S-ID> …` (e.g. S2 P8–P10 for Appendix A, S2 Lemma 5.1 remainder, S3 §6.2
  winding bookkeeping, S4 P5/P12/P14/G16/G17).
- The only Lean files you may read are the frozen anchor files listed in `graph/anchor-table.md` (statements only).

## 4. Standing assumptions

`STANDING_ASSUMPTIONS: asm:weights, asm:weights0`.
- `asm:weights`: Ω satisfies (1.3)–(1.5) (paper.txt L208–249), with ρ, γ as in (1.9)–(1.10); `KIND: assumption`, `LEAN_STATUS:
  ASSUMED` (the sealed structure `BipolarBusemann.Weights`).
- `asm:weights0`: §1.5 / §8 weights Ω⁰ with (1.3), (1.4) and ω⁰_{a,b} ≠ 0 ⇒ a = b (L879–884); the frozen `DiagWeights`.
Section-wide settings (coupling through one walk, the conditioning on E in §7) are local hypothesis packages: record them in
the consuming node's `SOURCE_HYPOTHESES`.

## 5. External-input policy

Cited results and named standard theorems that a proof explicitly invokes are `KIND: external` leaves (`LEAN_STATUS:
EXTERNAL`). Canonical IDs: `ext:bgw26a-<item>` (companion paper), `ext:<citationkey>-<item>` (other citations, e.g.
`ext:chu01-thm8.4.7`), `ext:standard-<name>` (unnamed standard results: optional stopping, Fatou, Donsker, dominated
convergence, Karamata/Tauberian theorem, Poisson integral, maximum principle, Skorokhod continuous mapping, heavy-tailed FCLT
with the citation key used). Report every ext ID you introduce; the orchestrator deduplicates. Routine algebra, Markov/
Chebyshev, union bounds and elementary calculus below the step threshold are not nodes.

## 6. Step threshold

Create a `step` / `application` node when omitting it would hide a plausible independent Lean lemma or an independently
failing obligation: a nontrivial estimate (every numbered lemma's key inequality, Taylor expansions with remainders, bounds on
ε/δ, gradient bounds); a construction (submaps M_I…M_V, events E^k_{ij}, the logarithm branch, the hat cell, the reversed cell);
a case split (LDP/SDP; t > 0 / t < 0; cases of a face step); a parameter or witness choice; an application of a theorem whose
premises must be discharged (every "by Lemma X" with nontrivial premises; every "the same as [BG25, …]" with its listed
changes); a limit interchange or passage to the limit; a measurability / independence / conditional-law claim; a carrier change
(walk ↔ map, ℤ-valued ↔ characteristic function ↔ Laplace transform, discrete ↔ continuum path); a complex-analytic step
(harmonic extension, Cauchy–Riemann identity, winding/branch bookkeeping); or a reused intermediate claim. An asserted but
unproved bridge is a `step` with `NOTE: SOURCE_GAP: …`. Alternatives are separate `KIND: route` nodes.

## 7. Exclusions (pre-marked in `graph/INVENTORY.md`; extractors may propose more with reasons)

Ruling R2: the §1 opening overview (L104–199), Remark 1.8, the edge-count remark after Cor 1.11 (L594–599), §1.6 with
Conjectures 1.15–1.17 (L945–1033), Remark 4.4, Remark 4.9, Remark 8.3, footnotes (unless a proof uses their content),
figures and captions (unless a proof relies on content only shown there), citations used only for attribution, results
feeding no root. Remark 6.4 is excluded only if no proof uses it. Remarks 2.2, 2.4 and 3.4 stay as graph nodes (relations
between constants and the tail exponents). The mechanical inventory misses some displays split across lines: add them.

## 8. Frozen anchors (copy these fields exactly; never infer or edit)

See `graph/anchor-table.md` (generated from the manifest; 97 graph anchors: the 48 theorem roots and 49 source-facing
definitions, each with an owning slice; frozen instances are not graph nodes). Definition anchors are `KIND: definition` nodes
with IDs `def:<Lean name>`. Other source definitions are ordinary `definition` nodes with `-` in every `FROZEN_*` field.

## 9. Slices (node ownership is exclusive; read-only context may overlap)

| Slice | Lines | Owns |
|---|---|---|
| A | L104–L1552 + App. B L5734–5764 | §1–§3: `asm:weights`, `asm:weights0`, (1.1)–(1.27) used by proofs, the statements of every root whose anchor-table slice is A (their proofs are assembly nodes owned where the proof text is), the proof of Thm 1.6 (L516–523, with the heavy-tailed FCLT external and Prop 1.7/Thm 1.9 inputs) and of the re-export roots (from `ext:bgw26a-*`), the §1.4 examples (each a root: the claimed ν, ρ, γ computations as steps), §2 (Props 2.1, 2.3 statements, Remarks 2.2, 2.4, the reduction of Thm 1.9 to Props 2.1/2.3 if stated there, §2.3), §3 (KMSW procedure Defs 3.1–3.3, Remark 3.4, Lemma 3.5 with its proof), the definition anchors of slice A. |
| B | L1553–L2373 | §4: (4.1)–(4.15), Prop 4.2 (re-export roots), Prop 4.3 (both cases) with its proof (§4.4) via both routes, Props 4.5, 4.6, 4.7, Cor 4.8, all §4.3 preliminaries, τ (4.7), E^k_{ij} (4.8). |
| C | L2374–L3536 + App. A L5223–5733 | §5: Lemmas 5.1–5.9, Props 5.5–5.7 (roots `prop:5.7.a/b` with their proofs), the proof of Prop 2.1 (`prop:2.1#proof`), §5.4 tail asymptotics and the proof of Thm 1.9(va) (`thm:1.9.va#proof`); Appendix A (Lemmas A.1–A.8 with all displays). |
| D | L3537–L4569 | §6: Lemmas 6.1–6.12, Props 6.8–6.10, §6.2 logarithm (both routes), the proof of Prop 2.3 (`prop:2.3#proof`), §6.3 and the proofs of Thm 1.9(vb) and its centered claim (`thm:1.9.vb#proof`, `thm:1.9.vb_centered#proof`); Remark 6.4 if used. |
| E | L4570–L5222 + BG25 §7 L5205–6109 | §7: proofs of Cors 1.12, 1.13 (`cor:1.12#proof`, `cor:1.13#proof`, via the BG25 §7 lemmas adapted, as `bg25:` nodes with the paper's changes), Lemma 7.1 (both claims; (7.3) = `ext:bgw26a-lem2.18`), the well-definedness of Defs 1.10 and 7.2 (`def:1.10.wd#proof`, `def:1.10.prob#proof`, `def:7.2.*`), Def 7.2, Cor 7.3 with Lemmas 7.4–7.8, the proof of Cor 1.11 (`cor:1.11#proof`); §8: Lemmas 8.1, 8.2, the proof of Prop 1.14 (`prop:1.14#proof`). |

Proofs of roots in another slice: the root's owner records DEPS on the canonical assembly ID (`<root>#proof`); the slice owning
the proof text owns the assembly node and the step nodes inside that proof. Assembly IDs: `thm:1.9.va#proof` (C),
`thm:1.9.vb#proof`, `thm:1.9.vb_centered#proof` (D), `prop:2.1#proof` (C), `prop:2.3#proof` (D), `cor:1.11#proof`,
`cor:1.12#proof`, `cor:1.13#proof`, `def:1.10.wd#proof`, `def:1.10.prob#proof`, `prop:1.14#proof` (E). Roots whose statement
and proof are in the same slice need no assembly node.

Canonical cross-slice IDs: numbered results `thm:N.M`, `lem:N.M`, `prop:N.M`, `cor:N.M`, `rem:N.M`, `def:N.M` (unfrozen
definitions) or `def:<LeanName>` (frozen definition anchors, §8); numbered displays `eq:N.M`, `eq:A.n`; `lem:A.n`; BG25 items
`bg25:<item>`; companion items `ext:bgw26a-<item>`. Unlabeled steps: `<parent>#<slug>`.

## 10. Field rules (from the template)

Every node block uses exactly the schema fields, in template order. Initial Lean fields: `LEAN_STATUS: NOT_STARTED`
(`EXTERNAL` for external nodes, `ASSUMED` for the two assumption nodes), `LEAN_REF: -`, `LEAN_NOTE: -`. `TOPOLOGY_STATUS:
PROPOSED`, `REVIEWER: -`. One `EDGE:` line per DEPS/ROUTES entry, citing where the **consumer's** proof uses it; the EDGE text
must not contain `|` except as the field separator (write `abs()` / `norm()`). `DEPS` direction is `NODE -> prerequisite`.
External nodes are owned by the first slice (alphabetically) that cites them; others refer to the canonical ID and do not
redefine it (the orchestrator deduplicates).
