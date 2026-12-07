# ERRATA, rulings and AUTO decisions

Rulings (`R-n`) are author decisions. `AUTO-n` are orchestrator decisions under the approval policy
(PLAN.md §10), vetoable retroactively. `E-n` are paper errata (confirmed by a source audit).

## Rulings

- **R0 (2026-12-07, author's launch instructions).** Formalize all results of the paper; Lean must
  compile with no `sorry`. At most two Sonnet subagents at a time; audits by Sonnet; Fable only for
  especially hard code. Follow the lean-orchestrator and build-proof-dependency-graph skills. Results of
  the DLQG1 formalization of [BG25] and of the bipolar-busemann formalization of [BGW26a] may be reused.
  Deliverable: private repo `github.com/ewaingwynne/bipolar-universality`. Minimize approval requests:
  batch them and auto-approve obvious decisions.

- **R1 (2026-12-07, Q1).** §1.4 examples are IN SCOPE as a low-priority final batch: for each of the
  seven weight families, the weights satisfy (1.3)–(1.5) and give the stated ν, ρ, γ (the [BGSP26]
  forward references stay out).
- **R2 (2026-12-07, Q2).** Default exclusions accepted: Conjectures 1.15–1.17 and §1.6, Remarks 1.8, 4.4,
  4.9, 6.4 (unless a proof uses it), 8.3, footnotes, and the edge-count remark after Cor 1.11 (L594–599).
  Remarks 2.2, 2.4 and 3.4 stay in as graph nodes.
- **R3 (2026-12-07, Q3).** PDF only; no TeX source.
- **Defaults (no veto):** reuse of the bipolar-busemann surface and sealed results through the Lake
  dependency; no externals; approval policy of PLAN.md §10.

## AUTO decisions

- **AUTO-1 (2026-12-07, M0).** DLQG1 import policy relaxed versus bipolar-busemann: any *generic* (not
  triangulation-specific) DLQG1 module may be imported after a `tools/closure/clos.py` check, whatever its
  closure size, if it is listed in `Infrastructure/DLQG1Imports.lean` and the joint-import gate passes. Reason
  (survey S-B): every useful DLQG1 analysis module (Tauberian chain 31–38 modules, skewed-stable fdd and window
  tightness 25–66) exceeds the old cap of 10, and all of them are already built with identical pins, so the
  cost is only name-clash risk, which the gate checks. Copying a small lemma stays preferred when it avoids a
  large closure.

## Errata candidates

(none yet; to be confirmed by the M1 source audits)
