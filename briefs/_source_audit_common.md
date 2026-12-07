## Common instructions for source audits S1–S4

Project: `~/bipolar-universality` (read `CLAUDE.md`, `PLAN.md` §§1–2, `ERRATA.md`). Paper: `source/universality.pdf`
(authoritative for formulas; read the relevant PDF pages, the transcript garbles fractions, hats, tildes and
sub/superscripts) and `source/paper.txt` (cite `paper.txt:Lx-Ly`). Companion paper [BGW26a]: `source/busemann.pdf` /
`source/busemann.txt`; it is fully formalized, so a claim "[BGW26a, X]" is checked only for (i) the cited statement
existing with that number and saying what is used, and (ii) its hypotheses being met where it is applied.
[BG25] v2: `source/secondary/bg25-arxiv-2510.26123v2/` (`bg25-v2.txt`, TeX in `tex/`).

Posture: refute-first. For every definition and numbered statement in your range transcribe hypotheses, quantifier
order, conclusion and constant dependence; check every derivation step that a Lean proof will need (not just the
idea). Classify findings: T (typo), P (precision issue with a unique repair), Q (needs an author/orchestrator
reading), F (false as stated — give a counterexample or a numeric witness), G (gap: a step asserted without proof
that a Lean proof must supply; estimate its size). Every "same as"/"verbatim"/"similarly" claim is a potential G:
say what exactly has to change.

Python checks (pure standard library + `fractions`/`cmath`/`math`; run with `python3 -I`) go in `tools/ref/<name>.py`
with a `selftest` entry point; report exact commands and outputs. The bipolar-busemann reference models
(`~/bipolar-busemann/tools/ref/kmsw.py`, `geodesic.py`, `quadrant.py`, `walksim.py`) may be imported by path or
copied (note the copy in your report).

Report: `review/source-audit/S<k>.md` — summary counts per class; one entry per finding (locator, quote, problem,
proposed reading/repair, evidence); a section "Lean-relevant conventions" (carriers, indexing, branch conventions,
degenerate cases, measurability/a.s. scopes the Lean statements must fix); a section "Proposed anchor list" for your
range (which numbered results should be frozen theorem anchors vs graph nodes, with LDP/SDP splits); and a
section "Dependencies on other sections" (cross-references with locators).

Hard rules: read-only except your report and your `tools/ref/` files. No Lean work, no commits, no subagents.
Use the full budget; do not stop early; if a check is infeasible say so and move on. Stop when the report is complete.
