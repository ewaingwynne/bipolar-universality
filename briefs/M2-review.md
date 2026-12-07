# Brief M2-R — fresh statement review of the frozen-surface draft (lean-statement-audit)

You are a fresh, independent auditor. Read `~/.claude/skills/lean-statement-audit/SKILL.md` (and the files it points to)
and apply its fail-closed checks (binders, carriers, definition bodies, quantifier order and scope, constants,
consumption, vacuity/satisfiability, hypothesis smuggling, weakening) to each declaration in your scope, against
`source/universality.pdf` (authoritative; read the PDF pages with your file-reading tool — `source/paper.txt` garbles
formulas and drops conjugate bars, ERRATA E-4). Also read `CLAUDE.md`, `ERRATA.md` (rulings R1–R3, AUTO-1..12, errata
E-1..E-4: AUTO decisions are already adopted — check that the Lean text implements them correctly, don't re-litigate
them) and `review/approvals/next-packet-pending.md` (items the author will be asked about; flag only if the Lean text
does not match the proposed reading).

Dependency objects (`BipolarBusemann.*`, read `.lake/packages/bipolarbusemann/BipolarBusemann/Frozen/**`) are sealed
and audited; check that they are used with the right meaning (e.g. `XDPKind.ldp.dist` is `⊥` without a path, `sdp` is
`⊤`), not their internal correctness.

For each declaration output one line of verdict: ACCEPT / ACCEPT-WITH-CHANGES (exact replacement Lean text) /
REJECT (why), plus any finding with severity (blocker / major / minor) and the PDF page. Where you claim a statement is
false, vacuous or weaker than the source, give a concrete reason (a counterexample or the precise quantifier
difference). Where you propose replacement text, elaborate it: copy the file into your own scratch directory
`.lake/probes/review-<yourscope>/` and compile it the way the scope's `build.sh` does (do not modify the scope's tree;
delete your scratch dir at the end).

Write the report to `review/approvals/M2-review-<scope>.md`. Read-only otherwise: no edits to any other file, no lake
build of the project, no commits, no subagents. Use your full budget; be thorough rather than fast.
