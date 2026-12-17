# Universality of directed distances in bipolar-oriented planar maps — Lean formalization

Formalization of Borga–Gwynne–Wang, *Universality of directed distances in bipolar-oriented planar
maps* ([arXiv:2612.18916v1](https://arxiv.org/abs/2612.18916v1), 11 Dec 2026, 91 pp.). Workflow: LeanAutoformalizationSkills (`lean-orchestrator`,
`build-proof-dependency-graph`, `lean-statement-audit`) in `~/.claude/skills/`. Plan: `PLAN.md`. Status
ledger: `STATUS.md`. Author rulings and errata: `ERRATA.md`. Vendored/copied code: `PROVENANCE.md`.

## Source of truth

- `source/universality.pdf` (exact arXiv v1 PDF, authoritative for formulas and numbering) and
  its line-addressable transcript `source/paper.txt` (line breaks kept stable across the v1 update, cite as `paper.txt:Lx-Ly`; it
  garbles fractions, sub/superscripts and hats — always check formulas against the PDF). Hashes:
  `source/SHA256SUMS`. See `review/source-audit/arxiv-v1.md` for changes from the original freeze.
  The manifest gives current ranges. Earlier audit files and sealed docstrings preserve their original citations.
- Companion paper [BGW26a] (`source/busemann.pdf`, transcript `source/busemann.txt`), formalized in the
  dependency `bipolarbusemann`. Secondary: [BG25] arXiv 2510.26123 **v2** (`source/secondary/`), whose
  §7 our §7 adapts.
- Toolchain and Mathlib pins (`lean-toolchain`, `lake-manifest.json`) are frozen.

## Dependencies (read-only)

- `.lake/packages/bipolarbusemann` = the sealed and audited formalization of [BGW26a]
  (`ewaingwynne/bipolar-busemann` @ `ca90e81`). Reuse its frozen definitions
  (`BipolarBusemann/Frozen/**`) and sealed anchors; its `Internal/` and `Infrastructure/` theorems may be
  imported too (prefer narrow imports). Never redefine an object it already defines.
- `.lake/packages/DirectedDistances` = DLQG1 (`jacopoborga/DLQG1-bipolar-triangulations-Lean` @
  `5c4602b`, Apache-2.0; the formalization of [BG25]). Import ONLY closure-checked generic modules: the
  allowed set is `BipolarUniversality/Infrastructure/DLQG1Imports.lean` (initially the set allowed in
  bipolar-busemann). Before importing any other DLQG1 module, measure its closure with
  `python3 -I tools/closure/clos.py <Module>` and ask the orchestrator. DLQG1's KMSW, Boltzmann and §7
  code is hard-wired to triangulations: use it as a pattern (read it), never as an import. Small generic
  lemmas may be copied with an Apache-2.0 attribution header; the orchestrator logs them in
  `PROVENANCE.md`.
- `~/directed-distance-ust` is NOT a dependency; small generic files are vendored under
  `BipolarUniversality/Infrastructure/` (see `PROVENANCE.md`).
- Never edit `.lake/packages/` (hard links into `~/bipolar-busemann`).

## Environment

```bash
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
```

`lake`/`lean` print harmless `getpwuid_r` and `could not canonicalize path` warnings.

- Compile one file: `lake env lean BipolarUniversality/Path/To/File.lean`
- Build one module: `lake build BipolarUniversality.Path.To.File`
- Full gate (orchestrator): `tools/check.sh` (`--quick` skips the build)
- Probes: `python3 -I tools/leanprobe.py axioms MODULE DECL` / `abi MODULE DECL`
- Disk is shared and tight (about 7–8 GB free): check `df -h ~` before any large build.

## Layout

- `BipolarUniversality/Frozen/` — author-approved anchors, **one public declaration per file**, bound by
  `frozen-anchor-manifest.json`. **Read-only for everyone except the orchestrator, and only after an
  author ruling.**
- `BipolarUniversality/Internal/` — providers (implementation modules) below the anchors.
- `BipolarUniversality/Infrastructure/` — reusable, source-independent mathematics (harmonic analysis on
  the upper half-plane, abstract logarithms, characteristic functions, stable FCLT, Tauberian wrappers).
- No root aggregator module. `lake build` builds every module under
  `BipolarUniversality/` via a glob.
- Lean module project: every file is a `module`.

## Approvals

Milestones roll over automatically. The orchestrator AUTO-approves obvious decisions (literal
transcriptions or convention choices with two fresh ACCEPT reviews, choices that follow earlier rulings
or base-formalization conventions, local errata with one unambiguous fix, conjunct splits without shared
witness, mechanical companions, re-routes that keep the statement), logging `AUTO-n` in ERRATA.md. All
remaining decisions go into **one packet per phase** (`review/approvals/<phase>.md`), asked as one
clickable question set. Never ask the author one item at a time; never ask "start the next milestone?".
AUTO never applies to anything weaker than the literal source. Push after every milestone commit.
Never change repository visibility without asking.

## Agents

At most two subagents at once (Fable counts). Writers, extractors, auditors: Sonnet. Fable only for an
especially hard packet (normally one a Sonnet attempt failed on), never two at once. Audits always by a
fresh agent. Workers never spawn subagents of their own. Commit with explicit paths
(`git commit -- <paths>`); never `git add -A` / `git commit -a` while workers run.

## Hard rules (repeat verbatim in every worker brief; copy in `briefs/_hard_rules.md`)

1. Never edit a file under `BipolarUniversality/Frozen/`, `frozen-anchor-manifest.json`, `DEPGRAPH*.md`,
   `STATUS.md`, `ERRATA.md`, `PLAN.md`, `CLAUDE.md`, `PROVENANCE.md`, `lakefile.toml`, `lean-toolchain`,
   `lake-manifest.json`, or anything under `.lake/packages/`. If a frozen declaration looks wrong, stop
   and report.
2. No `sorry`, `admit`, `axiom`, `opaque` placeholders, `native_decide`, `implemented_by`, `@[extern]`,
   `unsafe`, or `set_option maxHeartbeats` (or any other heartbeat / recursion / debug override) anywhere
   in tracked files — never, not even for one command in a tracked file. Draft with `sorry` only in
   `.lake/probes/`. Unfinished work stays out of `BipolarUniversality/` or is reported as unfinished.
3. Never add a hypothesis to a source-facing statement to make a proof go through. A needed intermediate
   result is proved, not assumed. Conditional helpers get distinct names. A `Prop` package you define
   must come with a satisfiability (non-vacuity) lemma for the real objects.
4. Never import a frozen anchor that is in state `DRAFT_SORRY`, nor its provider module (see the
   manifest). Consume only sealed anchors, your own files, allowed dependency modules, and Mathlib.
5. Every Lean file is a `module`: `module`, imports (`public import` for anything statements need),
   module docstring `/-! … -/`, `public section` (`@[expose] public section` for source-facing
   definitions). `autoImplicit` is off project-wide.
6. At most 1500 lines per file. Split larger files.
7. Do not run `lake clean`, delete anything under `.lake/` except your own probes, or modify Mathlib or
   the dependencies. `.lake/packages/*` are hard links into other projects: never write there.
8. Do not commit; the orchestrator commits. Do not touch files you were not given.
9. Scratch and probe files go in `.lake/probes/` and are deleted after use.
10. Report exactly: files changed, approach, the exact commands run and their output, `#print axioms`
    for every new public theorem, and anything unproved or uncertain.
11. Do not spawn subagents.
12. Before defining a new global name, check it is not already used in this project or the imported
    dependency modules (duplicate names across modules block joint imports).
13. Import from DLQG1 only modules listed in `BipolarUniversality/Infrastructure/DLQG1Imports.lean`; any
    other DLQG1 module needs the orchestrator's OK (closure check). Objects defined in
    `BipolarBusemann/Frozen/` are reused, never redefined.

Gate note: no line of a tracked file may begin with the lowercase word `axiom` or `unsafe`, even inside
a docstring — `tools/check.sh` greps `^[[:space:]]*(axiom|unsafe)[[:space:]]`.
