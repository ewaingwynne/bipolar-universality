# Brief M2-F — freeze the approved statement surface (mechanical)

The author approved (ERRATA.md R4) the exact declarations in the probe trees `.lake/probes/surface/{Defs,Anchors}`
(part A) and `.lake/probes/surfaceB/{Defs,Anchors}` (part B, list in `.lake/probes/surfaceB/ORDER`). A byte snapshot is
tracked in `review/approvals/M1-M2-probes/` (files `*.lean.txt`, `SHA256SUMS`, bundle hash in `BUNDLE_SHA256`). Your job
is to turn them into the frozen layer, with **declaration text byte-identical** to the snapshot (from the docstring of the
declaration through the end of its body; module docstrings may stay as they are). This is mechanical work: no
statement may change. If something can't be frozen without changing a statement, stop and report.

Read first: `CLAUDE.md`, `briefs/_hard_rules.md`, the tool docstrings of `tools/freeze_from_probe.py`,
`tools/manifest_add.py`, `tools/seal.py`, `tools/check_frozen_anchors.py`, `tools/check.sh`, and as a model of the finished
format the dependency's frozen layer (`~/bipolar-busemann/BipolarBusemann/Frozen/Anchors/thm_1_6.lean`, its manifest
`~/bipolar-busemann/frozen-anchor-manifest.json`). Read only; never write in `~/bipolar-busemann`.

**Explicit exceptions to hard rule 1 for this brief only:** you may create files under `BipolarUniversality/Frozen/`
and `BipolarUniversality/Internal/` and you may create/modify `frozen-anchor-manifest.json` **only through**
`tools/manifest_add.py` and `tools/seal.py`. You may adapt the tools in `tools/` (add a new script, or fix the banner
`BANNER` constant, which must name THIS paper: "Universality of directed distances in bipolar-oriented planar maps: a
Lean formalization."), and record what you changed.

Steps:
1. **Layout.** `BipolarUniversality/Frozen/Defs/<Name>.lean` and `BipolarUniversality/Frozen/Anchors/<name>.lean`
   (module names exactly as in the probes, `BipolarUniversality.Frozen.Defs.X` / `.Anchors.x`, so the imports between
   frozen files need no change). Definition files: whole file frozen (as in the probes, plus the banner). Theorem files:
   the FROZEN_ANCHOR prefix/proof/suffix marker format of the dependency, body exactly `by sorry` between the proof
   markers, and a private `import` of a provider module `BipolarUniversality.Internal.Anchors.<name>` (create each as
   an empty-but-valid `module` with a docstring, as `freeze_from_probe.py` does). Do not freeze the probe `Checks/` files.
2. `LevyPartitionLaw` (and any other file whose text was copied from DLQG1 — check the probe docstrings and
   `review/approvals/M2-surface-A.md`) gets an Apache-2.0 attribution comment in the banner area (outside the declaration
   text): "Adapted from DLQG1 (jacopoborga/DLQG1-bipolar-triangulations-Lean @ 5c4602b, Apache-2.0), file <path>". Report
   each such file so the orchestrator can log it in PROVENANCE.md.
3. **Build** every frozen module (`lake build BipolarUniversality.Frozen.Defs.X` …, or the glob target names); only `sorry`
   warnings on DRAFT_SORRY anchors are allowed. Check `df -h ~` first.
4. **Manifest.** One `tools/manifest_add.py` spec covering every frozen declaration in dependency order: ids
   `def.<Name>.v1` / `thm.<name>.v1`; `approved_at` 2026-12-07; `approval_ref`
   "review/approvals/M1-M2.md (probe bundle sha256 ac002e5161e0d131cffed9032c580effa13a5ebc58dacc0d98dba8977cf86029);
   review/approvals/M2-review-A.md; review/approvals/M2-review-B.md; ERRATA.md R4"; `ruling_ref` "ERRATA.md R1–R4,
   AUTO-1…AUTO-13"; `source_range` from each file's docstring locator; `contract_id` `paper.<name>`; split groups:
   `thm_1_6_ldp/sdp` → `paper.thm_1_6`, `thm_1_9_va/vb/vb_centered` → `paper.thm_1_9` (mode SPLIT), `prop_1_7_*` →
   `paper.prop_1_7`, `prop_4_2_*` → `paper.prop_4_2`, `prop_4_3_ldp/sdp` → `paper.prop_4_3`, `prop_5_7_*` →
   `paper.prop_5_7`, `def_1_10_*` → `paper.def_1_10`, `def_7_2_*` → `paper.def_7_2` (use the split-mode values the tool
   accepts; read it). Implementations: `{module: BipolarUniversality.Internal.Anchors.<name>, export:
   BipolarUniversality.Internal.<name>}`.
5. **Seal now** (AUTO-13), each with a real provider in its `Internal.Anchors.<name>` module, then `tools/seal.py`:
   - the re-export anchors `prop_1_5`, `prop_1_7_i…iv`, `prop_4_2_*` (all of them), `prop_4_7`: the proofs are in
     `.lake/probes/surface/Checks/ReexportProofs.lean` (provable by `exact`/projection from the dependency; prop_4_7 via
     `BipolarBusemann.Section4.lemma45`). Providers may import any dependency module and Mathlib.
   - `prop_5_7_extension`, `prop_5_7_gradient`: providers from `BipolarUniversality.Infrastructure.Harmonic`
     (`prop57_extension`, `prop57_gradient`). The frozen statements use the frozen `halfDiskPunctured`/`halfDiskOpen`
     (namespace `BipolarUniversality`), the infrastructure uses `BipolarUniversality.Harmonic.*` with the same bodies:
     bridge by unfolding (they should be definitionally equal). Do not edit the Harmonic files.
   Every other theorem anchor stays DRAFT_SORRY.
6. **Gate:** `tools/check.sh` (full) must pass; `python3 -I tools/leanprobe.py axioms <module> <decl>` for every sealed
   anchor (standard axioms only: propext, Classical.choice, Quot.sound). Also confirm the frozen declaration text equals
   the snapshot (write a small script that compares, per declaration, the docstring+declaration block of the frozen file
   with the snapshot file, and report its output).

Hard rules: `briefs/_hard_rules.md` verbatim, except the exceptions above. No commits, no subagents, no `lake clean`. If
`check.sh` rejects something for a reason the tool itself gets wrong, report it rather than weakening the checker.
Report: files created (counts), tool changes, manifest summary (number of entries, states), the comparison script output,
build/gate/axiom outputs, the list of DLQG1-derived files, and anything you could not do.
