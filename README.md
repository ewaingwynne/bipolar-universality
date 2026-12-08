# bipolar-universality

Lean 4 / Mathlib formalization of J. Borga, E. Gwynne and Y. Wang, *Universality of
directed distances in bipolar-oriented planar maps*. It builds on the formalization of the companion
paper, *Busemann functions for directed distances in bipolar-oriented planar maps*
([bipolar-busemann](https://github.com/ewaingwynne/bipolar-busemann), private), and on DLQG1
([jacopoborga/DLQG1-bipolar-triangulations-Lean](https://github.com/jacopoborga/DLQG1-bipolar-triangulations-Lean)).

**Status: complete.** All 48 theorem anchors (and 54 frozen definitions) are sealed, use only the standard axioms, and passed a post-seal statement audit. Paper → Lean map: `RESULTS.md`. Ledger: `STATUS.md`; plan: `PLAN.md`; rulings and errata: `ERRATA.md`.

Toolchain: Lean `v4.36.0-rc2`, Mathlib `9d581dff` (pinned in `lake-manifest.json`).
