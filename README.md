# Universality of directed distances in bipolar-oriented planar maps

This repository gives a **Lean 4 / Mathlib formalization of [arXiv:2612.18916v1](https://arxiv.org/abs/2612.18916v1)**
by Jacopo Borga, Ewain Gwynne and Yuanzheng Wang, submitted on 11 December 2026.
The [versioned PDF](https://arxiv.org/pdf/2612.18916v1) is [pinned in the repository](source/universality.pdf).

**All 48 theorem anchors in the agreed scope are proved.** The formalization includes the Busemann scaling
limits (Theorem 1.6), increment tails (Theorem 1.9), finite-map bounds (Corollaries 1.11–1.13), the seven
weight families in §1.4 and the diagonal case (Proposition 1.14). It uses 54 frozen definitions and only
the standard Lean axioms. The [agreed scope](ERRATA.md#rulings) excludes §1.6,
including Conjectures 1.15–1.17.

## From the paper to Lean

- [RESULTS.md](RESULTS.md) links each result to the v1 text, Lean declaration and original audit.
- [The v1 comparison](review/source-audit/arxiv-v1.md) explains why the proofs carry over from
  the 7 December draft. For instance, Corollary 1.13 now explicitly includes the endpoint already
  covered by the Lean statement.
- [Formalization notes](errata/paper-errata.pdf) explain conventions and proof differences.
  [ERRATA.md](ERRATA.md) records the author rulings and which draft issues v1 resolved.

## Verification

Use the pinned Lean toolchain (`v4.36.0-rc2`) and Mathlib revision (`9d581dff`). The project imports
[bipolar-busemann](https://github.com/ewaingwynne/bipolar-busemann/tree/ca90e81d36dfd60998cff8872a5a0dfea4b4a67d)
and selected modules from [DLQG1](https://github.com/jacopoborga/DLQG1-bipolar-triangulations-Lean/tree/5c4602bfd296e4e095fa3ea0e489c235ca1654e1).

```bash
python3 -I tools/check_source.py
lake exe cache get
tools/check.sh
python3 -I tools/check_results.py
```

The [project ledger](STATUS.md) records the check history. See the [plan](PLAN.md) and
[contribution rules](CLAUDE.md) before changing a frozen declaration.
