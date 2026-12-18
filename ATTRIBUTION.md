# Sources and attribution

This is a selected release of the [universality formalization at ec7c38c](https://github.com/ewaingwynne/bipolar-universality/tree/ec7c38cba75a6d03fa16e19735d3a368f818efbc).
The authors are Jacopo Borga, Ewain Gwynne and Yuanzheng Wang. The project code is
licensed under [MIT](LICENSE). Third-party material retains its own license and notices.
The repository snapshot excludes the manuscripts and their transcripts.

## Statements and proofs

The library retains the executable text of the 447 original modules. The release
shortens development comments. The original [provenance record](https://github.com/ewaingwynne/bipolar-universality/blob/ec7c38cba75a6d03fa16e19735d3a368f818efbc/PROVENANCE.md)
records the history of shared code.

* [Bipolar Busemann](https://github.com/ewaingwynne/bipolar-busemann/tree/ca90e81d36dfd60998cff8872a5a0dfea4b4a67d)
  supplies walk, map, distance and Busemann definitions and the proof used for
  Proposition 1.5. Selected definitions from its frozen modules are reproduced
  in the standalone statement. The library also adapts its import list and
  `ring_exists_R` argument, adding a relation condition.
* [DirectedDistances](https://github.com/jacopoborga/DLQG1-bipolar-triangulations-Lean/tree/5c4602bfd296e4e095fa3ea0e489c235ca1654e1)
  is by Jacopo Borga and contributors. Its [Apache 2.0 license](third-party/DLQG1/LICENSE)
  and [NOTICE](third-party/DLQG1/NOTICE) accompany this release. The Challenge
  collects definitions from the two directed path modules and three planar map
  modules identified in its header, shortening their documentation and spelling
  out the supremum instance. The library's `LevyPartitionLaw` adapts
  `StablePartitionLaw` from `BusemannConvergenceIdentified.lean` to a general exponent.
* Portions of the stable limit theory originate in the authors' directed-distance
  work on uniform spanning trees, revision `49cf5c9`. The corresponding headers
  detail the changes of namespace, scale, exponent and evaluation maps.
  `StableFCLT/Decomposition.lean` adapts `HeavyTail/Decomposition.lean` to a general
  exponent and its reciprocal. `StableFCLT/WholeLine.lean` adapts `HeavyTail/TwoSided.lean`
  to two independent halves with different Lévy exponents and a reversed left half.
* Lean, Mathlib and other dependencies remain external and are identified by the
  [toolchain](lean-toolchain) and [lockfile](lake-manifest.json).

## Interface construction

The root Challenge and Solution use the same 16 signatures. Lean can reuse automatically generated
case distinctions when many files are combined. In the Challenge, four explicit
case distinctions for step masses, sewing and the two directions of boundary traversal
keep the definitions comparable with the separate modules. Their bodies are just the
corresponding cases of a walk step or natural number.

The root statement module also spells out three auxiliary proofs whose compiler-generated
names otherwise depend on the grouping of source files. One shows that the face weight
is invariant under map isomorphisms. Two select the numeral and scalar-action instances
used by the original definitions. The local notation `twoS` means the real number 2.
The helpers are proved in the Challenge and add no assumptions. The Solution applies the original
theorems directly. No definition is left unspecified.

The additional statement modules reproduce the two directed path distances and
the relevant walk and sewing definitions. Challenge16 and Solution16 adapt
the formulas in DirectedDistances/Probability/SkorokhodJ1Window.lean,
SkorokhodJ1LocalPositive.lean, SkorokhodJ1WholeLineLocal.lean,
SkorokhodJ1WholeLineGlue.lean, SkorokhodJ1GlueContinuity.lean and WholeLineGlueLaw.lean.
They write the distances on path values, build the two metrics from explicit laws,
and use the left-limit reversal. The floor regularity result uses SkorokhodFloorStep.lean.
The stable exponent and increment laws are the project's frozen definitions.
Challenge114 uses the companion's continuous path subtype. Solution114 proves
uniqueness using Mathlib's Brownian projective family and supplies the original
Wiener law. All changes to the interfaces are local to these new modules.

Release preparation used Scott Armstrong's
[LeanAutoformalizationSkills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/tree/ad66167fc8997111c3e227a50bdbca622ce69d20)
([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)) for workflow guidance.
Human authorship, automation and the scope of review are recorded in [formalization.yaml](formalization.yaml).
