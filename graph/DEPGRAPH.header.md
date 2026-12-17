# Proof dependency database: Universality of directed distances in bipolar-oriented planar maps

GRAPH_VERSION: 4
ROOTS: thm:1.6.ldp, thm:1.6.sdp, prop:1.5, prop:1.7.i, prop:1.7.ii, prop:1.7.iii, prop:1.7.iv, thm:1.9.va, thm:1.9.vb, thm:1.9.vb_centered, def:1.10.wd, def:1.10.prob, cor:1.11, cor:1.12, cor:1.13, prop:1.14, ex:1.4.triangulation, ex:1.4.baxter, ex:1.4.kangulation, ex:1.4.schnyder, ex:1.4.strong_baxter, ex:1.4.poset_edges, ex:1.4.poset_vertices, prop:2.1, prop:2.3, lem:3.5, prop:4.2.exists_y, prop:4.2.exists_z, prop:4.2.i, prop:4.2.ii, prop:4.2.iii, prop:4.2.iv, prop:4.2.v, prop:4.2.law_z, prop:4.3.ldp, prop:4.3.sdp, prop:4.5, prop:4.6, prop:4.7, cor:4.8, prop:5.7.a, prop:5.7.b, lem:7.1.integrable, def:7.2.wd, def:7.2.prob, cor:7.3, lem:8.1, lem:8.2
CORPUS: source/paper.txt sha256:bf1ce6989096c3f72e9ee489f7c234c29aacf1a17796f1d8a84d805c0b8b942b (arXiv:2612.18916v1); secondary source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt (hash in source/SHA256SUMS); re-route record (PROOF_SOURCE of the AUTO-10 route-x nodes) review/plans/funceq-design.md sha256:3ad05081adf53e74f4409e73db447c7dc17e4232b363d51ac9c50d4dbbe44309
CONVENTIONS: see graph/EXTRACTION_SPEC.md §3 (rulings R1-R4, AUTO-1-AUTO-14, errata E-1-E-4, source findings S1-S4)
STANDING_ASSUMPTIONS: asm:weights, asm:weights0
EXTERNAL_POLICY: cited results and named standard theorems explicitly invoked by a proof are KIND external leaves (graph/EXTRACTION_SPEC.md §5); companion-paper results are ext:bgw26a-* leaves; adopted re-routes are KIND route alternatives beside the source's route; routine facts below the step threshold are not nodes
FROZEN_ANCHORS: thm:1.6.ldp, thm:1.6.sdp, prop:1.5, prop:1.7.i, prop:1.7.ii, prop:1.7.iii, prop:1.7.iv, thm:1.9.va, thm:1.9.vb, thm:1.9.vb_centered, def:1.10.wd, def:1.10.prob, cor:1.11, cor:1.12, cor:1.13, prop:1.14, ex:1.4.triangulation, ex:1.4.baxter, ex:1.4.kangulation, ex:1.4.schnyder, ex:1.4.strong_baxter, ex:1.4.poset_edges, ex:1.4.poset_vertices, prop:2.1, prop:2.3, lem:3.5, prop:4.2.exists_y, prop:4.2.exists_z, prop:4.2.i, prop:4.2.ii, prop:4.2.iii, prop:4.2.iv, prop:4.2.v, prop:4.2.law_z, prop:4.3.ldp, prop:4.3.sdp, prop:4.5, prop:4.6, prop:4.7, cor:4.8, prop:5.7.a, prop:5.7.b, lem:7.1.integrable, def:7.2.wd, def:7.2.prob, cor:7.3, lem:8.1, lem:8.2, def:rhoOfGamma, def:gammaOf, def:dL, def:dS, def:skL, def:skS, def:stableExponent, def:LevyPartitionLaw, def:IsStrictStableLaw, def:IsNegStableSubordinatorLaw, def:IsSpectrallyPositiveStableLaw, def:busemannScalingPath, def:laplacePsi, def:laplacePhi, def:FacesIn, def:weightRepJ, def:MRight, def:leftTiltedMass, def:leftTiltedTotal, def:leftTiltedLaw, def:StageVtx, def:instQuiverStageVtx, def:IsLowerBdyVtx, def:IsUpperBdyVtx, def:HasOutEdge, def:HasInEdge, def:IsLRHeadVtx, def:IsRightBdyVtx, def:DiagWeights, def:DiagWeights.c, def:DiagWeights.nuMass, def:DiagWeights.nu, def:DiagWeights.lawZ, def:DiagWeights.sigmaL, def:diamL, def:diamS, def:maxDrawup, def:charFunG, def:charFunH, def:tauNeg, def:EEvent, def:halfDiskOpen, def:halfDiskPunctured, def:drawupMax, def:MRightMarked, def:uJump, def:uTiltedMass, def:uTiltedTotal, def:uTiltedLaw
FROZEN_MANIFEST: frozen-anchor-manifest.json | sha256:8928b2e2e16ff46257af2a8d10e30b90935434c651934d81752eda33625f4113
WRITER: orchestrator/opus-5.5/session-87d54917
GLOBAL_REVIEWER: reviewer-global-1/sonnet
GLOBAL_REVIEW_REF: graph/reviews/global.review.md

The source is [arXiv:2612.18916v1](https://arxiv.org/abs/2612.18916v1). See [the comparison](review/source-audit/arxiv-v1.md)
for changes since the original topology review. For proof status see [RESULTS.md](RESULTS.md).

The dependency direction is `NODE -> prerequisite`. `DEPS` is conjunctive. `ROUTES` lists alternative `KIND: route`
nodes; one route is sufficient. Lean fields are initialized planning metadata and are not evaluated here. Node schema:
see `~/.claude/skills/build-proof-dependency-graph/assets/DEPGRAPH.template.md`.
