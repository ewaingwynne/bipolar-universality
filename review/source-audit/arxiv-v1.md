# Source comparison for arXiv:2612.18916v1

The [11 December 2026 paper](https://arxiv.org/abs/2612.18916v1) is the target of this formalization.
All 48 proved theorem anchors and 54 frozen definitions carry over under R1–R4. No new assumption,
definition, theorem split or proof change is needed. [RESULTS.md](../../RESULTS.md) gives the v1 ranges
and links to the original statement audits.

## Comparison with the December 7 draft

The baseline is [commit 67ecaaf](https://github.com/ewaingwynne/bipolar-universality/tree/67ecaafbc0e301cbb52b769d4ed3ce9a260489ab).
We compared the [old PDF](https://github.com/ewaingwynne/bipolar-universality/blob/67ecaafbc0e301cbb52b769d4ed3ce9a260489ab/source/universality.pdf)
with [the pinned PDF](../../source/universality.pdf) on all 91 pages. Decompressed page content streams
and an independent rendering comparison at 108 dpi gave the same 15 changed pages. Result numbers and
page numbers are unchanged. The table records what changed on those pages and the relevant Lean argument.

| Pages | Change in v1 | Consequence for Lean |
|---|---|---|
| 1–2 | arXiv identifier and link to this repository | Source and citation update only. |
| 11 | Corollary 1.13(iii) says “weakly to the right” of the root edge. | [IsLRHeadVtx](../../BipolarUniversality/Frozen/Defs/IsLRHeadVtx.lean) includes the head of the root edge. This is precisely R4 P2. |
| 33 | Proposition 4.6 uses non-crossing also for the geodesic from the vertex indexed by −1. | The entry formula and locality proof (AUTO-10) give the same joint law. |
| 44 | The reflected law in Lemma 5.3 is ν′(−i,j) = ν(−j,i). | This is the dual step law already used. |
| 47, 63 | Lemmas 5.4 and 6.7 explicitly permit shrinking the radius. | The existential radius in AUTO-4 allows both restrictions. |
| 52 | The proof of Proposition 5.6 cites the upper bound of 2 on the absolute value of ε. | The characteristic function has modulus at most one on the relevant half-plane. |
| 55 | In Theorem 1.9(va), Step 3 includes zero values of both indices. | Lean sums over all nonnegative indices and uses the joint law to avoid conditioning on null events. |
| 58 | Lemma 6.3 cites both companion propositions and uses passage through cut vertices. | Additivity through a cut vertex gives the required sign. |
| 77–78 | Both boundary intervals in Lemma 7.8 include their endpoints. | The weak inequalities in [Step 1](../../BipolarUniversality/Internal/Section7/HatSdpUpperStep1.lean) and the reflected argument allow equality. The stronger witness of AUTO-18 remains useful. |
| 79 | The proof of Lemma 8.2 counts the initial edge in (8.2) and specifies the orientation of the completed edges. | [The Lean proof](../../BipolarUniversality/Internal/Sec8/Lemma82.lean) derives (8.1) directly from the grading and the upper-left boundary length. |
| 80 | Both infima in the proof of Proposition 1.14 run over [0,t]. | [maxDrawup](../../BipolarUniversality/Frozen/Defs/maxDrawup.lean) uses precisely that interval. |
| 88 | Table 1 pairs [BG25, Lemma 3.10] with [BGW26a, Lemma 2.13]. | The existing proof counts boundary vertices with an outgoing edge. |

## Two readings retained in v1

- **Lemma 7.8, p. 78.** The sentence after the reflected joint law omits the conditional normalizer.
  With left boundary length ℓ, the conditional mass at distance j from the source is
  `(U(j) − U(j−1)) / U(ℓ)`. This follows by summing the weights in (7.7) and agrees with the
  distribution function used later in the proof. Lean works directly with the joint masses.
- **Lemma 8.2, p. 79.** In (8.1) the second map has a superscript n. Both diameters refer to the
  diagonal cell with superscript 0, as in Proposition 1.14 and the proof of Lemma 8.2.

## Reproducibility

[SHA256SUMS](../../source/SHA256SUMS) pins the exact [v1 download](https://arxiv.org/pdf/2612.18916v1)
and the [transcript](../../source/paper.txt). The transcript keeps the line breaks of the earlier
`pdftotext -layout` extraction wherever possible. Changed passages were transcribed from v1 into the
same line spans so the graph and historical citations keep their numbering. Count LF characters only.
Page breaks are form feeds. For formulas use the PDF, particularly for overlines and superscripts.

The [manifest](../../frozen-anchor-manifest.json) carries the updated transcript hash and reviewed
ranges. Some older locators ended too early or pointed to a neighboring example. Use the manifest
and RESULTS for current ranges. Frozen docstrings, approval packets, review reports and the historical
project ledger retain the wording of the original review. The initial graph reviews concern the
original topology. This update leaves all node IDs and dependencies unchanged.
