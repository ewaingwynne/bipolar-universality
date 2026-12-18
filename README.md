# Universality of directed distances in bipolar-oriented planar maps

This Lean 4 project formalizes results from
[*Universality of directed distances in bipolar-oriented planar maps*](https://arxiv.org/abs/2612.18916v1)
by Jacopo Borga, Ewain Gwynne and Yuanzheng Wang. The library retains the
[48 original statements and proofs](https://github.com/ewaingwynne/bipolar-universality/blob/ec7c38cba75a6d03fa16e19735d3a368f818efbc/RESULTS.md).

One [Palomar configuration](comparator.json) selects **26 declarations**. Read the
mathematical statements in [Challenge.lean](Challenge.lean), the proofs in
[Solution.lean](Solution.lean) and the [project metadata](formalization.yaml)
for the full list of names, sources and review status.

| Results | Namespace within `BipolarUniversality` | Declarations |
| --- | --- | ---: |
| Busemann functions, increment tails, finite maps and weight examples | `Palomar` | 16 |
| Theorem 1.6 and five supporting results | `Palomar16` | 7 |
| Proposition 1.14, Lemma 8.2 and normalization of the diagonal walk law | `Palomar114` | 3 |

## Boundary tails and finite maps

How long are the longest and shortest directed paths between two vertices
in a random bipolar-oriented planar map? The correlation between the two
coordinates of a step of the encoding walk determines the exponents for
**both** distances. The same exponents control fluctuations along the
boundary of an infinite map and distance estimates in finite maps.

Let $\rho$ be the step correlation and set $\gamma^2=4\arccos(-\rho)/\pi$,
$d_L=2-\gamma^2/2$ and $d_S=2+\gamma^2/2$. The statements use the moment,
balance and non-diagonal assumptions in `BipolarBusemann.Weights`. The function
$X$ records differences of distances to remote vertices, normalized at zero.

| Paper | Compared declarations | Content |
| --- | --- | --- |
| Proposition 1.5 | 1 | Existence, uniqueness and a measurable version in the companion project's boundary formulation. |
| Theorem 1.9 | 3 | The specified one-sided tails of $X(1)-X(0)$ and $X(0)-X(-1)$ have exponents $d_L/2$ and $d_S/2$ for the respective distances. Each set of three asymptotics shares one positive scale. Both shortest-path increments are integrable and centered. |
| Definition 1.10 | 2 | The total mass of the left-tilted law is positive and finite for every positive right boundary length. The normalized law is a probability measure. |
| Corollary 1.11 | 1 | With high probability at right boundary length $r$, the longest source-to-sink path has order $r^{2/d_L}$. The shortest source-to-sink path has an upper bound of order $r^{2/d_S}$. The lower bound at that scale is to some right-boundary vertex. |
| Corollaries 1.12 and 1.13 | 2 | In an $n$-step cell, the longest-path diameter has order $n^{1/d_L}$. Shortest-path estimates at scale $n^{1/d_S}$ concern crossings and a lower bound from the root tail. |
| Section 1.4 | 7 | Exact weights, step masses, correlations and parameters for the seven examples. These include a witness for the weight hypotheses. |

The finite estimates allow the comparison constant to depend on the weights and the
error probability. One constant works simultaneously for the conclusions of each
corollary, uniformly over the indicated positive sizes. The full quantifiers and tail
constants appear in [Challenge.lean](Challenge.lean).

## Theorem 1.6 and the stable process limits

For each measurable version of the boundary Busemann function, the floor paths
$k^{-2/d}X(\lfloor kt\rfloor)$ converge in law in the local Skorokhod $J_1$ topology
on the real line as real $k$ tends to infinity. In the longest-path case $d=d_L$
the right half is the negative of a stable subordinator. In the shortest-path case
$d=d_S$ it has only upward jumps. The reversed left half is independent of the
right half. Both are strictly stable Lévy processes of index $d/2$ with
positive scales. Writing $q=(1+2\rho)/(1-2\rho)$, the reversed left half
has skewness $-q$ for longest paths and $q$ for shortest paths. Reversal
uses left limits to preserve right continuity.

The comparison pairs the two original results with five supporting statements.
They establish that the walk law is a probability measure, that both local
Skorokhod distances are metrics, and that the glued and floor paths are càdlàg.
The Challenge gives the formulas for the distances, Borel structures and path
values. The Solution proves the five properties for these specific definitions.

## Proposition 1.14 and the diagonal case

For diagonal weights, the comparison establishes normalization of the walk law.
Lemma 8.2 identifies both diameters almost surely at every finite time with
one plus the maximum drawup of the walk. Proposition 1.14 gives
both limits after division by $\sqrt n$. The common limiting variable is
$\sigma_L\sup_{0\le t\le 1}(B_t-\inf_{0\le s\le t}B_s)$.
Here $B$ is standard Brownian motion and $\sigma_L$ is the standard deviation
of the first step coordinate. The [statement](Challenge.lean) specifies the
Brownian law by the coordinate process on continuous paths. The
[proof](Solution.lean) supplies the original Wiener measure, proves uniqueness
from finite-dimensional distributions and applies both convergence results.

## Errata and deviations

The [detailed account](docs/ERRATA-AND-DEVIATIONS.md) explains the readings of
Lemmas 7.8 and 8.2 and groups the formalization choices by source. These counts
cover only the results used here.

| Source | Formula readings retained | Groups of formalization choices |
| --- | ---: | ---: |
| Universality, arXiv:2612.18916v1 | 2 | 4 |
| Busemann functions, arXiv:2612.18914v1 | 0 | 1 |
| Directed distances in bipolar-oriented triangulations, arXiv:2510.26123v2 | 0 | 0 |

Section 1.6 of the paper, including Conjectures 1.15–1.17, lies outside the
formalization. The examples make no claim about permutation bijections.

## Reading and checking the proofs

The Challenge imports only Mathlib. It supplies all definition values and leaves
one deliberate proof placeholder for each of the 26 compared theorems. The Solution
proves those theorems using the library. Build the two modules separately because
they declare the same names.

The pinned compiler is Lean `v4.36.0-rc2`. The [manifest](lake-manifest.json)
locks Mathlib at `9d581dff`, the [companion formalization](https://github.com/ewaingwynne/bipolar-busemann/tree/ca90e81d36dfd60998cff8872a5a0dfea4b4a67d)
at `ca90e81d` and [DirectedDistances](https://github.com/jacopoborga/DLQG1-bipolar-triangulations-Lean/tree/5c4602bfd296e4e095fa3ea0e489c235ca1654e1)
at `5c4602bf`, together with their dependencies. The companion supplies Proposition
1.5 and the map and Busemann constructions. DirectedDistances supplies path distances
and map structures. [Attribution](ATTRIBUTION.md) records the reused material.

To verify the complete project, use a fresh Linux checkout with Git, Python 3.11
or newer, elan and bubblewrap. Allow enough space for Mathlib, both proof
libraries and the exports. The configuration requests the bundled `nanoda_bin`
checker, available through `lake env`.

```bash
lake exe cache get
lake build BipolarUniversality
lake build Challenge
lake build Solution
python3 tools/audit.py
lake env lake comparator --config comparator.json
```

The audit inspects all 48 original theorem anchors and all 26 Solution declarations.
The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
A fresh full build, an axiom audit of the compiled proofs, a protected comparison
and independent kernel replay remain pending for this unified entry.

## License and citation

The project code is released under the [MIT license](LICENSE). Third-party
material retains its own licenses and notices, as described in
[ATTRIBUTION.md](ATTRIBUTION.md). When referring to this formalization, cite
the paper above and identify the exact repository commit used.
