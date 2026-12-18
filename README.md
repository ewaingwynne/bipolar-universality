# Universality of directed distances in bipolar-oriented planar maps

This Lean 4 project formalizes results of Jacopo Borga, Ewain Gwynne and Yuanzheng Wang,
[*Universality of directed distances in bipolar-oriented planar maps*](https://arxiv.org/abs/2612.18916v1).
The library retains the [48 original statements and proofs](https://github.com/ewaingwynne/bipolar-universality/blob/ec7c38cba75a6d03fa16e19735d3a368f818efbc/RESULTS.md).
Three separate Palomar configurations share the root [metadata](formalization.yaml)
and project directory. Each configuration defines one submission.

| Selection | Configuration | Statement | Proof | Declarations |
| --- | --- | --- | --- | ---: |
| Boundary tails and finite maps | [comparator.json](comparator.json) | [Challenge](Challenge.lean) | [Solution](Solution.lean) | 16 |
| Theorem 1.6 | [palomar/theorem-1-6/comparator.json](palomar/theorem-1-6/comparator.json) | [Challenge16](Challenge16.lean) | [Solution16](Solution16.lean) | 7 |
| Proposition 1.14 | [palomar/proposition-1-14/comparator.json](palomar/proposition-1-14/comparator.json) | [Challenge114](Challenge114.lean) | [Solution114](Solution114.lean) | 3 |

## Boundary tails and finite maps

A bipolar orientation makes distances sensitive to direction. Between a reachable pair of vertices one
can follow a longest or a shortest directed path. For a large class of random planar maps,
the walk encoding the map determines exponents for **both** distances via the correlation
of its two step coordinates. This connects a boundary observable in an infinite map to
distance bounds in finite random geometry.

Let $\rho$ be the step correlation and set $\gamma^2=4\arccos(-\rho)/\pi$,
$d_L=2-\gamma^2/2$ and $d_S=2+\gamma^2/2$. The statements use the moment,
balance and non-diagonal assumptions in `BipolarBusemann.Weights`. The function
$X$ records differences of distances to remote vertices, normalized at zero.

| Paper | Compared declarations | Content |
| --- | --- | --- |
| Proposition 1.5 | 1 | Existence, uniqueness and a measurable version in the companion project's boundary formulation. |
| Theorem 1.9 | 3 | The one-sided tails of X(1) − X(0) and X(0) − X(−1) have exponents $d_L/2$ and $d_S/2$ for the respective distances. Each set of three asymptotics shares one positive scale. The two specified shortest-path increments are integrable and centered. |
| Definition 1.10 | 2 | The total mass of the left-tilted law is positive and finite for every positive right boundary length. The normalized law is a probability measure. |
| Corollary 1.11 | 1 | With high probability at right boundary length $r$, the longest source-to-sink path has order $r^{2/d_L}$. The shortest source-to-sink path has an upper bound of order $r^{2/d_S}$. The lower bound at that scale is to some right-boundary vertex. |
| Corollaries 1.12 and 1.13 | 2 | In an $n$-step cell, the longest-path diameter has order $n^{1/d_L}$. Shortest-path estimates at scale $n^{1/d_S}$ concern crossings and a lower bound from the root tail. |
| Section 1.4 | 7 | Exact weights, step masses, correlations and parameters for the seven examples. These include a witness for the weight hypotheses. |

The finite estimates allow the comparison constant to depend on the weights and the
error probability. One constant works simultaneously for the conclusions of each
corollary, uniformly over the indicated positive sizes. The full quantifiers and tail
constants appear in [Challenge.lean](Challenge.lean).

## Theorem 1.6

For each measurable version of the boundary Busemann function, the floor paths
$k^{-2/d}X(\lfloor kt\rfloor)$ converge in law in the local Skorokhod $J_1$ topology
on the real line as real $k$ tends to infinity. In the longest-path case $d=d_L$
the right half is the negative of a stable subordinator. In the shortest-path case
$d=d_S$ it has only upward jumps. The reversed left half is independent of the
right half. Both have index $d/2$. The [statement](Challenge16.lean) fixes
the skewness parameters and asserts the existence of positive scales.

The comparison pairs the two original results with five supporting statements.
They establish that the walk law is a probability measure, that both local
Skorokhod distances are metrics, and that the glued and floor paths are càdlàg.
These properties are proved on the Solution side. The definitions fix all distances,
Borel structures and path values. No choice of topology is left open.

## Proposition 1.14

For diagonal weights, the comparison establishes normalization of the walk law.
Lemma 8.2 identifies both diameters almost surely at every
finite time with one plus the maximum drawup of the walk. Proposition 1.14 gives
both limits after division by $\sqrt n$. The common limiting variable is
$\sigma_L\sup_{0\le t\le 1}(B_t-\inf_{0\le s\le t}B_s)$.
The [statement](Challenge114.lean) specifies the standard Brownian law by the
coordinate process on continuous paths. The [proof](Solution114.lean) supplies
the original Wiener measure, proves uniqueness and applies both limits.
This characterization keeps the construction of Wiener measure out of the statement.

See [errata and conventions](docs/ERRATA-AND-DEVIATIONS.md) for the interpretation
of the paper. Section 1.6, including Conjectures 1.15–1.17, lies outside the
formalization. The examples make no claim about permutation bijections.

## Reading and checking the proofs

Each Challenge imports only Mathlib. The 26 intentional theorem placeholders are
split 16, 7 and 3. All definition values are supplied. Never import a Challenge into
a Solution or combine Challenges in one module. The proof namespaces are
`BipolarUniversality.Palomar`, `BipolarUniversality.Palomar16` and
`BipolarUniversality.Palomar114`.

The pinned compiler is Lean `v4.36.0-rc2`. The [manifest](lake-manifest.json)
locks Mathlib at `9d581dff`, the [companion formalization](https://github.com/ewaingwynne/bipolar-busemann/tree/ca90e81d36dfd60998cff8872a5a0dfea4b4a67d)
at `ca90e81d` and [DirectedDistances](https://github.com/jacopoborga/DLQG1-bipolar-triangulations-Lean/tree/5c4602bfd296e4e095fa3ea0e489c235ca1654e1)
at `5c4602bf`, together with their dependencies. The companion supplies Proposition
1.5 and the map and Busemann constructions. DirectedDistances supplies path distances
and map structures. [Attribution](ATTRIBUTION.md) records the reused material.

On Linux with Git, Python 3.11 or newer, elan and bubblewrap available, run the following
from a fresh checkout. Allow enough space for Mathlib, both proof libraries and the exports. Each configuration requests the bundled
`nanoda_bin` checker, available on the path through `lake env`.

```bash
lake exe cache get
lake build BipolarUniversality
lake build Challenge Challenge16 Challenge114
lake build Solution Solution16 Solution114
python3 tools/audit.py
lake env lake comparator --config comparator.json
lake env lake comparator --config palomar/theorem-1-6/comparator.json
lake env lake comparator --config palomar/proposition-1-14/comparator.json
```

The audit inspects all 48 original theorem anchors and all 26 Solution declarations.
The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
A fresh full build, built-proof axiom audit, protected comparisons and independent
kernel replays remain pending. Palomar conducts its own checks for each entry.
