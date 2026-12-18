# Errata and deviations

The reference is [arXiv:2612.18916v1](https://arxiv.org/pdf/2612.18916v1).
These notes distinguish a reading of a displayed formula from an additional argument
for a true statement. An additional argument counts as a deviation here.
The [original comparison](https://github.com/ewaingwynne/bipolar-universality/blob/ec7c38cba75a6d03fa16e19735d3a368f818efbc/review/source-audit/arxiv-v1.md)
also reports earlier draft corrections already incorporated in v1.

| Source | Formula readings retained | Groups of formalization choices |
| --- | ---: | ---: |
| Universality, arXiv:2612.18916v1 | 2 | 4 |
| Busemann functions, arXiv:2612.18914v1 | 0 | 1 |
| Directed distances in bipolar-oriented triangulations, arXiv:2510.26123v2 | 0 | 0 |

These counts concern the issues described here. They make no claim to audit every
result in either dependency.

## Two readings of the main paper

* **Lemma 7.8, page 78.** With left boundary length $\ell$, the conditional mass at
  distance $j$ from the source uses the difference $U(j)-U(j-1)$ divided by
  $U(\ell)$. Summing these masses recovers the distribution function on that page.
  The argument in [HatSdpUpper](../BipolarUniversality/Internal/Section7/HatSdpUpper.lean)
  uses joint masses, avoiding division on a null event.
* **Lemma 8.2, page 79, equation (8.1).** The second superscript is printed as $n$.
  [The formal statement](../BipolarUniversality/Frozen/Anchors/lemma_8_2.lean)
  uses the same diagonal cell at both occurrences, consistent with the grading
  argument and Proposition 1.14. The Proposition 1.14 comparison includes this identity.

## Four groups of choices for the main paper

1. **Moment condition and examples.** The stored exponent is any $\eta>0$.
   Replacing it by $\min(\eta,1/2)$ gives the range in (1.3) and only decreases
   the summands, since face lengths are positive integers. Section 1.4 is represented
   by its weight identities and exact parameters. The enumeration bijections,
   decimal approximations and forward references are outside the entry.
2. **Proposition 1.5.** The formalization uses the companion theorem with a measurable
   version. The informal statement describes a sequence reachable from a given
   pair. The Lean predicate asks for eventual reachability from each indexed boundary
   vertex, allowing different thresholds. For the relationship, take an injective
   sequence reachable from the pair and fix another index. The companion
   [common cuts theorem](https://github.com/ewaingwynne/bipolar-busemann/blob/ca90e81d36dfd60998cff8872a5a0dfea4b4a67d/BipolarBusemann/Internal/Section4/CommonCut.lean)
   gives, almost surely, a common cut for a finite window containing all three
   indices. Only finitely many destinations from the first vertex can avoid that
   cut, by [finite separation](https://github.com/ewaingwynne/bipolar-busemann/blob/ca90e81d36dfd60998cff8872a5a0dfea4b4a67d/BipolarBusemann/Internal/Section4/CommonCutSep.lean).
   The sequence eventually avoids those exceptions. A path from the additional vertex
   to the cut then continues to the same destination. Conversely, for a fixed pair,
   discard two finite initial segments. This explanation is not a separately
   compared equivalence theorem.
3. **Finite maps and events.** The tilted law uses isomorphism classes. Statements
   about particular vertices quantify over representatives. Unreachable pairs
   have bottom longest distance and infinite shortest distance. The cell estimates
   quantify over the indicated live vertices. The boundary in Corollary 1.13(iii)
   includes the head of the root edge as v1 specifies. Each corollary uses a single
   common bound on its joint event.
4. **Path conventions.** [Theorem 1.6](../Challenge16.lean) uses windowed local
   Skorokhod metrics on the half-line and whole line. Reversal takes left limits.
   The floor paths use a scale of at least one, which leaves the limit unchanged.
   The stable laws use joint characteristic functions of successive increments.
   [Proposition 1.14](../Challenge114.lean) characterizes the standard Brownian law
   uniquely on continuous paths with their coordinate σ-algebra. Its witness
   is the pinned Wiener measure of the original theorem. Lemma 8.2 supplies the
   finite identity, and Proposition 1.14 supplies the two convergence statements.

## Companion boundary convention

The pinned [Busemann library](https://github.com/ewaingwynne/bipolar-busemann/tree/ca90e81d36dfd60998cff8872a5a0dfea4b4a67d)
defines admissibility by injectivity and eventual reachability.
The Busemann property separately requires eventual finite values in the difference.
For a fixed starting vertex, injectivity permits at most one target equal to that
vertex, so the eventually finite path lengths are eventually positive.
The [Challenge](../Challenge.lean) retains the pinned predicates verbatim in meaning.
It does not assert that reachability alone implies finite longest distance on an
arbitrary quiver.
