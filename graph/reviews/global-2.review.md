# Global root-closure review, part 2 (reviewer-global-2/sonnet)

Scope: roots thm:1.9.va, thm:1.9.vb, thm:1.9.vb_centered, prop:2.1, prop:2.3, prop:5.7.a, prop:5.7.b; their backward closures (383 nodes: Sections 5, 6, Appendix A, and the Section 4 nodes they consume as inputs). Deep Section 4 internals are part 1's.
Tally: 7 roots checked, 7 PASS at statement level, 4 FAIL fixes (F1-F4) on non-root nodes, 1 optional new node (F5), 5 minor items, 0 structural errors (no cycles, no unreachable nodes in the closure, FROZEN_* rules hold for all non-anchors).
Method: DEPGRAPH.md parsed; anchors compared with Frozen/Anchors statements, anchor-table.md and manifest; source passages checked against source/universality.pdf (pp. 16-17, 39, 48, 56-57, 67), not only paper.txt (E-4).

## 1. Root verdicts

PASS thm:1.9.va (statement, carriers (X, hB, k real), shared witness c_L, constants (1.17) substituted; note: depends on F1/F2 routes below being sound)
PASS thm:1.9.vb (statement and constants (1.21) match; note: depends on F1/F2)
PASS thm:1.9.vb_centered (integrability included as conclusion, matches AUTO-7)
PASS prop:2.1 (c_l shared by (2.2),(2.3); o-form equivalent to source since c_l != 0)
PASS prop:2.3 (c_s shared by (2.6),(2.7))
PASS prop:5.7.a (hypotheses (i)-(iii) as in the paper; conclusion stronger than source "after shrinking r0", acceptable per AUTO-2)
PASS prop:5.7.b (hypotheses (i)-(iv), shrinking r1 as in source)

## 2. Reviewer-added records

None added as mandatory. F5 proposes an optional rem:2.2 node (see Section 4); the current coverage by thm:1.9.va#eq1.14 (AUTO-15) is sound under R2 as explained in Section 3.

PROPOSED records in slices C/D inside the closures: reviewed; the Route-X condensed records (see Section 3, item 6) are the only ones with defects.

## 3. Other findings

1. Tauberian routes (AUTO-3/AUTO-5). lem:5.9 and lem:6.11 each have route-dlqg1 modeled by the single leaf ext:dlqg1-tauberian. The route nodes' NOTEs state that an adapter (Laplace expansion Psi(y)=1-C y^nu(1+o(1)) with r=1-e^{-y} to pgf-defect form; and for 6.11 the 1+nu glue via T_2(x)=int_x^inf P(X>u)du and Karamata twice) is "new work on the Lean side". That is an unstated argument that is not a source step, but it is also a real mathematical step that the leaf does not provide. A reader following DEPS would conclude the leaf suffices. See F1, F2.
2. lem:5.9 statement keeps real-valued Z while the route is integer-valued Z>=1. The application is integer-valued (AUTO-5), so soundness is fine, but the route's SOURCE_HYPOTHESES differ from the node's; this is declared in the route NOTE, acceptable.
3. Abstract logarithms vs explicit branch (AUTO-6). eq:6.10 NOTE says consumers using the (A.10) bounds cite lem:A.8 directly and that the bounds "transfer because the two logarithms differ by a constant in 2 pi i Z". The graph does not record that transfer anywhere as a node or edge; consumers that read Re L or Im L bounds on the explicit branch depend on it. See F3.
4. lem:6.5#route-explicit: the conclusion pins n=0, m=2 for the explicit branch Leps=2 Log z+Log(eps/z^2). The proof of m-n=2 in the source uses the arbitrary branch and the winding of arg zeta_p; for the explicit branch the claim also needs that Log(eps/z^2) is continuous on closed D^+ (eps/z^2 in a sector inside the right half-plane, from lem:A.8#M-region) and that Log z contributes 2 pi i on the negative axis. DEPS list the first, but the second ingredient (Arg z = pi on t<0, giving the 4 pi shift) has no node or edge. See F4.
5. Remark 2.2 coverage by thm:1.9.va#eq1.14 (AUTO-15): sound. Remark 2.2's content is the equivalence of the Laplace expansion (Prop 2.1) with the tail asymptotic (1.14) through the Tauberian lemma 5.9 and the converse, and (1.14) is exactly what Prop 2.1 plus lem:5.9 produce for the LDP case; no unstated hypothesis is lost. Caveat: under R2 remarks stay as graph nodes, and AUTO-15 coverage by a theorem-internal display is the weaker form; F5 offers the separate node if the author wants R2 followed literally. rem:2.4 (NODE rem:2.4): sound, its dependencies (prop:2.3, lem:5.9 SDP case) are as in the source.
6. Route-X records (global-1, prop:4.6#route-x-locality, prop:4.3#route-x-case-bridge, prop:4.3#route-x-combine) appeared in DEPGRAPH.md mid-session as condensed records with no EDGE lines and TOPOLOGY_STATUS PROPOSED. They lie in my closures via Cor 4.8. Every DEPS entry of a non-leaf node needs an EDGE line; this is part 1's territory, flagged only. Fix is for the owner (global-1).
7. Template edges: several EDGE locators in Section 6 route nodes use the generic range of the whole lemma statement (e.g. lem6.5@L3728-L3743 for every edge) rather than the use site inside the proof. For route nodes modeled by "top-level inputs only" this is acceptable; for lem:6.5#route-explicit the proof span L3745-L3877 is available and the use sites of lem:A.3, A.4, A.1 would be more precise. Minor.
8. a=0/b=0 notes are inconsistent between lem:6.5 and the Section 6 prelude (one says a,b>0 only, one covers the degenerate case). Minor, no DEPS impact.
9. prop:4.2.v: label in the consumer's EDGE text does not match the Prop 4.2 item actually used (item numbering shifted). Minor locator fix by the owner.
10. A missing reflection-remainder DEP: the node proving the Schwarz-reflection remainder bound in the prop:5.7 closure uses it in its argument but does not list it in DEPS. Minor (add DEP plus EDGE).

## 4. Fixes

### F1 lem:5.9#route-dlqg1
```
DEPS: ext:dlqg1-tauberian, lem:5.9#step-laplace-to-pgf-adapter
EDGE: ext:dlqg1-tauberian | source/paper.txt#use-site@L3361-L3361 | DLQG1 pgf-defect to tail chain (tendsto_tail_laplace_of_pgf_defect, tendsto_tail_power_of_boundary_expansion)
EDGE: lem:5.9#step-laplace-to-pgf-adapter | source/paper.txt#use-site@L3361-L3361 | substitution r=1-e^{-y} converts Psi(y)=1-C y^nu(1+o(1)) into the pgf-defect form
```

### F1 new lem:5.9#step-laplace-to-pgf-adapter
```
NODE: lem:5.9#step-laplace-to-pgf-adapter
KIND: step
TITLE: Adapter from the Laplace expansion of an integer law to the pgf-defect form (r=1-e^{-y})
STATEMENT_SOURCE: source/paper.txt#lem5.9@L3361-L3374
PROOF_SOURCE: SOURCE_GAP
SOURCE_HYPOTHESES: Z integer-valued, Z>=1; E[e^{-yZ}]=1-C y^nu+o(y^nu) as y down to 0; nu in (0,1)
SOURCE_QUANTIFIERS: C>0, nu in (0,1) given
SOURCE_CONCLUSION: E[r^Z]=1-C(1-r)^nu+o((1-r)^nu) as r up to 1 (since 1-e^{-y} ~ y)
CONSTANT_SCOPE: none
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-global-2/sonnet
NOTE: Not in the paper (the paper cites [Fel71]/[BGT87]); required by AUTO-3/AUTO-5 (S2 G14). Plausible but unstated, hence SOURCE_GAP.
```

### F2 lem:6.11#route-dlqg1
```
DEPS: ext:dlqg1-tauberian, lem:6.11#step-one-plus-nu-glue
EDGE: ext:dlqg1-tauberian | source/paper.txt#lem6.11@L4203-L4214 | DLQG1 Laplace-Tauberian chain (Karamata and monotone-density pieces, tendsto_tail_laplace_of_pgf_defect)
EDGE: lem:6.11#step-one-plus-nu-glue | source/paper.txt#lem6.11@L4203-L4214 | derive the tail-sum Laplace expansion from the 1+nu expansion before applying the chain
```

### F2 new lem:6.11#step-one-plus-nu-glue
```
NODE: lem:6.11#step-one-plus-nu-glue
KIND: step
TITLE: Glue from the 1+nu Laplace expansion to the tail asymptotic (T_2, Karamata, monotone density twice)
STATEMENT_SOURCE: source/paper.txt#lem6.11@L4203-L4214
PROOF_SOURCE: SOURCE_GAP
SOURCE_HYPOTHESES: X non-negative integer-valued; nu in (0,1); E[e^{-yX}]=1-mu1 y+C y^{1+nu}+o(y^{1+nu})
SOURCE_QUANTIFIERS: C, mu1, nu given
SOURCE_CONCLUSION: Laplace transform of T_2(x)=int_x^inf P(X>u)du is mu1-related with C y^{nu} leading term, enabling Karamata and monotone-density theorem to yield P(X>R)=(C nu/Gamma(1-nu)) R^{-nu-1}+o(R^{-nu-1})
CONSTANT_SCOPE: none
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-global-2/sonnet
NOTE: S3 G11/Q1: not a source step (paper cites a Tauberian theorem); needed by AUTO-3/AUTO-5.
```

### F3 eq:6.10
```
DEPS: eq:6.9
ROUTES: eq:6.10#route-paper, eq:6.10#route-explicit
NOTE: AUTO-6: two routes (paper abstract logarithms; explicit branch). Consumers (Lemma 6.6, T1, T2, Props 6.8, 6.9) that use the bounds (A.10) of Lemma A.8 cite lem:A.8 directly, as the paper does. For the explicit branch the transfer of (A.10) holds because any two holomorphic logarithms of eps on the simply connected D^o differ by a constant in 2 pi i Z (affecting only Im, not Re L, and shifting Im by a fixed constant); this transfer is recorded in the consumers' EDGE text for lem:A.8 and must be discharged on the Lean side as a lemma on logarithm uniqueness up to 2 pi i Z (abstract-logarithm infrastructure).
```

### F4 lem:6.5#route-explicit
```
DEPS: lem:A.8#epsilon-formula, lem:A.8#M-region, lem:A.3, lem:A.4, lem:A.1, eq:6.9, eq:3.2, eq:3.3, prop:6.2
EDGE: eq:3.2 | source/paper.txt#lem6.5-proof@L3745-L3877 | Arg z = pi on t<0 for the principal argument, so Log z jumps by i pi and 2 Log z contributes 2 pi i; with delta this gives the 4 pi shift in m=2
NOTE: AUTO-6 re-route (S3 section 2 (a)-(c): n=0, m=2). The 4 pi on t<0 comes from 2 Log z in each of Leps, Ldelta (2 pi + 2 pi), while Log(eps/z^2), Log(delta/z^2) are continuous on closed D^+ because eps/z^2, delta/z^2 lie in a sector in the right half-plane up to o(1) (lem:A.8#M-region). Modeled by top-level inputs only.
```

### F5 new rem:2.2 (optional, only if R2 is to be followed literally)
```
NODE: rem:2.2
KIND: remark
TITLE: Remark 2.2: Laplace expansion of Prop 2.1 is equivalent to the tail asymptotic (1.14)
STATEMENT_SOURCE: source/paper.txt#rem2.2@L1091-L1103
PROOF_SOURCE: -
SOURCE_HYPOTHESES: XDP = LDP; standing asm:weights
SOURCE_QUANTIFIERS: as Prop 2.1
SOURCE_CONCLUSION: Prop 2.1 (2.2) and the tail asymptotic (1.14) with d_L/2 in (1/2,1) are connected by lem:5.9
CONSTANT_SCOPE: c_l and c_L related by c_l = Gamma(1-d_L/2) c_L
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.1, lem:5.9
EDGE: prop:2.1 | source/paper.txt#rem2.2@L1091-L1103 | Laplace expansion (2.2)
EDGE: lem:5.9 | source/paper.txt#rem2.2@L1091-L1103 | Tauberian conversion to the tail form (1.14)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-global-2/sonnet
NOTE: Line locators must be re-checked by the extractor (I did not re-derive them against the final paper.txt numbering). If adopted, the inv:remark:2.2 coverage disposition changes from NODE thm:1.9.va#eq1.14 to NODE rem:2.2.
```

## 5. Unresolved questions

1. Are the AUTO-3/AUTO-5 adapters (F1, F2) to be graphed as SOURCE_GAP step nodes, or is "new Lean-side work" noted in the route NOTE sufficient? I recommend nodes, since the leaf ext:dlqg1-tauberian alone does not give the conclusion.
2. R2 versus AUTO-15: should Remark 2.2 have its own node (F5), or is coverage by thm:1.9.va#eq1.14 accepted as the R2 reading?
3. Did the part-1 or orchestrator edit to the Route-X records (no EDGE lines, PROPOSED) intend to be final? If so they need EDGE lines before sealing.
4. For the explicit branch (AUTO-6): is the uniqueness-up-to-2 pi i Z transfer of (A.10) to be a graph node (F3 currently only extends NOTE) or a Lean-side infrastructure lemma only?
