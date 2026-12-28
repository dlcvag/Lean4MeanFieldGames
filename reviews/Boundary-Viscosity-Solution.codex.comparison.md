# Fidelity comparison: Boundary-Viscosity-Solution

Source premises reconstructed before opening note or Lean: `literature/books/Tran2021/appendix-boundary-value.tex:22–58,73–89,154–170,237–251`. U is open bounded with smooth boundary in R^n. F on closure(U)×R×R^n and B on boundary(U)×R×R^n are continuous. u is continuous on closure(U). Every C¹ test touching strictly from above/below at any point of the closure must satisfy F<=0/F>=0 in U, and min(F,B)<=0/max(F,B)>=0 on the boundary. Solution means both. State constraint requires only the supersolution inequality at the boundary, plus both inequalities in the interior. Dirichlet uses B=z-g(x), for continuous boundary datum g; this is relaxed viscosity data, not pointwise equality. Neumann uses B=p dot gamma(x)-g(x), continuous gamma with strictly positive outward-normal component. One dimension specializes to real intervals; relative touching at endpoints is essential.

Inspected definition: `lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:40`.

| Binder or hypothesis | Classification |
|---|---|
| n, finite Euclidean dimension | typing |
| U, domain | source |
| F, interior equation | source |
| B, boundary equation | source |
| u, unknown function | source |
| phi, every test function | source |
| ContDiff real 1 phi: C¹ regularity | source |
| x0, touching point | source |
| x0 in closure U | source |
| y, every comparison point | source |
| y in closure U | source |
| y != x0 | source |
| strict maximum/minimum inequality for u-phi at x0 | source |
| x0 in U: premise of the interior test | source |
| x0 in frontier U: premise of the boundary test | source |

Source against note: the source's strict maximum/minimum on the closure and relaxed boundary min/max are preserved. The note explicitly spells out strict global rather than merely local extremum. Its broader data types and omission of continuity are disclosed, not silently supplied by the word solution. The source-domain qualification and equivalence argument below delimit the comparison.

Note against Lean: the subsolution body returns a conjunction of implications: membership in U gives F<=0, and membership in frontier U gives min(F,B)<=0. The supersolution reverses the sign and uses max, with strict minimum inequalities. The solution is precisely their conjunction, not an independent stronger assertion. In an open U, interior and boundary are disjoint. For an arbitrary nonopen U a point can trigger both implications, exactly as the note says.

Definition checks: **body PASS** for each of the three declarations at lines 40,55,70; **carrier PASS** as explicitly generalized test predicates, interpreted as source solutions only on source data; **representatives PASS on the source domain**, extension of a test off the closure cannot change its gradient on the closure of an open set, and only the stated restrictions of u,F,B are queried. On an isolated or irregular set the predicate can depend on ambient test jets; the note does not claim a C¹ quotient on such a set. **Characterization PASS** of the source test conditions under source conventions; **choice PASS**, every test and touching point is universally quantified, with no selected maximizer.

Vacuity/junk: with F=B=0 and continuous constant u all three predicates hold. With F=1, u=0 and U=(-1,1), phi(x)=x² is a strict touching upper test at 0 and fails the subsolution inequality. With F=-1, phi=-x² gives failure of the supersolution inequality. An empty U makes the predicate vacuous, correctly a test condition with no points; it is outside the source's nonempty domain setting. C¹ test regularity guarantees a genuine gradient, so no fderiv-zero fallback is used. No integrals or division appear. The boundary test asks an alternative inequality (via min or max); it must not be replaced by two inequalities or classical equality B=0.

Source-domain qualification: the source assumes an open bounded smooth domain, continuous u on its closure, and continuous equation data on their relevant domains. Those hypotheses are not conjuncts of these Lean predicates. The notes explicitly disclose that they instead define the test conditions for arbitrary sets and functions, to be paired with the source's regularity assumptions in uses. Thus this is a test predicate, not a certificate of continuity or smoothness. On irregular sets or discontinuous data it must not be described as the source's full class of solutions. For instance with F=B=0 every u passes the tests, even a discontinuous u; this is a disclosed off-source extension, not proof of source continuity.

Test-function equivalence on the source domain: on a bounded smooth domain a C¹ function on the closure extends to a neighbourhood and then, using a cutoff equal to one near the compact closure, to a global C¹ function. Conversely restriction of a global C¹ test is a source test. Values and first derivatives on the closure are preserved; strict extrema there are preserved as well. Consequently global C¹ testing is neither too weak nor too strong on the source domain. For continuous u on a compact closure, the usual localization of touching tests can also be globalized by raising/lowering the test away from the touching neighbourhood. No gradient of u is taken.

Mechanical check: `mfg.py coherence` printed no warning for this note or argument-free Prop in its closure. No project structure with unexpanded fields is used: the dependent predicates are the test conditions tabulated above and below. These are definitions, with no conclusion constant, existence witness, or weakened theorem target. No build or kernel replay was run. The compact-support-density, L-infinity-dual, and L¹ weak-compactness traps do not apply; the finite-dimensional real carrier avoids vector-valued completeness issues.

Verdict: PASS
