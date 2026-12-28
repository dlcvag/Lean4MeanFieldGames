# Fidelity comparison: Boundary-Viscosity-Solution-One-Dimensional

Source premises reconstructed before opening note or Lean: `literature/books/Tran2021/appendix-boundary-value.tex:22–58,73–89,154–170,237–251`. U is open bounded with smooth boundary in R^n. F on closure(U)×R×R^n and B on boundary(U)×R×R^n are continuous. u is continuous on closure(U). Every C¹ test touching strictly from above/below at any point of the closure must satisfy F<=0/F>=0 in U, and min(F,B)<=0/max(F,B)>=0 on the boundary. Solution means both. State constraint requires only the supersolution inequality at the boundary, plus both inequalities in the interior. Dirichlet uses B=z-g(x), for continuous boundary datum g; this is relaxed viscosity data, not pointwise equality. Neumann uses B=p dot gamma(x)-g(x), continuous gamma with strictly positive outward-normal component. One dimension specializes to real intervals; relative touching at endpoints is essential.

Inspected definition: `lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:107`.

| Binder or hypothesis | Classification |
|---|---|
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
| state-constraint subtest: x0 in U | source |
| state-constraint subtest: every phi with C¹ regularity | source |
| state-constraint subtest: every y in closure U distinct from x0 | source |
| state-constraint subtest: strict maximum of u-phi on closure U | source |
| g, boundary datum for Dirichlet/Neumann | source |
| gamma, boundary direction for Neumann | source |
| Dirichlet boundary lambda: x, position | source |
| Dirichlet boundary lambda: z, scalar value | source |
| Dirichlet boundary lambda: p, unused gradient input | source |
| Neumann boundary lambda: x, position | source |
| Neumann boundary lambda: z, unused scalar input | source |
| Neumann boundary lambda: p, gradient input | source |

Source against note: these are the six source test notions specialized to n=1, with real coordinate gradients written as derivatives and inner product written as multiplication. The source's interval examples use exactly these endpoint tests. The note refers to the n-dimensional definitions for its complete Statement and disclosure of broader sets/data; it does not add different one-dimensional hypotheses.

Note against Lean: I inspected all six bodies at lines 107,116,125,130,135,139. Subsolution uses strict maximum and min<=0; supersolution uses strict minimum and max>=0; solution is their conjunction. State constraint tests maxima only for x0 in U and uses supersolution with B=F on closure U. Dirichlet substitutes z-g(x). Neumann substitutes p*gamma(x)-g(x). None tests an ambient extremum in place of an extremum relative to closure U: the universal comparison point y is always restricted to that closure.

Definition checks: **body PASS** separately for all six declarations; **carrier PASS**, real coordinates faithfully model one-dimensional Euclidean space; **representatives PASS** under transport through the real-linear isometry between R and R¹, which carries closure, frontier, function values and test jets correctly; **characterization PASS** on the source domain; **choice PASS**, no representative, derivative value or touching point is chosen. The derivative of a transported test is the only coordinate of its gradient, proving the equivalence directly. There are no hidden dimension or nonzero-vector assumptions.

Vacuity/junk: F=B=0 makes the boundary solution predicates true for continuous u, while F=1 with u=0 on (-1,1) fails the upper test phi=x² at zero. The state-constraint counterexample u=0, F=z+|p-1|-1 and phi=x-1 at the right endpoint gives -1<0 and is rejected; this checks endpoint directions. Continuous g=0 and outward gamma with gamma(-1)<0<gamma(1) give admissible Neumann data with F=u=0. C¹ test regularity makes deriv a genuine derivative at endpoints too because tests are globally C¹; no one-sided derivative of u or zero derivative fallback is used. Division and integration do not occur.

Source-domain qualification: the source assumes an open bounded smooth domain, continuous u on its closure, and continuous equation data on their relevant domains. Those hypotheses are not conjuncts of these Lean predicates. The notes explicitly disclose that they instead define the test conditions for arbitrary sets and functions, to be paired with the source's regularity assumptions in uses. Thus this is a test predicate, not a certificate of continuity or smoothness. On irregular sets or discontinuous data it must not be described as the source's full class of solutions. For instance with F=B=0 every u passes the tests, even a discontinuous u; this is a disclosed off-source extension, not proof of source continuity.

Test-function equivalence on the source domain: on a bounded smooth domain a C¹ function on the closure extends to a neighbourhood and then, using a cutoff equal to one near the compact closure, to a global C¹ function. Conversely restriction of a global C¹ test is a source test. Values and first derivatives on the closure are preserved; strict extrema there are preserved as well. Consequently global C¹ testing is neither too weak nor too strong on the source domain. For continuous u on a compact closure, the usual localization of touching tests can also be globalized by raising/lowering the test away from the touching neighbourhood. No gradient of u is taken.

Mechanical check: `mfg.py coherence` printed no warning for this note or argument-free Prop in its closure. No project structure with unexpanded fields is used: the dependent predicates are the test conditions tabulated above and below. These are definitions, with no conclusion constant, existence witness, or weakened theorem target. No build or kernel replay was run. The compact-support-density, L-infinity-dual, and L¹ weak-compactness traps do not apply; the finite-dimensional real carrier avoids vector-valued completeness issues.

Verdict: PASS
