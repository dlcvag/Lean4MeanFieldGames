# Fidelity comparison: Boundary-Viscosity-Special-Problems

Source premises reconstructed before opening note or Lean: `literature/books/Tran2021/appendix-boundary-value.tex:22–58,73–89,154–170,237–251`. U is open bounded with smooth boundary in R^n. F on closure(U)×R×R^n and B on boundary(U)×R×R^n are continuous. u is continuous on closure(U). Every C¹ test touching strictly from above/below at any point of the closure must satisfy F<=0/F>=0 in U, and min(F,B)<=0/max(F,B)>=0 on the boundary. Solution means both. State constraint requires only the supersolution inequality at the boundary, plus both inequalities in the interior. Dirichlet uses B=z-g(x), for continuous boundary datum g; this is relaxed viscosity data, not pointwise equality. Neumann uses B=p dot gamma(x)-g(x), continuous gamma with strictly positive outward-normal component. One dimension specializes to real intervals; relative touching at endpoints is essential.

Inspected definition: `lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:78`.

| Binder or hypothesis | Classification |
|---|---|
| n, finite Euclidean dimension | typing |
| U, domain | source |
| F, interior equation | source |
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

Source against note: the three source problems specialize Definition E.1 exactly as the note says. Neumann obliqueness n(x) dot gamma(x)>0 and continuity of gamma,g are source hypotheses for the boundary problem but deliberately not included in the total test predicates. This omission is explicitly disclosed; arbitrary gamma does not become a geometric outward direction just by passing the predicate.

Note against Lean: the state-constraint definition has an interior-only upper test followed by IsBoundaryViscositySupersolution U F F u. On the boundary its max(F,F) is exactly F. Every point of closure U lies in U or in frontier U, so the supersolution conditions cover the entire closure even before imposing openness. The Dirichlet substitution is z-g(x), not g-z, and keeps the relaxed min/max test. The Neumann substitution is inner p (gamma x)-g x, not the gradient's norm or the outward normal implicitly substituted for gamma.

Definition checks: **body PASS** for all three declarations at lines 78,89,97; **carrier PASS** as the disclosed total test conditions with the source regularity supplied in uses; **representatives PASS on the source domain**, only boundary values of g,gamma and interior/closure values of F,u enter, and a smooth extension of a test preserves its first jet there; **characterization PASS**, state-constraint imposes no boundary subsolution requirement and the other two impose the correct relaxed conditions; **choice PASS**, no normal vector is chosen internally and no test is selected.

Vacuity and examples: F=0 and u=0 give a state-constraint solution; adding g=0 and any continuous outward direction supplies Dirichlet and Neumann witnesses. The source's counterexample u=0 for F(x,z,p)=z+|p-1|-1 on (-1,1) fails state constraint at x=1 using phi=x-1, since the supersolution value is -1. The function u(x)=x on (0,1), F=p-1 and g=0, satisfies relaxed Dirichlet while failing the classical condition at 1; thus no accidental classical boundary equality was added. Gradients are only of C¹ functions. With no openness assumed, the word interior in prose means membership in U, exactly as the Statement writes; geometric interior(U) is not silently substituted. No junk integral, denominator or L¹ compactness premise occurs.

Source-domain qualification: the source assumes an open bounded smooth domain, continuous u on its closure, and continuous equation data on their relevant domains. Those hypotheses are not conjuncts of these Lean predicates. The notes explicitly disclose that they instead define the test conditions for arbitrary sets and functions, to be paired with the source's regularity assumptions in uses. Thus this is a test predicate, not a certificate of continuity or smoothness. On irregular sets or discontinuous data it must not be described as the source's full class of solutions. For instance with F=B=0 every u passes the tests, even a discontinuous u; this is a disclosed off-source extension, not proof of source continuity.

Test-function equivalence on the source domain: on a bounded smooth domain a C¹ function on the closure extends to a neighbourhood and then, using a cutoff equal to one near the compact closure, to a global C¹ function. Conversely restriction of a global C¹ test is a source test. Values and first derivatives on the closure are preserved; strict extrema there are preserved as well. Consequently global C¹ testing is neither too weak nor too strong on the source domain. For continuous u on a compact closure, the usual localization of touching tests can also be globalized by raising/lowering the test away from the touching neighbourhood. No gradient of u is taken.

Mechanical check: `mfg.py coherence` printed no warning for this note or argument-free Prop in its closure. No project structure with unexpanded fields is used: the dependent predicates are the test conditions tabulated above and below. These are definitions, with no conclusion constant, existence witness, or weakened theorem target. No build or kernel replay was run. The compact-support-density, L-infinity-dual, and L¹ weak-compactness traps do not apply; the finite-dimensional real carrier avoids vector-valued completeness issues.

Verdict: PASS
