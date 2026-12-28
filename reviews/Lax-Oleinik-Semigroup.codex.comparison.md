# Fidelity comparison: Lax-Oleinik-Semigroup

Source premises reconstructed before opening note or Lean: `literature/books/Tran2021/appendix-minimizers.tex:17–43,59–74,161–177,218–223` and `literature/books/Tran2021/chapter-weakkam.tex:17–29,97–108,148–167`. Dimension n is finite; positions belong to the flat torus, velocities to R^n. L is C² and has uniformly positive and bounded velocity Hessian: one theta>0 works for all positions and velocities. Time T>0. Competitors are absolutely continuous paths, with endpoint equality on the torus, not equality of arbitrary lifts. Action is the integral of L along the path; its positive part may be infinite, never an arbitrary zero. A minimizer compares against every competitor with the same endpoints. Fixed-endpoint V is their infimum. Lax–Oleinik has continuous periodic initial datum and free starting point, fixed terminal point, t>=0; at t=0 it returns the initial datum. Gradients are the ordinary partial Euclidean gradients of the smooth L. Momentum is D_v L; strict convexity makes its inverse unique. Equi-absolute continuity is uniform in the path index: for each epsilon>0 one delta>0 controls sums of increments over any finite disjoint collection of subintervals of total length below delta. The source proves this via a uniform L² velocity estimate, not weak compactness of arbitrary L¹-bounded families.

Inspected definition: `lean/PDEBase/Spec/Control/LaxOleinikSemigroup.lean:30`.

| Binder or hypothesis | Classification |
|---|---|
| n, Euclidean dimension | typing |
| L, Lagrangian | source |
| t, terminal time | source |
| u0, initial cost | source |
| x, terminal point | source |
| cauchyValue: r, candidate real cost | source |
| cauchyValue: omega, existential competing velocity | source |
| CauchyAdmissible field 1: IntervalIntegrable omega volume 0 t | source |
| CauchyAdmissible field 2: IntervalIntegrable L(path x t omega,omega) volume 0 t | source |
| cost equality r=cauchyAction L u0 x t omega | source |
| cauchyAction: integration variable s | source |
| path: x, terminal starting point for the backward parametrization | source |
| path: t, anchoring time | source |
| path: omega, velocity | source |
| path: s, path evaluation time | source |

Source against note: the book restricts to continuous torus initial data, Tonelli L, and t>=0. The note discloses both the Euclidean lifted formulation and the total extension to arbitrary data/time. Under periodicity, all lifts have equal action and initial cost; fixing the terminal lift x loses no curve because a torus curve has a lift ending at x. Unlike the fixed-endpoint action-minimizer predicate, the initial lift is free here.

Note against Lean: the definition is exactly cauchyValue with reordered arguments. I inspected its closure in `lean/PDEBase/Spec/Control/CauchyValue.lean:37–72`: the competitors have both interval-integrable velocity and interval-integrable Lagrangian, and the real cost is the action plus u0 evaluated at the initial point path x t omega 0. Path is x+integral(t,s)omega=x-integral(s,t)omega, so the sign and terminal endpoint agree. Every field of this admissibility conjunction is tabulated above.

Definition checks: **body PASS**; **carrier PASS** for the intended real finite values with the totalization explicitly disclosed; **representatives PASS** under a.e. velocity changes and integer translation when L,u0 are periodic; **characterization PASS** on the source domain; **choice PASS**, no minimizing path is selected. Infinite positive-action paths can be omitted without changing the infimum, since zero velocity gives a finite competitor and Tonelli L is bounded below. Continuous periodic u0 is bounded below as well, so every cost is bounded below by -Kt+min u0. The infimum is therefore genuine.

At t=0 every admissible path has the same initial/terminal x and cost u0(x), hence T0 is the identity. For positive t and quadratic L, Cauchy–Schwarz and the affine path prove the Hopf–Lax formula in Behaviour; its quotient formula is for t>0, while the note separately states t=0. Without lower bounds the sInf can be zero on unbounded-below costs; the note explicitly warns of this. Merely naming the family semigroup does not prove the semigroup law for arbitrary totalized inputs: the source and the linked properties use the stated source hypotheses.

Mechanical check: No warning for this note was printed by `mfg.py coherence`; in particular no argument-free Prop in its closure was reported.

These are definitions, not existence or regularity theorems: there are no output constants or witnesses with hidden dependencies, and no challenge target is being substituted for a source theorem. No build or kernel replay was run; this is a fidelity review of the displayed bodies. The compact-support/density, L-infinity-dual and vector-valued-completeness traps do not enter these finite-dimensional definitions. No weak subsequence is inferred from an L¹ bound.

Verdict: PASS
