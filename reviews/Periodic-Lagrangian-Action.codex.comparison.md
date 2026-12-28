# Fidelity comparison: Periodic-Lagrangian-Action

Source premises reconstructed before opening note or Lean: `literature/books/Tran2021/appendix-minimizers.tex:17–43,59–74,161–177,218–223` and `literature/books/Tran2021/chapter-weakkam.tex:17–29,97–108,148–167`. Dimension n is finite; positions belong to the flat torus, velocities to R^n. L is C² and has uniformly positive and bounded velocity Hessian: one theta>0 works for all positions and velocities. Time T>0. Competitors are absolutely continuous paths, with endpoint equality on the torus, not equality of arbitrary lifts. Action is the integral of L along the path; its positive part may be infinite, never an arbitrary zero. A minimizer compares against every competitor with the same endpoints. Fixed-endpoint V is their infimum. Lax–Oleinik has continuous periodic initial datum and free starting point, fixed terminal point, t>=0; at t=0 it returns the initial datum. Gradients are the ordinary partial Euclidean gradients of the smooth L. Momentum is D_v L; strict convexity makes its inverse unique. Equi-absolute continuity is uniform in the path index: for each epsilon>0 one delta>0 controls sums of increments over any finite disjoint collection of subintervals of total length below delta. The source proves this via a uniform L² velocity estimate, not weak compactness of arbitrary L¹-bounded families.

Inspected definition: `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:50`.

| Binder or hypothesis | Classification |
|---|---|
| n, Euclidean dimension | typing |
| L, Lagrangian | source |
| T, terminal time | source |
| x, initial point | source |
| omega, velocity | source |
| s, integration variable | source |
| path: x, starting position | source |
| path: t, starting time | source |
| path: omega, velocity | source |
| path: s, evaluation time | source |
| Euc: dimension d, represented by Fin d | typing |

Source against note: the source integrates the Lagrangian of a torus curve and its a.e. velocity. The note gives the same expression on a lift, and explicitly limits the genuine-action interpretation to admissible L² velocities for periodic Tonelli L. Note against Lean: the interval integral is from 0 to T, and evaluates L at path x 0 omega s and omega s. In particular the velocity sign is positive and the initial point is x.

Definition checks: **body PASS**; **carrier PASS** as a real-valued finite-action operation on the stated domain, not an extended-action functional on all AC paths; **representatives PASS**, a.e.-equal velocities give equal primitives on [0,T], and equal integrands a.e. Integer translation of the initial point translates the whole path, leaving the action unchanged by periodicity; **characterization PASS** on the declared domain; **choice PASS**, no selected minimizer or representative enters.

The finite-action qualification is necessary: an AC velocity in L¹ but not L² has infinite quadratic action in the book, whereas this Bochner expression returns zero. This is explicitly disclosed, not silently used. For admissible omega, the quadratic bound dominates |L| by a constant plus C|omega|², proving integrability. A zero velocity has action T L(x,0); a constant v for L=|v|²/2 has action T|v|²/2. These supply nonzero witnesses. At T<0 this is an oriented integral; it is not a negative-time source action. The note's generic formula specifies the interval-integral convention; intended uses require nonnegative time.

Mechanical check: No warning for this note was printed by `mfg.py coherence`; in particular no argument-free Prop in its closure was reported.

These are definitions, not existence or regularity theorems: there are no output constants or witnesses with hidden dependencies, and no challenge target is being substituted for a source theorem. No build or kernel replay was run; this is a fidelity review of the displayed bodies. The compact-support/density, L-infinity-dual and vector-valued-completeness traps do not enter these finite-dimensional definitions. No weak subsequence is inferred from an L¹ bound.

Verdict: PASS
