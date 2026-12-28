# Fidelity comparison: Tonelli-Legendre-Hamiltonian

Source premises reconstructed before opening note or Lean: `literature/books/Tran2021/appendix-minimizers.tex:17–43,59–74,161–177,218–223` and `literature/books/Tran2021/chapter-weakkam.tex:17–29,97–108,148–167`. Dimension n is finite; positions belong to the flat torus, velocities to R^n. L is C² and has uniformly positive and bounded velocity Hessian: one theta>0 works for all positions and velocities. Time T>0. Competitors are absolutely continuous paths, with endpoint equality on the torus, not equality of arbitrary lifts. Action is the integral of L along the path; its positive part may be infinite, never an arbitrary zero. A minimizer compares against every competitor with the same endpoints. Fixed-endpoint V is their infimum. Lax–Oleinik has continuous periodic initial datum and free starting point, fixed terminal point, t>=0; at t=0 it returns the initial datum. Gradients are the ordinary partial Euclidean gradients of the smooth L. Momentum is D_v L; strict convexity makes its inverse unique. Equi-absolute continuity is uniform in the path index: for each epsilon>0 one delta>0 controls sums of increments over any finite disjoint collection of subintervals of total length below delta. The source proves this via a uniform L² velocity estimate, not weak compactness of arbitrary L¹-bounded families.

Inspected definition: `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:82`.

| Binder or hypothesis | Classification |
|---|---|
| n, Euclidean dimension | typing |
| L, Lagrangian | source |
| y, fixed position | source |
| p, momentum | source |
| v, existential velocity solving DvL L y v=p | source |
| DvL: gradient of L y in the velocity variable | source |

Source against note: Appendix D passes from momentum DvL to the Legendre Hamiltonian under its standing uniform convexity assumptions. The note describes the inverse-based construction and its off-domain choice explicitly. Note against Lean: velOfMom checks existence, chooses a solution if present, and otherwise returns zero. hamOfTonelli uses inner p v - L y v at that same velocity; there is no sign change or independent second choice.

Definition checks: **body PASS** for both; **carrier PASS** for Euclidean y,p,v; **representatives PASS** on the Tonelli domain, where unique inversion commutes with integer position shifts; **characterization PASS** on that domain; **choice PASS on the intended domain only**, with arbitrary selection and a zero fallback outside it exactly as the note says. The functions themselves do not take a Tonelli bundle; it is the interpretation domain, not a concealed premise.

Independent proof sketch: at fixed y, minimize L(y,v)-p·v. The Hessian lower bound makes this strongly convex and coercive, so it has a unique minimizer in finite dimensions. Its gradient vanishes, giving DvL=p. Strong monotonicity proves uniqueness of every solution; the supporting-plane inequality shows p·w-L(y,w)<=p·v-L(y,v) for all w, so the displayed value is the conjugate supremum. The positive Hessian and C² regularity give a C¹ inverse by the inverse-function theorem; differentiating cancels the DvL terms, yielding DpH=v and DxH=-DxL. This verifies the stated characterization without merely assuming the cited library theorem.

For L=|v|²/2, v=p and H=|p|²/2, so the construction is nonvacuous. For L=0 and p!=0 there is no inverse and the result is a fallback, not the infinite Legendre supremum; the note explicitly excludes this interpretation. No zero denominator or integral is involved.

Mechanical check: No warning for this note was printed by `mfg.py coherence`; in particular no argument-free Prop in its closure was reported.

These are definitions, not existence or regularity theorems: there are no output constants or witnesses with hidden dependencies, and no challenge target is being substituted for a source theorem. No build or kernel replay was run; this is a fidelity review of the displayed bodies. The compact-support/density, L-infinity-dual and vector-valued-completeness traps do not enter these finite-dimensional definitions. No weak subsequence is inferred from an L¹ bound.

Verdict: PASS
