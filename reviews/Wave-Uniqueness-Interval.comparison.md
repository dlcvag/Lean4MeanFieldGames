# Fidelity comparison: Wave-Uniqueness-Interval

Auditor: codex. Date: 2026-11-29.

## Source premises and quantifiers — recorded before reading Lean

Evans, literature/books/foundations/Evans2010.pdf, §2.4.3, printed pp. 82–83 (PDF 98–99), Theorem 5 and its proof, checked in the page image. For any bounded open U⊂R^n with smooth boundary, T>0 and prescribed forcing f, boundary/initial position g on Γ_T, and initial velocity h, at most one C² solution exists on the closed cylinder. Two solutions have the same forcing, lateral values, initial values and initial velocities. Their difference has zero data and zero energy. No existence is concluded. An interval version with zero forcing is a restriction, not the complete source result.

Verdict: PASS

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| u : ℝ×ℝ→ℝ | source | First candidate classical solution, represented by an ambient function. |
| v : ℝ×ℝ→ℝ | source | Second candidate solution. |
| a : ℝ | ruled | plan.md §7 decision of 22 November 2026: interval restriction explicitly disclosed. |
| b : ℝ | ruled | Same plan.md §7 decision: right endpoint of the interval. |
| T : ℝ | source | Terminal time. |
| hab : a<b | standing | Nonempty bounded open interval is a smooth one-dimensional domain. |
| hT : 0<T | source | Positive time horizon. |
| hu | source | u is C² up to the cylinder boundary. |
| hv | source | v is C² up to the cylinder boundary. |
| hforcing | source | Both functions solve the equation with the same forcing. |
| x in hforcing | source | Every spatial point in the PDE domain. |
| x∈(a,b) in hforcing | source | Spatial interior. |
| t in hforcing | source | Every PDE time. |
| t∈(0,T] in hforcing | source | Evans uses this time interval. |
| hboundary | source | Equal lateral Dirichlet traces; its two conjuncts cover the left and right endpoints. |
| t in hboundary | source | Every lateral time. |
| t∈[0,T] in hboundary | standing | Traces up to initial time by continuity. |
| hinitial | source | Equal initial displacements. |
| x in hinitial | source | Every initial spatial point. |
| x∈[a,b] in hinitial | standing | Boundary endpoints included by the lateral trace and continuity. |
| hvelocity | source | Equal initial velocities. |
| x in hvelocity | source | Every initial spatial interior point. |
| x∈(a,b) in hvelocity | source | Initial velocity domain in Evans. |
| p and p∈[a,b]×[0,T] in EqOn | source | Pointwise equality throughout the closed cylinder. |
| u, S, p in waveDx and waveDt | typing | Inputs to the explicit derivative definitions, not extra regularity assumptions. |

## Comparison and independent proof

`wave_unique_interval` at `lean/PDEBase/Hyperbolic/WaveEnergy.lean:405` matches the note. In particular it compares the two wave operators; it does not restrict the common forcing to zero. The source-first benchmark mentioned that zero forcing would be a restriction to check, but inspection establishes that no such restriction occurs here. The only substantive specialization is the disclosed interval/n=1 setting, allowed by the plan.md §7 decision and not counted as the full arbitrary-domain theorem.

For w=u−v, the energy E(t)=½∫_a^b(w_t²+w_x²) is a genuine finite integral by C² regularity. Equal boundary traces imply w_t=0 at a,b. Differentiation and integration by parts give E′=∫w_t(w_tt−w_xx)=0. Initial displacement zero makes w_x zero on the initial interval, and initial velocity zero makes E(0)=0. Continuity covers endpoints. Thus w_t=w_x=0 and initial displacement fixes w=0. This checks the complete uniqueness target without assuming it.

No existence, bound or selectable constant is asserted. Equality depends only on the given common forcing and traces. Nonvacuity: a=0,b=1,T=1,u=v=0; arbitrary identical C² functions also work with their common forcing.

## Definitions, junk values and known traps

Read `lean/PDEBase/Spec/Hyperbolic/Wave.lean`: waveDx(u,S,p)=fderivWithin ℝ u S p (1,0), and waveDt uses (0,1). There are no bundled hypotheses. On a rectangle with a<b,T>0, and on the nonnegative-time half-space, UniqueDiffOn holds, including at the boundary. ContDiffOn ℝ 2 makes the first within-derivative maps continuously differentiable there. Iterating waveDx/waveDt therefore gives the intended second partials, not arbitrary or zero fallback derivatives. Ambient values outside the domain do not affect these derivatives. The hypotheses are readable classical PDE assumptions. No variable division or integral is in either theorem signature, no scalar/vector duality identification occurs, and no compact-support or weak-compactness inference is used. No challenge was requested or used for these declarations.


## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with exit 1: unrelated missing notes `Box-C1-Poincare-Wirtinger-Top` and `Interval-C1-Poincare-Top`; five unrelated paper/task status warnings; aggregate notice of 388 upstream declarations without notes. It printed no warning for this statement, including no argument-free `Prop` warning. The project definitions used here were inspected directly. No other auditor’s comparison or seeded-test fixture was read. This is a source/statement audit, not a fresh build or proof-certification claim. Only the requested comparison files were written in the repository.
