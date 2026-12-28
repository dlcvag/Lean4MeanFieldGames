# Fidelity comparison: Adjoint-Gradient-Representation

Auditor: codex. Scope: the requested statement and its defining predicates.

## Source premises reconstructed first

GPV, literature/books/GomesPimentelVoskanyan2016.pdf, pp. 51–52, Proposition 5.4 with the Chapter 5 standing smoothness: u,V are smooth periodic functions, T > 0, -u_t + |Du|²/2 + V = Δu, and ρ solves ρ_t - div(Duρ) = Δρ with initial δ_x₀. For every coordinate i and point x₀, D_i u(x₀,0) equals minus the space-time pairing of D_i V with ρ plus the terminal pairing of D_i u with ρ. Differentiating the PDE requires the indicated higher regularity; no estimate constant is present.

These source premises were recorded before opening the target Lean or challenge and before reading the full note.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ; spatial dimension | standing |
| T : ℝ | source |
| hT : 0 < T | source |
| u : R^d × ℝ → ℝ | source |
| ρ : R^d × ℝ → ℝ; regular density replacing Dirac initial data | ruled (plan.md section 7, explicitly disclosed regular-density restriction) |
| V : R^d × ℝ → ℝ | source |
| hu : joint C² on the closed slab | standing |
| hux : spatial C³ on each time slice | standing |
| hu_per : spatial integer periodicity | standing |
| hρ : joint C¹ on the closed slab | ruled (plan.md section 7, explicitly disclosed regular-density restriction) |
| hρx : spatial C² on every slice | ruled (plan.md section 7, explicitly disclosed regular-density restriction) |
| hρ_per : spatial integer periodicity | standing |
| i : Fin d; arbitrary requested gradient component | source |
| hVx : spatial C¹ of V on every slice | ruled (plan.md section 14; direct duality proof below) |
| h_hj : Hamilton–Jacobi equation at every point of the closed slab | source |
| h_adj : adjoint equation at every point of the closed slab | ruled (plan.md section 7, explicitly disclosed regular-density restriction) |
| x : R^d in the PDE hypotheses; every spatial point | source |
| t : ℝ and t ∈ Icc 0 T in the slice/PDE hypotheses | source |
| IsPeriodic.k : Fin d → ℤ; every lattice translate | standing |
| IsPeriodic.x : R^d; every base point | standing |
| coordinate indices in the derivative sums : Fin d | typing |
| Q defining index : Fin d; 0 < x_i ≤ 1 | standing |
| integration variables x : R^d and t : ℝ | typing |

## Source against note and Lean

`lean/PDEBase/FokkerPlanck/AdjointEstimates/ConservedQuantities.lean:48` has the same signature as its target in `Challenges/PDEBase/FokkerPlanck/AdjointEstimates.lean` (checked as text, ignoring whitespace). The note's Statement names the regularity and the initial **pairing** rather than point evaluation; its Fidelity explicitly says the Dirac initial-data result is not formalized. This is an eligible disclosed restriction under plan.md section 7, not full coverage of the printed proposition. In particular setting a smooth function ρ(·,0) equal to a Dirac measure is not a legitimate substitution in this theorem; the explanatory prose about the Dirac case describes the intended later extension.

The signs, factors 1/2, drift product divergence, final-time term and time interval agree. Ordinary cell integration is equivalent to torus integration of these periodic functions. The time derivative in the assumptions is `derivWithin` on [0,T], matching the note's endpoint convention.

## Independent proof, integrability and dependence

Put w=D_i u. Joint C² regularity gives joint C¹ regularity of w and equality of the mixed space-time derivatives; spatial C³ permits differentiating Δu. Thus -w_t+Du·Dw+D_i V=Δw. Differentiating A(t)=∫_Q wρ and substituting the adjoint equation cancels diffusion and transport by periodic integration by parts, leaving A′(t)=∫_Q D_i V ρ. Therefore A(0)=A(T)-∫₀ᵀ∫_Q D_i V ρ, with exactly the sign in the statement.

Only slice C¹ regularity of V is assumed. It does **not** by itself imply joint continuity of D_i V. That gap is harmless here for a substantive reason: the **spatially integrated** forcing equals A′ on (0,T), and A has a continuous derivative on the closed slab, computed from joint C¹ regularity of wρ. The spatial forcing is integrable on every slice, and its time integral agrees almost everywhere with this integrable derivative; endpoints have zero measure. Thus the outer integral is not a junk Bochner value. No pointwise joint continuity of D_i V is smuggled into the argument.

There is no existential constant, probability normalization or hidden mass factor. The identity is homogeneous in the density; signed, unnormalized regular densities are permitted because duality is linear.

## Definitions, vacuity and known traps

`partialDeriv` in `lean/AnalysisBase/Spec/Domains/Torus.lean:31` applies the Fréchet derivative to a coordinate unit vector. The stated regularity makes it a genuine derivative, including derivatives of products. Because T>0, the closed interval has unique one-sided derivatives at its endpoints; on interior times the joint regularity becomes ordinary differentiability. The d=0 case has empty spatial sums and a one-point spatial cell; there is no coordinate i in dimension zero, so the component theorem is appropriately uninstantiable there.

`IsPeriodic` means invariance under every integer translate, and `euclideanCell` is (0,1]^d. Neither is a bundle hiding an estimate or a PDE. No `SmoothPeriodic` structure is assumed: the note link is for the periodicity and derivative definitions only. All functions are real-valued, apart from the finite-dimensional drift. Compactness is that of the **closed** cell, on which the functions are continuous, so the use of the half-open integration cell is legitimate. There is no restricted-measure support shortcut, duality assertion or weak L¹ subsequence claim.

Nonvacuity: u=a-ct, V=-c, ρ=1 satisfy the equations (and b=0 for the upper-bound version). A nonconstant example is a smooth periodic stationary u=v(x), V=Δv-|Dv|²/2, ρ=exp(-v), which satisfies the adjoint equation.

## Mechanical checks

`mfg.py coherence` reported stale built book/status editions and 475 upstream declarations without notes, but no target-specific zero-argument Prop warning. These reports do not establish compilation; no build was run. No other auditor's comparison was read.

Verdict: PASS — the explicitly disclosed regular-density statement matches Lean, and duality supplies the asserted finite integrals under precisely the stated regularity.

Validation: `mfg.py audit-form` checked this comparison after the final edits.
