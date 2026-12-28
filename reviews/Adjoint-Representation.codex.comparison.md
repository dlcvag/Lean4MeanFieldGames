# Fidelity comparison: Adjoint-Representation

Auditor: codex. Scope: the requested statement and its defining predicates.

## Source premises reconstructed first

Gomes–Pimentel–Voskanyan, literature/books/GomesPimentelVoskanyan2016.pdf, Chapter 5, printed p. 51: T > 0, space is the unit torus, V is smooth, and u solves -u_t + |Du|²/2 + V = Δu. For each x₀, ρ solves ρ_t - div(Du ρ) = Δρ with initial measure δ_x₀; ρ ≥ 0 and its spatial mass is one. Proposition 5.1 represents u(x₀,0) by the integral of (|Du|²/2 - V)ρ over space-time plus the terminal pairing. No arbitrary constants occur. The Dirac initial datum is part of the printed result, not a smooth density at time zero.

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
| hu : joint C¹ on the closed slab | standing |
| hux : spatial C² on each time slice | standing |
| hu_per : spatial integer periodicity | standing |
| hρ : joint C¹ on the closed slab | ruled (plan.md section 7, explicitly disclosed regular-density restriction) |
| hρx : spatial C² on every slice | ruled (plan.md section 7, explicitly disclosed regular-density restriction) |
| hρ_per : spatial integer periodicity | standing |
| hVx : spatial continuity of V on every slice | ruled (plan.md section 14; direct duality proof below) |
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

`lean/PDEBase/FokkerPlanck/AdjointEstimates/Representation.lean:531` has the same signature as its target in `Challenges/PDEBase/FokkerPlanck/AdjointEstimates.lean` (checked as text, ignoring whitespace). The note's Statement names the regularity and the initial **pairing** rather than point evaluation; its Fidelity explicitly says the Dirac initial-data result is not formalized. This is an eligible disclosed restriction under plan.md section 7, not full coverage of the printed proposition. In particular setting a smooth function ρ(·,0) equal to a Dirac measure is not a legitimate substitution in this theorem; the explanatory prose about the Dirac case describes the intended later extension.

The signs, factors 1/2, drift product divergence, final-time term and time interval agree. Ordinary cell integration is equivalent to torus integration of these periodic functions. The time derivative in the assumptions is `derivWithin` on [0,T], matching the note's endpoint convention.

## Independent proof, integrability and dependence

For A(t)=∫_Q uρ, differentiate the product pairing. Substitution gives A′=∫_Q[(|Du|²/2+V-Δu)ρ+u(div(Duρ)+Δρ)]. Periodic integration by parts cancels the two Laplacians and transforms the drift term into -∫_Q|Du|²ρ. Consequently A′=-∫_Q(|Du|²/2-V)ρ, which integrates to the asserted representation.

Only spatial continuity of V is assumed. It does **not** imply joint continuity of V. Nevertheless each spatial integral is finite; the PDE and the preceding cancellation identify the cost pairing on interior times with minus the continuous derivative of the joint C¹ product pairing. Hence the time integrand is a.e. equal to an integrable function on [0,T]. This independently justifies the time integral without claiming extra regularity of V or using its possible junk value.

There is no existential constant, probability normalization or hidden mass factor. The identity is homogeneous in the density; signed, unnormalized regular densities are permitted because duality is linear.

## Definitions, vacuity and known traps

`partialDeriv` in `lean/AnalysisBase/Spec/Domains/Torus.lean:31` applies the Fréchet derivative to a coordinate unit vector. The stated regularity makes it a genuine derivative, including derivatives of products. Because T>0, the closed interval has unique one-sided derivatives at its endpoints; on interior times the joint regularity becomes ordinary differentiability. The d=0 case has empty spatial sums and a one-point spatial cell; the assertion reduces to the time product rule.

`IsPeriodic` means invariance under every integer translate, and `euclideanCell` is (0,1]^d. Neither is a bundle hiding an estimate or a PDE. No `SmoothPeriodic` structure is assumed: the note link is for the periodicity and derivative definitions only. All functions are real-valued, apart from the finite-dimensional drift. Compactness is that of the **closed** cell, on which the functions are continuous, so the use of the half-open integration cell is legitimate. There is no restricted-measure support shortcut, duality assertion or weak L¹ subsequence claim.

Nonvacuity: u=a-ct, V=-c, ρ=1 satisfy the equations (and b=0 for the upper-bound version). A nonconstant example is a smooth periodic stationary u=v(x), V=Δv-|Dv|²/2, ρ=exp(-v), which satisfies the adjoint equation.

## Mechanical checks

`mfg.py coherence` reported stale built book/status editions and 475 upstream declarations without notes, but no target-specific zero-argument Prop warning. These reports do not establish compilation; no build was run. No other auditor's comparison was read.

Verdict: PASS — the explicitly disclosed regular-density statement matches Lean, and duality supplies the asserted finite integrals under precisely the stated regularity.

Validation: `mfg.py audit-form` checked this comparison after the final edits.
