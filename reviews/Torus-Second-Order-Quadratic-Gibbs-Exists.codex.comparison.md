# Fidelity comparison — Torus-Second-Order-Quadratic-Gibbs-Exists

## Source premises (written before opening Lean or challenge)

GPV local PDF §2.3 p.16: d≥1, Euclidean stationary diffusion of unit strength, quadratic potential β|x|², logarithmic coupling, m=μ exp(-u), u=α|x|², β<0 so a positive α exists; normalize m by its integral. GPV (6.1), p.61: standard unit torus, smooth periodic V, smooth positive probability m, smooth u, real ergodic constant, viscosity ε≥0, smooth local coupling on positive densities (or nonlocal coupling). HJB is -εΔu+|Du|²/2+V=F(m)+Hbar and FP is -εΔm-div(mDu)=0. These sources do not quantify an arbitrary ψ and manufacture V. Such a project construction must explicitly quantify ψ first and permit V to depend on ψ, rather than asserting existence for every independently prescribed V.

Verdict: PASS

The inspected theorem (`lean/MFG/LinearQuadratic/TorusQuadratic.lean:452`) and challenge (`Challenges/MFG/LinearQuadratic/TorusQuadratic.lean:55`) have matching signatures and formulas. This is explicitly a manufactured-potential project lemma, not existence for a prescribed arbitrary potential. GPV supplies the equation and Gibbs ansatz, not this theorem; the note says so and has the required project-lemma tag.

Independent verification: the cell has volume one. Continuity on its compact closure gives genuine integrals, and exp(-ψ/ν)>0 gives Z>0. Subtracting the cell mean gives integral u=0; dividing exp(-ψ/ν) by Z gives integral m=1. The identity log m=-log Z-ψ/ν reduces both HJB sides to -σψ/ν. Also ∇m=-(m/ν)∇u, hence -ν∇m-m∇u=0; taking divergence proves FP. All functions and differentiated fields are smooth and periodic. Trace of the derivative of the gradient is the Euclidean Laplacian, and trace of the flux derivative is divergence; no sup-norm squared substitutes for the Euclidean norm.

All witnesses are explicit let-bindings: u,Z,m,V,Hbar depend only on d,ν,σ,ψ (some on fewer). In particular V is not an independent input. There is no uniform estimate with an illicit constant dependence. The positivity, mean, mass, smoothness, periodicity, and both equations in the note are all present in the conclusion, so it is not merely a formula for a candidate.

Vacuity: ψ=0 gives Z=1,u=0,m=1,V=0,Hbar=0 for any positive ν,σ. In d=0 the unit cell is a singleton of mass one and the empty derivative traces vanish; the same formulas work. Positive ν prevents division by zero; Z and m are strictly positive before reciprocal/logarithm identities are used. σ>0 is unnecessary algebraically but the explicitly stated positive-coupling project specialization is permitted by section 7. No endpoint of an Lp estimate is suppressed.

Definitions: IsPeriodic quantifies over every integer lattice shift and every point. euclideanCell is (0,1]^d. No SmoothPeriodic bundle is an input here; smoothness and periodicity are separate hypotheses. The source's Euclidean Gaussian example is not falsely identified with these periodic functions.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ | ruled (plan.md section 7, project-lemma ruling) |
| ν : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| σ : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| hν : 0<ν | ruled (plan.md section 7, project-lemma ruling) |
| hσ : 0<σ | ruled (plan.md section 7, project-lemma ruling) |
| ψ : EuclideanSpace ℝ (Fin d) → ℝ | ruled (plan.md section 7, project-lemma ruling) |
| hψ_smooth : ContDiff ℝ ∞ ψ | ruled (plan.md section 7, project-lemma ruling) |
| hψ_per : IsPeriodic ψ | ruled (plan.md section 7, project-lemma ruling) |
| IsPeriodic.k : Fin d → ℤ | standing |
| IsPeriodic.x : EuclideanSpace ℝ (Fin d) | typing |
| u : prescribed mean-zero ψ | ruled (plan.md section 7, project-lemma ruling) |
| Z : prescribed cell integral | ruled (plan.md section 7, project-lemma ruling) |
| m : prescribed normalized exponential | ruled (plan.md section 7, project-lemma ruling) |
| Hbar : σ log Z | ruled (plan.md section 7, project-lemma ruling) |
| V : prescribed matched potential | ruled (plan.md section 7, project-lemma ruling) |
| integration variable x | typing |
| integration variable y | typing |
| cell coordinate index i | typing |
| all x in positivity, HJB, FP conclusions | ruled (plan.md section 7, project-lemma ruling) |

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with two failures: the built book edition and built status edition are out of date. Its five task-status warnings concern FGU/GPSM notes, not this statement; it also reports 422 unnoted upstream declarations globally. It printed no warning about a nullary Prop or this declaration. Those global failures were not repaired because only this comparison may be changed. No build, audit recording, or comparison from another system was used. Inspection of the definitions used here found no hidden nullary proposition assumed as a theorem.

The compact-support, L∞-dual, and L¹ weak-subsequence traps do not enter this argument. Vector-valued operations, if any, use the explicitly identified finite-dimensional Euclidean or normed target, not an unstated completeness/reflexivity assertion.
