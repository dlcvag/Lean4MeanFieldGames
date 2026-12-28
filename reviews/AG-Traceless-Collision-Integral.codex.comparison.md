# Fidelity comparison — AG-Traceless-Collision-Integral

## Source premises reconstructed before opening note or Lean

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`.
The notation section (lines 360–418) fixes a planar bounded simply connected
Lipschitz domain unless specified otherwise, Lebesgue area measure, arclength
boundary measure, positive tangent (-ν₂,ν₁), and D⊥ψ=(ψ_y,-ψ_x).
Sobolev functions and boundary traces are interpreted almost everywhere.
TD²ψ=(2ψ_xy,ψ_xx-ψ_yy), distributionally for nonsmooth functions.
A consists of W¹,¹ functions with integrable TD² and the fixed lifting's trace;
B allows finite vector Radon measure TD² with the same trace. J is
π⁻¹∫|TD²ψ| and the relaxed energy is π⁻¹|TD²ψ|(Ω).

Remark `rem:traceless_collision_integral` (579–581) specializes Proposition
`prop:collision_integral` (510–577): for EVERY real symmetric 2×2 matrix A
with trace zero, I(A)=∫₀²π max(-e(θ)ᵀAe(θ),0)dθ=2√(-det A).
Eigenvalues are ordered λ₁≥λ₂ and obey λ₁=-λ₂=√(-det A)≥0.
No invertibility, strict sign, positive determinant, or nonzero hypothesis
is imposed. A=0 is included. This is a finite-dimensional matrix statement;
it requires no domain, velocity field, flux, or variational admissibility.

## Source against note; note against Lean

Verdict: PASS

The note and target state exactly the traceless specialization of the source:
every real symmetric 2×2 matrix of trace zero has collision integral
2√(-det A). There is no spectral witness assumption, invertibility assumption,
strict-positivity restriction, or PDE premise.

Production is
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/CollisionIntegral.lean:229`;
the independent challenge contains the same
`CrowdCollision.collisionIntegral_of_trace_eq_zero` signature. The definitions
are at `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:63`
and line 68. The finite dot product, matrix-vector product, negative part,
and integration interval agree with the source. Changing a half-open circle
parametrization to an interval integral including its endpoint changes no
Lebesgue integral.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| `A : Matrix (Fin 2) (Fin 2) ℝ` | source |
| `hA : A.IsSymm` | source |
| `htr : A.trace = 0` | source |
| Matrix coordinate indices `i,j : Fin 2` inside symmetry, products, trace and determinant | typing |
| `unitVec`: real angle `θ` | standing |
| `collisionIntegral`: angular integration variable `θ` | standing |
| Integration bounds 0 and 2π | source |

No project-defined structure or bundled hypothesis is used. `A.IsSymm` is
transpose equality; it contains no analytic assumption.

## Independent calculation; endpoints and dependence

Write A=[[a,b],[b,-a]]. Then det A=-(a²+b²), and
 e(θ)ᵀAe(θ)=a cos(2θ)+b sin(2θ).
For r=√(a²+b²)>0 choose a phase φ so this equals r cos(2θ-φ).
A period change of variables gives ∫₀²π max(-r cos(2θ-φ),0)dθ=2r.
For r=0, a=b=0 and both sides vanish directly. Thus the square root argument
is nonnegative for every admitted matrix; the theorem is not accidentally
true because `Real.sqrt` returns zero on negative arguments.

Examples A=0 and diag(1,-1) satisfy the premises and give respectively 0 and 2.
For A=[[0,1],[1,0]] the same value 2 checks the off-diagonal contribution.
The conclusion is an explicit function of A, with no existential witness or
undisclosed constant; the phase used in this calculation is not part of the
formal conclusion. The ordering of eigenvalues disappears because the trace
and determinant already give the invariant expression.

## Definition checks and known traps

**Body: PASS.** `unitVec` is (cos θ,sin θ), and `collisionIntegral` integrates
max(-eᵀAe,0) with neither a missing factor nor an extra normalization by π.
**Carrier/type: PASS.** Matrices are real 2×2 matrices and the result is real;
the Euclidean quadratic form uses the coordinate dot product, not a product
sup norm. **Representative independence: PASS.** There is no quotient or
representative choice. **Characterization: PASS.** This is the actual angular
influx integral, not a closed-form substitute defined to make the theorem true.
**Arbitrary choice: PASS.** The definitions use no `Classical.choose` or
conditional fallback.

For any A the integrand is continuous on the compact interval [0,2π], hence
integrable. The integral therefore cannot be Lean's nonintegrable zero. No
`fderiv`, variable denominator, trace, support, duality or weak compactness
issue appears. The symmetric traceless hypotheses are satisfiable and the
zero-matrix endpoint is retained. The matrix statement is readable and fully
captures this remark rather than a weaker instance.

## Verification scope and mechanical warnings

The bibliography key `ashrafyanQuantifyingMinimizingCollision2026` resolves in
`bibliography/mfgv10_nn.bib`; title and authors agree with the local source.
Its SHA256 agrees with `paper_registry/AshrafyanGomes2026.toml`. The local
source version, rather than the earlier arXiv version, was compared.
Production signatures were compared as text with the independent challenge;
they match. The relevant definition bodies in `Spec/Definitions.lean` and the
challenge match. No other auditor's comparison was read.

The existing export contains every named target. I ran the same
`coherence.disguised_theorems` check used by `mfg.py coherence`, restricted to
these notes, directly on that export: no warnings. This avoids the full
command's automatic rebuild/write path. I also inspected the actual definition
closure. `CrowdCollision.influx._proof_1` is an internal generated theorem,
not an assumed argument-free proposition. No `LocalRegularity` or
`DenseAssumptions` bundle occurs in these targets. No new compilation or kernel
replay is claimed; this is a statement fidelity audit.

Validation: `mfg.py audit-form` checks this comparison's verdict and binder table.
