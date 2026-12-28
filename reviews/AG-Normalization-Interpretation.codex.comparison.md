# Fidelity comparison — AG-Normalization-Interpretation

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

The remark `rem:dense_normalization_interpretation` (1054–1074), with
`eq:dense_kernel_projection` (945–962), quantifies over every disk B_R(c), R>0,
and every admissible ψ (indeed every W¹,¹ function for the moment statement).
Set q₀=(|x-c|²-R²)/2, P₀ψ=(∫ψq₀/∫q₀²)q₀, and ψ̂=ψ-P₀ψ.
Then ∫ψ̂q₀=0; among ψ+K₀ this representative is unique.
K₀=span{q₀} on a disk. D⊥q₀=(y-c₂,-(x-c₁)) everywhere.
The coefficient depends on ψ,c,R; no universal coefficient is asserted.

## Source against note; note against Lean

Verdict: PASS

The note states the remark's moment, kernel-coset, uniqueness-a.e., and rotation
claims. It explicitly strengthens W¹,¹ to L¹. This is a useful concrete
extension of the moment projection, allowed by `plan.md`, section 14; it
introduces no unmentioned regularity assumption. The source's preservation
claim is explicitly assigned to the separate invariance note.

The two production declarations are at
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Normalization.lean:391`
and line 427; challenge counterparts are at
`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:586`
and line 600. Their signatures agree. The quantified competitor `k` is any
kernel member, not merely a previously chosen multiple. Equality is a.e. on
the disk, while the smooth generator's derivative formula is pointwise on the
whole plane. The derivative theorem does not need R>0: R² is a constant term.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| `diskNormalization_unique`: center `c : ℝ × ℝ` | source |
| `diskNormalization_unique`: radius `R : ℝ` | source |
| `diskNormalization_unique`: `hR : 0 < R` | source |
| `diskNormalization_unique`: arbitrary function `ψ` | source |
| `hψ : IntegrableOn ψ (euclDisk c R)` in place of W¹,¹ | ruled (plan.md, section 14; concrete L¹ moment projection, proof below) |
| Uniqueness conclusion: competitor `k : ℝ² → ℝ` | source |
| Uniqueness conclusion: `k ∈ zeroTraceKernel (euclDisk c R)` | source |
| Uniqueness conclusion: integral of `(ψ+k)q₀` is zero | source |
| `perpGrad_diskGenerator`: center `c` | source |
| `perpGrad_diskGenerator`: unrestricted real `R` | ruled (plan.md, section 14; derivative of the constant R² vanishes) |
| `perpGrad_diskGenerator`: arbitrary point `p` | source |

The following rows expand the predicates rather than hiding assumptions behind
membership notation. Repeated uses have the same classification.

| Binder or hypothesis | Classification |
|---|---|
| `MemW110 Ω u`: function `u` | source |
| `MemW110`: `IntegrableOn u Ω` | standing |
| `MemW110`: existential gradient component `g₁` | standing |
| `MemW110`: existential gradient component `g₂` | standing |
| `MemW110`: `IntegrableOn g₁ Ω` | standing |
| `MemW110`: `IntegrableOn g₂ Ω` | standing |
| `MemW110`: sequence `φ : ℕ → (ℝ² → ℝ)` | ruled (owner's decision, `examples/AshrafyanGomes2026/CONVENTIONS.md`, 29 November 2026) |
| `MemW110`: index `n : ℕ` | typing |
| `MemW110`: every `φ n` is a test function | ruled (owner's decision, `examples/AshrafyanGomes2026/CONVENTIONS.md`, 29 November 2026) |
| `MemW110`: integral of sum of absolute function/gradient errors tends to zero | ruled (owner's decision, `examples/AshrafyanGomes2026/CONVENTIONS.md`, 29 November 2026) |
| `IsTestFn Ω φ`: test function `φ` | standing |
| `IsTestFn`: `ContDiff ℝ ∞ φ` | standing |
| `IsTestFn`: `HasCompactSupport φ` | standing |
| `IsTestFn`: `tsupport φ ⊆ Ω` | standing |
| `TD2VanishesOn Ω u`: every test function `φ` | standing |
| `TD2VanishesOn`: hypothesis `IsTestFn Ω φ` | standing |
| `TD2VanishesOn`: mixed derivative pairing is zero | source |
| `TD2VanishesOn`: difference of pure derivative pairings is zero | source |
| `zeroTraceKernel Ω`: member `k` and its `MemW110 Ω k` requirement | source |
| `zeroTraceKernel Ω`: its `TD2VanishesOn Ω k` requirement | source |
| Coordinate evaluation/integration variable `p` (or `x`) in the definitions | typing |
| Functions supplied to `dx` and `dy`, and the coordinate directions `(1,0)`, `(0,1)` | standing |

## Independent mathematical check and dependence

Put N=∫q₀². The disk has positive area and q₀ is strictly negative in its
interior. Therefore N>0; explicitly polar integration gives N=πR⁶/12.
The estimate abs(q₀)≤R²/2 proves ψq₀ integrable for every ψ∈L¹.
Let a=(∫ψq₀)/N. Then ∫(ψ-aq₀)q₀=0 and -aq₀ belongs to K₀.
For any k∈K₀, the disk kernel classification gives k=tq₀ a.e.; its zero moment
forces ∫ψq₀+tN=0, hence t=-a. This proves the L¹ generalization without any
unassumed derivative or trace of ψ. Finally differentiating the quadratic
gives dy q₀=y-c₂ and -dx q₀=-(x-c₁).

The scalar a depends only on ψ,c,R. The equality witness for k may initially
depend on k,c,R, but its moment fixes it to -a. There is no uniform or hidden
constant. Examples ψ=0 and ψ=q₀ show satisfiability and a nontrivial projection.
Changing ψ or k on a null set leaves the conclusions unchanged.

## Definition checks

**Body: PASS.** `euclDisk` is the squared Euclidean disk; `diskGenerator` is
exactly q₀; `diskProj` is the source's moment formula. `zeroTraceKernel`
combines Sobolev zero boundary values with distributional TD²=0.
**Carrier: PASS.** Real coordinate functions with a.e. comparison correctly
represent the source's Sobolev classes. The squared-radius disk convention is
used only with positive radius in the projection theorem.
**Representative independence: PASS.** The moment and kernel predicates are
a.e. invariant. **Characterization: PASS.** The kernel on a disk is precisely
span{q₀}, not an arbitrarily selected subspace, and the moment condition singles
out precisely one coset representative. **Arbitrary choice: PASS.** There is
no `Classical.choose` in these definitions; N>0 prevents division-by-zero junk.
The smooth polynomial prevents `fderiv` junk. Compactly supported tests have
`tsupport ⊆ Ω`; all their products with L¹ functions are integrable. The
Sobolev closure integrand is L¹, so its convergence is not a zero-integral
fallback. Other known traps (L∞ duality, weak L¹ compactness, arbitrary vector
spaces) do not arise. The statement remains readable and is not a weaker
substitute for the moment-uniqueness claim.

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
