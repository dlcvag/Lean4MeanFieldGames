# Fidelity comparison (Codex)

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/Tran2021/chapter-weakkam.tex`, checked in the shared
literature copy because this worktree has no literature directory. Chapter standing
assumptions (lines 17–31): positive finite dimension n, unit periodic torus,
H in C²(Tⁿ × Rⁿ), and some θ > 0 with θI ≤ H_pp ≤ θ⁻¹I everywhere.
L is its Legendre dual, also C² and uniformly convex with two-sided bounds
(after decreasing θ if necessary). Spatial integrals use unit-cell Lebesgue
measure. Functions on the torus may equivalently be periodic lifts.

Lines 1333–1350: for each ε > 0, regularized solution w^ε of (C1), and terminal point x₀ on the torus, a backward fundamental solution exists. Its equation is −εσ_t − div(H_p(x,Dw)σ) = ε⁴Δσ on 0 < t < 1, with terminal measure δ_x₀. It is strictly positive inside this cylinder. Standing data for (C1): a Lipschitz periodic cell solution u with effective constant zero and a standard mollifier; w starts from u mollified at scale ε⁴. The kernel depends on all this data, ε and x₀; it is a density only before terminal time.

## Binder and hypothesis table

E denotes `EuclideanSpace ℝ (Fin n)`. Internal quantifiers, including those
in conclusion bundles, are expanded below. Repeated predicate occurrences
use the same rows, with the stated parameter substituted.

| Binder or hypothesis | Classification | Source or purpose |
|---|---|---|
| n : ℕ | ruled (plan.md section 14, The setting) | Finite Euclidean dimension; zero-dimensional case checked below. |
| θ : ℝ | standing | Convexity parameter. |
| L : E→E→ℝ | standing | Legendre dual of H. |
| hL : IsPeriodicTonelli L θ | standing | Expanded below. |
| hL.theta_pos : 0<θ | standing | Positive lower bound. |
| hL.periodic : ∀ v, IsPeriodic (L · v) | standing | Spatial periodicity. |
| hL.contDiff : ContDiff ℝ 2 (uncurry L) | standing | Joint C² regularity. |
| hL.hess_lower : ∀ y v z, θ‖z‖²≤D²ᵥᵥL(y,v)[z,z] | standing | Each vector is universally quantified. |
| hL.hess_upper : ∀ y v z, D²ᵥᵥL(y,v)[z,z]≤θ⁻¹‖z‖² | standing | Each vector is universally quantified. |
| ε : ℝ | source |  |
| hε : 0<ε | source |  |
| g : E→ℝ | ruled (plan.md section 14, The setting) | Any C² periodic datum; the source uses a mollified datum. |
| hg : ContDiff ℝ 2 g | ruled (plan.md section 14, The setting) | The project generalization and proof sketch below cover these data. |
| hg_per : IsPeriodic g | standing |  |
| w : E×ℝ→ℝ | source |  |
| hw : IsRegularizedCauchySolution H ε g w | source |  |
| x₀ : E | source |  |
| ∃ σ : E×ℝ→ℝ with the kernel predicate | source |  |
| ∀ x : E in positivity conclusion | source |  |
| ∀ t : ℝ, t∈(0,1) → 0<σ(x,t) | source |  |
| IsRegularizedCauchySolution: IsViscousHJSolutionL (ε³) 0 (ε⁻¹H) 1 w | source | The six fields below define the actual solution class. |
| IsViscousHJSolutionL.x_smooth: ∀ t∈(0,1], ContDiff ℝ 2 (w(·,t)) | source | Classical spatial derivatives at positive times. |
| IsViscousHJSolutionL.t_smooth: ∀ x, ContDiffOn ℝ 1 (w(x,·)) (0,1] | source | One-sided time regularity at 1. |
| IsViscousHJSolutionL.cont: ContinuousOn w (E×[0,1]) | source | Includes the initial trace. |
| IsViscousHJSolutionL.bdd: ∃ B : ℝ, ∀ z∈E×[0,1], abs(w(z))≤B | standing | Continuity and periodicity on the compact cylinder already give this. |
| IsViscousHJSolutionL.grad_bdd: ∃ G : ℝ, ∀ z∈E×(0,1], ‖Dw(z)‖≤G | ruled (plan.md section 7, Restricted statements and project lemmas) | Qualitative bounded-gradient classical class; G may depend on this solution and ε, not a uniform estimate. |
| IsViscousHJSolutionL.eq: ∀ z∈E×(0,1], ∂ₜwithin w−ε³Δw+0w+ε⁻¹H(x,Dw)=0 | source | Equivalent to (C1)/(C2) only for ε≠0. Coordinate index i ranges over Fin n. |
| IsRegularizedCauchySolution: ∀ t∈[0,1], IsPeriodic (w(·,t)) | standing | Space periodicity at every physical time. |
| IsRegularizedCauchySolution: ∀ x, w(x,0)=g(x) | source | Initial datum; no equation is asserted at t=0. |
| IsBackwardAdjointKernel: ContinuousOn σ (E×[0,1)) | source | The regular kernel before its terminal pole. |
| IsBackwardAdjointKernel: ∀ t∈[0,1), IsPeriodic (σ(·,t)) | standing | Spatial periodicity. |
| IsBackwardAdjointKernel: ∀ x, ∀ t∈[0,1), 0≤σ(x,t) | source | Nonnegativity, with strict positivity a separate conclusion. |
| IsBackwardAdjointKernel: IntegrableOn σ (cell×(0,1)) | source | The source kernel has finite space-time mass; this is not pointwise normalization. |
| IsBackwardAdjointKernel: ∀ ψ : E×ℝ→ℝ | source | Universal space-time test function. |
| Kernel test: ContDiff ℝ 2 ψ | typing | A smooth determining class for the distributional equation; spatial derivatives of order two are required. |
| Kernel test: ∀ t : ℝ, IsPeriodic (ψ(·,t)) | standing | Global periodic test extensions; only [0,1] enters the identity. |
| Kernel weak identity with terminal εψ(x₀,1) and initial −ε∫cell σ(x,0)ψ(x,0) | source | Integrations t∈[0,1], x∈cell; coordinate index i : Fin n in Δψ. Signs checked by integration by parts. |
| Each IsPeriodic f: ∀ k : Fin n → ℤ, ∀ x : E, f(x+k)=f(x) | standing | An actual periodic lift, not a choice of torus representative. |

## Source versus note; note versus Lean

`Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:153` has the weak
kernel and strict interior positivity as separate conclusions. This matches
the source's prose after `eq:sig`, with the disclosed generalization from
the particular mollified datum to any C² periodic g. The note tags the
assertion as a project lemma and makes no unsupported uniqueness claim.
Neither mass nor positivity is assumed in the premises.

Proof sketch for this generalization: the bounded-gradient class makes
b=H_p(x,Dw) a bounded measurable periodic drift. Reverse time s=1−t to
obtain ∂ₛσ=ε³Δσ+ε⁻¹div(bσ), with initial measure δ_x₀. A uniformly
parabolic fundamental solution for bounded drift is positive at s>0;
periodizing it gives the torus kernel. Its density is continuous away from
s=0, extends to s=1, and has conserved mass one. Consequently its integral
over the time interval is finite. Testing this forward equation and reversing
time gives exactly the written space-time weak identity. The initial datum
of w is not used beyond obtaining an admissible bounded drift, so the C²
periodic generalization is valid. This is a mathematical proof sketch of the
project statement, not a claim these analytic tools are implemented in Lean.

Witness dependence: σ can depend on n,L,ε,g,w,x₀; no uniform lower bound is
claimed and no bound may be inferred independent of ε or time. The positivity
range is exactly (0,1). At t=1 the kernel is a measure trace, and σ's arbitrary
pointwise value there cannot interfere. Choosing L=‖v‖²/2,g=0,w=0 gives the
periodized heat kernel at elapsed time 1−t with diffusion coefficient ε³.
This satisfies every condition, including the sign of the drift-free PDE.

The unrestricted kernel definition's ε=0 counterexample does not refute this
target, since `hε` excludes it; the drift regularity and integrability issues
are also resolved by `hL` and `hw`.

Under `hL`, minimizing L(x,v)−p·v gives an attained unique minimizer:
the lower Hessian bound gives quadratic coercivity and strict convexity.
Its Euler equation is DᵥL=p. Thus `velOfMom`'s `Classical.choose` selects the
unique velocity and its zero fallback is unreachable. The inverse function
theorem gives a C¹ inverse; H is C², H_pp=(L_vv)⁻¹, with the same reciprocal
bounds, and H is spatially periodic. Moving the chapter assumptions from H
to L therefore adds no restriction. Every derivative of H in this statement
is a genuine derivative. These definitions were read in
`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:117` and its imported `Action`.

The nested Cauchy class has C² spatial slices and C¹ time slices on
(0,1], using `derivWithin` at the endpoint. It does not require gradients to
extend to t=0. Each slice gradient is measurable jointly, as a limit of
coordinate difference quotients of continuous w. The qualitative gradient
bound and periodicity put (x,Dw) in a compact spatial cell times a bounded
momentum ball, where H_p is bounded. Thus the drift is bounded measurable,
and σ times the tested operator is integrable when σ is space-time
integrable. No default-zero integral is used. Only physical-time values enter.


## Shared semantic checks

The bibliography key `tranHamiltonJacobiEquationsTheory2021` identifies Hung Vinh
Tran's book in `bibliography/mfgv10_nn.bib:16365`; the checked source is the
author's LaTeX version registered in `paper_registry/Tran2021.toml`, not a
claim to have inspected the publisher's pagination. Some note line locators
are offset; the equation labels and named results locate the passages above.
No other system's comparison was read.

The dimension-zero extension permitted by `plan.md` section 14 is harmless:
E and its torus are singletons with volume one, spatial derivatives and their
finite sums vanish, the cell constant is H(0,0), stationary density and kernel
are 1, and for positive ε the Cauchy solution is g(0)−tH(0,0)/ε. A normalized
mollifier in dimension zero is the function 1. These observations verify the
extra case without an empty-space or empty-integral trick.

`mfg.py coherence` emitted no statement-specific mechanical warning, including
no argument-free Prop warning. It reported the existing generated ledger as
out of date and noted a project-wide backlog of 367 upstream declarations
without notes. Neither record was changed. The exported local closures and
source definitions were inspected; no fixed unproved proposition is hidden
as an assumption. Mathlib's carrier/measure structures are not new project
bundles. All project bundle fields relevant here are expanded in the table.

The usual compact-support-on-a-restricted-measure trap, L∞ duality trap,
L¹ weak compactness trap, and arbitrary Banach target trap do not arise:
these statements concern real scalars on explicit finite-dimensional
Euclidean periodic domains. Where support is used it is the global
`tsupport`, not support relative to a restricted measure. The open targets
are not proofs: their declarations occur in
`Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean`, with `sorry` proofs;
there is no implemented `lean/PDEBase/HamiltonJacobi/ViscousAdjoint.lean` in
this tree. This comparison assesses the contracts, not proof completion.

Form validation: `mfg.py audit-form` accepted this comparison. The audit is
a source-and-signature review; no theorem proof or counterexample was newly
compiled, and no audit record or generated ledger was changed.

Verdict: PASS

The statement supplies a positive kernel, with the correct terminal trace and all dependencies allowed by the source. The generalization to C² periodic data is justified by the bounded-drift argument.
