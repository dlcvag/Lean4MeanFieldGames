# Fidelity comparison (Codex)

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/Tran2021/chapter-weakkam.tex`, checked in the shared
literature copy because this worktree has no literature directory. Chapter standing
assumptions (lines 17–31): positive finite dimension n, unit periodic torus,
H in C²(Tⁿ × Rⁿ), and some θ > 0 with θI ≤ H_pp ≤ θ⁻¹I everywhere.
L is its Legendre dual, also C² and uniformly convex with two-sided bounds
(after decreasing θ if necessary). Spatial integrals use unit-cell Lebesgue
measure. Functions on the torus may equivalently be periodic lifts.

Lines 1038–1048: for every ε>0 and viscous cell solution u^ε, the adjoint −div(H_p(x,Du^ε)σ)−εΔσ=0 has a unique nonnegative normalized solution ∫σ=1. The density is periodic, with regularity supplied by ellipticity. It depends on ε and the drift of the chosen cell solution; additive constants of that solution do not change it.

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
| c : ℝ | source |  |
| hε : 0<ε | source |  |
| u : E→ℝ | source |  |
| hu : IsViscousCellSolution H ε c u | source |  |
| ∃! σ : E→ℝ, IsStationaryAdjointDensity H ε u σ | source | One normalized density; uniqueness against every second candidate σ′ with the same predicate. |
| IsViscousCellSolution: ContDiff ℝ 2 u | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 7) | The recorded classical solution restriction. |
| IsViscousCellSolution: IsPeriodic u | standing | Unit spatial periodicity. |
| IsViscousCellSolution: ∀ x, H(x,Du)=ε∑ᵢD²u[eᵢ,eᵢ]+c | source | Every spatial point; i : Fin n is the trace index. |
| IsStationaryAdjointDensity: Continuous σ | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 7) | Continuous weak density in the recorded classical setting. |
| IsStationaryAdjointDensity: IsPeriodic σ | standing | Periodic lift. |
| IsStationaryAdjointDensity: ∀ x, 0≤σ(x) | source | Nonnegative density. |
| IsStationaryAdjointDensity: ∫cell σ=1 | source | Explicit normalization. |
| IsStationaryAdjointDensity: ∀ φ : E→ℝ | source | Universal spatial test function. |
| IsStationaryAdjointDensity test: ContDiff ℝ 2 φ | source | The book tests the adjoint against C² functions. |
| IsStationaryAdjointDensity test: IsPeriodic φ | standing | Torus test. |
| IsStationaryAdjointDensity weak identity: ∫cell (H_p·Dφ−ε∑ᵢD²φ[eᵢ,eᵢ])σ=0 | source | x is the spatial integration variable; i is the finite trace index. |
| Each IsPeriodic f: ∀ k : Fin n → ℤ, ∀ x : E, f(x+k)=f(x) | standing | An actual periodic lift, not a choice of torus representative. |

## Source versus note; note versus Lean

The statement at `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:74`
makes the prose assertion immediately after `eq: adjoint 0 ep` explicit.
The note accurately says this is an unnumbered assertion and tags it as a
project lemma. It neither replaces existence with a choice function nor
assumes an adjoint density. The bundle asks for genuine mass one.
`∃!` is equality of actual continuous functions on E, matching uniqueness
of periodic densities; continuity upgrades a.e. equality to pointwise equality.

Proof sketch for the explicit weak-class formulation: b(x)=H_p(x,Du(x))
is C¹ and periodic. The uniformly elliptic diffusion with generator
εΔ−b·D on the compact connected torus has a positive transition density.
An invariant probability can be obtained by time averages and compactness;
elliptic smoothing makes its density continuous and the positivity/maximum
principle makes the invariant probability unique. The invariant identity is
∫(b·Dφ−εΔφ)σ=0. Conversely every continuous nonnegative normalized weak
solution is invariant (test the evolution against smooth spatial functions),
so uniqueness holds in exactly the class written. This argument uses no
C∞ assumption on H or u and no Bernstein estimate.

Dependencies: the unique σ may depend on n,L,ε,u and thus its drift; c and
θ enter the data but no uniform quantitative constant is asserted. Adding
constants to u leaves the drift unchanged. For L=‖v‖²/2,u=0,c=0, σ=1 is
the required witness. These satisfy the hypotheses, not merely the target.

The standalone density definition has an unrestricted-parameter problem,
but it cannot occur here: `hL` and `hu` give C² H and u. All weak-form
integrands are continuous and periodic and hence integrable on the finite
cell. The source's smoothness shorthand is replaced by the disclosed
continuous weak class, not by a vacuous equation.

Under `hL`, minimizing L(x,v)−p·v gives an attained unique minimizer:
the lower Hessian bound gives quadratic coercivity and strict convexity.
Its Euler equation is DᵥL=p. Thus `velOfMom`'s `Classical.choose` selects the
unique velocity and its zero fallback is unreachable. The inverse function
theorem gives a C¹ inverse; H is C², H_pp=(L_vv)⁻¹, with the same reciprocal
bounds, and H is spatially periodic. Moving the chapter assumptions from H
to L therefore adds no restriction. Every derivative of H in this statement
is a genuine derivative. These definitions were read in
`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:117` and its imported `Action`.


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

The existence and uniqueness target faithfully makes the source’s unnumbered assertion precise in a continuous weak class. Its hypotheses exclude the standalone definition’s junk-gradient cases.
