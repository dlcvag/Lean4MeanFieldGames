/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AubrySet
import PDEBase.Spec.HamiltonJacobi.DiscountedCell
import PDEBase.Spec.HamiltonJacobi.EvaluationCones

/-!
# Challenge: the selection problem for the vanishing discount

Open targets for Lemma 6.8, Theorem 6.9 and Theorem 6.10 of Hung V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications* (`chapter-convextorus.tex`, lines 430–436, 465–469 and
527–538). The solution module `PDEBase.HamiltonJacobi.VanishingDiscountSelection` does not exist
yet.

As in `Challenges.PDEBase.HamiltonJacobi.EvaluationCones`, a measure on `𝕋ⁿ × B̄_h` is a real-linear
functional on `PeriodicContinuousBall n h`, the periodic lifts of `C(𝕋ⁿ × B̄_h)`; the dual cones
are the functionals nonnegative on the cones, and weak convergence of measures is pointwise
convergence of the functionals. A probability measure is a functional that is nonnegative on `G₀`
(hence on nonnegative costs) and equal to `1` on the cost `1`.
-/

set_option autoImplicit false

open Set Filter Topology Metric

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Lemma 6.8, stability of the dual cones** (Tran, `lem: measures stab`,
`chapter-convextorus.tex`, statement lines 430–436, proof lines 438–449): fix `z`, let
`λⱼ > 0` tend to `0`, let `μⱼ` lie in the dual cone of `G_{z,λⱼ}`, and let `μⱼ → μ` weakly.
Then `μ` lies in the dual cone of `G₀`.

In Lean: `ℓ j` is nonnegative on `evalCone h z (lam j)`, `ℓ j f → ℓ₀ f` for every cost `f`, and the
conclusion is that `ℓ₀` is nonnegative on `evalConeZero h`. The functionals need not be measures:
the proof uses only `⟨μⱼ, u(z) - u⟩ = ℓ j (u(z) - u)` converging, which is the weak convergence
at the cost `u(z) - u`. -/
theorem nonneg_on_evalConeZero_of_weak_limit {n : ℕ} {h : ℝ} (hh : 0 < h)
    (z : EuclideanSpace ℝ (Fin n)) {lam : ℕ → ℝ} (hlam_pos : ∀ j, 0 < lam j)
    (hlam : Tendsto lam atTop (𝓝 0))
    (ℓ : ℕ → PeriodicContinuousBall n h →ₗ[ℝ] ℝ)
    (hℓ : ∀ j, ∀ f : PeriodicContinuousBall n h, f.1 ∈ evalCone h z (lam j) → 0 ≤ ℓ j f)
    (ℓ₀ : PeriodicContinuousBall n h →ₗ[ℝ] ℝ)
    (hconv : ∀ f : PeriodicContinuousBall n h, Tendsto (fun j => ℓ j f) atTop (𝓝 (ℓ₀ f))) :
    ∀ f : PeriodicContinuousBall n h, f.1 ∈ evalConeZero h → 0 ≤ ℓ₀ f := by
  sorry

/-- **Theorem 6.9, the selection problem for the vanishing discount** (Tran,
`thm: selection problem vanishing discount`, `chapter-convextorus.tex`, statement lines 465–469,
proof lines 471–514): let `H` be continuous, `ℤⁿ`-periodic in `y`, coercive and convex in `p`
(`condition H convex in torus`). For `λ > 0` let `v^λ` be the unique Lipschitz solution of
`λ v^λ + H(y, Dv^λ) = 0` on the torus. Then `v^λ + λ⁻¹ H̄(0)` converges in `C(𝕋ⁿ)` as `λ → 0`.

`v^λ` is `discountedCellSolution hH lam 0`, the unique bounded continuous viscosity solution on
`ℝⁿ` (it is periodic and Lipschitz). Convergence in `C(𝕋ⁿ)` is uniform convergence on `ℝⁿ` of the
periodic lifts, along `λ → 0⁺`, to some continuous function. -/
theorem IsPeriodicCoerciveHamiltonian.exists_tendstoUniformly_discounted_add_effective {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y)) :
    ∃ v₀ : EuclideanSpace ℝ (Fin n) → ℝ, Continuous v₀ ∧
      TendstoUniformly
        (fun (lam : ℝ) (y : EuclideanSpace ℝ (Fin n)) =>
          discountedCellSolution hH lam 0 y + effectiveHamiltonian hH 0 / lam)
        v₀ (𝓝[>] 0) := by
  sorry

/-- **Theorem 6.10, the limit of the vanishing discount** (Tran,
`thm: selection problem vanishing discount with characterization`, `chapter-convextorus.tex`,
statement lines 527–538, proof lines 546–606): under the assumptions of Theorem 6.9,
`v^λ + λ⁻¹ H̄(0)`
converges as `λ → 0` to `v⁰ = sup_{v ∈ 𝓔} v`, where `𝓔` is the family of subsolutions `v` of the
cell problem `H(y, Dv) = H̄(0)` with `⟨μ, v⟩ ≤ 0` for every minimizing measure `μ ∈ 𝓜₀`.

The book's `𝓜₀` is the set of probability measures in the dual cone of `G₀` with
`∫ L dμ = -H̄(0)`, defined after the reduction at lines 52–86 to a Hamiltonian of the form
`H(y, p) = max_{|v| ≤ h} (p · v - L(y, v))` with `L` continuous. This statement is for such an `H`:
`hHL` says `H = H_L` for a cost `L`, in the `evalHamiltonian` of the specification. `𝓜₀` is the set
`M₀` of functionals `ℓ` nonnegative on `G₀`, equal to `1` on the cost `1`, with `ℓ L = -H̄(0)`; `𝓔`
is `periodicLipschitzSubsolutions H H̄(0)` cut by `ℓ (y ↦ v(y)) ≤ 0` for every `ℓ ∈ M₀`. -/
theorem IsPeriodicCoerciveHamiltonian.tendstoUniformly_discounted_add_effective_sSup {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    {h : ℝ} (hh : 0 < h) (L : PeriodicContinuousBall n h)
    (hHL : ∀ y p, H y p = evalHamiltonian h L.1 y p) :
    let M₀ : Set (PeriodicContinuousBall n h →ₗ[ℝ] ℝ) :=
      {ℓ | (∀ f : PeriodicContinuousBall n h, f.1 ∈ evalConeZero h → 0 ≤ ℓ f) ∧
        (∀ f : PeriodicContinuousBall n h,
          (∀ y, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) h, f.1 (y, v) = 1) →
            ℓ f = 1) ∧
        ℓ L = -effectiveHamiltonian hH 0}
    let E : Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
      {v | v ∈ periodicLipschitzSubsolutions H (effectiveHamiltonian hH 0) ∧
        ∀ ℓ ∈ M₀, ∀ hv : IsPeriodicContinuousOnBall h
          (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => v q.1),
          ℓ ⟨fun q => v q.1, hv⟩ ≤ 0}
    TendstoUniformly
      (fun (lam : ℝ) (y : EuclideanSpace ℝ (Fin n)) =>
        discountedCellSolution hH lam 0 y + effectiveHamiltonian hH 0 / lam)
      (fun y => sSup ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v y) '' E)) (𝓝[>] 0) := by
  sorry

end PDEBase.HamiltonJacobi

end
