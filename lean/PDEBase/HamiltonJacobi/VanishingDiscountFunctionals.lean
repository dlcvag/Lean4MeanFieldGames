/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.VanishingDiscountBase

/-!
# Positive functionals on the periodic costs

Linear functionals on `PeriodicContinuousBall n h` that are nonnegative on the nonnegative costs
(the book's positive measures, with no continuity assumed), their automatic boundedness and
locality, and ultrafilter limits of bounded families of them. The ultrafilter limit replaces the
weak compactness of the probability measures in the book's proof of Theorems 6.9 and 6.10.

## Main declarations

* `PDEBase.HamiltonJacobi.IsPositiveFunctional`
* `PDEBase.HamiltonJacobi.exists_ultrafilter_limit_functional`
-/

set_option autoImplicit false

open Set Filter Topology Metric

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A linear functional on the periodic costs that is nonnegative on the nonnegative costs. -/
def IsPositiveFunctional {n : ℕ} {h : ℝ} (ℓ : PeriodicContinuousBall n h →ₗ[ℝ] ℝ) : Prop :=
  ∀ f : PeriodicContinuousBall n h,
    (∀ y, ∀ v ∈ Metric.closedBall (0 : E n) h, 0 ≤ f.1 (y, v)) → 0 ≤ ℓ f

lemma isPositiveFunctional_of_nonneg_on_evalCone {n : ℕ} {h lam : ℝ} (hh : 0 < h) (z : E n)
    {ℓ : PeriodicContinuousBall n h →ₗ[ℝ] ℝ}
    (hℓ : ∀ f : PeriodicContinuousBall n h, f.1 ∈ evalCone h z lam → 0 ≤ ℓ f) :
    IsPositiveFunctional ℓ :=
  fun f hf => linearMap_nonneg_of_nonneg_on_evalCone hh z ℓ hℓ f hf

lemma isPositiveFunctional_of_nonneg_on_evalConeZero {n : ℕ} {h : ℝ} (hh : 0 < h)
    {ℓ : PeriodicContinuousBall n h →ₗ[ℝ] ℝ}
    (hℓ : ∀ f : PeriodicContinuousBall n h, f.1 ∈ evalConeZero h → 0 ≤ ℓ f) :
    IsPositiveFunctional ℓ := by
  have heq : evalConeZero (n := n) h = evalCone h (0 : E n) 0 := by
    ext f; simp [evalConeZero, evalSetZero, evalCone]
  exact isPositiveFunctional_of_nonneg_on_evalCone hh (0 : E n) (lam := 0) (by
    intro f hf; rw [← heq] at hf; exact hℓ f hf)

namespace IsPositiveFunctional

variable {n : ℕ} {h : ℝ} {ℓ : PeriodicContinuousBall n h →ₗ[ℝ] ℝ}

/-- A positive functional is monotone. -/
lemma mono (hℓ : IsPositiveFunctional ℓ) {f g : PeriodicContinuousBall n h}
    (hfg : ∀ y, ∀ v ∈ Metric.closedBall (0 : E n) h, f.1 (y, v) ≤ g.1 (y, v)) : ℓ f ≤ ℓ g := by
  have := hℓ (g - f) (fun y v hv => by
    simp only [Submodule.coe_sub, Pi.sub_apply]
    linarith [hfg y v hv])
  rw [map_sub] at this
  linarith

/-- A positive functional is bounded by its value at `1`. -/
lemma le_mul_one (hℓ : IsPositiveFunctional ℓ) {f : PeriodicContinuousBall n h} {m : ℝ}
    (hf : ∀ y, ∀ v ∈ Metric.closedBall (0 : E n) h, f.1 (y, v) ≤ m) :
    ℓ f ≤ m * ℓ (oneBall n h) := by
  have := hℓ.mono (g := m • oneBall n h) (f := f) (fun y v hv => by
    simpa [oneBall] using hf y v hv)
  simpa using this

/-- Two costs equal on the ball have the same value. -/
lemma congr (hℓ : IsPositiveFunctional ℓ) {f g : PeriodicContinuousBall n h}
    (hfg : ∀ y, ∀ v ∈ Metric.closedBall (0 : E n) h, f.1 (y, v) = g.1 (y, v)) : ℓ f = ℓ g :=
  le_antisymm (hℓ.mono fun y v hv => (hfg y v hv).le) (hℓ.mono fun y v hv => (hfg y v hv).ge)

end IsPositiveFunctional

/-- **Weak compactness along an ultrafilter**: a family `ℓ i` of linear functionals on the periodic
costs with `|ℓ i f| ≤ M f` has a pointwise limit along every ultrafilter, which is linear. -/
theorem exists_ultrafilter_limit_functional {n : ℕ} {h : ℝ} {ι : Type*} (𝒰 : Ultrafilter ι)
    (ℓ : ι → PeriodicContinuousBall n h →ₗ[ℝ] ℝ)
    (hbd : ∀ f : PeriodicContinuousBall n h, ∃ M : ℝ, ∀ i, |ℓ i f| ≤ M) :
    ∃ ℓ₀ : PeriodicContinuousBall n h →ₗ[ℝ] ℝ,
      ∀ f, Tendsto (fun i => ℓ i f) 𝒰 (𝓝 (ℓ₀ f)) := by
  have hex : ∀ f : PeriodicContinuousBall n h, ∃ x : ℝ, Tendsto (fun i => ℓ i f) 𝒰 (𝓝 x) := by
    intro f
    obtain ⟨M, hM⟩ := hbd f
    obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -M) (b := M)).ultrafilter_le_nhds
      (𝒰.map fun i => ℓ i f) (by
        rw [le_principal_iff]
        exact Filter.mem_map.mpr (Eventually.of_forall fun i => abs_le.mp (hM i)))
    exact ⟨x, hx⟩
  choose ℓ₀ hℓ₀ using hex
  refine ⟨{ toFun := ℓ₀, map_add' := fun f g => ?_, map_smul' := fun r f => ?_ }, hℓ₀⟩
  · exact tendsto_nhds_unique (hℓ₀ (f + g)) (by simpa using (hℓ₀ f).add (hℓ₀ g))
  · exact tendsto_nhds_unique (hℓ₀ (r • f)) (by simpa using (hℓ₀ f).const_mul r)

end PDEBase.HamiltonJacobi

end
