/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Systems.PowerGrowth

/-!
# The separable Hamiltonian `H(x, p, m) = H₀(x, p) - g(m)`

The standard example of the hypotheses of `MFG.Systems.PowerGrowth`: a convex Hamiltonian `H₀`
with momentum derivative `D`, and an increasing coupling `g` of the density. The conditions on
`H₀`, `D` and `g` that give (H1), (A1) and (A2) are written out in
`SeparableHamiltonian`, `SeparableCoupling` and `SeparableGrowth`:

* `MFG.Systems.PowerGrowth.SeparableHamiltonian.regularityH`: (H1).
* `MFG.Systems.PowerGrowth.hypothesisMonotone_separable`: (A1). With
  `u = D(p₁)·(p₁ - p₂) - (H₀(p₁) - H₀(p₂)) ≥ 0` and `v = (H₀(p₁) - H₀(p₂)) - D(p₂)·(p₁ - p₂) ≥ 0`
  (the supporting hyperplane inequalities), the monotonicity expression equals
  `(g(m₁) - g(m₂))(m₁ - m₂) + m₁ u + m₂ v`.
* `MFG.Systems.PowerGrowth.SeparableGrowth.hypothesisPowerGrowth`: (A2), with the constant `2 C₀`.
-/

open MeasureTheory Set

namespace MFG.Systems.PowerGrowth

noncomputable section

variable {d : ℕ}

/-- The separable Hamiltonian `H(x, p, m) = H₀(x, p) - g(m)`. -/
def separableHamiltonian (H₀ : Point d → Point d → ℝ) (g : ℝ → ℝ) :
    Point d → Point d → ℝ → ℝ :=
  fun x p m => H₀ x p - g m

/-- Its momentum derivative `D(x, p)`, which does not depend on the density. -/
def separableDrift (D : Point d → Point d → Point d) : Point d → Point d → ℝ → Point d :=
  fun x p _ => D x p

/-- Conditions on `H₀` and its momentum derivative `D` for (H1) and (A1): `H₀` is periodic and
jointly measurable, differentiable in the momentum with derivative `D`, which is continuous in the
momentum, and convex in the momentum, in the form of the supporting hyperplane inequality. -/
structure SeparableHamiltonian (H₀ : Point d → Point d → ℝ) (D : Point d → Point d → Point d) :
    Prop where
  periodic : ∀ p, IsPeriodic (fun x => H₀ x p)
  measurable : Measurable (fun xp : Point d × Point d => H₀ xp.1 xp.2)
  hasFDerivAt : ∀ᵐ x ∂cubeMeasure d, ∀ p : Point d,
    HasFDerivAt (fun q : Point d => H₀ x q) (dotFunctional (D x p)) p
  continuous_D : ∀ᵐ x ∂cubeMeasure d, Continuous (D x)
  supporting : ∀ᵐ x ∂cubeMeasure d, ∀ p q : Point d,
    H₀ x p + dotProduct (D x p) (q - p) ≤ H₀ x q

/-- Conditions on the coupling `g` for (H1) and (A1): continuous and nondecreasing on `m > 0`. -/
structure SeparableCoupling (g : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn g (Ioi 0)
  monotoneOn : MonotoneOn g (Ioi 0)

/-- Conditions for (A2) with constants `C α β`: `H₀(x, 0) ≤ C`, `‖D(x, p)‖ ≤ C (‖p‖^(α-1) + 1)`,
`H₀(x, p) ≥ ‖p‖^α / C - C`, and `m^β / C - C ≤ g(m) ≤ C (m^β + 1)` for `m > 0`. -/
structure SeparableGrowth (H₀ : Point d → Point d → ℝ) (D : Point d → Point d → Point d)
    (g : ℝ → ℝ) (C α β : ℝ) : Prop where
  H₀_zero : ∀ᵐ x ∂cubeMeasure d, H₀ x 0 ≤ C
  D_upper : ∀ᵐ x ∂cubeMeasure d, ∀ p : Point d, ‖D x p‖ ≤ C * (‖p‖ ^ (α - 1) + 1)
  H₀_lower : ∀ᵐ x ∂cubeMeasure d, ∀ p : Point d, H₀ x p ≥ ‖p‖ ^ α / C - C
  g_lower : ∀ m : ℝ, 0 < m → m ^ β / C - C ≤ g m
  g_upper : ∀ m : ℝ, 0 < m → g m ≤ C * (m ^ β + 1)

variable {H₀ : Point d → Point d → ℝ} {D : Point d → Point d → Point d} {g : ℝ → ℝ}

/-- (H1) for the separable Hamiltonian. -/
theorem SeparableHamiltonian.regularityH (hH : SeparableHamiltonian H₀ D)
    (hg : SeparableCoupling g) :
    RegularityH (separableHamiltonian H₀ g) (separableDrift D) where
  periodic_H p m _ := by
    intro k x
    exact congrArg (fun r => r - g m) (hH.periodic p k x)
  measurable_H := by
    have hgm : Measurable (fun m : {m : ℝ // 0 < m} => g m) :=
      (hg.continuousOn.restrict : Continuous ((Ioi (0 : ℝ)).restrict g)).measurable
    exact (hH.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
      (hgm.comp (measurable_snd.comp measurable_snd))
  continuous_H_pm := by
    filter_upwards [hH.hasFDerivAt] with x hx
    have hc : Continuous (H₀ x) :=
      continuous_iff_continuousAt.mpr fun p => (hx p).continuousAt
    exact (hc.comp continuous_fst).continuousOn.sub
      (hg.continuousOn.comp continuousOn_snd (fun pm hpm => hpm))
  hasFDerivAt_H_p := by
    filter_upwards [hH.hasFDerivAt] with x hx
    intro p m _
    exact (hx p).sub_const (g m)
  continuous_DpH_pm := by
    filter_upwards [hH.continuous_D] with x hx
    exact (hx.comp continuous_fst).continuousOn

/-- (A1) for the separable Hamiltonian: Lasry–Lions monotonicity. -/
theorem hypothesisMonotone_separable (hH : SeparableHamiltonian H₀ D) (hg : SeparableCoupling g) :
    HypothesisMonotone (separableHamiltonian H₀ g) (separableDrift D) where
  toRegularityH := hH.regularityH hg
  monotone := by
    filter_upwards [hH.supporting] with x hx
    intro p₁ m₁ p₂ m₂ hm₁ hm₂
    have hu := hx p₁ p₂
    have hv := hx p₂ p₁
    have hgm : 0 ≤ (g m₁ - g m₂) * (m₁ - m₂) := by
      rcases le_total m₁ m₂ with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hg.monotoneOn hm₁ hm₂ h)) (sub_nonpos.mpr h)
      · exact mul_nonneg (sub_nonneg.mpr (hg.monotoneOn hm₂ hm₁ h)) (sub_nonneg.mpr h)
    have h₁ := mul_nonneg hm₁.le (sub_nonneg.mpr hu)
    have h₂ := mul_nonneg hm₂.le (sub_nonneg.mpr hv)
    simp only [separableHamiltonian, separableDrift, smul_dotProduct,
      smul_eq_mul, sub_dotProduct, dotProduct_sub] at *
    nlinarith

/-- (A2) for the separable Hamiltonian, with the constant `2 C`. -/
def SeparableGrowth.hypothesisPowerGrowth {C α β : ℝ}
    (hs : SeparableGrowth H₀ D g C α β) (hC : 0 < C) (hα : 1 < α) (hβ : 0 < β) :
    HypothesisPowerGrowth (separableHamiltonian H₀ g) (separableDrift D) where
  C := 2 * C
  α := α
  β := β
  hC := by positivity
  hα := hα
  hβ := hβ
  H_zero_momentum_upper := by
    filter_upwards [hs.H₀_zero] with x hx
    intro m hm
    have h1 := hs.g_lower m hm
    have hmβ : 0 ≤ m ^ β := Real.rpow_nonneg hm.le β
    have h2 : m ^ β / (2 * C) ≤ m ^ β / C :=
      div_le_div_of_nonneg_left hmβ hC (by linarith)
    simp only [separableHamiltonian]
    rw [neg_div]
    linarith
  DpH_upper := by
    filter_upwards [hs.D_upper] with x hx
    intro p m hm
    have h1 := hx p
    have h2 : 0 ≤ m ^ (β - β / α) := Real.rpow_nonneg hm.le _
    have h3 : 0 ≤ ‖p‖ ^ (α - 1) := Real.rpow_nonneg (norm_nonneg _) _
    simp only [separableDrift]
    nlinarith
  H_lower := by
    filter_upwards [hs.H₀_lower] with x hx
    intro p m hm
    have h1 := hx p
    have h2 := hs.g_upper m hm
    have hmβ : 0 ≤ m ^ β := Real.rpow_nonneg hm.le β
    have hpα : 0 ≤ ‖p‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α
    have h3 : ‖p‖ ^ α / (2 * C) ≤ ‖p‖ ^ α / C :=
      div_le_div_of_nonneg_left hpα hC (by linarith)
    simp only [separableHamiltonian]
    nlinarith

end

end MFG.Systems.PowerGrowth
