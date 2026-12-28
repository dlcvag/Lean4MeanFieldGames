/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral
import AnalysisBase.Stochastic.FilteredBrownianMotion
import AnalysisBase.Stochastic.ItoIsometry

/-!
# The indefinite integral of an elementary process is a continuous martingale

For a generator `e 1_[a, b)` of the elementary processes and a real Brownian motion `B` for a
filtration `ℱ`, the indefinite integral `t ↦ e (B_{b ∧ t} - B_{a ∧ t})` is the Itô integral of the
generator over `[0, t]` (Øksendal, *Stochastic Differential Equations*, proof of Theorem 3.2.5).
This file shows that it is a martingale for `ℱ` (Øksendal (3.2.2)), that its paths are continuous
where those of `B` are, and that from time `T` on it is the integral `e (B_b - B_a)` of (3.1.10);
and the same for finite combinations of generators.

For the martingale property, write the indefinite integral as `e (B_{c(t)} - B_a)` with
`c(t) = max a (min b t)`. From a time `s` on its increment is `e (B_{c(t)} - B_{c(s)})`, which is
`0` if `s ≥ b`, and otherwise has `s ≤ c(s) ≤ c(t)` with `e` an `ℱ_{c(s)}`-measurable bounded random
variable. Given `ℱ_{c(s)}` its conditional expectation is `e E[B_{c(t)} - B_{c(s)} | ℱ_{c(s)}] = 0`,
and so it is `0` given `ℱ_s` too.

## Main results

* `AnalysisBase.Stochastic.IsFilteredPreBrownianReal.condExp_mul_inc_eq_zero`:
  `E[Z (B_v - B_u) | ℱ_s] = 0` for `s ≤ u ≤ v` and a bounded `ℱ_u`-measurable `Z`.
* `AnalysisBase.Stochastic.ElementaryGen.integralProcess`: the indefinite integral of a generator.
* `AnalysisBase.Stochastic.ElementaryGen.martingale_integralProcess`,
  `AnalysisBase.Stochastic.martingale_elementaryIntegralProcess`: they are martingales.
* `AnalysisBase.Stochastic.continuous_elementaryIntegralProcess`: their paths are continuous where
  those of `B` are.
* `AnalysisBase.Stochastic.elementaryIntegralProcess_of_le`: from time `T` on they are the
  integral (3.1.10).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {S T : ℝ≥0}

/-- `E[Z (B_v - B_u) | ℱ_s] = 0` for `s ≤ u ≤ v` and a bounded `ℱ_u`-measurable `Z`: given `ℱ_u`
the increment has mean `0`, and `Z` comes out. -/
theorem IsFilteredPreBrownianReal.condExp_mul_inc_eq_zero (hB : IsFilteredPreBrownianReal B ℱ P)
    {s u v : ℝ≥0} (hsu : s ≤ u) (huv : u ≤ v) {Z : Ω → ℝ} (hZ : Measurable[ℱ u] Z) {C : ℝ}
    (hC : ∀ ω, |Z ω| ≤ C) : P[Z * (B v - B u) | ℱ s] =ᵐ[P] 0 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hinc : Integrable (B v - B u) P := (hB.memLp_inc u v).integrable one_le_two
  have hZm : StronglyMeasurable[ℱ u] Z := hZ.stronglyMeasurable
  have hprod : Integrable (Z * (B v - B u)) P :=
    hinc.bdd_mul (c := C) (hZm.mono (ℱ.le u)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)
  have h1 : P[Z * (B v - B u) | ℱ u] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hZm hprod hinc,
      hB.condExp_sub_eq_zero huv] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
  calc P[Z * (B v - B u) | ℱ s] =ᵐ[P] P[P[Z * (B v - B u) | ℱ u] | ℱ s] :=
        (condExp_condExp_of_le (ℱ.mono hsu) (ℱ.le u)).symm
    _ =ᵐ[P] P[(0 : Ω → ℝ) | ℱ s] := condExp_congr_ae h1
    _ = 0 := condExp_zero

namespace ElementaryGen

/-- The **indefinite integral of a generator** `e 1_[a, b)` (Øksendal, proof of Theorem 3.2.5):
`t ↦ e (B_{b ∧ t} - B_{a ∧ t})`, its Itô integral over `[0, t]`. -/
noncomputable def integralProcess (g : ElementaryGen ℱ S T) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  g.e ω * (B (min g.b t) ω - B (min g.a t) ω)

/-- The indefinite integral of a generator is `e (B_{c(t)} - B_a)` with `c(t) = max a (min b t)`,
the time `t` clamped into `[a, b]`. -/
theorem integralProcess_eq (g : ElementaryGen ℱ S T) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    g.integralProcess B t = g.e * (B (max g.a (min g.b t)) - B g.a) := by
  funext ω
  simp only [integralProcess, Pi.mul_apply, Pi.sub_apply]
  rcases le_total t g.a with h | h
  · rw [min_eq_right (h.trans g.a_le_b), min_eq_right h, max_eq_left h, sub_self, sub_self]
  · rw [min_eq_left h, max_eq_right (le_min g.a_le_b h)]

/-- From time `T` on, the indefinite integral of a generator is its integral `e (B_b - B_a)`
(Øksendal (3.1.10)). -/
theorem integralProcess_of_le (g : ElementaryGen ℱ S T) (B : ℝ≥0 → Ω → ℝ) {t : ℝ≥0}
    (ht : T ≤ t) : g.integralProcess B t = fun ω ↦ g.e ω * (B g.b ω - B g.a ω) := by
  funext ω
  rw [integralProcess, min_eq_left (g.b_le.trans ht),
    min_eq_left ((g.a_le_b.trans g.b_le).trans ht)]

/-- The paths of the indefinite integral of a generator are continuous where those of `B` are. -/
theorem continuous_integralProcess (g : ElementaryGen ℱ S T) {ω : Ω}
    (hω : Continuous fun t ↦ B t ω) : Continuous fun t ↦ g.integralProcess B t ω :=
  continuous_const.mul ((hω.comp (continuous_const.min continuous_id)).sub
    (hω.comp (continuous_const.min continuous_id)))

/-- **The indefinite integral of a generator is a martingale** (Øksendal (3.2.2)). -/
theorem martingale_integralProcess (hB : IsFilteredPreBrownianReal B ℱ P)
    (g : ElementaryGen ℱ S T) : Martingale (g.integralProcess B) ℱ P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨C, hC⟩ := g.bounded_e
  have hc_mono : Monotone fun t ↦ max g.a (min g.b t) :=
    fun s t h ↦ max_le_max le_rfl (min_le_min le_rfl h)
  refine martingale_of_condExp_sub_eq_zero (fun t ↦ ?_) (fun t ↦ ?_) fun s t hst ↦ ?_
  · refine Measurable.stronglyMeasurable ?_
    rcases le_total g.a t with h | h
    · have he : Measurable[ℱ t] g.e := g.measurable_e.mono (ℱ.mono h) le_rfl
      have hb : Measurable[ℱ t] (B (min g.b t)) :=
        (hB.adapted _).mono (ℱ.mono (min_le_right _ _)) le_rfl
      have ha : Measurable[ℱ t] (B (min g.a t)) :=
        (hB.adapted _).mono (ℱ.mono (min_le_right _ _)) le_rfl
      exact he.mul (hb.sub ha)
    · have h0 : g.integralProcess B t = 0 := by
        funext ω
        rw [integralProcess, min_eq_right (h.trans g.a_le_b), min_eq_right h, sub_self,
          mul_zero, Pi.zero_apply]
      rw [h0]
      exact measurable_const
  · exact ((hB.memLp_inc _ _).integrable one_le_two).bdd_mul (c := C)
      g.measurable_e'.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)
  · have heq : g.integralProcess B t - g.integralProcess B s =
        g.e * (B (max g.a (min g.b t)) - B (max g.a (min g.b s))) := by
      rw [integralProcess_eq, integralProcess_eq]
      ring
    rw [heq]
    rcases le_total g.b s with hbs | hsb
    · have h1 : max g.a (min g.b s) = g.b := by
        rw [min_eq_left hbs, max_eq_right g.a_le_b]
      have h2 : max g.a (min g.b t) = g.b := by
        rw [min_eq_left (hbs.trans hst), max_eq_right g.a_le_b]
      rw [h1, h2, sub_self, mul_zero, condExp_zero]
    · have hu : s ≤ max g.a (min g.b s) := by
        rw [min_eq_right hsb]
        exact le_max_right _ _
      exact hB.condExp_mul_inc_eq_zero hu (hc_mono hst)
        (g.measurable_e.mono (ℱ.mono (le_max_left _ _)) le_rfl) hC

end ElementaryGen

/-- The **indefinite integral of an elementary process** `∑ c_g e_g 1_[a_g, b_g)`:
`t ↦ ∑ c_g e_g (B_{b_g ∧ t} - B_{a_g ∧ t})`, its Itô integral over `[0, t]`. -/
noncomputable def elementaryIntegralProcess (B : ℝ≥0 → Ω → ℝ) (φ : ElementaryGen ℱ S T →₀ ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  φ.sum fun g c ↦ c * g.integralProcess B t ω

/-- The indefinite integral of an elementary process is the corresponding combination of the
indefinite integrals of its generators. -/
theorem elementaryIntegralProcess_eq_sum (B : ℝ≥0 → Ω → ℝ) (φ : ElementaryGen ℱ S T →₀ ℝ) :
    elementaryIntegralProcess B φ = ∑ g ∈ φ.support, φ g • g.integralProcess B := by
  funext t ω
  simp [elementaryIntegralProcess, Finsupp.sum, Finset.sum_apply, smul_eq_mul]

/-- **The indefinite integral of an elementary process is a martingale** (Øksendal (3.2.2)). -/
theorem martingale_elementaryIntegralProcess (hB : IsFilteredPreBrownianReal B ℱ P)
    (φ : ElementaryGen ℱ S T →₀ ℝ) : Martingale (elementaryIntegralProcess B φ) ℱ P := by
  rw [elementaryIntegralProcess_eq_sum]
  exact Finset.sum_induction _ (fun X ↦ Martingale X ℱ P) (fun _ _ h1 h2 ↦ h1.add h2)
    (martingale_zero ℝ ℱ P) fun g _ ↦ (g.martingale_integralProcess hB).smul (φ g)

/-- The paths of the indefinite integral of an elementary process are continuous where those of
`B` are. -/
theorem continuous_elementaryIntegralProcess (φ : ElementaryGen ℱ S T →₀ ℝ) {ω : Ω}
    (hω : Continuous fun t ↦ B t ω) : Continuous fun t ↦ elementaryIntegralProcess B φ t ω := by
  unfold elementaryIntegralProcess Finsupp.sum
  exact continuous_finsetSum _ fun g _ ↦ continuous_const.mul (g.continuous_integralProcess hω)

/-- From time `T` on, the indefinite integral of an elementary process is its integral (3.1.10)
`∑ c_g e_g (B_{b_g} - B_{a_g})`. -/
theorem elementaryIntegralProcess_of_le (B : ℝ≥0 → Ω → ℝ) (φ : ElementaryGen ℱ S T →₀ ℝ)
    {t : ℝ≥0} (ht : T ≤ t) :
    elementaryIntegralProcess B φ t =
      fun ω ↦ φ.sum fun g c ↦ c * (g.e ω * (B g.b ω - B g.a ω)) := by
  funext ω
  unfold elementaryIntegralProcess
  simp only [ElementaryGen.integralProcess_of_le _ _ ht]

end AnalysisBase.Stochastic
