/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.ExistenceMFGGreenBV
import Papers.GomesRicciardi2026.JoinedDual
import AnalysisBase.BoundedVariation.SingularPartPairing

/-!
# `teo:ex_mfg`: the clipped source is admissible (packet P12, E20; paper 2144–2152)

Record: `docs/proposals/GR-EXISTENCE-MFG.md`. No new definition.

For `(u,α) ∈ 𝒦` write `A = -u_t^{ac} + H(x,∇u)`. The paper replaces `α` by
`α̃ = A ∨ f(·,0)` and says "the inequality also holds in the sense of distributions as in
`eq:distribution`. Hence `(u,α̃) ∈ 𝒦`" (2150). `hj_clip` proves the distributional inequality for
any source `α̃ ≥ A`: with the Green formula in time against the tests of the class `C^{1,0}`
(`green_time_testTimeC1`) it is `-∫ φ dτ + ∫ H φ ≤ ∫ φ (A) ...` with `∫ φ dτ ≥ ∫ φ u_t^{ac}`
because the singular part of `u_t` is nonnegative (`ae_form_of_hj`), `φ ≥ 0`, and
`u(T) ≤ u_T`.
`RelaxedData.withAlpha` is the datum with the source replaced; `withAlpha_admissible` is the
membership in `𝒦`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026
open scoped ContDiff

namespace GomesRicciardiChallenge

section Clip

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- The datum `d` with the source replaced by `α'`. -/
def RelaxedData.withAlpha (d : RelaxedData N) (α' : SpaceTime N → ℝ) : RelaxedData N :=
  { d with α := α' }

/-- **The distributional inequality for a larger source** (`2150`, `E20`). -/
theorem hj_clip (hT : 0 < T) (hq : 1 < q) {d : RelaxedData N}
    (hd : d.IsAdmissible a b T H uT q r)
    (hH : Integrable (fun z => H z.2 (d.g z)) (cylMeasure a b T))
    {α' : SpaceTime N → ℝ} (hα' : MemLp α' (ENNReal.ofReal (conjExp q)) (cylMeasure a b T))
    (hge : ∀ᵐ z ∂(cylMeasure a b T), -(timeDerivAC d.τ z) + H z.2 (d.g z) ≤ α' z)
    (huT : Integrable uT (boxMeasure a b)) :
    ∀ φ : TestTimeC1 N, (∀ z, 0 ≤ φ.toFun z) →
      Integrable (fun z => H z.2 (d.g z) * φ.toFun z) (cylMeasure a b T) ∧
      (∫ z, (d.v z * φ.dt z + H z.2 (d.g z) * φ.toFun z) ∂(cylMeasure a b T)) ≤
        (∫ z, α' z * φ.toFun z ∂(cylMeasure a b T))
          + ∫ x, uT x * φ.toFun (T, x) ∂(boxMeasure a b) := by
  classical
  intro φ hφ0
  set μ := cylMeasure a b T with hμ
  have hHφ := (hd.hj φ hφ0).1
  refine ⟨hHφ, ?_⟩
  obtain ⟨hs, -⟩ := ae_form_of_hj hT hq hd hH
  have hv := hd.bv
  have hbv := hv.toHasBoxBV
  have hτvar : d.τ.variation (cylinder a b T)ᶜ = 0 := hbv.variation_compl_eq_zero
  -- the Green formula
  have hG := green_time_testTimeC1 hT hv φ
  obtain ⟨δ, hδ, hφδ⟩ := φ.vanishes_near_zero
  have hZ : (∫ x, d.u0 x * φ.toFun (0, x) ∂(boxMeasure a b)) = 0 := by
    have : ∀ x, φ.toFun (0, x) = 0 := fun x => hφδ 0 hδ.le x
    simp [this]
  rw [hZ, sub_zero] at hG
  -- the pairing with `τ` from below
  obtain ⟨Cφ, hCφ⟩ := (isCompact_closedCylinder a b T).exists_bound_of_continuousOn
    φ.continuous.continuousOn
  set Cφ' : ℝ := max Cφ 0 with hCφ'
  set φ' : SpaceTime N → ℝ := (cylinder a b T).indicator φ.toFun with hφ'
  have hφ'm : Measurable φ' := φ.continuous.measurable.indicator (measurableSet_cylinder a b T)
  have hφ'0 : ∀ z, 0 ≤ φ' z := fun z => by
    by_cases hz : z ∈ cylinder a b T
    · simp [hφ', hz, hφ0 z]
    · simp [hφ', hz]
  have hφ'C : ∀ z, φ' z ≤ Cφ' := fun z => by
    by_cases hz : z ∈ cylinder a b T
    · simp only [hφ', indicator_of_mem hz]
      have h1 : ‖φ.toFun z‖ ≤ Cφ := hCφ z (cylinder_subset_closedCylinder a b T hz)
      rw [Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
    · simp only [hφ', indicator_of_notMem hz]; exact le_max_right _ _
  have hlow := AnalysisBase.BoundedVariation.integral_mul_rnDeriv_le_of_nonneg_singularPart
    (volume : Measure (SpaceTime N)) d.τ hs hφ'm hφ'0 hφ'C
  have hae : ∀ᵐ z ∂d.τ.variation, z ∈ cylinder a b T := by
    rw [ae_iff]; exact hτvar
  have hcongr : ∫ᵛ z, φ' z ∂•d.τ = ∫ᵛ z, φ.toFun z ∂•d.τ := by
    refine VectorMeasure.integral_congr_ae ?_
    filter_upwards [hae] with z hz
    simp [hφ', hz]
  have hIS : integralSigned d.τ φ.toFun = ∫ᵛ z, φ.toFun z ∂•d.τ :=
    integralSigned_eq_integral d.τ hv.carried φ.continuous
  have hP : (∫ z, φ' z * d.τ.rnDeriv volume z ∂(volume : Measure (SpaceTime N))) =
      ∫ z, φ.toFun z * timeDerivAC d.τ z ∂μ := by
    have : (fun z => φ' z * d.τ.rnDeriv volume z) =
        (cylinder a b T).indicator (fun z => φ.toFun z * timeDerivAC d.τ z) := by
      funext z
      by_cases hz : z ∈ cylinder a b T <;> simp [hφ', hz, timeDerivAC]
    rw [this, hμ, integral_indicator (measurableSet_cylinder a b T)]
  rw [hP, hcongr, ← hIS] at hlow
  -- integrability
  have hρI : Integrable (timeDerivAC d.τ) μ :=
    (SignedMeasure.integrable_rnDeriv d.τ volume).restrict
  have hφρ : Integrable (fun z => φ.toFun z * timeDerivAC d.τ z) μ := by
    have := integrable_mul_toFun hρI φ (a := a) (b := b) (T := T)
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp [mul_comm]
  have hα'I : Integrable α' μ := hα'.integrable (by
    have := one_lt_conjExp hq
    exact ENNReal.one_le_ofReal.mpr this.le)
  have hα'φ : Integrable (fun z => α' z * φ.toFun z) μ := integrable_mul_toFun hα'I φ
  have hvφ : Integrable (fun z => d.v z * φ.dt z) μ := integrable_mul_dt hv.integrable_u φ
  have hE : Integrable (fun x => d.uEnd x * φ.toFun (T, x)) (boxMeasure a b) :=
    integrable_mul_terminal hT.le hv.integrable_uEnd φ
  have hE' : Integrable (fun x => uT x * φ.toFun (T, x)) (boxMeasure a b) :=
    integrable_mul_terminal hT.le huT φ
  -- the terminal term
  have hterm : (∫ x, d.uEnd x * φ.toFun (T, x) ∂(boxMeasure a b)) ≤
      ∫ x, uT x * φ.toFun (T, x) ∂(boxMeasure a b) := by
    refine integral_mono_ae hE hE' ?_
    filter_upwards [hd.terminal, ae_boxOpen a b] with x h1 hx
    exact mul_le_mul_of_nonneg_right h1 (hφ0 _)
  -- the bulk term
  have hbulk : (∫ z, (H z.2 (d.g z) * φ.toFun z - φ.toFun z * timeDerivAC d.τ z) ∂μ) ≤
      ∫ z, α' z * φ.toFun z ∂μ := by
    refine integral_mono_ae (hHφ.sub hφρ) hα'φ ?_
    filter_upwards [hge] with z hz
    have := mul_le_mul_of_nonneg_left hz (hφ0 z)
    nlinarith
  rw [integral_add hvφ hHφ, hG]
  rw [integral_sub hHφ hφρ] at hbulk
  linarith

/-- **Membership of the clipped datum in `𝒦`** (2150). -/
theorem withAlpha_admissible (hT : 0 < T) (hq : 1 < q) {d : RelaxedData N}
    (hd : d.IsAdmissible a b T H uT q r)
    (hH : Integrable (fun z => H z.2 (d.g z)) (cylMeasure a b T))
    {α' : SpaceTime N → ℝ} (hα' : MemLp α' (ENNReal.ofReal (conjExp q)) (cylMeasure a b T))
    (hge : ∀ᵐ z ∂(cylMeasure a b T), -(timeDerivAC d.τ z) + H z.2 (d.g z) ≤ α' z)
    (huT : Integrable uT (boxMeasure a b)) :
    (d.withAlpha α').IsAdmissible a b T H uT q r where
  bv := hd.bv
  alpha_mem := hα'
  grad_mem := hd.grad_mem
  hj := hj_clip hT hq hd hH hα' hge huT
  terminal := hd.terminal

end Clip

end GomesRicciardiChallenge
end
