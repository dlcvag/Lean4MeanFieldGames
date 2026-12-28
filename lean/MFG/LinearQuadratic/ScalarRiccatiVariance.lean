/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.LinearQuadratic.ScalarRiccati

/-!
# The variance equation attached to the scalar Riccati equation

With `P = scalarRiccati θ T` the solution of `P' = P² - θ`, `P(T) = 0`
(`MFG.LinearQuadratic.ScalarRiccati`), the variance equation
`Σ' = 2 ν d - 2 P Σ`, `Σ(0) = Σ₀` is the scalar case of the Lyapunov ODE that `docs/LQ_PLAN.md`
(groups LQ4 and LQ6) plans in matrix form. Its solution is
`Σ(t) = Φ(0, t)² Σ₀ + 2 ν d ∫₀ᵗ Φ(s, t)² ds` with `Φ` the integrating factor of `P`.

## Main results

* `MFG.LinearQuadratic.hasDerivAt_scalarRiccatiVariance`,
  `MFG.LinearQuadratic.scalarRiccatiVariance_unique`: the formula solves the equation, and
  uniquely.
* `MFG.LinearQuadratic.scalarRiccatiVariance_of_pos`, `scalarRiccatiVariance_zero_theta`,
  `scalarRiccatiVariance_of_neg`: closed forms in the three regimes `θ > 0`, `θ = 0`, `θ < 0`.
* `MFG.LinearQuadratic.scalarRiccatiVariance_nonneg`, `scalarRiccatiVariance_pos`: sign.
* `MFG.LinearQuadratic.hasDerivAt_scalarRiccatiVarianceDeriv₂`: the third-order equation
  `Σ⁽³⁾ = 4 θ Σ'`, with terminal values `Σ'(T) = 2 ν d`, `Σ''(T) = 2 θ Σ(T)`.
* The last section restates the results for an arbitrary solution of the two terminal-value
  problems, with no reference to the explicit formulas.
-/

noncomputable section

open MeasureTheory Filter Set

namespace MFG.LinearQuadratic

/-! ### The explicit variance and its first-order equation -/

/-- Explicit variance trajectory:
$\Sigma(t) = \Phi(0, t)^2 \Sigma_0 + 2\nu d \int_0^t \Phi(s, t)^2\,ds$. -/
def scalarRiccatiVariance (θ T ν : ℝ) (d : ℕ) (σ₀ t : ℝ) : ℝ :=
  scalarRiccatiFactor θ T 0 t ^ 2 * σ₀ +
    2 * ν * d * ∫ s in (0 : ℝ)..t, scalarRiccatiFactor θ T s t ^ 2

/-- Initial value $\Sigma(0) = \Sigma_0$. -/
@[simp]
theorem scalarRiccatiVariance_zero (θ T ν : ℝ) (d : ℕ) (σ₀ : ℝ) :
    scalarRiccatiVariance θ T ν d σ₀ 0 = σ₀ := by
  simp [scalarRiccatiVariance]

lemma scalarRiccatiVariance_factor_open {θ T ν : ℝ} (d : ℕ) (σ₀ : ℝ) {t : ℝ}
    (hT : RiccatiAdmissible θ T) (ht : θ < 0 → t ∈ riccatiTanSet θ T) :
    scalarRiccatiVariance θ T ν d σ₀ t =
      scalarRiccatiFactor θ T 0 t ^ 2 *
        (σ₀ + 2 * ν * d * ∫ s in (0 : ℝ)..t, (scalarRiccatiFactor θ T 0 s)⁻¹ ^ 2) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.1.le⟩
  have h0_neg : θ < 0 → (0 : ℝ) ∈ riccatiTanSet θ T := fun hθ ↦ Icc_subset_riccatiTanSet hT hθ h0
  have heq : Set.EqOn (fun s ↦ scalarRiccatiFactor θ T s t ^ 2)
      (fun s ↦ scalarRiccatiFactor θ T 0 t ^ 2 * (scalarRiccatiFactor θ T 0 s)⁻¹ ^ 2) (Set.uIcc 0 t)
          := by
    intro s hs
    have hs_neg : θ < 0 → s ∈ riccatiTanSet θ T := fun hθ ↦
      (convex_riccatiTanSet θ T).ordConnected.uIcc_subset (h0_neg hθ) (ht hθ) hs
    have hmul := scalarRiccatiFactor_mul_open h0_neg hs_neg ht
    have hpos : scalarRiccatiFactor θ T 0 s ≠ 0 := (scalarRiccatiFactor_pos θ T 0 s).ne'
    have hst : scalarRiccatiFactor θ T s t = scalarRiccatiFactor θ T 0 t *
        (scalarRiccatiFactor θ T 0 s)⁻¹ := by
      rw [← hmul]
      field_simp [hpos]
    dsimp only
    rw [hst]
    ring
  rw [scalarRiccatiVariance, intervalIntegral.integral_congr heq,
      intervalIntegral.integral_const_mul]
  ring

/-- Factored integral representation of `scalarRiccatiVariance` on `[0, T]`:
$\Sigma(t) = \Phi(0, t)^2 \bigl(\Sigma_0 + 2\nu d \int_0^t \Phi(0, s)^{-2}\,ds\bigr)$. -/
theorem scalarRiccatiVariance_factor {θ T ν : ℝ} (d : ℕ) (σ₀ : ℝ) {t : ℝ}
    (hT : RiccatiAdmissible θ T) (ht : t ∈ Set.Icc 0 T) :
    scalarRiccatiVariance θ T ν d σ₀ t =
      scalarRiccatiFactor θ T 0 t ^ 2 *
        (σ₀ + 2 * ν * d * ∫ s in (0 : ℝ)..t, (scalarRiccatiFactor θ T 0 s)⁻¹ ^ 2) :=
  scalarRiccatiVariance_factor_open d σ₀ hT (fun hθ ↦ Icc_subset_riccatiTanSet hT hθ ht)

lemma continuousOn_inv_scalarRiccatiFactor_sq_open {θ T : ℝ} (hT : RiccatiAdmissible θ T) :
    ∀ t : ℝ, (θ < 0 → t ∈ riccatiTanSet θ T) →
      ContinuousAt (fun s ↦ (scalarRiccatiFactor θ T 0 s)⁻¹ ^ 2) t := by
  intro t ht
  have h0 : θ < 0 → (0 : ℝ) ∈ riccatiTanSet θ T := fun hθ ↦
    Icc_subset_riccatiTanSet hT hθ ⟨le_rfl, hT.1.le⟩
  have hder := hasDerivAt_scalarRiccatiFactor_right_open h0 ht
  have hne : scalarRiccatiFactor θ T 0 t ≠ 0 := (scalarRiccatiFactor_pos θ T 0 t).ne'
  exact (hder.continuousAt.inv₀ hne).pow 2

/-- First-order ODE $\dot\Sigma(t) = 2\nu d - 2 P(t)\Sigma(t)$ on `[0, T]`. -/
theorem hasDerivAt_scalarRiccatiVariance {θ T : ℝ} (ν : ℝ) (d : ℕ) (σ₀ : ℝ) {t : ℝ}
    (hT : RiccatiAdmissible θ T) (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (scalarRiccatiVariance θ T ν d σ₀)
      (2 * ν * d - 2 * scalarRiccati θ T t * scalarRiccatiVariance θ T ν d σ₀ t) t := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.1.le⟩
  let g : ℝ → ℝ := fun r ↦
    scalarRiccatiFactor θ T 0 r ^ 2 *
      (σ₀ + 2 * ν * d * ∫ s in (0 : ℝ)..r, (scalarRiccatiFactor θ T 0 s)⁻¹ ^ 2)
  have heq : scalarRiccatiVariance θ T ν d σ₀ =ᶠ[nhds t] g := by
    by_cases h2 : θ < 0
    · filter_upwards [(isOpen_riccatiTanSet θ T).mem_nhds
        (Icc_subset_riccatiTanSet hT h2 ht)] with r hr
      exact scalarRiccatiVariance_factor_open d σ₀ hT (fun _ ↦ hr)
    · exact Filter.Eventually.of_forall fun r ↦
        scalarRiccatiVariance_factor_open d σ₀ hT (fun hθ ↦ absurd hθ h2)
  have h0_neg : θ < 0 → (0 : ℝ) ∈ riccatiTanSet θ T :=
    fun hθ ↦ Icc_subset_riccatiTanSet hT hθ h0_mem
  have ht_neg : θ < 0 → t ∈ riccatiTanSet θ T := fun hθ ↦ Icc_subset_riccatiTanSet hT hθ ht
  have hPhi : HasDerivAt (fun r ↦ scalarRiccatiFactor θ T 0 r)
      (-scalarRiccati θ T t * scalarRiccatiFactor θ T 0 t) t :=
    hasDerivAt_scalarRiccatiFactor_right hT h0_mem ht
  have hPhi2 : HasDerivAt (fun r ↦ scalarRiccatiFactor θ T 0 r ^ 2)
      (-2 * scalarRiccati θ T t * scalarRiccatiFactor θ T 0 t ^ 2) t := by
    refine (hPhi.pow 2).congr_deriv ?_
    ring
  have hInt : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, (scalarRiccatiFactor θ T 0 s)⁻¹ ^ 2)
      ((scalarRiccatiFactor θ T 0 t)⁻¹ ^ 2) t := by
    let gInv : ℝ → ℝ := fun s ↦ (scalarRiccatiFactor θ T 0 s)⁻¹ ^ 2
    have hcont : ContinuousOn gInv (Set.uIcc 0 t) :=
      fun s hs ↦ (continuousOn_inv_scalarRiccatiFactor_sq_open hT s
        (fun hθ ↦ (convex_riccatiTanSet θ T).ordConnected.uIcc_subset
          (h0_neg hθ) (ht_neg hθ) hs)).continuousWithinAt
    have hint : IntervalIntegrable gInv volume 0 t := hcont.intervalIntegrable
    let U : Set ℝ := if θ < 0 then riccatiTanSet θ T else Set.univ
    have hU_open : IsOpen U := by
      by_cases h2 : θ < 0
      · simp [U, h2, isOpen_riccatiTanSet]
      · simp [U, h2, isOpen_univ]
    have htU : t ∈ U := by
      by_cases h2 : θ < 0
      · simp [U, h2, ht_neg h2]
      · simp [U, h2]
    have hcontU : ContinuousOn gInv U := fun s hs ↦ by
      refine (continuousOn_inv_scalarRiccatiFactor_sq_open hT s ?_).continuousWithinAt
      intro hθ
      simpa [U, hθ] using hs
    have hcontAt : ContinuousAt gInv t := continuousOn_inv_scalarRiccatiFactor_sq_open hT t ht_neg
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hcontU.stronglyMeasurableAtFilter hU_open t htU) hcontAt
  have hFac : HasDerivAt
      (fun r ↦ σ₀ + 2 * ν * d * ∫ s in (0 : ℝ)..r, (scalarRiccatiFactor θ T 0 s)⁻¹ ^ 2)
      (2 * ν * d * (scalarRiccatiFactor θ T 0 t)⁻¹ ^ 2) t :=
    (hInt.const_mul (2 * ν * d)).const_add σ₀
  have hprod : HasDerivAt g
      (2 * ν * d - 2 * scalarRiccati θ T t * scalarRiccatiVariance θ T ν d σ₀ t) t := by
    refine (hPhi2.mul hFac).congr_deriv ?_
    have hne : scalarRiccatiFactor θ T 0 t ≠ 0 := (scalarRiccatiFactor_pos θ T 0 t).ne'
    have hEv := scalarRiccatiVariance_factor (ν := ν) d σ₀ hT ht
    rw [hEv]
    field_simp [hne]
    ring
  exact hprod.congr_of_eventuallyEq heq

/-- Uniqueness of the first-order variance ODE $\dot\Sigma = 2\nu d - 2 P \Sigma$ on `[0, T]`. -/
theorem scalarRiccatiVariance_unique {θ T ν : ℝ} {d : ℕ} {σ₀ : ℝ}
    (hT : RiccatiAdmissible θ T) {σ : ℝ → ℝ}
    (hσ₀ : σ 0 = σ₀)
    (hσ : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt σ (2 * ν * d - 2 * scalarRiccati θ T t * σ t) (Set.Icc 0 T) t) :
    Set.EqOn σ (scalarRiccatiVariance θ T ν d σ₀) (Set.Icc 0 T) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.1.le⟩
  let F : ℝ → ℝ := fun t ↦
    (σ t - scalarRiccatiVariance θ T ν d σ₀ t) * (scalarRiccatiFactor θ T 0 t)⁻¹ ^ 2
  have hF_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt F 0 (Set.Icc 0 T) t := by
    intro t ht
    have hdiff : HasDerivWithinAt (fun r ↦ σ r - scalarRiccatiVariance θ T ν d σ₀ r)
        (-2 * scalarRiccati θ T t * (σ t - scalarRiccatiVariance θ T ν d σ₀ t))
        (Set.Icc 0 T) t := by
      have hE := (hasDerivAt_scalarRiccatiVariance ν d σ₀ hT ht).hasDerivWithinAt (s := Set.Icc 0 T)
      refine ((hσ t ht).sub hE).congr_deriv ?_
      ring
    have hPhi := hasDerivAt_scalarRiccatiFactor_right hT h0_mem ht
    have hne : scalarRiccatiFactor θ T 0 t ≠ 0 := (scalarRiccatiFactor_pos θ T 0 t).ne'
    have hInvSq : HasDerivWithinAt (fun r ↦ (scalarRiccatiFactor θ T 0 r)⁻¹ ^ 2)
        (2 * scalarRiccati θ T t * (scalarRiccatiFactor θ T 0 t)⁻¹ ^ 2) (Set.Icc 0 T) t := by
      have h1 := ((hPhi.inv hne).pow 2).hasDerivWithinAt (s := Set.Icc 0 T)
      refine h1.congr_deriv ?_
      simp only [Pi.inv_apply]
      norm_num
      field_simp [hne]
    refine (hdiff.mul hInvSq).congr_deriv ?_
    ring
  intro t ht
  have hmvt := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hF_deriv
    (fun _ _ ↦ norm_zero.le) h0_mem ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
  have hF0 : F 0 = 0 := by simp [F, hσ₀]
  have hFt : F t = 0 := by rw [hmvt, hF0]
  have hpos : (scalarRiccatiFactor θ T 0 t)⁻¹ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (inv_ne_zero (scalarRiccatiFactor_pos θ T 0 t).ne')
  exact sub_eq_zero.mp ((mul_eq_zero.mp hFt).resolve_right hpos)

lemma tanh_sub_tanh {a b : ℝ} :
    Real.tanh a - Real.tanh b = Real.sinh (a - b) / (Real.cosh a * Real.cosh b) := by
  have ha : Real.cosh a ≠ 0 := (Real.cosh_pos a).ne'
  have hb : Real.cosh b ≠ 0 := (Real.cosh_pos b).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_sub]
  field_simp [ha, hb]

lemma tan_sub_tan {a b : ℝ} (ha : Real.cos a ≠ 0) (hb : Real.cos b ≠ 0) :
    Real.tan a - Real.tan b = Real.sin (a - b) / (Real.cos a * Real.cos b) := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]
  field_simp [ha, hb]

/-- Closed form for $\theta > 0$:
$\Sigma(t) = \Sigma_0 \frac{\cosh^2(\riccatiRate(T-t))}{\cosh^2(\riccatiRate T)} +
\frac{2\nu d}{\riccatiRate}\frac{\sinh(\riccatiRate t)\cosh(\riccatiRate(T-t))}{\cosh(\riccatiRate
T)}$. -/
theorem scalarRiccatiVariance_of_pos {θ : ℝ} (hθ : 0 < θ) (T ν : ℝ) (d : ℕ) (σ₀ t : ℝ) :
    scalarRiccatiVariance θ T ν d σ₀ t =
      σ₀ * (Real.cosh (riccatiRate θ * (T - t)) / Real.cosh (riccatiRate θ * T)) ^ 2 +
        (2 * ν * d / riccatiRate θ) *
          (Real.sinh (riccatiRate θ * t) * Real.cosh (riccatiRate θ * (T - t)) /
              Real.cosh (riccatiRate θ * T)) := by
  have hκ : 0 < riccatiRate θ := riccatiRate_pos_iff.mpr hθ.ne'
  have hfac0 : ∀ r : ℝ, scalarRiccatiFactor θ T 0 r =
      Real.cosh (riccatiRate θ * (T - r)) / Real.cosh (riccatiRate θ * T) := by
    intro r
    simpa [sub_zero] using scalarRiccatiFactor_of_pos hθ T 0 r
  have hint : ∫ s in (0 : ℝ)..t, (Real.cosh (riccatiRate θ * (T - s)))⁻¹ ^ 2 =
      (riccatiRate θ)⁻¹ * (Real.tanh (riccatiRate θ * T) - Real.tanh (riccatiRate θ * (T - t)))
          := by
    let F : ℝ → ℝ := fun s ↦ -(riccatiRate θ)⁻¹ * Real.tanh (riccatiRate θ * (T - s))
    have hF : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt F ((Real.cosh (riccatiRate θ * (T - s)))⁻¹ ^ 2) s := by
      intro s _
      have hlin : HasDerivAt (fun x ↦ riccatiRate θ * (T - x)) (-riccatiRate θ) s := by
        simpa using ((hasDerivAt_const s T).sub (hasDerivAt_id s)).const_mul (riccatiRate θ)
      have htanh :=
        ((hasDerivAt_tanh_aux (riccatiRate θ * (T - s))).comp s hlin).const_mul (-(riccatiRate θ)⁻¹)
      refine htanh.congr_deriv ?_
      have hne : riccatiRate θ ≠ 0 := hκ.ne'
      field_simp [hne]
    have hc : Continuous (fun s ↦ (Real.cosh (riccatiRate θ * (T - s)))⁻¹ ^ 2) :=
      ((Real.continuous_cosh.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).inv₀
        (fun s ↦ (Real.cosh_pos _).ne')).pow 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable 0 t)]
    dsimp [F]
    simp only [sub_zero]
    ring
  have hT_pos : 0 < Real.cosh (riccatiRate θ * T) := Real.cosh_pos _
  have heq : Set.EqOn (fun s ↦ scalarRiccatiFactor θ T s t ^ 2)
      (fun s ↦ (Real.cosh (riccatiRate θ * (T - t))) ^ 2 *
          (Real.cosh (riccatiRate θ * (T - s)))⁻¹ ^ 2)
      (Set.uIcc 0 t) := by
    intro s _
    dsimp only
    rw [scalarRiccatiFactor_of_pos hθ T s t]
    ring
  rw [scalarRiccatiVariance, hfac0 t, intervalIntegral.integral_congr heq,
    intervalIntegral.integral_const_mul, hint, tanh_sub_tanh]
  have hdiff : riccatiRate θ * T - riccatiRate θ * (T - t) = riccatiRate θ * t := by ring
  rw [hdiff]
  have hcT : Real.cosh (riccatiRate θ * T) ≠ 0 := hT_pos.ne'
  have hct : Real.cosh (riccatiRate θ * (T - t)) ≠ 0 := (Real.cosh_pos _).ne'
  have hκne : riccatiRate θ ≠ 0 := hκ.ne'
  field_simp [hcT, hct, hκne]

/-- Closed form for $\theta = 0$:
$\Sigma(t) = \Sigma_0 + 2\nu d\,t$. -/
theorem scalarRiccatiVariance_zero_theta (T ν : ℝ) (d : ℕ) (σ₀ t : ℝ) :
    scalarRiccatiVariance 0 T ν d σ₀ t = σ₀ + 2 * ν * d * t := by
  simp [scalarRiccatiVariance]

/-- Closed form for $\theta < 0$:
$\Sigma(t) = \Sigma_0 \frac{\cos^2(\riccatiRate(T-t))}{\cos^2(\riccatiRate T)} +
\frac{2\nu d}{\riccatiRate}\frac{\sin(\riccatiRate t)\cos(\riccatiRate(T-t))}{\cos(\riccatiRate
T)}$. -/
theorem scalarRiccatiVariance_of_neg {θ T : ℝ} (hT : RiccatiAdmissible θ T) (hθ : θ < 0)
    (ν : ℝ) (d : ℕ) (σ₀ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    scalarRiccatiVariance θ T ν d σ₀ t =
      σ₀ * (Real.cos (riccatiRate θ * (T - t)) / Real.cos (riccatiRate θ * T)) ^ 2 +
        (2 * ν * d / riccatiRate θ) *
          (Real.sin (riccatiRate θ * t) * Real.cos (riccatiRate θ * (T - t)) /
              Real.cos (riccatiRate θ * T)) := by
  have hκ : 0 < riccatiRate θ := riccatiRate_pos_iff.mpr hθ.ne
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.1.le⟩
  have hcosT : Real.cos (riccatiRate θ * T) ≠ 0 := by
    simpa [sub_zero] using (cos_riccatiRate_sub_pos hT hθ h0).ne'
  have hcost : Real.cos (riccatiRate θ * (T - t)) ≠ 0 := (cos_riccatiRate_sub_pos hT hθ ht).ne'
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc h0 ht
  have hint : ∫ s in (0 : ℝ)..t, (Real.cos (riccatiRate θ * (T - s)))⁻¹ ^ 2 =
      (riccatiRate θ)⁻¹ * (Real.tan (riccatiRate θ * T) - Real.tan (riccatiRate θ * (T - t))) := by
    let F : ℝ → ℝ := fun s ↦ -(riccatiRate θ)⁻¹ * Real.tan (riccatiRate θ * (T - s))
    have hF : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt F ((Real.cos (riccatiRate θ * (T - s)))⁻¹ ^ 2) s := by
      intro s hs
      have hs' : s ∈ Set.Icc 0 T := hsub hs
      have hcs : Real.cos (riccatiRate θ * (T - s)) ≠ 0 := (cos_riccatiRate_sub_pos hT hθ hs').ne'
      have hlin : HasDerivAt (fun x ↦ riccatiRate θ * (T - x)) (-riccatiRate θ) s := by
        simpa using ((hasDerivAt_const s T).sub (hasDerivAt_id s)).const_mul (riccatiRate θ)
      have htan := ((hasDerivAt_tan_local hcs).comp s hlin).const_mul (-(riccatiRate θ)⁻¹)
      refine htan.congr_deriv ?_
      have hne : riccatiRate θ ≠ 0 := hκ.ne'
      rw [one_div]
      field_simp [hne]
    have hcont : ContinuousOn (fun s ↦ (Real.cos (riccatiRate θ * (T - s)))⁻¹ ^ 2) (Set.uIcc 0 t)
        := by
      refine ((Real.continuous_cos.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.inv₀
        (fun s hs ↦ (cos_riccatiRate_sub_pos hT hθ (hsub hs)).ne')).pow 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
    dsimp [F]
    simp only [sub_zero]
    ring
  have heq : Set.EqOn (fun s ↦ scalarRiccatiFactor θ T s t ^ 2)
      (fun s ↦ (Real.cos (riccatiRate θ * (T - t))) ^ 2 *
          (Real.cos (riccatiRate θ * (T - s)))⁻¹ ^ 2)
      (Set.uIcc 0 t) := by
    intro s hs
    dsimp only
    rw [scalarRiccatiFactor_of_neg hT hθ (hsub hs) ht]
    ring
  have hfac0t : scalarRiccatiFactor θ T 0 t =
      Real.cos (riccatiRate θ * (T - t)) / Real.cos (riccatiRate θ * T) := by
    simpa [sub_zero] using scalarRiccatiFactor_of_neg hT hθ h0 ht
  rw [scalarRiccatiVariance, hfac0t, intervalIntegral.integral_congr heq,
    intervalIntegral.integral_const_mul, hint, tan_sub_tan hcosT hcost]
  have hdiff : riccatiRate θ * T - riccatiRate θ * (T - t) = riccatiRate θ * t := by ring
  rw [hdiff]
  have hκne : riccatiRate θ ≠ 0 := hκ.ne'
  field_simp [hcosT, hcost, hκne]

/-- Nonnegativity of `scalarRiccatiVariance` on `[0, T]` when `0 ≤ ν`, `0 ≤ σ₀`. -/
theorem scalarRiccatiVariance_nonneg {θ T ν : ℝ} (hT : RiccatiAdmissible θ T) (hν : 0 ≤ ν)
    (d : ℕ) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    0 ≤ scalarRiccatiVariance θ T ν d σ₀ t := by
  rw [scalarRiccatiVariance_factor d σ₀ hT ht]
  refine mul_nonneg (sq_nonneg _) (add_nonneg hσ₀ ?_)
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg ht.1 fun s _ ↦ sq_nonneg _

/-- Strict positivity of `scalarRiccatiVariance` on `(0, T]` when `0 < ν`, `0 < d`, `0 ≤ σ₀`. -/
theorem scalarRiccatiVariance_pos {θ T ν : ℝ} (hT : RiccatiAdmissible θ T) (hν : 0 < ν)
    {d : ℕ} (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    0 < scalarRiccatiVariance θ T ν d σ₀ t := by
  rw [scalarRiccatiVariance_factor d σ₀ hT ⟨ht.1.le, ht.2⟩]
  have hfac_pos : 0 < scalarRiccatiFactor θ T 0 t ^ 2 := pow_pos (scalarRiccatiFactor_pos θ T 0 t) 2
  have hcont : ContinuousOn (fun s ↦ (scalarRiccatiFactor θ T 0 s)⁻¹ ^ 2) (Set.Icc 0 t) :=
    fun s hs ↦ (continuousOn_inv_scalarRiccatiFactor_sq_open hT s
      (fun hθ ↦ Icc_subset_riccatiTanSet hT hθ ⟨hs.1, hs.2.trans ht.2⟩)).continuousWithinAt
  have hint_pos : 0 < ∫ s in (0 : ℝ)..t, (scalarRiccatiFactor θ T 0 s)⁻¹ ^ 2 := by
    refine intervalIntegral.integral_pos ht.1 hcont (fun s _ ↦ sq_nonneg _) ?_
    exact ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.1]⟩,
      pow_pos (inv_pos.mpr (scalarRiccatiFactor_pos θ T 0 (t / 2))) 2⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hterm : 0 < 2 * ν * (d : ℝ) * ∫ s in (0 : ℝ)..t, (scalarRiccatiFactor θ T 0 s)⁻¹ ^ 2 := by
    positivity
  exact mul_pos hfac_pos (by linarith)

/-! ### Higher-order and closed variance ODEs -/

/-- First derivative formula $\dot\Sigma(t) = 2\nu d - 2 P(t)\Sigma(t)$. -/
def scalarRiccatiVarianceDeriv (θ T ν : ℝ) (d : ℕ) (σ₀ t : ℝ) : ℝ :=
  2 * ν * d - 2 * scalarRiccati θ T t * scalarRiccatiVariance θ T ν d σ₀ t

/-- Second derivative formula $\ddot\Sigma(t) = 2(P(t)^2 + \theta)\Sigma(t) - 4\nu d P(t)$. -/
def scalarRiccatiVarianceDeriv₂ (θ T ν : ℝ) (d : ℕ) (σ₀ t : ℝ) : ℝ :=
  2 * (scalarRiccati θ T t ^ 2 + θ) * scalarRiccatiVariance θ T ν d σ₀ t - 4 * ν * d *
      scalarRiccati θ T t

/-- `HasDerivAt` for `scalarRiccatiVariance` matching `scalarRiccatiVarianceDeriv`. -/
theorem hasDerivAt_scalarRiccatiVariance_eq_deriv {θ T : ℝ} (ν : ℝ) (d : ℕ) (σ₀ : ℝ) {t : ℝ}
    (hT : RiccatiAdmissible θ T) (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (scalarRiccatiVariance θ T ν d σ₀) (scalarRiccatiVarianceDeriv θ T ν d σ₀ t) t :=
  hasDerivAt_scalarRiccatiVariance ν d σ₀ hT ht

/-- `HasDerivAt` for `scalarRiccatiVarianceDeriv` matching `scalarRiccatiVarianceDeriv₂`. -/
theorem hasDerivAt_scalarRiccatiVarianceDeriv {θ T : ℝ} (ν : ℝ) (d : ℕ) (σ₀ : ℝ) {t : ℝ}
    (hT : RiccatiAdmissible θ T) (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (scalarRiccatiVarianceDeriv θ T ν d σ₀)
      (scalarRiccatiVarianceDeriv₂ θ T ν d σ₀ t) t := by
  have hP := hasDerivAt_scalarRiccati hT ht
  have hS := hasDerivAt_scalarRiccatiVariance ν d σ₀ hT ht
  have hmul := (hP.const_mul 2).mul hS
  have hsub := (hasDerivAt_const t (2 * ν * (d : ℝ))).sub hmul
  refine hsub.congr_deriv ?_
  dsimp [scalarRiccatiVarianceDeriv₂]
  ring

/-- Third-order ODE $\dddot\Sigma(t) - 4\theta\,\dot\Sigma(t) = 0$ on `[0, T]`. -/
theorem hasDerivAt_scalarRiccatiVarianceDeriv₂ {θ T : ℝ} (ν : ℝ) (d : ℕ) (σ₀ : ℝ) {t : ℝ}
    (hT : RiccatiAdmissible θ T) (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (scalarRiccatiVarianceDeriv₂ θ T ν d σ₀)
      (4 * θ * scalarRiccatiVarianceDeriv θ T ν d σ₀ t) t := by
  have hP := hasDerivAt_scalarRiccati hT ht
  have hS := hasDerivAt_scalarRiccatiVariance ν d σ₀ hT ht
  have hcoef : HasDerivAt (fun r ↦ 2 * (scalarRiccati θ T r ^ 2 + θ))
      (4 * scalarRiccati θ T t * (scalarRiccati θ T t ^ 2 - θ)) t := by
    have h1 := ((hP.pow 2).add_const θ).const_mul 2
    refine h1.congr_deriv ?_
    ring
  have hterm1 := hcoef.mul hS
  have hterm2 := hP.const_mul (4 * ν * (d : ℝ))
  refine (hterm1.sub hterm2).congr_deriv ?_
  dsimp [scalarRiccatiVarianceDeriv]
  ring

/-- Third-order ODE residual $\dddot\Sigma(t) - 4\theta\,\dot\Sigma(t) = 0$ on `[0, T]`. -/
theorem scalarRiccatiVariance_third_order_ode {θ T ν : ℝ} (d : ℕ) (σ₀ : ℝ) {t : ℝ}
    (hT : RiccatiAdmissible θ T) (ht : t ∈ Set.Icc 0 T) :
    deriv (scalarRiccatiVarianceDeriv₂ θ T ν d σ₀) t -
      4 * θ * scalarRiccatiVarianceDeriv θ T ν d σ₀ t = 0 := by
  rw [(hasDerivAt_scalarRiccatiVarianceDeriv₂ ν d σ₀ hT ht).deriv]
  ring

/-- Terminal slope $\dot\Sigma(T) = 2\nu d$. -/
@[simp]
theorem scalarRiccatiVarianceDeriv_terminal (θ T ν : ℝ) (d : ℕ) (σ₀ : ℝ) :
    scalarRiccatiVarianceDeriv θ T ν d σ₀ T = 2 * ν * d := by
  simp [scalarRiccatiVarianceDeriv]

/-- Terminal curvature $\ddot\Sigma(T) = 2\theta\,\Sigma(T)$. -/
@[simp]
theorem scalarRiccatiVarianceDeriv₂_terminal (θ T ν : ℝ) (d : ℕ) (σ₀ : ℝ) :
    scalarRiccatiVarianceDeriv₂ θ T ν d σ₀ T =
      2 * θ * scalarRiccatiVariance θ T ν d σ₀ T := by
  simp [scalarRiccatiVarianceDeriv₂]

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `scalarRiccatiVariance` on `[0, T]`. -/
theorem contDiffOn_scalarRiccatiVariance {θ T ν : ℝ} (hT : RiccatiAdmissible θ T)
    (d : ℕ) (σ₀ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (scalarRiccatiVariance θ T ν d σ₀) (Set.Icc 0 T) := by
  by_cases h1 : 0 < θ
  · have heq : scalarRiccatiVariance θ T ν d σ₀ = fun t ↦
        σ₀ * (Real.cosh (riccatiRate θ * (T - t)) / Real.cosh (riccatiRate θ * T)) ^ 2 +
          (2 * ν * d / riccatiRate θ) *
            (Real.sinh (riccatiRate θ * t) * Real.cosh (riccatiRate θ * (T - t)) /
              Real.cosh (riccatiRate θ * T)) := by
      ext t; exact scalarRiccatiVariance_of_pos h1 T ν d σ₀ t
    rw [heq]
    refine ContDiff.contDiffOn ?_
    have hch : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ Real.cosh (riccatiRate θ * (T - t))) :=
      Real.contDiff_cosh.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
    have hsh : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ Real.sinh (riccatiRate θ * t)) :=
      Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)
    exact (contDiff_const.mul ((hch.div_const _).pow 2)).add
      (contDiff_const.mul ((hsh.mul hch).div_const _))
  · by_cases h2 : θ < 0
    · refine ContDiffOn.congr ?_ (fun t ht ↦ scalarRiccatiVariance_of_neg hT h2 ν d σ₀ ht)
      have hcs : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ Real.cos (riccatiRate θ * (T - t))) :=
        Real.contDiff_cos.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
      have hsn : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ Real.sin (riccatiRate θ * t)) :=
        Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
      exact ((contDiff_const.mul ((hcs.div_const _).pow 2)).add
        (contDiff_const.mul ((hsn.mul hcs).div_const _))).contDiffOn
    · have h0 : θ = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      subst h0
      have heq : scalarRiccatiVariance 0 T ν d σ₀ = fun t ↦ σ₀ + 2 * ν * d * t := by
        ext t; exact scalarRiccatiVariance_zero_theta T ν d σ₀ t
      rw [heq]
      exact (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn

/-- Recovery of `scalarRiccati` via $P = (2\nu d - \dot\Sigma) / (2\Sigma)$ on `(0, T]`. -/
theorem scalarRiccati_eq_of_scalarRiccatiVariance {θ T ν : ℝ} (hT : RiccatiAdmissible θ T)
    (hν : 0 < ν) {d : ℕ} (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    scalarRiccati θ T t =
      (2 * ν * d - scalarRiccatiVarianceDeriv θ T ν d σ₀ t) /
        (2 * scalarRiccatiVariance θ T ν d σ₀ t) := by
  have hpos : scalarRiccatiVariance θ T ν d σ₀ t ≠ 0 :=
    (scalarRiccatiVariance_pos hT hν hd hσ₀ ht).ne'
  dsimp [scalarRiccatiVarianceDeriv]
  field_simp [hpos]
  ring

/-- Closed nonlinear second-order ODE:
$\ddot\Sigma = 2\theta\Sigma + \frac{\dot\Sigma^2}{2\Sigma} - \frac{2\nu^2 d^2}{\Sigma}$
for $t \in (0, T]$. -/
theorem scalarRiccatiVariance_closed_second_order_ode {θ T ν : ℝ} (hT : RiccatiAdmissible θ T)
    (hν : 0 < ν) {d : ℕ} (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    scalarRiccatiVarianceDeriv₂ θ T ν d σ₀ t =
      2 * θ * scalarRiccatiVariance θ T ν d σ₀ t +
        scalarRiccatiVarianceDeriv θ T ν d σ₀ t ^ 2 / (2 * scalarRiccatiVariance θ T ν d σ₀ t) -
        2 * ν ^ 2 * (d : ℝ) ^ 2 / scalarRiccatiVariance θ T ν d σ₀ t := by
  have hpos : scalarRiccatiVariance θ T ν d σ₀ t ≠ 0 :=
    (scalarRiccatiVariance_pos hT hν hd hσ₀ ht).ne'
  dsimp [scalarRiccatiVarianceDeriv, scalarRiccatiVarianceDeriv₂]
  field_simp [hpos]
  ring

/-- Continuous-extension identity:
$(\dot\Sigma^2 - 4\nu^2 d^2) / (2\Sigma) = 2 P^2 \Sigma - 4\nu d P$ on $(0, T]$. -/
theorem scalarRiccatiVariance_closed_ode_cont_ext {θ T ν : ℝ} (hT : RiccatiAdmissible θ T)
    (hν : 0 < ν) {d : ℕ} (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    (scalarRiccatiVarianceDeriv θ T ν d σ₀ t ^ 2 - 4 * ν ^ 2 * (d : ℝ) ^ 2) /
        (2 * scalarRiccatiVariance θ T ν d σ₀ t) =
      2 * scalarRiccati θ T t ^ 2 * scalarRiccatiVariance θ T ν d σ₀ t -
        4 * ν * d * scalarRiccati θ T t := by
  have hpos : scalarRiccatiVariance θ T ν d σ₀ t ≠ 0 :=
    (scalarRiccatiVariance_pos hT hν hd hσ₀ ht).ne'
  dsimp [scalarRiccatiVarianceDeriv]
  field_simp [hpos]
  ring

/-! ### Results for an arbitrary solution of the differential equations -/

section Solutions

open scoped ContDiff

lemma riccatiAdmissible_of_hyp {θ T : ℝ} (hT : 0 < T)
    (hκ : θ < 0 → Real.sqrt |θ| * T < Real.pi / 2) : RiccatiAdmissible θ T :=
  ⟨hT, hκ⟩

lemma riccatiAdmissible_of_nonneg {θ T : ℝ} (hθ : 0 ≤ θ) (hT : 0 < T) :
    RiccatiAdmissible θ T :=
  ⟨hT, fun h ↦ absurd h (not_lt.mpr hθ)⟩

lemma riccatiRate_of_pos {θ : ℝ} (hθ : 0 < θ) : riccatiRate θ = Real.sqrt θ := by
  simp [riccatiRate, abs_of_pos hθ]

lemma riccatiRate_of_neg {θ : ℝ} (hθ : θ < 0) : riccatiRate θ = Real.sqrt (-θ) := by
  simp [riccatiRate, abs_of_neg hθ]

lemma scalarRiccatiVariance_eq_of_solution {θ T ν σ₀ : ℝ} {d : ℕ}
    (hT : RiccatiAdmissible θ T) {P σ : ℝ → ℝ}
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Icc 0 T) t) (hPT : P T = 0)
    (hσ₀ : σ 0 = σ₀)
    (hσ : ∀ t ∈ Icc 0 T, HasDerivWithinAt σ (2 * ν * d - 2 * P t * σ t) (Icc 0 T) t) :
    EqOn σ (scalarRiccatiVariance θ T ν d σ₀) (Icc 0 T) := by
  have hPe := scalarRiccati_unique hT hP hPT
  refine scalarRiccatiVariance_unique hT hσ₀ fun t ht ↦ ?_
  have h := hσ t ht
  rwa [hPe ht] at h

/-- The terminal-value problem `P' = P² - θ`, `P(T) = 0` has a smooth solution on `[0, T]`, and
any solution agrees with it. -/
theorem scalar_riccati_exists_unique {θ T : ℝ} (hT : 0 < T)
    (hκ : θ < 0 → Real.sqrt |θ| * T < Real.pi / 2) :
    ∃ P : ℝ → ℝ, ContDiffOn ℝ ∞ P (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Icc 0 T) t) ∧ P T = 0 ∧
      ∀ Q : ℝ → ℝ, (∀ t ∈ Icc 0 T, HasDerivWithinAt Q (Q t ^ 2 - θ) (Icc 0 T) t) →
        Q T = 0 → EqOn Q P (Icc 0 T) := by
  have hA := riccatiAdmissible_of_hyp hT hκ
  exact ⟨scalarRiccati θ T, contDiffOn_scalarRiccati hA,
    fun t ht ↦ (hasDerivAt_scalarRiccati hA ht).hasDerivWithinAt, scalarRiccati_terminal θ T,
    fun Q hQ hQT ↦ scalarRiccati_unique hA hQ hQT⟩

/-- For `θ > 0`, the solution is `√θ tanh (√θ (T - t))`, nonnegative, below `√θ`, and positive
before `T`. -/
theorem scalar_riccati_of_pos {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) {Q : ℝ → ℝ}
    (hQ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Q (Q t ^ 2 - θ) (Icc 0 T) t) (hQT : Q T = 0) :
    ∀ t ∈ Icc 0 T, Q t = Real.sqrt θ * Real.tanh (Real.sqrt θ * (T - t)) ∧ 0 ≤ Q t ∧
      Q t < Real.sqrt θ ∧ (t < T → 0 < Q t) := by
  intro t ht
  have hA := riccatiAdmissible_of_nonneg hθ.le hT
  have hQe : Q t = scalarRiccati θ T t := scalarRiccati_unique hA hQ hQT ht
  rw [hQe]
  refine ⟨?_, scalarRiccati_nonneg_of_pos hθ ht, ?_, fun h ↦ scalarRiccati_pos_of_pos hθ ⟨ht.1, h⟩⟩
  · rw [scalarRiccati_of_pos hθ, riccatiRate_of_pos hθ]
  · have := scalarRiccati_lt_riccatiRate_of_pos hθ T t
    rwa [riccatiRate_of_pos hθ] at this

/-- For `θ < 0`, the solution is `-√(-θ) tan (√(-θ) (T - t))`, nonpositive, and negative before
`T`. -/
theorem scalar_riccati_of_neg {θ T : ℝ} (hθ : θ < 0) (hT : 0 < T)
    (hκ : Real.sqrt (-θ) * T < Real.pi / 2) {Q : ℝ → ℝ}
    (hQ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Q (Q t ^ 2 - θ) (Icc 0 T) t) (hQT : Q T = 0) :
    ∀ t ∈ Icc 0 T, Q t = -(Real.sqrt (-θ) * Real.tan (Real.sqrt (-θ) * (T - t))) ∧ Q t ≤ 0 ∧
      (t < T → Q t < 0) := by
  intro t ht
  have hA : RiccatiAdmissible θ T :=
    ⟨hT, fun _ ↦ by rwa [riccatiRate_of_neg hθ]⟩
  have hQe : Q t = scalarRiccati θ T t := scalarRiccati_unique hA hQ hQT ht
  rw [hQe]
  refine
      ⟨?_, scalarRiccati_nonpos_of_neg hA hθ ht, fun h ↦ scalarRiccati_neg_of_neg hA hθ ⟨ht.1, h⟩⟩
  rw [scalarRiccati_of_neg hθ, riccatiRate_of_neg hθ]

/-- For `θ = 0`, the only solution is `0`. -/
theorem scalar_riccati_of_zero {T : ℝ} (hT : 0 < T) {Q : ℝ → ℝ}
    (hQ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Q (Q t ^ 2 - 0) (Icc 0 T) t) (hQT : Q T = 0) :
    ∀ t ∈ Icc 0 T, Q t = 0 := by
  intro t ht
  have hA := riccatiAdmissible_of_nonneg (le_refl (0 : ℝ)) hT
  rw [scalarRiccati_unique hA hQ hQT ht, scalarRiccati_zero]

/-- For `θ > 0`, `exp (-∫ₛᵗ P) = cosh (√θ (T - t)) / cosh (√θ (T - s))`. -/
theorem scalar_riccati_factor_of_pos {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) {P : ℝ → ℝ}
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Icc 0 T) t) (hPT : P T = 0)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    Real.exp (-∫ r in s..t, P r) =
      Real.cosh (Real.sqrt θ * (T - t)) / Real.cosh (Real.sqrt θ * (T - s)) := by
  have hA := riccatiAdmissible_of_nonneg hθ.le hT
  have hint : ∫ r in s..t, P r = ∫ r in s..t, scalarRiccati θ T r :=
    intervalIntegral.integral_congr fun r hr ↦
      scalarRiccati_unique hA hP hPT ((uIcc_subset_Icc hs ht) hr)
  have := scalarRiccatiFactor_of_pos hθ T s t
  rw [riccatiRate_of_pos hθ] at this
  rw [hint]
  exact this

/-- For `θ < 0`, `exp (-∫ₛᵗ P) = cos (√(-θ) (T - t)) / cos (√(-θ) (T - s))`. -/
theorem scalar_riccati_factor_of_neg {θ T : ℝ} (hθ : θ < 0) (hT : 0 < T)
    (hκ : Real.sqrt (-θ) * T < Real.pi / 2) {P : ℝ → ℝ}
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Icc 0 T) t) (hPT : P T = 0)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    Real.exp (-∫ r in s..t, P r) =
      Real.cos (Real.sqrt (-θ) * (T - t)) / Real.cos (Real.sqrt (-θ) * (T - s)) := by
  have hA : RiccatiAdmissible θ T :=
    ⟨hT, fun _ ↦ by rwa [riccatiRate_of_neg hθ]⟩
  have hint : ∫ r in s..t, P r = ∫ r in s..t, scalarRiccati θ T r :=
    intervalIntegral.integral_congr fun r hr ↦
      scalarRiccati_unique hA hP hPT ((uIcc_subset_Icc hs ht) hr)
  have := scalarRiccatiFactor_of_neg hA hθ hs ht
  rw [riccatiRate_of_neg hθ] at this
  rw [hint]
  exact this

/-- Closed form of the variance for `θ > 0`. -/
theorem scalar_riccati_variance_of_pos {θ T ν σ₀ : ℝ} {d : ℕ} (hθ : 0 < θ) (hT : 0 < T)
    {P σ : ℝ → ℝ}
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Icc 0 T) t) (hPT : P T = 0)
    (hσ₀ : σ 0 = σ₀)
    (hσ : ∀ t ∈ Icc 0 T, HasDerivWithinAt σ (2 * ν * d - 2 * P t * σ t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, σ t =
      σ₀ * (Real.cosh (Real.sqrt θ * (T - t)) / Real.cosh (Real.sqrt θ * T)) ^ 2 +
        (2 * ν * d / Real.sqrt θ) * (Real.sinh (Real.sqrt θ * t) *
          Real.cosh (Real.sqrt θ * (T - t)) / Real.cosh (Real.sqrt θ * T)) := by
  intro t ht
  have hA := riccatiAdmissible_of_nonneg hθ.le hT
  rw [scalarRiccatiVariance_eq_of_solution hA hP hPT hσ₀ hσ ht,
    scalarRiccatiVariance_of_pos hθ T ν d σ₀ t, riccatiRate_of_pos hθ]

/-- Closed form of the variance for `θ = 0`. -/
theorem scalar_riccati_variance_of_zero {T ν σ₀ : ℝ} {d : ℕ} (hT : 0 < T) {P σ : ℝ → ℝ}
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - 0) (Icc 0 T) t) (hPT : P T = 0)
    (hσ₀ : σ 0 = σ₀)
    (hσ : ∀ t ∈ Icc 0 T, HasDerivWithinAt σ (2 * ν * d - 2 * P t * σ t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, σ t = σ₀ + 2 * ν * d * t := by
  intro t ht
  have hA := riccatiAdmissible_of_nonneg (le_refl (0 : ℝ)) hT
  rw [scalarRiccatiVariance_eq_of_solution hA hP hPT hσ₀ hσ ht,
    scalarRiccatiVariance_zero_theta]

/-- Closed form of the variance for `θ < 0`. -/
theorem scalar_riccati_variance_of_neg {θ T ν σ₀ : ℝ} {d : ℕ} (hθ : θ < 0) (hT : 0 < T)
    (hκ : Real.sqrt (-θ) * T < Real.pi / 2) {P σ : ℝ → ℝ}
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Icc 0 T) t) (hPT : P T = 0)
    (hσ₀ : σ 0 = σ₀)
    (hσ : ∀ t ∈ Icc 0 T, HasDerivWithinAt σ (2 * ν * d - 2 * P t * σ t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, σ t =
      σ₀ * (Real.cos (Real.sqrt (-θ) * (T - t)) / Real.cos (Real.sqrt (-θ) * T)) ^ 2 +
        (2 * ν * d / Real.sqrt (-θ)) * (Real.sin (Real.sqrt (-θ) * t) *
          Real.cos (Real.sqrt (-θ) * (T - t)) / Real.cos (Real.sqrt (-θ) * T)) := by
  intro t ht
  have hA : RiccatiAdmissible θ T :=
    ⟨hT, fun _ ↦ by rwa [riccatiRate_of_neg hθ]⟩
  rw [scalarRiccatiVariance_eq_of_solution hA hP hPT hσ₀ hσ ht,
    scalarRiccatiVariance_of_neg hA hθ ν d σ₀ ht, riccatiRate_of_neg hθ]

/-- The variance is nonnegative when `ν ≥ 0` and `Σ₀ ≥ 0`, and positive on `(0, T]` when
moreover `ν > 0` and `d > 0`. -/
theorem scalar_riccati_variance_nonneg_pos {θ T ν σ₀ : ℝ} {d : ℕ} (hT : 0 < T)
    (hκ : θ < 0 → Real.sqrt |θ| * T < Real.pi / 2) {P σ : ℝ → ℝ}
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Icc 0 T) t) (hPT : P T = 0)
    (hσ₀ : σ 0 = σ₀)
    (hσ : ∀ t ∈ Icc 0 T, HasDerivWithinAt σ (2 * ν * d - 2 * P t * σ t) (Icc 0 T) t)
    (hν : 0 ≤ ν) (hσ₀nn : 0 ≤ σ₀) :
    (∀ t ∈ Icc 0 T, 0 ≤ σ t) ∧ (0 < ν → 0 < d → ∀ t ∈ Ioc 0 T, 0 < σ t) := by
  have hA := riccatiAdmissible_of_hyp hT hκ
  have he := scalarRiccatiVariance_eq_of_solution hA hP hPT hσ₀ hσ
  refine ⟨fun t ht ↦ ?_, fun hν' hd t ht ↦ ?_⟩
  · rw [he ht]
    exact scalarRiccatiVariance_nonneg hA hν d hσ₀nn ht
  · rw [he ⟨ht.1.le, ht.2⟩]
    exact scalarRiccatiVariance_pos hA hν' hd hσ₀nn ht

/-- Third-order equation `Σ⁽³⁾ = 4 θ Σ'` at interior points, and the terminal values
`Σ'(T) = 2 ν d`, `Σ''(T) = 2 θ Σ(T)`. -/
theorem scalar_riccati_variance_third_order {θ T ν : ℝ} {d : ℕ} {P σ : ℝ → ℝ}
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Icc 0 T) t) (hPT : P T = 0)
    (hσ : ∀ t ∈ Icc 0 T, HasDerivWithinAt σ (2 * ν * d - 2 * P t * σ t) (Icc 0 T) t) :
    (∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => 2 * ν * d - 2 * P s * σ s)
        (2 * (P t ^ 2 + θ) * σ t - 4 * ν * d * P t) t ∧
      HasDerivAt (fun s => 2 * (P s ^ 2 + θ) * σ s - 4 * ν * d * P s)
        (4 * θ * (2 * ν * d - 2 * P t * σ t)) t) ∧
    2 * ν * d - 2 * P T * σ T = 2 * ν * d ∧
    2 * (P T ^ 2 + θ) * σ T - 4 * ν * d * P T = 2 * θ * σ T := by
  refine ⟨fun t ht ↦ ?_, by simp [hPT], by simp [hPT]⟩
  have hmem : Icc 0 T ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  have hP' := (hP t (Ioo_subset_Icc_self ht)).hasDerivAt hmem
  have hσ' := (hσ t (Ioo_subset_Icc_self ht)).hasDerivAt hmem
  refine ⟨?_, ?_⟩
  · have h := (hasDerivAt_const t (2 * ν * (d : ℝ))).sub ((hP'.const_mul 2).mul hσ')
    refine h.congr_deriv ?_
    ring
  · have h1 : HasDerivAt (fun s => 2 * (P s ^ 2 + θ)) (4 * P t * (P t ^ 2 - θ)) t := by
      refine (((hP'.pow 2).add_const θ).const_mul 2).congr_deriv ?_
      ring
    have h := (h1.mul hσ').sub (hP'.const_mul (4 * ν * (d : ℝ)))
    refine h.congr_deriv ?_
    ring

end Solutions

end MFG.LinearQuadratic
