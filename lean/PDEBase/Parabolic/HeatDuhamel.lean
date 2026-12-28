/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.HeatCauchy
import PDEBase.Spec.Parabolic.Heat

/-!
# Duhamel's principle and the nonhomogeneous Cauchy problem for the heat equation

For compactly supported `f ∈ C²₁(ℝⁿ × [0, ∞))`, Duhamel's integral formula
`u(x, t) = ∫₀ᵗ ∫_{ℝⁿ} Φ(x - y, t - s) f(y, s) dy ds` (`t > 0`),
where `Φ = PDEBase.Parabolic.heatKernel`, defines a function `u ∈ C²₁(ℝⁿ × (0, ∞))` solving the
nonhomogeneous heat equation `u_t - Δu = f` on `ℝⁿ × (0, ∞)` and converging to `0` as
`(x, t) → (x⁰, 0)` with `t > 0`, following L. C. Evans, *Partial Differential Equations*, 2nd ed.,
§2.3.1, Theorem 2 (p. 50).

## Main declarations

* `PDEBase.Parabolic.heatDuhamel`: Duhamel's space-time convolution
  `u(x, t) = ∫ s in 0..t, ∫ y, Φ(x - y, t - s) f(y, s)` (Evans §2.3.1, formula (13), p. 50).
* `PDEBase.Parabolic.heatDuhamel_nonhomogeneous_problem`: Evans §2.3.1, Theorem 2 (p. 50), proving
  integrability, `C²₁(ℝⁿ × (0, ∞))` regularity, `u_t - Δu = f` on `ℝⁿ × (0, ∞)`, and
  `u(x, t) → 0` as `(x, t) → (x⁰, 0)` with `t > 0`.
-/

open MeasureTheory Real Set Filter Topology Metric intervalIntegral
open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace PDEBase.Parabolic

/-! ### Compact support bounds and `C¹`-in-time extension across `t = 0` -/

private theorem exists_radius_and_bound_of_compact_support {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsupp : IsCompact (closure {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ p.2 ∧ f p.1 p.2 ≠ 0})) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
      0 ≤ t → (R < ‖x‖ ∨ R < t) → f x t = 0 := by
  obtain ⟨M, hM⟩ := hsupp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n) × ℝ)
  set R : ℝ := max M 1
  refine ⟨R, by positivity, fun x t ht hRt => ?_⟩
  by_contra hne
  have hmem : (x, t) ∈ closure {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ p.2 ∧ f p.1 p.2 ≠ 0} :=
    subset_closure ⟨ht, hne⟩
  have hball := hM hmem
  rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_of_nonneg ht] at hball
  have hMR : max ‖x‖ t ≤ R := hball.trans (le_max_left M 1)
  rcases hRt with hx | htR
  · exact not_lt_of_ge ((le_max_left _ _).trans hMR) hx
  · exact not_lt_of_ge ((le_max_right _ _).trans hMR) htR

private theorem exists_bound_of_continuousOn_vanish {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hF : ContinuousOn F {p | 0 ≤ p.2}) {R : ℝ} (_hR : 0 < R)
    (hzero : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 ≤ t → (R < ‖x‖ ∨ R < t) → F (x, t) = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 ≤ t → |F (x, t)| ≤ M := by
  let K : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc 0 R
  have hK_comp : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hF.mono fun _ hp => hp.2.1)
  refine ⟨max 0 M, le_max_left 0 M, fun x t ht => ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · by_cases htR : t ≤ R
    · have hmem : (x, t) ∈ K := ⟨by simpa [mem_closedBall_zero_iff] using hx, ⟨ht, htR⟩⟩
      have h1 := hM (x, t) hmem
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_right 0 M)
    · push Not at htR
      rw [hzero x t ht (Or.inr htR), abs_zero]
      exact le_max_left 0 M
  · push Not at hx
    rw [hzero x t ht (Or.inl hx), abs_zero]
    exact le_max_left 0 M

private theorem partials_vanish_outside_support {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {R : ℝ}
    (hf_zero : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
      0 ≤ t → (R < ‖x‖ ∨ R < t) → f x t = 0) :
    (∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      0 ≤ t → (R < ‖x‖ ∨ R < t) →
        fderiv ℝ (fun y => f y t) x (EuclideanSpace.single i 1) = 0) ∧
    (∀ (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      0 ≤ t → (R < ‖x‖ ∨ R < t) →
        fderiv ℝ (fderiv ℝ (fun y => f y t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0) ∧
    (∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      0 ≤ t → (R < ‖x‖ ∨ R < t) →
        derivWithin (fun s => f x s) (Ici 0) t = 0) := by
  have h1 : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      0 ≤ t → (R < ‖x‖ ∨ R < t) → fderiv ℝ (fun y => f y t) x = 0 := by
    intro x t ht hRt
    rcases hRt with hx | htR
    · have hev : (fun y => f y t) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
          fun y hy => hf_zero y t ht (Or.inl hy)
      rw [hev.fderiv_eq, fderiv_const_apply]
    · have hfun : (fun y => f y t) = fun _ => (0 : ℝ) :=
        funext fun y => hf_zero y t ht (Or.inr htR)
      rw [hfun, fderiv_const_apply]
  refine ⟨fun i x t ht hRt => by rw [h1 x t ht hRt]; simp,
    fun i j x t ht hRt => ?_, fun x t ht hRt => ?_⟩
  · rcases hRt with hx | htR
    · have hev : fderiv ℝ (fun y => f y t) =ᶠ[𝓝 x]
          fun _ => (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
        Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
          fun y hy => h1 y t ht (Or.inl hy)
      rw [hev.fderiv_eq, fderiv_const_apply]
      simp
    · have hfun : fderiv ℝ (fun y => f y t) =
          fun _ => (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
        funext fun y => h1 y t ht (Or.inr htR)
      rw [hfun, fderiv_const_apply]
      simp
  · rcases hRt with hx | htR
    · have hfun : EqOn (fun s => f x s) (fun _ => (0 : ℝ)) (Ici 0) :=
        fun s hs => hf_zero x s hs (Or.inl hx)
      rw [derivWithin_congr hfun (hf_zero x t ht (Or.inl hx)), derivWithin_fun_const]
      rfl
    · have hev : (fun s => f x s) =ᶠ[𝓝[Ici 0] t] fun _ => (0 : ℝ) := by
        filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_id).mem_nhds
          htR), self_mem_nhdsWithin] with s hsR hs0
        exact hf_zero x s hs0 (Or.inr hsR)
      rw [hev.derivWithin_eq (hf_zero x t ht (Or.inr htR)), derivWithin_fun_const]
      rfl

/-- Bounded `C¹`-in-time extension of `f` from `ℝⁿ × [0, ∞)` to `ℝⁿ × ℝ`. -/
private def fTimeExt {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  f x (max t 0) + Real.sin (min t 0) * derivWithin (fun s => f x s) (Ici 0) 0

/-- Global time derivative of `fTimeExt f`. -/
private def ftTimeExt {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  derivWithin (fun s => f x s) (Ici 0) (max t 0) +
    (Real.cos (min t 0) - 1) * derivWithin (fun s => f x s) (Ici 0) 0

private theorem fTimeExt_of_nonneg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    fTimeExt f x t = f x t := by
  simp [fTimeExt, max_eq_left ht, min_eq_right ht]

private theorem ftTimeExt_of_nonneg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    ftTimeExt f x t = derivWithin (fun s => f x s) (Ici 0) t := by
  simp [ftTimeExt, max_eq_left ht, min_eq_right ht]

private theorem continuous_fTimeExt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => f p.1 p.2) {p | 0 ≤ p.2})
    (hft_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ => derivWithin (fun s => f p.1 s) (Ici 0) p.2)
      {p | 0 ≤ p.2}) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ => fTimeExt f p.1 p.2) := by
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ => f p.1 (max p.2 0)) :=
    hf_cont.comp_continuous (continuous_fst.prodMk (continuous_snd.max continuous_const))
      fun p => le_max_right p.2 0
  have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      derivWithin (fun s => f p.1 s) (Ici 0) 0) :=
    hft_cont.comp_continuous (continuous_fst.prodMk (continuous_const (y := (0 : ℝ))))
      fun _ => (le_rfl : (0 : ℝ) ≤ 0)
  have h3 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ => Real.sin (min p.2 0)) :=
    Real.continuous_sin.comp (continuous_snd.min continuous_const)
  exact h1.add (h3.mul h2)

private theorem continuous_ftTimeExt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hft_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ => derivWithin (fun s => f p.1 s) (Ici 0) p.2)
      {p | 0 ≤ p.2}) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ => ftTimeExt f p.1 p.2) := by
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      derivWithin (fun s => f p.1 s) (Ici 0) (max p.2 0)) :=
    hft_cont.comp_continuous (continuous_fst.prodMk (continuous_snd.max continuous_const))
      fun p => le_max_right p.2 0
  have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      derivWithin (fun s => f p.1 s) (Ici 0) 0) :=
    hft_cont.comp_continuous (continuous_fst.prodMk (continuous_const (y := (0 : ℝ))))
      fun _ => (le_rfl : (0 : ℝ) ≤ 0)
  have h3 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ => Real.cos (min p.2 0) - 1) :=
    (Real.continuous_cos.comp (continuous_snd.min continuous_const)).sub continuous_const
  exact h1.add (h3.mul h2)

private theorem hasDerivAt_fTimeExt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hft : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => f x t) (Ici 0))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s => fTimeExt f x s) (ftTimeExt f x t) t := by
  set d₀ : ℝ := derivWithin (fun s => f x s) (Ici 0) 0
  have hd_pos : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s => fTimeExt f x s)
        (derivWithin (fun s => f x s) (Ici 0) τ) (Ici 0) τ := by
    intro τ hτ
    have hd_f : DifferentiableWithinAt ℝ (fun s => f x s) (Ici 0) τ :=
      (hft x).differentiableOn one_ne_zero τ hτ
    exact hd_f.hasDerivWithinAt.congr (fun s hs => fTimeExt_of_nonneg f x hs)
      (fTimeExt_of_nonneg f x hτ)
  have hd_neg : ∀ τ ∈ Iic (0 : ℝ),
      HasDerivWithinAt (fun s => fTimeExt f x s) (Real.cos τ * d₀) (Iic 0) τ := by
    intro τ hτ
    have haff : HasDerivAt (fun s : ℝ => f x 0 + Real.sin s * d₀) (Real.cos τ * d₀) τ :=
      ((Real.hasDerivAt_sin τ).mul_const d₀).const_add (f x 0)
    refine haff.hasDerivWithinAt.congr (fun s hs => ?_) ?_
    · have hs' : s ≤ 0 := hs
      simp [fTimeExt, d₀, max_eq_right hs', min_eq_left hs']
    · have hτ' : τ ≤ 0 := hτ
      simp [fTimeExt, d₀, max_eq_right hτ', min_eq_left hτ']
  rcases lt_trichotomy t 0 with ht_lt | rfl | ht_gt
  · have hw := hd_neg t ht_lt.le
    have hft_eq : ftTimeExt f x t = Real.cos t * d₀ := by
      simp only [ftTimeExt, d₀, max_eq_right ht_lt.le, min_eq_left ht_lt.le]
      ring
    rw [hft_eq]
    exact hw.hasDerivAt (Iic_mem_nhds ht_lt)
  · have hw_r := hd_pos 0 (by simp : (0 : ℝ) ∈ Ici 0)
    have hw_l := hd_neg 0 (by simp : (0 : ℝ) ∈ Iic 0)
    rw [Real.cos_zero, one_mul] at hw_l
    have hunion := hw_l.union hw_r
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    simpa [ftTimeExt, d₀] using hunion
  · have hw := hd_pos t ht_gt.le
    rw [ftTimeExt_of_nonneg f x ht_gt.le]
    exact hw.hasDerivAt (Ici_mem_nhds ht_gt)

/-! ### Continuity and differentiation of shifted Duhamel slices -/

/-- Shifted spatial heat convolution `σ > 0 ? ∫ Φ(y, σ) H(x - y, t - σ) dy : H(x, t)`. -/
private def duhamelSlice {n : ℕ} (H : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t σ : ℝ) : ℝ :=
  if 0 < σ then ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n y σ * H (x - y, t - σ)
  else H (x, t)

private theorem duhamelSlice_of_pos {n : ℕ} (H : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    duhamelSlice H x t σ =
      ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n y σ * H (x - y, t - σ) := by
  simp [duhamelSlice, hσ]

private theorem duhamelSlice_of_nonpos {n : ℕ} (H : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) {σ : ℝ} (hσ : σ ≤ 0) :
    duhamelSlice H x t σ = H (x, t) := by
  simp [duhamelSlice, not_lt.mpr hσ]

private theorem integrable_heatKernel_mul_shifted {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hH_cont : Continuous H)
    {M : ℝ} (hH_bdd : ∀ p, |H p| ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable
      (fun y : EuclideanSpace ℝ (Fin n) => heatKernel n y σ * H (x - y, t - σ)) volume := by
  have hbase : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      max 0 M * heatKernel n y σ) volume :=
    (integrable_heatKernel (n := n) hσ).const_mul (max 0 M)
  have hmeas : Continuous fun y : EuclideanSpace ℝ (Fin n) =>
      heatKernel n y σ * H (x - y, t - σ) := by
    have hk : Continuous fun y : EuclideanSpace ℝ (Fin n) => heatKernel n y σ :=
      (heatKernel_contDiffOn (n := n)).continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const) fun _ => hσ
    have hh : Continuous fun y : EuclideanSpace ℝ (Fin n) => H (x - y, t - σ) :=
      hH_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
    exact hk.mul hh
  refine hbase.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg y hσ), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hH_bdd _).trans (le_max_right 0 M)) (heatKernel_nonneg y hσ)

private theorem abs_duhamelSlice_le {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hH_cont : Continuous H)
    {M : ℝ} (_hM_nn : 0 ≤ M) (hH_bdd : ∀ p, |H p| ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) (t σ : ℝ) :
    |duhamelSlice H x t σ| ≤ M := by
  by_cases hσ : 0 < σ
  · rw [duhamelSlice_of_pos H x t hσ]
    calc
      |∫ y : EuclideanSpace ℝ (Fin n), heatKernel n y σ * H (x - y, t - σ)|
        ≤ ∫ y : EuclideanSpace ℝ (Fin n), ‖heatKernel n y σ * H (x - y, t - σ)‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
      _ ≤ ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n y σ * M := by
          refine integral_mono
            (integrable_heatKernel_mul_shifted hH_cont hH_bdd x t hσ).norm
            ((integrable_heatKernel (n := n) hσ).mul_const M) fun y => ?_
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg y hσ)]
          exact mul_le_mul_of_nonneg_left (hH_bdd _) (heatKernel_nonneg y hσ)
      _ = (∫ y : EuclideanSpace ℝ (Fin n), heatKernel n y σ) * M :=
          MeasureTheory.integral_mul_const _ _
      _ = M := by rw [integral_heatKernel hσ, one_mul]
  · rw [duhamelSlice_of_nonpos H x t (not_lt.mp hσ)]
    exact hH_bdd (x, t)

private theorem heatKernel_tail_le_two_mul_aux {n : ℕ} {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {z : EuclideanSpace ℝ (Fin n)} (hz : r ≤ ‖z‖) :
    heatKernel n z t ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * rexp (-r ^ 2 / (8 * t)) *
      heatKernel n z (2 * t) := by
  unfold heatKernel
  have h4pt_pos : 0 < 4 * π * t := by positivity
  have hrpow : (4 * π * t) ^ (-(n : ℝ) / 2) =
      (2 : ℝ) ^ ((n : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(n : ℝ) / 2) := by
    have hmul : 4 * π * (2 * t) = 2 * (4 * π * t) := by ring
    rw [hmul, Real.mul_rpow two_pos.le h4pt_pos.le, ← mul_assoc, ← Real.rpow_add two_pos]
    have : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
    rw [this, Real.rpow_zero, one_mul]
  have hsq : r ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hr.le hz 2
  have hexp : rexp (-‖z‖ ^ 2 / (4 * t)) ≤
      rexp (-r ^ 2 / (8 * t)) * rexp (-‖z‖ ^ 2 / (4 * (2 * t))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : -‖z‖ ^ 2 / (4 * t) = -‖z‖ ^ 2 / (8 * t) + -‖z‖ ^ 2 / (4 * (2 * t)) := by ring
    rw [h1]
    have h2 : -‖z‖ ^ 2 / (8 * t) ≤ -r ^ 2 / (8 * t) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  calc
    (4 * π * t) ^ (-(n : ℝ) / 2) * rexp (-‖z‖ ^ 2 / (4 * t))
      ≤ ((2 : ℝ) ^ ((n : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(n : ℝ) / 2)) *
          (rexp (-r ^ 2 / (8 * t)) * rexp (-‖z‖ ^ 2 / (4 * (2 * t)))) := by
        rw [hrpow]
        gcongr
    _ = (2 : ℝ) ^ ((n : ℝ) / 2) * rexp (-r ^ 2 / (8 * t)) *
          ((4 * π * (2 * t)) ^ (-(n : ℝ) / 2) * rexp (-‖z‖ ^ 2 / (4 * (2 * t)))) := by ring

private theorem continuousOn_duhamelSlice {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hH_cont : Continuous H)
    {M : ℝ} (hM_nn : 0 ≤ M) (hH_bdd : ∀ p, |H p| ≤ M) :
    ContinuousOn
      (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ => duhamelSlice H q.1.1 q.1.2 q.2)
      {q | 0 ≤ q.2} := by
  intro q₀ hq₀
  have hσ₀_nn : 0 ≤ q₀.2 := hq₀
  rcases eq_or_lt_of_le hσ₀_nn with hσ0 | hσ_pos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ :=
      Metric.continuousAt_iff.mp (hH_cont.continuousAt (x := q₀.1)) (ε / 2) (half_pos hε)
    set r : ℝ := η / 2
    have hr_pos : 0 < r := half_pos hη_pos
    set K : ℝ := 2 * (M + 1) * (2 : ℝ) ^ ((n : ℝ) / 2)
    have hK_pos : 0 < K := by positivity
    have htend_zero : Tendsto (fun σ : ℝ => K * rexp (-r ^ 2 / (8 * σ))) (𝓝[>] 0) (𝓝 0) := by
      have hinv : Tendsto (fun σ : ℝ => (8 * σ)⁻¹) (𝓝[>] 0) atTop := by
        have hmul : Tendsto (fun σ : ℝ => 8 * σ) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hc8 : Continuous fun σ : ℝ => (8 : ℝ) * σ := continuous_const.mul continuous_id
            simpa using (hc8.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          · filter_upwards [self_mem_nhdsWithin] with σ hσ
            have hσ' : 0 < σ := hσ
            change 0 < 8 * σ
            positivity
        exact tendsto_inv_nhdsGT_zero.comp hmul
      have hneg : Tendsto (fun σ : ℝ => -r ^ 2 / (8 * σ)) (𝓝[>] 0) atBot := by
        have heq : (fun σ : ℝ => -r ^ 2 / (8 * σ)) = fun σ => -(r ^ 2 * (8 * σ)⁻¹) := by
          ext σ; ring
        rw [heq]
        exact tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (by positivity) hinv)
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul K
    obtain ⟨τ, hτ_pos, hτ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend_zero (ε / 2) (half_pos hε)
    refine ⟨min r τ, lt_min hr_pos hτ_pos, fun q hq_mem hq_dist => ?_⟩
    have hq2_nn : 0 ≤ q.2 := hq_mem
    rw [duhamelSlice_of_nonpos H q₀.1.1 q₀.1.2 hσ0.symm.le]
    rw [Prod.dist_eq] at hq_dist
    have h1_dist : dist q.1 q₀.1 < r :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hq_dist (min_le_left _ _))
    have h2_dist : dist q.2 0 < min r τ := by
      have h := lt_of_le_of_lt (le_max_right _ _) hq_dist
      rwa [← hσ0] at h
    rcases eq_or_lt_of_le hq2_nn with hq2_zero | hq2_pos
    · rw [duhamelSlice_of_nonpos H q.1.1 q.1.2 hq2_zero.symm.le]
      have hlt : dist q.1 q₀.1 < η := lt_trans h1_dist (by simp only [r]; linarith)
      exact lt_trans (hη hlt) (half_lt_self hε)
    · have htail_lt : K * rexp (-r ^ 2 / (8 * q.2)) < ε / 2 := by
        have hdτ : dist q.2 0 < τ := lt_of_lt_of_le h2_dist (min_le_right _ _)
        have h := hτ hq2_pos hdτ
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
        exact h
      have hσ_lt_r : q.2 < r := by
        have hdr : dist q.2 0 < r := lt_of_lt_of_le h2_dist (min_le_left _ _)
        rwa [Real.dist_eq, sub_zero, abs_of_pos hq2_pos] at hdr
      rw [Real.dist_eq, duhamelSlice_of_pos H q.1.1 q.1.2 hq2_pos]
      have hint1 := integrable_heatKernel_mul_shifted hH_cont hH_bdd q.1.1 q.1.2 hq2_pos
      have hint2 := (integrable_heatKernel (n := n) hq2_pos).mul_const (H q₀.1)
      have hdiff_eq :
          (∫ y : EuclideanSpace ℝ (Fin n), heatKernel n y q.2 * H (q.1.1 - y, q.1.2 - q.2)) -
            H q₀.1 =
          ∫ y : EuclideanSpace ℝ (Fin n),
            heatKernel n y q.2 * (H (q.1.1 - y, q.1.2 - q.2) - H q₀.1) := by
        calc
          (∫ y : EuclideanSpace ℝ (Fin n), heatKernel n y q.2 * H (q.1.1 - y, q.1.2 - q.2)) -
              H q₀.1
            = (∫ y : EuclideanSpace ℝ (Fin n), heatKernel n y q.2 * H (q.1.1 - y, q.1.2 - q.2)) -
                (∫ y : EuclideanSpace ℝ (Fin n), heatKernel n y q.2) * H q₀.1 := by
              rw [integral_heatKernel hq2_pos, one_mul]
          _ = (∫ y : EuclideanSpace ℝ (Fin n), heatKernel n y q.2 * H (q.1.1 - y, q.1.2 - q.2)) -
                ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n y q.2 * H q₀.1 := by
              rw [MeasureTheory.integral_mul_const]
          _ = ∫ y : EuclideanSpace ℝ (Fin n),
                (heatKernel n y q.2 * H (q.1.1 - y, q.1.2 - q.2) -
                  heatKernel n y q.2 * H q₀.1) := (integral_sub hint1 hint2).symm
          _ = ∫ y : EuclideanSpace ℝ (Fin n),
                heatKernel n y q.2 * (H (q.1.1 - y, q.1.2 - q.2) - H q₀.1) := by
              refine integral_congr_ae (Eventually.of_forall fun y => ?_)
              dsimp only
              ring
      rw [hdiff_eq]
      have hint_abs : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
          heatKernel n y q.2 * |H (q.1.1 - y, q.1.2 - q.2) - H q₀.1|) volume := by
        have hsub := (hint1.sub hint2).norm
        refine hsub.congr (Eventually.of_forall fun y => ?_)
        simp only [Pi.sub_apply]
        rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg y hq2_pos)]
      have hint_rhs : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
          (ε / 2) * heatKernel n y q.2 +
            K * rexp (-r ^ 2 / (8 * q.2)) * heatKernel n y (2 * q.2)) volume :=
        ((integrable_heatKernel (n := n) hq2_pos).const_mul (ε / 2)).add
          ((integrable_heatKernel (n := n) (by positivity : 0 < 2 * q.2)).const_mul
            (K * rexp (-r ^ 2 / (8 * q.2))))
      have hpwise : ∀ y : EuclideanSpace ℝ (Fin n),
          heatKernel n y q.2 * |H (q.1.1 - y, q.1.2 - q.2) - H q₀.1| ≤
            (ε / 2) * heatKernel n y q.2 +
              K * rexp (-r ^ 2 / (8 * q.2)) * heatKernel n y (2 * q.2) := by
        intro y
        by_cases hy : ‖y‖ < r
        · have hp_dist : dist (q.1.1 - y, q.1.2 - q.2) q₀.1 < η := by
            rw [Prod.dist_eq] at h1_dist ⊢
            have hx1 : dist q.1.1 q₀.1.1 < r := lt_of_le_of_lt (le_max_left _ _) h1_dist
            have ht1 : dist q.1.2 q₀.1.2 < r := lt_of_le_of_lt (le_max_right _ _) h1_dist
            rw [max_lt_iff]
            refine ⟨?_, ?_⟩
            · rw [dist_eq_norm] at hx1 ⊢
              calc
                ‖q.1.1 - y - q₀.1.1‖ = ‖(q.1.1 - q₀.1.1) - y‖ := by congr 1; abel
                _ ≤ ‖q.1.1 - q₀.1.1‖ + ‖y‖ := norm_sub_le _ _
                _ < r + r := add_lt_add hx1 hy
                _ = η := by simp [r]
            · rw [Real.dist_eq] at ht1 ⊢
              calc
                |q.1.2 - q.2 - q₀.1.2| = |(q.1.2 - q₀.1.2) - q.2| := by congr 1; ring
                _ ≤ |q.1.2 - q₀.1.2| + |q.2| := abs_sub _ _
                _ = |q.1.2 - q₀.1.2| + q.2 := by rw [abs_of_pos hq2_pos]
                _ < r + r := add_lt_add ht1 hσ_lt_r
                _ = η := by simp [r]
          have hH_lt : |H (q.1.1 - y, q.1.2 - q.2) - H q₀.1| ≤ ε / 2 := by
            have h := hη hp_dist
            rw [Real.dist_eq] at h
            exact h.le
          have hnn2 : 0 ≤ K * rexp (-r ^ 2 / (8 * q.2)) * heatKernel n y (2 * q.2) :=
            mul_nonneg (by positivity) (heatKernel_nonneg y (by positivity))
          calc
            heatKernel n y q.2 * |H (q.1.1 - y, q.1.2 - q.2) - H q₀.1|
              ≤ heatKernel n y q.2 * (ε / 2) :=
                mul_le_mul_of_nonneg_left hH_lt (heatKernel_nonneg y hq2_pos)
            _ = (ε / 2) * heatKernel n y q.2 := mul_comm _ _
            _ ≤ (ε / 2) * heatKernel n y q.2 +
                  K * rexp (-r ^ 2 / (8 * q.2)) * heatKernel n y (2 * q.2) :=
                le_add_of_nonneg_right hnn2
        · push Not at hy
          have hH_b : |H (q.1.1 - y, q.1.2 - q.2) - H q₀.1| ≤ 2 * (M + 1) := by
            have h1 := hH_bdd (q.1.1 - y, q.1.2 - q.2)
            have h2 := hH_bdd q₀.1
            have h3 : |H (q.1.1 - y, q.1.2 - q.2) - H q₀.1| ≤
                |H (q.1.1 - y, q.1.2 - q.2)| + |H q₀.1| := abs_sub _ _
            linarith
          have hker := heatKernel_tail_le_two_mul_aux hr_pos hq2_pos hy
          have hnn1 : 0 ≤ (ε / 2) * heatKernel n y q.2 :=
            mul_nonneg (by positivity) (heatKernel_nonneg y hq2_pos)
          have hrhs_nn : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * rexp (-r ^ 2 / (8 * q.2)) *
              heatKernel n y (2 * q.2) :=
            mul_nonneg (by positivity) (heatKernel_nonneg y (by positivity))
          calc
            heatKernel n y q.2 * |H (q.1.1 - y, q.1.2 - q.2) - H q₀.1|
              ≤ ((2 : ℝ) ^ ((n : ℝ) / 2) * rexp (-r ^ 2 / (8 * q.2)) *
                  heatKernel n y (2 * q.2)) * (2 * (M + 1)) :=
                mul_le_mul hker hH_b (abs_nonneg _) hrhs_nn
            _ = K * rexp (-r ^ 2 / (8 * q.2)) * heatKernel n y (2 * q.2) := by
                simp only [K]; ring
            _ ≤ (ε / 2) * heatKernel n y q.2 +
                  K * rexp (-r ^ 2 / (8 * q.2)) * heatKernel n y (2 * q.2) :=
                le_add_of_nonneg_left hnn1
      calc
        |∫ y : EuclideanSpace ℝ (Fin n),
            heatKernel n y q.2 * (H (q.1.1 - y, q.1.2 - q.2) - H q₀.1)|
          ≤ ∫ y : EuclideanSpace ℝ (Fin n),
              ‖heatKernel n y q.2 * (H (q.1.1 - y, q.1.2 - q.2) - H q₀.1)‖ := by
            rw [← Real.norm_eq_abs]
            exact norm_integral_le_integral_norm _
        _ = ∫ y : EuclideanSpace ℝ (Fin n),
              heatKernel n y q.2 * |H (q.1.1 - y, q.1.2 - q.2) - H q₀.1| := by
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg y hq2_pos)]
        _ ≤ ∫ y : EuclideanSpace ℝ (Fin n),
              ((ε / 2) * heatKernel n y q.2 +
                K * rexp (-r ^ 2 / (8 * q.2)) * heatKernel n y (2 * q.2)) :=
            integral_mono hint_abs hint_rhs hpwise
        _ = (ε / 2) * (∫ y : EuclideanSpace ℝ (Fin n), heatKernel n y q.2) +
              (K * rexp (-r ^ 2 / (8 * q.2))) *
                ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n y (2 * q.2) := by
            rw [integral_add
              ((integrable_heatKernel (n := n) hq2_pos).const_mul (ε / 2))
              ((integrable_heatKernel (n := n) (by positivity : 0 < 2 * q.2)).const_mul
                (K * rexp (-r ^ 2 / (8 * q.2)))),
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
        _ = ε / 2 + K * rexp (-r ^ 2 / (8 * q.2)) := by
            rw [integral_heatKernel hq2_pos, integral_heatKernel (by positivity : 0 < 2 * q.2),
              mul_one, mul_one]
        _ < ε / 2 + ε / 2 := by linarith
        _ = ε := add_halves ε
  · refine ContinuousAt.continuousWithinAt ?_
    let U : Set ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) :=
      {q | q₀.2 / 2 < q.2 ∧ q.2 < 2 * q₀.2}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)
    have hq₀U : q₀ ∈ U := ⟨half_lt_self hσ_pos, by linarith⟩
    set Cσ : ℝ := max ((4 * π * (q₀.2 / 2)) ^ (-(n : ℝ) / 2))
      ((4 * π * (2 * q₀.2)) ^ (-(n : ℝ) / 2))
    have hCσ_pos : 0 < Cσ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
      M * (Cσ * (4 * π * (2 * q₀.2)) ^ ((n : ℝ) / 2)) * heatKernel n y (2 * q₀.2)
    have hcont_int : ContinuousAt
        (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ =>
          ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n y q.2 * H (q.1.1 - y, q.1.2 - q.2)) q₀ := by
      refine continuousAt_of_dominated (bound := bound) ?_ ?_ ?_ ?_
      · filter_upwards [hU_open.mem_nhds hq₀U] with q hq
        have hq_pos : 0 < q.2 := lt_trans (half_pos hσ_pos) hq.1
        exact (integrable_heatKernel_mul_shifted hH_cont hH_bdd q.1.1 q.1.2 hq_pos).1
      · filter_upwards [hU_open.mem_nhds hq₀U] with q hq
        refine Eventually.of_forall fun y => ?_
        have hq_pos : 0 < q.2 := lt_trans (half_pos hσ_pos) hq.1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg y hq_pos)]
        have hrpow_le : (4 * π * q.2) ^ (-(n : ℝ) / 2) ≤ Cσ := by
          have hexp_np : -(n : ℝ) / 2 ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) zero_le_two
          have hlo : 4 * π * (q₀.2 / 2) ≤ 4 * π * q.2 := by nlinarith [Real.pi_pos, hq.1]
          have hle1 : (4 * π * q.2) ^ (-(n : ℝ) / 2) ≤
              (4 * π * (q₀.2 / 2)) ^ (-(n : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hlo hexp_np
          exact hle1.trans (le_max_left _ _)
        have hexp_le : rexp (-‖y‖ ^ 2 / (4 * q.2)) ≤ rexp (-‖y‖ ^ 2 / (4 * (2 * q₀.2))) := by
          apply Real.exp_le_exp.mpr
          have h1 : -‖y‖ ^ 2 / (4 * q.2) = -(‖y‖ ^ 2 / (4 * q.2)) := by ring
          have h2 : -‖y‖ ^ 2 / (4 * (2 * q₀.2)) = -(‖y‖ ^ 2 / (4 * (2 * q₀.2))) := by ring
          rw [h1, h2]
          exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (by linarith [hq.2]))
        have hker_le : heatKernel n y q.2 ≤
            (Cσ * (4 * π * (2 * q₀.2)) ^ ((n : ℝ) / 2)) * heatKernel n y (2 * q₀.2) := by
          have hcancel : (4 * π * (2 * q₀.2)) ^ ((n : ℝ) / 2) *
              (4 * π * (2 * q₀.2)) ^ (-(n : ℝ) / 2) = 1 := by
            rw [← Real.rpow_add (by positivity)]
            have : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
            rw [this, Real.rpow_zero]
          calc
            heatKernel n y q.2
              = (4 * π * q.2) ^ (-(n : ℝ) / 2) * rexp (-‖y‖ ^ 2 / (4 * q.2)) := rfl
            _ ≤ Cσ * rexp (-‖y‖ ^ 2 / (4 * (2 * q₀.2))) :=
                mul_le_mul hrpow_le hexp_le (Real.exp_pos _).le hCσ_pos.le
            _ = Cσ * 1 * rexp (-‖y‖ ^ 2 / (4 * (2 * q₀.2))) := by ring
            _ = Cσ * ((4 * π * (2 * q₀.2)) ^ ((n : ℝ) / 2) *
                  (4 * π * (2 * q₀.2)) ^ (-(n : ℝ) / 2)) *
                rexp (-‖y‖ ^ 2 / (4 * (2 * q₀.2))) := by rw [hcancel]
            _ = (Cσ * (4 * π * (2 * q₀.2)) ^ ((n : ℝ) / 2)) * heatKernel n y (2 * q₀.2) := by
                unfold heatKernel; ring
        calc
          heatKernel n y q.2 * |H (q.1.1 - y, q.1.2 - q.2)|
            ≤ ((Cσ * (4 * π * (2 * q₀.2)) ^ ((n : ℝ) / 2)) * heatKernel n y (2 * q₀.2)) * M :=
              mul_le_mul hker_le (hH_bdd _) (abs_nonneg _)
                (mul_nonneg (by positivity) (heatKernel_nonneg y (by positivity)))
          _ = bound y := by simp only [bound]; ring
      · exact (integrable_heatKernel (n := n) (by positivity : 0 < 2 * q₀.2)).const_mul _
      · refine Eventually.of_forall fun y => ?_
        have hk_at : ContinuousAt
            (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ => heatKernel n y q.2) q₀ := by
          have hc : ContinuousAt
              (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatKernel n p.1 p.2) (y, q₀.2) :=
            (heatKernel_contDiffOn (n := n)).continuousOn.continuousAt
              ((isOpen_lt continuous_const continuous_snd).mem_nhds hσ_pos)
          exact ContinuousAt.comp
            (g := fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatKernel n p.1 p.2)
            (f := fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ => (y, q.2)) hc
            (continuous_const.prodMk continuous_snd).continuousAt
        have hh_at : ContinuousAt
            (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ => H (q.1.1 - y, q.1.2 - q.2)) q₀ :=
          (hH_cont.comp (((continuous_fst.comp continuous_fst).sub continuous_const).prodMk
            ((continuous_snd.comp continuous_fst).sub continuous_snd))).continuousAt
        exact hk_at.mul hh_at
    refine hcont_int.congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds hq₀U] with q hq
    exact duhamelSlice_of_pos H q.1.1 q.1.2 (lt_trans (half_pos hσ_pos) hq.1)

private theorem intervalIntegrable_duhamelSlice {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hH_cont : Continuous H)
    {M : ℝ} (hM_nn : 0 ≤ M) (hH_bdd : ∀ p, |H p| ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) (t a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun σ => duhamelSlice H x t σ) volume a b := by
  have hcont : ContinuousOn (fun σ : ℝ => duhamelSlice H x t σ) (uIcc a b) :=
    ContinuousOn.comp
      (g := fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ => duhamelSlice H q.1.1 q.1.2 q.2)
      (f := fun σ : ℝ => ((x, t), σ))
      (continuousOn_duhamelSlice hH_cont hM_nn hH_bdd)
      (continuousOn_const.prodMk continuousOn_id)
      (fun _ hσ => le_trans (le_min ha hb) hσ.1)
  exact hcont.intervalIntegrable

private theorem continuousOn_integral_duhamelSlice {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hH_cont : Continuous H)
    {M : ℝ} (hM_nn : 0 ≤ M) (hH_bdd : ∀ p, |H p| ≤ M) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        ∫ σ in (0 : ℝ)..p.2, duhamelSlice H p.1 p.2 σ)
      {p | 0 < p.2} := by
  intro p₀ hp₀
  have ht₀_pos : 0 < p₀.2 := hp₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt]
  have hsplit : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝 p₀,
      (∫ σ in (0 : ℝ)..p.2, duhamelSlice H p.1 p.2 σ) =
        (∫ σ in (0 : ℝ)..p₀.2, duhamelSlice H p.1 p.2 σ) +
          ∫ σ in p₀.2..p.2, duhamelSlice H p.1 p.2 σ := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds ht₀_pos] with p hp
    have hp_pos : 0 < p.2 := hp
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_duhamelSlice hH_cont hM_nn hH_bdd p.1 p.2 0 p₀.2 le_rfl ht₀_pos.le)
      (intervalIntegrable_duhamelSlice hH_cont hM_nn hH_bdd p.1 p.2 p₀.2 p.2 ht₀_pos.le
        hp_pos.le)).symm
  rw [tendsto_congr' hsplit, ← add_zero (∫ σ in (0 : ℝ)..p₀.2, duhamelSlice H p₀.1 p₀.2 σ)]
  refine Tendsto.add ?_ ?_
  · simp_rw [intervalIntegral.integral_of_le ht₀_pos.le]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun p => ?_
      have hc : ContinuousOn (fun σ => duhamelSlice H p.1 p.2 σ) (Ioc 0 p₀.2) :=
        (continuousOn_duhamelSlice hH_cont hM_nn hH_bdd).comp
          (continuousOn_const.prodMk continuousOn_id) fun _ hσ => hσ.1.le
      exact hc.aestronglyMeasurable measurableSet_Ioc
    · refine Eventually.of_forall fun p => Eventually.of_forall fun σ => ?_
      rw [Real.norm_eq_abs]
      exact abs_duhamelSlice_le hH_cont hM_nn hH_bdd p.1 p.2 σ
    · simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      have hc := continuousOn_duhamelSlice hH_cont hM_nn hH_bdd (p₀, σ) hσ.1.le
      have hmem : {q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ | 0 ≤ q.2} ∈ 𝓝 (p₀, σ) :=
        Filter.mem_of_superset ((isOpen_lt continuous_const continuous_snd).mem_nhds hσ.1)
          fun q (hq : 0 < q.2) => (hq.le : 0 ≤ q.2)
      exact ContinuousAt.comp
        (g := fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ => duhamelSlice H q.1.1 q.1.2 q.2)
        (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ => (p, σ))
        (hc.continuousAt hmem) (continuous_id.prodMk continuous_const).continuousAt
  · rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    set δ : ℝ := min (p₀.2 / 2) (ε / (M + 1))
    have hδ_pos : 0 < δ := lt_min (half_pos ht₀_pos) (by positivity)
    refine ⟨δ, hδ_pos, fun p hp => ?_⟩
    rw [Prod.dist_eq] at hp
    have ht_dist : |p.2 - p₀.2| < δ := by
      have h := lt_of_le_of_lt (le_max_right _ _) hp
      rwa [Real.dist_eq] at h
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    calc
      ‖∫ σ in p₀.2..p.2, duhamelSlice H p.1 p.2 σ‖
        ≤ M * |p.2 - p₀.2| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ _ => ?_
          rw [Real.norm_eq_abs]
          exact abs_duhamelSlice_le hH_cont hM_nn hH_bdd p.1 p.2 σ
      _ ≤ (M + 1) * |p.2 - p₀.2| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M + 1) * (ε / (M + 1)) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le ht_dist (min_le_right _ _)) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

/-! ### Translation-invariance integration by parts on `ℝⁿ` -/

private theorem integral_fderiv_eq_zero_of_ball_vanish {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ 1 w)
    {R : ℝ} (hzero : ∀ y : EuclideanSpace ℝ (Fin n), R < ‖y‖ → w y = 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∫ y : EuclideanSpace ℝ (Fin n), fderiv ℝ w y v = 0 := by
  set R₁ : ℝ := max 0 R + ‖v‖ + 1
  set R₂ : ℝ := R₁ + ‖v‖
  let K₁ : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R₁
  let K₂ : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R₂
  have hw'_cont : Continuous fun z : EuclideanSpace ℝ (Fin n) => fderiv ℝ w z v :=
    (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂).exists_bound_of_continuousOn
      hw'_cont.continuousOn
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := K₁.indicator fun _ => max 0 C
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
    exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
  have h_vanish_deriv : ∀ z : EuclideanSpace ℝ (Fin n), R < ‖z‖ → fderiv ℝ w z v = 0 := by
    intro z hz
    have hev : w =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
        fun u hu => hzero u hu
    rw [hev.fderiv_eq, fderiv_const_apply]
    simp
  have hw_int : ∀ h : ℝ,
      Integrable (fun y : EuclideanSpace ℝ (Fin n) => w (y + h • v)) volume := by
    intro h
    set Rh : ℝ := max 0 R + |h| * ‖v‖ + 1
    let Kh : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 Rh
    have hc_h : Continuous fun y : EuclideanSpace ℝ (Fin n) => w (y + h • v) :=
      hw.continuous.comp (continuous_id.add continuous_const)
    obtain ⟨Ch, hCh⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) Rh).exists_bound_of_continuousOn
        hc_h.continuousOn
    have hb_h : Integrable (Kh.indicator fun _ : EuclideanSpace ℝ (Fin n) => max 0 Ch) volume := by
      rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
      exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
    refine hb_h.mono' hc_h.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Kh
    · rw [indicator_of_mem hy]
      exact (hCh y hy).trans (le_max_right 0 Ch)
    · have hyR : Rh < ‖y‖ := by simpa [Kh, mem_closedBall_zero_iff] using hy
      have hnorm : R < ‖y + h • v‖ := by
        have htri : ‖y‖ ≤ ‖y + h • v‖ + ‖h • v‖ := by
          calc
            ‖y‖ = ‖(y + h • v) - h • v‖ := by congr 1; abel
            _ ≤ ‖y + h • v‖ + ‖h • v‖ := norm_sub_le _ _
        rw [norm_smul, Real.norm_eq_abs] at htri
        simp only [Rh] at hyR
        linarith [le_max_right 0 R]
      rw [hzero (y + h • v) hnorm, norm_zero, indicator_of_notMem hy]
  have hd_param : HasDerivAt
      (fun h : ℝ => ∫ y : EuclideanSpace ℝ (Fin n), w (y + h • v))
      (∫ y : EuclideanSpace ℝ (Fin n), fderiv ℝ w y v) 0 := by
    have hd_raw := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball (0 : ℝ) 1)
      (F := fun h y => w (y + h • v))
      (F' := fun h y => fderiv ℝ w (y + h • v) v)
      (bound := bound)
      (ball_mem_nhds 0 one_pos)
      (Eventually.of_forall fun h => (hw_int h).1)
      (hw_int 0)
      (hw'_cont.aestronglyMeasurable.congr (Eventually.of_forall fun _ => by simp))
      ?_ hbound_int ?_).2
    · simpa only [zero_smul, add_zero] using hd_raw
    · refine Eventually.of_forall fun y h hh => ?_
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
      by_cases hy : y ∈ K₁
      · have hy2 : y + h • v ∈ K₂ := by
          rw [mem_closedBall_zero_iff] at hy ⊢
          calc
            ‖y + h • v‖ ≤ ‖y‖ + ‖h • v‖ := norm_add_le _ _
            _ = ‖y‖ + |h| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ R₁ + 1 * ‖v‖ := add_le_add hy (mul_le_mul_of_nonneg_right hh.le (norm_nonneg v))
            _ = R₂ := by simp only [R₂]; ring
        simp only [bound, indicator_of_mem hy]
        exact (hC (y + h • v) hy2).trans (le_max_right 0 C)
      · have hyR : R₁ < ‖y‖ := by simpa [K₁, mem_closedBall_zero_iff] using hy
        have hnorm : R < ‖y + h • v‖ := by
          have htri : ‖y‖ ≤ ‖y + h • v‖ + ‖h • v‖ := by
            calc
              ‖y‖ = ‖(y + h • v) - h • v‖ := by congr 1; abel
              _ ≤ ‖y + h • v‖ + ‖h • v‖ := norm_sub_le _ _
          rw [norm_smul, Real.norm_eq_abs] at htri
          have hh_mul : |h| * ‖v‖ ≤ ‖v‖ := by
            simpa using mul_le_mul_of_nonneg_right hh.le (norm_nonneg v)
          simp only [R₁] at hyR
          linarith [le_max_right 0 R]
        simp only [bound, indicator_of_notMem hy, h_vanish_deriv (y + h • v) hnorm, norm_zero,
          le_rfl]
    · refine Eventually.of_forall fun y h _ => ?_
      have hcurve : HasDerivAt (fun r : ℝ => y + r • v) v h := by
        simpa using ((hasDerivAt_id h).smul_const v).const_add y
      exact ((hw.differentiable one_ne_zero) (y + h • v)).hasFDerivAt.comp_hasDerivAt h hcurve
  have hconst_fn : (fun h : ℝ => ∫ y : EuclideanSpace ℝ (Fin n), w (y + h • v)) =
      fun _ => ∫ y : EuclideanSpace ℝ (Fin n), w y := by
    ext h
    exact integral_add_right_eq_self w (h • v)
  have hd_zero : HasDerivAt
      (fun h : ℝ => ∫ y : EuclideanSpace ℝ (Fin n), w (y + h • v)) 0 0 := by
    rw [hconst_fn]
    exact hasDerivAt_const 0 _
  exact hd_param.unique hd_zero

private theorem integrable_of_continuous_ball_vanish {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : Continuous w)
    {R : ℝ} (hzero : ∀ y : EuclideanSpace ℝ (Fin n), R < ‖y‖ → w y = 0) :
    Integrable w volume := by
  set R' : ℝ := max 0 R + 1
  let K : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R'
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R').exists_bound_of_continuousOn
      hw.continuousOn
  have hb : Integrable (K.indicator fun _ : EuclideanSpace ℝ (Fin n) => max 0 C) volume := by
    rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
    exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
  refine hb.mono' hw.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ K
  · rw [indicator_of_mem hy]
    exact (hC y hy).trans (le_max_right 0 C)
  · have hyR : R' < ‖y‖ := by simpa [K, mem_closedBall_zero_iff] using hy
    have hR : R < ‖y‖ := lt_of_le_of_lt ((le_max_right 0 R).trans (by simp [R'])) hyR
    rw [hzero y hR, norm_zero, indicator_of_notMem hy]

private theorem integral_mul_fderiv_eq_neg {n : ℕ}
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    {R : ℝ} (hzero : ∀ y : EuclideanSpace ℝ (Fin n), R < ‖y‖ → ψ y = 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    (∫ y : EuclideanSpace ℝ (Fin n), φ y * fderiv ℝ ψ y v) =
      -∫ y : EuclideanSpace ℝ (Fin n), fderiv ℝ φ y v * ψ y := by
  have hw_c1 : ContDiff ℝ 1 (fun y => φ y * ψ y) := hφ.mul hψ
  have hw_zero : ∀ y : EuclideanSpace ℝ (Fin n), R < ‖y‖ → φ y * ψ y = 0 := by
    intro y hy
    rw [hzero y hy, mul_zero]
  have hzero_dψ : ∀ y : EuclideanSpace ℝ (Fin n), R < ‖y‖ → fderiv ℝ ψ y v = 0 := by
    intro y hy
    have hev : ψ =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hy)
        fun z hz => hzero z hz
    rw [hev.fderiv_eq, fderiv_const_apply]
    simp
  have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) => φ y * fderiv ℝ ψ y v) volume := by
    have hc : Continuous fun y => φ y * fderiv ℝ ψ y v :=
      hφ.continuous.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    exact integrable_of_continuous_ball_vanish hc fun y hy => by rw [hzero_dψ y hy, mul_zero]
  have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin n) => fderiv ℝ φ y v * ψ y) volume := by
    have hc : Continuous fun y => fderiv ℝ φ y v * ψ y :=
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hψ.continuous
    exact integrable_of_continuous_ball_vanish hc fun y hy => by rw [hzero y hy, mul_zero]
  have hsum_zero := integral_fderiv_eq_zero_of_ball_vanish hw_c1 hw_zero v
  have hprod_deriv : ∀ y : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fun z => φ z * ψ z) y v = φ y * fderiv ℝ ψ y v + fderiv ℝ φ y v * ψ y := by
    intro y
    have hdφ := ((hφ.differentiable one_ne_zero) y).hasFDerivAt
    have hdψ := ((hψ.differentiable one_ne_zero) y).hasFDerivAt
    change (fderiv ℝ (φ * ψ) y) v = φ y * fderiv ℝ ψ y v + fderiv ℝ φ y v * ψ y
    rw [(hdφ.mul hdψ).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp_rw [hprod_deriv] at hsum_zero
  rw [integral_add hint1 hint2] at hsum_zero
  linarith

private theorem integral_heatKernel_laplacian_shift {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    {R : ℝ} (hg_zero : ∀ z : EuclideanSpace ℝ (Fin n), R < ‖z‖ → g z = 0)
    (x : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    (∫ y : EuclideanSpace ℝ (Fin n),
        heatKernel n y σ *
          ∑ i : Fin n,
            fderiv ℝ (fderiv ℝ g) (x - y)
              (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
      ∫ y : EuclideanSpace ℝ (Fin n),
        deriv (fun s => heatKernel n y s) σ * g (x - y) := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => heatKernel n y σ
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (heatKernel_contDiffOn (n := n)).comp_contDiff
      (contDiff_id.prodMk contDiff_const) fun _ => hσ
  set Rx : ℝ := max 0 R + ‖x‖
  have h_shift_out : ∀ y : EuclideanSpace ℝ (Fin n), Rx < ‖y‖ → R < ‖x - y‖ := by
    intro y hy
    have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      calc
        ‖y‖ = ‖x - (x - y)‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
        _ = ‖x - y‖ + ‖x‖ := add_comm _ _
    simp only [Rx] at hy
    linarith [le_max_right 0 R]
  have hterm : ∀ i : Fin n,
      (∫ y : EuclideanSpace ℝ (Fin n),
          φ y * fderiv ℝ (fderiv ℝ g) (x - y)
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
        ∫ y : EuclideanSpace ℝ (Fin n),
          fderiv ℝ (fderiv ℝ φ) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) * g (x - y) := by
    intro i
    set ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    let ψ₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => -fderiv ℝ g (x - y) ei
    have hψ₁_c1 : ContDiff ℝ 1 ψ₁ := by
      have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) le_rfl
      exact ((hg'.comp (contDiff_const.sub contDiff_id)).clm_apply contDiff_const).neg
    have hψ₁_zero : ∀ y : EuclideanSpace ℝ (Fin n), Rx < ‖y‖ → ψ₁ y = 0 := by
      intro y hy
      have hev : g =ᶠ[𝓝 (x - y)] fun _ => (0 : ℝ) :=
        Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds
          (h_shift_out y hy)) fun z hz => hg_zero z hz
      dsimp only [ψ₁]
      rw [hev.fderiv_eq, fderiv_const_apply, zero_apply, neg_zero]
    have hdψ₁ : ∀ y : EuclideanSpace ℝ (Fin n),
        fderiv ℝ ψ₁ y ei = fderiv ℝ (fderiv ℝ g) (x - y) ei ei := by
      intro y
      let evi : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ ei
      have hg'_diff : DifferentiableAt ℝ (fderiv ℝ g) (x - y) :=
        ((hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) (x - y)
      have hsub_d := (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
      have hneg_d := ((evi.hasFDerivAt.comp (x - y) hg'_diff.hasFDerivAt).comp y hsub_d).neg
      have hneg_d' := hneg_d.congr_of_eventuallyEq (Eventually.of_forall fun z =>
        show ψ₁ z = _ from rfl)
      rw [hneg_d'.fderiv]
      simp [evi]
    let φ₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => fderiv ℝ φ y ei
    have hφ₁_c1 : ContDiff ℝ 1 φ₁ :=
      ((hφ_smooth.of_le (m := 2) (by simp)).fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
    have hdφ₁ : ∀ y : EuclideanSpace ℝ (Fin n),
        fderiv ℝ φ₁ y ei = fderiv ℝ (fderiv ℝ φ) y ei ei := by
      intro y
      let evi : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ ei
      have hφ'_diff : DifferentiableAt ℝ (fderiv ℝ φ) y :=
        (((hφ_smooth.of_le (m := 2) (by simp)).fderiv_right (m := 1) le_rfl).differentiable
          one_ne_zero) y
      have hc := (evi.hasFDerivAt.comp y hφ'_diff.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun z => show φ₁ z = _ from rfl)
      rw [hc.fderiv]
      rfl
    let ψ₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => g (x - y)
    have hψ₀_c1 : ContDiff ℝ 1 ψ₀ :=
      (hg.of_le (by norm_num)).comp (contDiff_const.sub contDiff_id)
    have hψ₀_zero : ∀ y : EuclideanSpace ℝ (Fin n), Rx < ‖y‖ → ψ₀ y = 0 :=
      fun y hy => hg_zero (x - y) (h_shift_out y hy)
    have hdψ₀ : ∀ y : EuclideanSpace ℝ (Fin n), fderiv ℝ ψ₀ y ei = ψ₁ y := by
      intro y
      have hg_d := ((hg.differentiable (by norm_num)) (x - y)).hasFDerivAt
      have hc := (hg_d.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => show ψ₀ z = _ from rfl)
      rw [hc.fderiv]
      simp [ψ₁]
    have hibp1 := integral_mul_fderiv_eq_neg (hφ_smooth.of_le (by simp)) hψ₁_c1 hψ₁_zero ei
    have hibp2 := integral_mul_fderiv_eq_neg hφ₁_c1 hψ₀_c1 hψ₀_zero ei
    simp_rw [hdψ₁] at hibp1
    simp_rw [hdψ₀, hdφ₁] at hibp2
    change (∫ y, φ y * fderiv ℝ (fderiv ℝ g) (x - y) ei ei) =
      ∫ y, fderiv ℝ (fderiv ℝ φ) y ei ei * ψ₀ y
    have hcomm : (∫ y, φ₁ y * ψ₁ y) = ∫ y, fderiv ℝ φ y ei * ψ₁ y := rfl
    linarith
  have hint_lhs : ∀ i : Fin n, Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      φ y * fderiv ℝ (fderiv ℝ g) (x - y)
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) volume := by
    intro i
    have hc : Continuous fun y : EuclideanSpace ℝ (Fin n) =>
        φ y * fderiv ℝ (fderiv ℝ g) (x - y)
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
      have hg2 : Continuous (fderiv ℝ (fderiv ℝ g)) :=
        (hg.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
      have hcomp : Continuous (fun y : EuclideanSpace ℝ (Fin n) =>
          fderiv ℝ (fderiv ℝ g) (x - y)) :=
        hg2.comp ((continuous_const (y := x)).sub continuous_id)
      exact hφ_smooth.continuous.mul
        ((hcomp.clm_apply continuous_const).clm_apply continuous_const)
    refine integrable_of_continuous_ball_vanish hc (R := Rx) fun y hy => ?_
    have hxz : R < ‖x - y‖ := h_shift_out y hy
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin n) | R < ‖z‖} :=
      isOpen_lt continuous_const continuous_norm
    have hev1 : fderiv ℝ g =ᶠ[𝓝 (x - y)] fun _ => (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
      filter_upwards [hopen.mem_nhds hxz] with w hw
      have hw_ev : g =ᶠ[𝓝 w] fun _ => (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hw) fun z hz => hg_zero z hz
      rw [hw_ev.fderiv_eq, fderiv_const_apply]
    rw [hev1.fderiv_eq, fderiv_const_apply]
    simp
  have hint_rhs : ∀ i : Fin n, Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      fderiv ℝ (fderiv ℝ φ) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) * g (x - y)) volume := by
    intro i
    have hc : Continuous fun y : EuclideanSpace ℝ (Fin n) =>
        fderiv ℝ (fderiv ℝ φ) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) * g (x - y) := by
      have hφ2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
        (((hφ_smooth.of_le (m := 2) (by simp)).fderiv_right (m := 1) le_rfl).continuous_fderiv
          one_ne_zero)
      exact ((hφ2.clm_apply continuous_const).clm_apply continuous_const).mul
        (hg.continuous.comp (continuous_const.sub continuous_id))
    exact integrable_of_continuous_ball_vanish hc fun y hy => by
      rw [hg_zero (x - y) (h_shift_out y hy), mul_zero]
  calc
    (∫ y : EuclideanSpace ℝ (Fin n),
        φ y * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ g) (x - y)
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
      = ∫ y : EuclideanSpace ℝ (Fin n),
          ∑ i : Fin n, φ y *
            fderiv ℝ (fderiv ℝ g) (x - y)
              (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [Finset.mul_sum]
    _ = ∑ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
          φ y * fderiv ℝ (fderiv ℝ g) (x - y)
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) :=
        integral_finsetSum _ fun i _ => hint_lhs i
    _ = ∑ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
          fderiv ℝ (fderiv ℝ φ) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) * g (x - y) := by
        simp_rw [hterm]
    _ = ∫ y : EuclideanSpace ℝ (Fin n),
          ∑ i : Fin n, fderiv ℝ (fderiv ℝ φ) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) * g (x - y) :=
        (integral_finsetSum _ fun i _ => hint_rhs i).symm
    _ = ∫ y : EuclideanSpace ℝ (Fin n),
          deriv (fun s => heatKernel n y s) σ * g (x - y) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only [φ]
        rw [← Finset.sum_mul]
        have hkeq := sub_eq_zero.mp (heatKernel_heat_eq y hσ)
        rw [← hkeq]

/-! ### Finite-dimensional coordinate expansion and spatial differentiation of slice integrals -/

private theorem clm_eq_sum_single_proj {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    L = ∑ i : Fin n, L (EuclideanSpace.single i 1) •
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
  ext v
  have hv : ∑ i : Fin n, v.ofLp i • EuclideanSpace.single i (1 : ℝ) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← hv, map_sum]
  simp only [sum_apply, smul_apply, EuclideanSpace.coe_proj, map_smul, smul_eq_mul, mul_comm]

private theorem norm_clm_le_sum_single {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i : Fin n, |L (EuclideanSpace.single i 1)| *
      ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)‖ := by
  conv_lhs => rw [clm_eq_sum_single_proj L]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]

private theorem hasFDerivAt_integral_duhamelSlice {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hG_cont : Continuous G)
    {MG : ℝ} (hMG_nn : 0 ≤ MG) (hG_bdd : ∀ p, |G p| ≤ MG)
    {G' : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hG'_cont : ∀ i, Continuous (G' i))
    {MG' : Fin n → ℝ} (hMG'_nn : ∀ i, 0 ≤ MG' i)
    (hG'_bdd : ∀ i p, |G' i p| ≤ MG' i)
    {t : ℝ} (ht : 0 < t)
    (hG_c1 : ∀ σ ∈ Ioo (0 : ℝ) t, ContDiff ℝ 1 (fun u => G (u, t - σ)))
    (hG_deriv : ∀ σ ∈ Ioo (0 : ℝ) t, ∀ (u : EuclideanSpace ℝ (Fin n)) (i : Fin n),
      fderiv ℝ (fun w => G (w, t - σ)) u (EuclideanSpace.single i 1) = G' i (u, t - σ))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z => ∫ σ in (0 : ℝ)..t, duhamelSlice G z t σ)
      (∑ i : Fin n, (∫ σ in (0 : ℝ)..t, duhamelSlice (G' i) x t σ) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
  set Mgrad : ℝ := ∑ i : Fin n, MG' i *
    ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)‖
  have hy_fderiv : ∀ σ ∈ Ioo (0 : ℝ) t, ∀ z : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (fun w => duhamelSlice G w t σ)
        (∑ i : Fin n, duhamelSlice (G' i) z t σ •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) z := by
    intro σ hσ z
    have hσ_pos : 0 < σ := hσ.1
    have hg_c1 : ContDiff ℝ 1 (fun u => G (u, t - σ)) := hG_c1 σ hσ
    have heq_fn : (fun w => duhamelSlice G w t σ) =
        fun w => ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n y σ * G (w - y, t - σ) := by
      ext w
      exact duhamelSlice_of_pos G w t hσ_pos
    rw [heq_fn]
    have hF : HasFDerivAt
        (fun w : EuclideanSpace ℝ (Fin n) =>
          ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n y σ * G (w - y, t - σ))
        (∫ y : EuclideanSpace ℝ (Fin n),
          heatKernel n y σ • fderiv ℝ (fun u => G (u, t - σ)) (z - y)) z := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
        (F := fun w y => heatKernel n y σ * G (w - y, t - σ))
        (F' := fun w y => heatKernel n y σ • fderiv ℝ (fun u => G (u, t - σ)) (w - y))
        (bound := fun y => Mgrad * heatKernel n y σ)
        univ_mem ?_ ?_ ?_ ?_ ?_ ?_
      · refine Eventually.of_forall fun w => ?_
        have hk : Continuous fun y : EuclideanSpace ℝ (Fin n) => heatKernel n y σ :=
          (heatKernel_contDiffOn (n := n)).continuousOn.comp_continuous
            (continuous_id.prodMk continuous_const) fun _ => hσ_pos
        exact (hk.mul (hg_c1.continuous.comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable
      · exact integrable_heatKernel_mul_shifted hG_cont hG_bdd z t hσ_pos
      · have hk : Continuous fun y : EuclideanSpace ℝ (Fin n) => heatKernel n y σ :=
          (heatKernel_contDiffOn (n := n)).continuousOn.comp_continuous
            (continuous_id.prodMk continuous_const) fun _ => hσ_pos
        have hfd : Continuous (fderiv ℝ (fun u => G (u, t - σ))) :=
          hg_c1.continuous_fderiv one_ne_zero
        exact (hk.smul (hfd.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      · refine Eventually.of_forall fun y w _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (heatKernel_nonneg y hσ_pos), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (heatKernel_nonneg y hσ_pos)
        refine (norm_clm_le_sum_single _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [hG_deriv σ hσ (w - y) i]
        exact mul_le_mul_of_nonneg_right (hG'_bdd i (w - y, t - σ)) (norm_nonneg _)
      · exact (integrable_heatKernel (n := n) hσ_pos).const_mul Mgrad
      · refine Eventually.of_forall fun y w _ => ?_
        have hfd_w : HasFDerivAt (fun u => G (u, t - σ))
            (fderiv ℝ (fun u => G (u, t - σ)) (w - y)) (w - y) :=
          ((hg_c1.differentiable one_ne_zero) (w - y)).hasFDerivAt
        have hc := hfd_w.comp w ((hasFDerivAt_id w).sub_const y)
        rw [ContinuousLinearMap.comp_id] at hc
        exact (hc.const_smul (heatKernel n y σ)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl)
    have hval_eq : (∫ y : EuclideanSpace ℝ (Fin n),
          heatKernel n y σ • fderiv ℝ (fun u => G (u, t - σ)) (z - y)) =
        ∑ i : Fin n, duhamelSlice (G' i) z t σ •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
      ext v
      have hint_clm : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
          heatKernel n y σ • fderiv ℝ (fun u => G (u, t - σ)) (z - y)) volume := by
        have hk : Continuous fun y : EuclideanSpace ℝ (Fin n) => heatKernel n y σ :=
          (heatKernel_contDiffOn (n := n)).continuousOn.comp_continuous
            (continuous_id.prodMk continuous_const) fun _ => hσ_pos
        have hfd : Continuous (fderiv ℝ (fun u => G (u, t - σ))) :=
          hg_c1.continuous_fderiv one_ne_zero
        refine ((integrable_heatKernel (n := n) hσ_pos).const_mul Mgrad).mono'
          (hk.smul (hfd.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
          (Eventually.of_forall fun y => ?_)
        rw [norm_smul, Real.norm_of_nonneg (heatKernel_nonneg y hσ_pos), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (heatKernel_nonneg y hσ_pos)
        refine (norm_clm_le_sum_single _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [hG_deriv σ hσ (z - y) i]
        exact mul_le_mul_of_nonneg_right (hG'_bdd i (z - y, t - σ)) (norm_nonneg _)
      rw [ContinuousLinearMap.integral_apply hint_clm]
      simp only [sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
      have hint_i : ∀ i : Fin n, Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
          (heatKernel n y σ * G' i (z - y, t - σ)) * v i) volume :=
        fun i => (integrable_heatKernel_mul_shifted (hG'_cont i) (hG'_bdd i) z t hσ_pos).mul_const _
      have hrhs_eq : ∀ i : Fin n,
          duhamelSlice (G' i) z t σ * v i =
            ∫ y : EuclideanSpace ℝ (Fin n),
              (heatKernel n y σ * G' i (z - y, t - σ)) * v i := by
        intro i
        rw [duhamelSlice_of_pos (G' i) z t hσ_pos, MeasureTheory.integral_mul_const]
      simp_rw [hrhs_eq]
      rw [← integral_finsetSum _ fun i _ => hint_i i]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      have hv_exp := DFunLike.congr_fun
        (clm_eq_sum_single_proj (fderiv ℝ (fun u => G (u, t - σ)) (z - y))) v
      rw [hv_exp]
      simp only [sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hG_deriv σ hσ (z - y) i]
      ring
    rwa [hval_eq] at hF
  have hIoo_ae : ∀ᵐ σ ∂(volume.restrict (uIoc 0 t)), σ ∈ Ioo 0 t := by
    rw [uIoc_of_le ht.le]
    exact ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc (ae_restrict_mem measurableSet_Ioo)
  let F' : EuclideanSpace ℝ (Fin n) → ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun z σ => ∑ i : Fin n, duhamelSlice (G' i) z t σ •
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  have hF'_term : ∀ z (i : Fin n), IntervalIntegrable
      (fun σ => duhamelSlice (G' i) z t σ •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) volume 0 t :=
    fun z i => (intervalIntegrable_duhamelSlice (hG'_cont i) (hMG'_nn i) (hG'_bdd i)
      z t 0 t le_rfl ht.le).smul_continuousOn continuousOn_const
  have hF'_int : ∀ z, IntervalIntegrable (F' z) volume 0 t := by
    intro z
    have hsum_fn : F' z = ∑ i : Fin n, fun σ => duhamelSlice (G' i) z t σ •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
      ext σ; simp [F']
    rw [hsum_fn]
    exact IntervalIntegrable.sum Finset.univ fun i _ => hF'_term z i
  have hparam := hasFDerivAt_integral_of_dominated_of_fderiv_le'' (s := univ) (x₀ := x)
    (a := 0) (b := t) (μ := volume)
    (F := fun z σ => duhamelSlice G z t σ)
    (F' := F')
    (bound := fun _ => Mgrad)
    univ_mem
    (Eventually.of_forall fun z =>
      (intervalIntegrable_duhamelSlice hG_cont hMG_nn hG_bdd z t 0 t
        le_rfl ht.le).aestronglyMeasurable_restrict_uIoc)
    (intervalIntegrable_duhamelSlice hG_cont hMG_nn hG_bdd x t 0 t le_rfl ht.le)
    (hF'_int x).aestronglyMeasurable_restrict_uIoc
    (hIoo_ae.mono fun σ _ z _ => by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (abs_duhamelSlice_le (hG'_cont i) (hMG'_nn i) (hG'_bdd i) z t σ) (norm_nonneg _))
    intervalIntegrable_const
    (hIoo_ae.mono fun σ hσ z _ => hy_fderiv σ hσ z)
  have hsum_int : (∫ σ in (0 : ℝ)..t, F' x σ) =
      ∑ i : Fin n, (∫ σ in (0 : ℝ)..t, duhamelSlice (G' i) x t σ) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
    rw [intervalIntegral.integral_finsetSum fun i _ => hF'_term x i]
    exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_smul_const _ _
  rwa [hsum_int] at hparam

/-! ### Modular components of Evans §2.3.1, Theorem 2 -/

private theorem heatDuhamel_eq_slice_integral {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hH0_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ => fTimeExt f p.1 p.2))
    {MH0 : ℝ} (hMH0_nn : 0 ≤ MH0)
    (hH0_bdd : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |fTimeExt f p.1 p.2| ≤ MH0)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    (∀ s ∈ Ioo 0 t,
      Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        heatKernel n (x - y) (t - s) * f y s) volume) ∧
    IntervalIntegrable
      (fun s => ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n (x - y) (t - s) * f y s)
      volume 0 t ∧
    heatDuhamel f x t =
      ∫ σ in (0 : ℝ)..t,
        duhamelSlice (fun p => fTimeExt f p.1 p.2) x t σ := by
  let H0 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => fTimeExt f p.1 p.2
  have hint_y : ∀ s ∈ Ioo 0 t, Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      heatKernel n (x - y) (t - s) * f y s) volume := by
    intro s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hshift := (integrable_heatKernel_mul_shifted hH0_cont hH0_bdd x t hts).comp_sub_left x
    refine hshift.congr (Eventually.of_forall fun y => ?_)
    dsimp only [H0]
    rw [sub_sub_cancel, sub_sub_cancel, fTimeExt_of_nonneg f y hs.1.le]
  have h_ae_eq :
      (fun s => ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n (x - y) (t - s) * f y s)
        =ᵐ[volume.restrict (uIoc 0 t)]
      (fun s => duhamelSlice H0 x t (t - s)) := by
    rw [uIoc_of_le ht.le]
    filter_upwards [ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc
      (ae_restrict_mem measurableSet_Ioo)] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [duhamelSlice_of_pos H0 x t hts]
    have hsub := integral_sub_left_eq_self
      (fun y : EuclideanSpace ℝ (Fin n) => heatKernel n y (t - s) * H0 (x - y, t - (t - s)))
      volume x
    refine (MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)).trans hsub
    dsimp only [H0]
    rw [sub_sub_cancel, sub_sub_cancel, fTimeExt_of_nonneg f y hs.1.le]
  have hint_slice : IntervalIntegrable (fun s => duhamelSlice H0 x t (t - s)) volume 0 t := by
    have hcont : ContinuousOn (fun s : ℝ => duhamelSlice H0 x t (t - s)) (uIcc 0 t) := by
      rw [uIcc_of_le ht.le]
      exact ContinuousOn.comp
        (g := fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ => duhamelSlice H0 q.1.1 q.1.2 q.2)
        (f := fun s : ℝ => ((x, t), t - s))
        (continuousOn_duhamelSlice hH0_cont hMH0_nn hH0_bdd)
        (continuousOn_const.prodMk (continuousOn_const.sub continuousOn_id))
        fun s hs => sub_nonneg.mpr hs.2
    exact hcont.intervalIntegrable
  have hint_orig := hint_slice.congr_ae (EventuallyEq.symm h_ae_eq)
  refine ⟨hint_y, hint_orig, ?_⟩
  unfold heatDuhamel
  rw [intervalIntegral.integral_congr_ae_restrict h_ae_eq]
  have hcomp := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
    (f := fun σ => duhamelSlice H0 x t σ) t
  simp only [sub_self, sub_zero] at hcomp
  exact hcomp

private theorem heatDuhamel_spatial_c2 {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hfx : ∀ t : ℝ, 0 ≤ t → ContDiff ℝ 2 (fun x => f x t))
    (hH0_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ => fTimeExt f p.1 p.2))
    {MH0 : ℝ} (hMH0_nn : 0 ≤ MH0)
    (hH0_bdd : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |fTimeExt f p.1 p.2| ≤ MH0)
    (hHx_cont : ∀ i : Fin n, Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      fderiv ℝ (fun y => f y (max p.2 0)) p.1 (EuclideanSpace.single i 1)))
    {Mfx : Fin n → ℝ} (hMfx_nn : ∀ i, 0 ≤ Mfx i)
    (hHx_bdd : ∀ (i : Fin n) (p : EuclideanSpace ℝ (Fin n) × ℝ),
      |fderiv ℝ (fun y => f y (max p.2 0)) p.1 (EuclideanSpace.single i 1)| ≤ Mfx i)
    (hHxx_cont : ∀ i j : Fin n, Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      fderiv ℝ (fderiv ℝ (fun y => f y (max p.2 0))) p.1
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
    {Mfxx : Fin n → Fin n → ℝ} (hMfxx_nn : ∀ i j, 0 ≤ Mfxx i j)
    (hHxx_bdd : ∀ (i j : Fin n) (p : EuclideanSpace ℝ (Fin n) × ℝ),
      |fderiv ℝ (fderiv ℝ (fun y => f y (max p.2 0))) p.1
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ Mfxx i j)
    {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (fun x => heatDuhamel f x t) ∧
    (∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin n),
      fderiv ℝ (fun y => heatDuhamel f y t) x (EuclideanSpace.single i 1) =
        ∫ σ in (0 : ℝ)..t, duhamelSlice
          (fun p => fderiv ℝ (fun y => f y (max p.2 0)) p.1 (EuclideanSpace.single i 1))
          x t σ) ∧
    (∀ (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n),
      fderiv ℝ (fderiv ℝ (fun y => heatDuhamel f y t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        ∫ σ in (0 : ℝ)..t, duhamelSlice
          (fun p => fderiv ℝ (fderiv ℝ (fun y => f y (max p.2 0))) p.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          x t σ) := by
  let H0 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => fTimeExt f p.1 p.2
  let Hx : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun i p => fderiv ℝ (fun y => f y (max p.2 0)) p.1 (EuclideanSpace.single i 1)
  let Hxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun i j p => fderiv ℝ (fderiv ℝ (fun y => f y (max p.2 0))) p.1
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hduhamel_eq : (fun z => heatDuhamel f z t) =
      fun z => ∫ σ in (0 : ℝ)..t, duhamelSlice H0 z t σ :=
    funext fun z => (heatDuhamel_eq_slice_integral hH0_cont hMH0_nn hH0_bdd z ht).2.2
  have hfd1_at : ∀ x : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (fun z => heatDuhamel f z t)
        (∑ i : Fin n, (∫ σ in (0 : ℝ)..t, duhamelSlice (Hx i) x t σ) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
    intro x
    rw [hduhamel_eq]
    refine hasFDerivAt_integral_duhamelSlice hH0_cont hMH0_nn hH0_bdd
      hHx_cont hMfx_nn hHx_bdd ht ?_ ?_ x
    · intro σ hσ
      have htσ_nn : 0 ≤ t - σ := (sub_pos.mpr hσ.2).le
      have heq : (fun u => H0 (u, t - σ)) = fun u => f u (t - σ) :=
        funext fun u => fTimeExt_of_nonneg f u htσ_nn
      rw [heq]
      exact (hfx (t - σ) htσ_nn).of_le (by norm_num)
    · intro σ hσ u i
      have htσ_nn : 0 ≤ t - σ := (sub_pos.mpr hσ.2).le
      have heq : (fun w => H0 (w, t - σ)) = fun w => f w (t - σ) :=
        funext fun w => fTimeExt_of_nonneg f w htσ_nn
      rw [heq]
      simp [max_eq_left htσ_nn]
  have hux_formula : ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin n),
      fderiv ℝ (fun y => heatDuhamel f y t) x (EuclideanSpace.single i 1) =
        ∫ σ in (0 : ℝ)..t, duhamelSlice (Hx i) x t σ := by
    intro x i
    rw [(hfd1_at x).fderiv]
    simp [sum_apply, smul_apply]
  have hfd2_coord : ∀ (j : Fin n) (x : EuclideanSpace ℝ (Fin n)),
      HasFDerivAt (fun z => ∫ σ in (0 : ℝ)..t, duhamelSlice (Hx j) z t σ)
        (∑ i : Fin n, (∫ σ in (0 : ℝ)..t, duhamelSlice (Hxx i j) x t σ) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
    intro j x
    refine hasFDerivAt_integral_duhamelSlice (hHx_cont j) (hMfx_nn j) (hHx_bdd j)
      (fun i => hHxx_cont i j) (fun i => hMfxx_nn i j) (fun i => hHxx_bdd i j) ht ?_ ?_ x
    · intro σ hσ
      have htσ_nn : 0 ≤ t - σ := (sub_pos.mpr hσ.2).le
      have heq : (fun u => Hx j (u, t - σ)) =
          fun u => fderiv ℝ (fun y => f y (t - σ)) u (EuclideanSpace.single j 1) := by
        ext u; simp [Hx, max_eq_left htσ_nn]
      rw [heq]
      exact ((hfx (t - σ) htσ_nn).fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
    · intro σ hσ u i
      have htσ_nn : 0 ≤ t - σ := (sub_pos.mpr hσ.2).le
      set ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
      let evj : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ ej
      have hfd_d := (((hfx (t - σ) htσ_nn).fderiv_right (m := 1) le_rfl).differentiable
        one_ne_zero) u
      have hev : (fun w => Hx j (w, t - σ)) =ᶠ[𝓝 u]
          (evj ∘ fderiv ℝ (fun y => f y (t - σ))) :=
        Eventually.of_forall fun w => by simp [Hx, evj, ej, max_eq_left htσ_nn]
      have hc := (evj.hasFDerivAt.comp u hfd_d.hasFDerivAt).congr_of_eventuallyEq hev
      rw [hc.fderiv]
      simp [evj, ej, max_eq_left htσ_nn]
  have hfd1_eq : fderiv ℝ (fun y => heatDuhamel f y t) =
      fun z => ∑ j : Fin n, (∫ σ in (0 : ℝ)..t, duhamelSlice (Hx j) z t σ) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    funext fun z => (hfd1_at z).fderiv
  have hfd2_at : ∀ x : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (fderiv ℝ (fun y => heatDuhamel f y t))
        (∑ j : Fin n,
          (∑ i : Fin n, (∫ σ in (0 : ℝ)..t, duhamelSlice (Hxx i j) x t σ) •
            (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).smulRight
              (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
    intro x
    have hsum_fn : fderiv ℝ (fun y => heatDuhamel f y t) =
        ∑ j : Fin n, fun z => (∫ σ in (0 : ℝ)..t, duhamelSlice (Hx j) z t σ) •
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
      ext z v; simp [hfd1_eq, sum_apply]
    rw [hsum_fn]
    exact HasFDerivAt.sum fun j _ =>
      (hfd2_coord j x).smul_const (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  have hfxx_formula : ∀ (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n),
      fderiv ℝ (fderiv ℝ (fun y => heatDuhamel f y t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        ∫ σ in (0 : ℝ)..t, duhamelSlice (Hxx i j) x t σ := by
    intro x i j
    rw [(hfd2_at x).fderiv]
    simp [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply]
  have hc2 : ContDiff ℝ 2 (fun x => heatDuhamel f x t) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hfd1_at x).differentiableAt, by simp, ?_⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hfd2_at x).differentiableAt, by simp, ?_⟩
    rw [contDiff_zero]
    have hfd2_eq : fderiv ℝ (fderiv ℝ (fun y => heatDuhamel f y t)) =
        fun x => ∑ j : Fin n,
          (∑ i : Fin n, (∫ σ in (0 : ℝ)..t, duhamelSlice (Hxx i j) x t σ) •
            (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).smulRight
              (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      funext fun x => (hfd2_at x).fderiv
    rw [hfd2_eq]
    refine continuous_finsetSum Finset.univ fun j _ => ?_
    let smR := ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    have h_inner : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        ∑ i : Fin n, (∫ σ in (0 : ℝ)..t, duhamelSlice (Hxx i j) x t σ) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) := by
      refine continuous_finsetSum Finset.univ fun i _ => ?_
      have hc_ij : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
          ∫ σ in (0 : ℝ)..t, duhamelSlice (Hxx i j) x t σ) :=
        (continuousOn_integral_duhamelSlice (hHxx_cont i j) (hMfxx_nn i j)
          (hHxx_bdd i j)).comp_continuous (continuous_id.prodMk continuous_const) fun _ => ht
      exact hc_ij.smul continuous_const
    exact (smR.continuous.comp h_inner).clm_apply continuous_const
  exact ⟨hc2, hux_formula, hfxx_formula⟩

private theorem heatDuhamel_hasDerivAt_time {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hft : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => f x t) (Ici 0))
    (hH0_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ => fTimeExt f p.1 p.2))
    {MH0 : ℝ} (hMH0_nn : 0 ≤ MH0)
    (hH0_bdd : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |fTimeExt f p.1 p.2| ≤ MH0)
    (hHt_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ => ftTimeExt f p.1 p.2))
    {MHt : ℝ} (hMHt_nn : 0 ≤ MHt)
    (hHt_bdd : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |ftTimeExt f p.1 p.2| ≤ MHt)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => heatDuhamel f x s)
      (duhamelSlice (fun p => fTimeExt f p.1 p.2) x t t +
        ∫ σ in (0 : ℝ)..t, duhamelSlice (fun p => ftTimeExt f p.1 p.2) x t σ) t := by
  let H0 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => fTimeExt f p.1 p.2
  let Ht : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => ftTimeExt f p.1 p.2
  have hslice_t_deriv : ∀ {σ : ℝ}, 0 ≤ σ → ∀ τ : ℝ,
      HasDerivAt (fun r => duhamelSlice H0 x r σ) (duhamelSlice Ht x τ σ) τ := by
    intro σ hσ_nn τ
    rcases eq_or_lt_of_le hσ_nn with rfl | hσ_pos
    · simp only [duhamelSlice_of_nonpos _ _ _ le_rfl, H0, Ht]
      exact hasDerivAt_fTimeExt hft x τ
    · simp only [duhamelSlice_of_pos _ _ _ hσ_pos]
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (x₀ := τ)
        (F := fun r y => heatKernel n y σ * H0 (x - y, r - σ))
        (F' := fun r y => heatKernel n y σ * Ht (x - y, r - σ))
        (bound := fun y => MHt * heatKernel n y σ)
        univ_mem
        (Eventually.of_forall fun r =>
          (integrable_heatKernel_mul_shifted hH0_cont hH0_bdd x r hσ_pos).1)
        (integrable_heatKernel_mul_shifted hH0_cont hH0_bdd x τ hσ_pos)
        (integrable_heatKernel_mul_shifted hHt_cont hHt_bdd x τ hσ_pos).1
        (Eventually.of_forall fun y r _ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg y hσ_pos), mul_comm]
          exact mul_le_mul_of_nonneg_right (hHt_bdd _) (heatKernel_nonneg y hσ_pos))
        ((integrable_heatKernel (n := n) hσ_pos).const_mul MHt)
        (Eventually.of_forall fun y r _ => by
          have hd := (hasDerivAt_fTimeExt hft (x - y) (r - σ)).comp_sub_const r σ
          simpa [H0, Ht] using hd.const_mul (heatKernel n y σ))).2
  have hIoc_nn : ∀ᵐ σ ∂(volume.restrict (uIoc 0 t)), 0 ≤ σ := by
    rw [uIoc_of_le ht.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ using hσ.1.le
  have hfixed_deriv : HasDerivAt
      (fun r : ℝ => ∫ σ in (0 : ℝ)..t, duhamelSlice H0 x r σ)
      (∫ σ in (0 : ℝ)..t, duhamelSlice Ht x t σ) t := by
    have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le'' (s := univ) (x₀ := t)
      (a := 0) (b := t) (μ := volume)
      (F := fun r σ => duhamelSlice H0 x r σ)
      (F' := fun r σ => duhamelSlice Ht x r σ • (1 : ℝ →L[ℝ] ℝ))
      (bound := fun _ => MHt)
      univ_mem
      (Eventually.of_forall fun r =>
        (intervalIntegrable_duhamelSlice hH0_cont hMH0_nn hH0_bdd x r 0 t
          le_rfl ht.le).aestronglyMeasurable_restrict_uIoc)
      (intervalIntegrable_duhamelSlice hH0_cont hMH0_nn hH0_bdd x t 0 t le_rfl ht.le)
      (((intervalIntegrable_duhamelSlice hHt_cont hMHt_nn hHt_bdd x t 0 t
          le_rfl ht.le).smul_continuousOn continuousOn_const).aestronglyMeasurable_restrict_uIoc)
      (hIoc_nn.mono fun σ _ r _ => by
        rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs]
        exact abs_duhamelSlice_le hHt_cont hMHt_nn hHt_bdd x r σ)
      intervalIntegrable_const
      (hIoc_nn.mono fun σ hσ r _ => by
        have hd_f := (hslice_t_deriv hσ r).hasFDerivAt
        have hclm : ContinuousLinearMap.toSpanSingleton ℝ (duhamelSlice Ht x r σ) =
            duhamelSlice Ht x r σ • (1 : ℝ →L[ℝ] ℝ) := by
          ext; simp
        rwa [hclm] at hd_f)
    have hd := hfderiv.hasDerivAt
    rw [intervalIntegral.integral_smul_const] at hd
    simpa using hd
  have hupper_deriv : HasDerivAt
      (fun r : ℝ => ∫ σ in t..r, duhamelSlice H0 x r σ)
      (duhamelSlice H0 x t t) t := by
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcont_at : ContinuousAt
        (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ => duhamelSlice H0 q.1.1 q.1.2 q.2)
        ((x, t), t) := by
      have hc := continuousOn_duhamelSlice hH0_cont hMH0_nn hH0_bdd ((x, t), t) ht.le
      have hmem : {q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ | 0 ≤ q.2} ∈ 𝓝 ((x, t), t) :=
        Filter.mem_of_superset ((isOpen_lt continuous_const continuous_snd).mem_nhds ht)
          fun q (hq : 0 < q.2) => (hq.le : 0 ≤ q.2)
      exact hc.continuousAt hmem
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_at (ε / 2) (half_pos hε)
    set δ' : ℝ := min (t / 2) δ
    have hδ'_pos : 0 < δ' := lt_min (half_pos ht) hδ_pos
    refine ⟨δ', hδ'_pos, fun h hh_ne hh_dist => ?_⟩
    have hh_nz : h ≠ 0 := hh_ne
    rw [Real.dist_eq, sub_zero] at hh_dist
    have ht_add_pos : 0 < t + h := by
      have h1 : |h| < t / 2 := lt_of_lt_of_le hh_dist (min_le_left _ _)
      rw [abs_lt] at h1
      linarith
    have hh_lt_δ : |h| < δ := lt_of_lt_of_le hh_dist (min_le_right _ _)
    rw [intervalIntegral.integral_same, sub_zero, smul_eq_mul]
    have hconst_int : ∫ _σ in t..(t + h), duhamelSlice H0 x t t = h * duhamelSlice H0 x t t := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    have hslope_eq : h⁻¹ * (∫ σ in t..(t + h), duhamelSlice H0 x (t + h) σ) -
          duhamelSlice H0 x t t =
        h⁻¹ * ∫ σ in t..(t + h),
          (duhamelSlice H0 x (t + h) σ - duhamelSlice H0 x t t) := by
      have hint_a : IntervalIntegrable (fun σ => duhamelSlice H0 x (t + h) σ) volume t (t + h) :=
        intervalIntegrable_duhamelSlice hH0_cont hMH0_nn hH0_bdd
          x (t + h) t (t + h) ht.le ht_add_pos.le
      rw [intervalIntegral.integral_sub hint_a intervalIntegrable_const, hconst_int]
      field_simp
    rw [Real.dist_eq, hslope_eq, abs_mul, abs_inv]
    have hint_le : |∫ σ in t..(t + h),
          (duhamelSlice H0 x (t + h) σ - duhamelSlice H0 x t t)| ≤
        (ε / 2) * |t + h - t| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
      have hσ_dist : |σ - t| ≤ |h| := by
        simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hσ)
      have hq_dist : dist ((x, t + h), σ) ((x, t), t) < δ := by
        rw [Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, Real.dist_eq]
        simp only [add_sub_cancel_left]
        exact max_lt (max_lt hδ_pos hh_lt_δ) (lt_of_le_of_lt hσ_dist hh_lt_δ)
      have hlt := hδ hq_dist
      rw [Real.dist_eq] at hlt
      rw [Real.norm_eq_abs]
      exact hlt.le
    calc
      |h|⁻¹ * |∫ σ in t..(t + h),
          (duhamelSlice H0 x (t + h) σ - duhamelSlice H0 x t t)|
        ≤ |h|⁻¹ * ((ε / 2) * |h|) := by
          gcongr
          simpa using hint_le
      _ = ε / 2 := by
          have h_abs_ne : |h| ≠ 0 := abs_ne_zero.mpr hh_nz
          field_simp
      _ < ε := half_lt_self hε
  refine (hupper_deriv.add hfixed_deriv).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr
  have hr_pos : 0 < r := hr
  change heatDuhamel f x r =
    (∫ σ in t..r, duhamelSlice H0 x r σ) + ∫ σ in (0 : ℝ)..t, duhamelSlice H0 x r σ
  rw [(heatDuhamel_eq_slice_integral hH0_cont hMH0_nn hH0_bdd x hr_pos).2.2]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_duhamelSlice hH0_cont hMH0_nn hH0_bdd x r 0 t le_rfl ht.le)
    (intervalIntegrable_duhamelSlice hH0_cont hMH0_nn hH0_bdd x r t r ht.le hr_pos.le)
  exact hadj.symm.trans (add_comm _ _)

private theorem heatDuhamel_pde_identity {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hfx : ∀ t : ℝ, 0 ≤ t → ContDiff ℝ 2 (fun x => f x t))
    (hft : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => f x t) (Ici 0))
    {R : ℝ}
    (hf_zero : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
      0 ≤ t → (R < ‖x‖ ∨ R < t) → f x t = 0)
    (hft_zero : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
      0 ≤ t → (R < ‖x‖ ∨ R < t) → derivWithin (fun s => f x s) (Ici 0) t = 0)
    (hH0_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ => fTimeExt f p.1 p.2))
    {MH0 : ℝ} (hMH0_nn : 0 ≤ MH0)
    (hH0_bdd : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |fTimeExt f p.1 p.2| ≤ MH0)
    (hHt_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ => ftTimeExt f p.1 p.2))
    {MHt : ℝ} (hMHt_nn : 0 ≤ MHt)
    (hHt_bdd : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |ftTimeExt f p.1 p.2| ≤ MHt)
    (hHxx_cont : ∀ i j : Fin n, Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      fderiv ℝ (fderiv ℝ (fun y => f y (max p.2 0))) p.1
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
    {Mfxx : Fin n → Fin n → ℝ} (hMfxx_nn : ∀ i j, 0 ≤ Mfxx i j)
    (hHxx_bdd : ∀ (i j : Fin n) (p : EuclideanSpace ℝ (Fin n) × ℝ),
      |fderiv ℝ (fderiv ℝ (fun y => f y (max p.2 0))) p.1
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ Mfxx i j)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    duhamelSlice (fun p => fTimeExt f p.1 p.2) x t t +
      (∫ σ in (0 : ℝ)..t, duhamelSlice (fun p => ftTimeExt f p.1 p.2) x t σ) -
      ∑ i : Fin n, ∫ σ in (0 : ℝ)..t, duhamelSlice
        (fun p => fderiv ℝ (fderiv ℝ (fun y => f y (max p.2 0))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
        x t σ = f x t := by
  let H0 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => fTimeExt f p.1 p.2
  let Ht : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => ftTimeExt f p.1 p.2
  let Hxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun i j p => fderiv ℝ (fderiv ℝ (fun y => f y (max p.2 0))) p.1
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  let D : ℝ → ℝ := fun σ =>
    duhamelSlice Ht x t σ - ∑ i : Fin n, duhamelSlice (Hxx i i) x t σ
  have hsum_xx_int : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun σ => ∑ i : Fin n, duhamelSlice (Hxx i i) x t σ) volume a b := by
    intro a b ha hb
    have hfn : (fun σ => ∑ i : Fin n, duhamelSlice (Hxx i i) x t σ) =
        ∑ i : Fin n, fun σ => duhamelSlice (Hxx i i) x t σ := by
      ext σ; simp
    rw [hfn]
    exact IntervalIntegrable.sum Finset.univ fun i _ =>
      intervalIntegrable_duhamelSlice (hHxx_cont i i) (hMfxx_nn i i) (hHxx_bdd i i)
        x t a b ha hb
  have hD_int : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable D volume a b :=
    fun a b ha hb =>
      (intervalIntegrable_duhamelSlice hHt_cont hMHt_nn hHt_bdd x t a b ha hb).sub
        (hsum_xx_int a b ha hb)
  set MD : ℝ := MHt + ∑ i : Fin n, Mfxx i i
  have hMD_nn : 0 ≤ MD :=
    add_nonneg hMHt_nn (Finset.sum_nonneg fun i _ => hMfxx_nn i i)
  have hD_bdd : ∀ σ : ℝ, |D σ| ≤ MD := by
    intro σ
    refine (abs_sub _ _).trans (add_le_add
      (abs_duhamelSlice_le hHt_cont hMHt_nn hHt_bdd x t σ) ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      abs_duhamelSlice_le (hHxx_cont i i) (hMfxx_nn i i) (hHxx_bdd i i) x t σ)
  have hlhs_eq :
      duhamelSlice H0 x t t + (∫ σ in (0 : ℝ)..t, duhamelSlice Ht x t σ) -
          ∑ i : Fin n, ∫ σ in (0 : ℝ)..t, duhamelSlice (Hxx i i) x t σ =
        duhamelSlice H0 x t t + ∫ σ in (0 : ℝ)..t, D σ := by
    have hsum_i := (intervalIntegral.integral_finsetSum fun i (_ : i ∈ Finset.univ) =>
      intervalIntegrable_duhamelSlice (hHxx_cont i i) (hMfxx_nn i i) (hHxx_bdd i i)
        x t 0 t le_rfl ht.le).symm
    rw [hsum_i]
    have hsub_i := intervalIntegral.integral_sub
      (intervalIntegrable_duhamelSlice hHt_cont hMHt_nn hHt_bdd x t 0 t le_rfl ht.le)
      (hsum_xx_int 0 t le_rfl ht.le)
    linarith
  rw [hlhs_eq]
  have hG_deriv : ∀ {σ : ℝ}, 0 < σ → σ ≤ t →
      HasDerivAt (fun r => duhamelSlice H0 x t r) (-D σ) σ := by
    intro σ hσ_pos hσ_le
    set δ : ℝ := σ / 2
    have hδ_pos : 0 < δ := half_pos hσ_pos
    set Rx : ℝ := max 0 R + ‖x‖ + 1
    let Kx : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 Rx
    have hH0_vanish : ∀ (y : EuclideanSpace ℝ (Fin n)) (r : ℝ),
        Rx ≤ ‖y‖ → H0 (x - y, t - r) = 0 ∧ Ht (x - y, t - r) = 0 := by
      intro y r hy
      have hxy : R < ‖x - y‖ := by
        have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
          calc
            ‖y‖ = ‖x - (x - y)‖ := by congr 1; abel
            _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
            _ = ‖x - y‖ + ‖x‖ := add_comm _ _
        simp only [Rx] at hy
        linarith [le_max_right 0 R]
      refine ⟨?_, ?_⟩
      · simp only [H0, fTimeExt, hf_zero (x - y) _ (le_max_right _ _) (Or.inl hxy),
          hft_zero (x - y) 0 le_rfl (Or.inl hxy), mul_zero, add_zero]
      · simp only [Ht, ftTimeExt, hft_zero (x - y) _ (le_max_right _ _) (Or.inl hxy),
          hft_zero (x - y) 0 le_rfl (Or.inl hxy), mul_zero, add_zero]
    let Q : Set (EuclideanSpace ℝ (Fin n) × ℝ) := Kx ×ˢ Icc (σ - δ) (σ + δ)
    have hQ_comp : IsCompact Q := (isCompact_closedBall 0 Rx).prod isCompact_Icc
    have hQ_sub : Q ⊆ {p | 0 < p.2} := by
      intro p hp
      have : σ - δ ≤ p.2 := hp.2.1
      change 0 < p.2
      simp only [δ] at this
      linarith
    have hk_dt_cont : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          |deriv (fun r => heatKernel n p.1 r) p.2| * MH0 + heatKernel n p.1 p.2 * MHt) Q := by
      have hk_c1 := ((heatKernel_contDiffOn (n := n)).fderiv_of_isOpen
        (isOpen_lt continuous_const continuous_snd) (m := 0) (by simp)).clm_apply
          (contDiffOn_const (c := ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))))
      have hdt_eq : EqOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          deriv (fun r => heatKernel n p.1 r) p.2)
          (fun p => fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ => heatKernel n q.1 q.2)
            p (0, 1)) {p | 0 < p.2} := by
        intro p hp
        have hdiff := ((heatKernel_contDiffOn (n := n)).differentiableOn
          (by simp)).differentiableAt
            ((isOpen_lt continuous_const continuous_snd).mem_nhds hp)
        have hcurve : HasDerivAt (fun r : ℝ => (p.1, r))
            ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) p.2 :=
          (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
        exact (hdiff.hasFDerivAt.comp_hasDerivAt p.2 hcurve).deriv
      have hdt_c : ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
            deriv (fun r => heatKernel n p.1 r) p.2) Q :=
        (hk_c1.continuousOn.congr hdt_eq).mono hQ_sub
      exact ((hdt_c.abs.mul continuousOn_const).add
        (((heatKernel_contDiffOn (n := n)).continuousOn.mono hQ_sub).mul continuousOn_const))
    obtain ⟨CQ, hCQ⟩ := hQ_comp.exists_bound_of_continuousOn hk_dt_cont
    let bnd : EuclideanSpace ℝ (Fin n) → ℝ := Kx.indicator fun _ => max 0 CQ
    have hbnd_int : Integrable bnd volume := by
      rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
      exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
    have hderiv_int : HasDerivAt
        (fun r : ℝ => ∫ y : EuclideanSpace ℝ (Fin n),
          heatKernel n y r * H0 (x - y, t - r))
        (∫ y : EuclideanSpace ℝ (Fin n),
          (deriv (fun s => heatKernel n y s) σ * H0 (x - y, t - σ) -
            heatKernel n y σ * Ht (x - y, t - σ))) σ := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball σ δ) (x₀ := σ)
        (F := fun r y => heatKernel n y r * H0 (x - y, t - r))
        (F' := fun r y => deriv (fun s => heatKernel n y s) r * H0 (x - y, t - r) -
          heatKernel n y r * Ht (x - y, t - r))
        (bound := bnd)
        (ball_mem_nhds σ hδ_pos) ?_ ?_ ?_ ?_ hbnd_int ?_).2
      · filter_upwards [ball_mem_nhds σ hδ_pos] with r hr
        rw [mem_ball, Real.dist_eq, abs_lt] at hr
        have hr_pos : 0 < r := by simp only [δ] at hr; linarith
        exact (integrable_heatKernel_mul_shifted hH0_cont hH0_bdd x t hr_pos).1
      · exact integrable_heatKernel_mul_shifted hH0_cont hH0_bdd x t hσ_pos
      · have hc : Continuous fun y : EuclideanSpace ℝ (Fin n) =>
            deriv (fun s => heatKernel n y s) σ * H0 (x - y, t - σ) -
              heatKernel n y σ * Ht (x - y, t - σ) := by
          have hk1 := ((heatKernel_contDiffOn (n := n)).fderiv_of_isOpen
            (isOpen_lt continuous_const continuous_snd) (m := 0) (by simp)).continuousOn
          have hdt_y : Continuous fun y : EuclideanSpace ℝ (Fin n) =>
              deriv (fun s => heatKernel n y s) σ := by
            have hcomp := (hk1.clm_apply
              (continuousOn_const (c := ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))))).comp_continuous
                (continuous_id.prodMk continuous_const) (fun _ => hσ_pos)
            refine hcomp.congr fun y => ?_
            have hdiff := ((heatKernel_contDiffOn (n := n)).differentiableOn
              (by simp)).differentiableAt (x := (y, σ))
                ((isOpen_lt continuous_const continuous_snd).mem_nhds hσ_pos)
            have hcurve : HasDerivAt (fun r : ℝ => (y, r))
                ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) σ :=
              (hasDerivAt_const σ y).prodMk (hasDerivAt_id σ)
            exact (hdiff.hasFDerivAt.comp_hasDerivAt σ hcurve).deriv.symm
          have hk0 : Continuous fun y : EuclideanSpace ℝ (Fin n) => heatKernel n y σ :=
            (heatKernel_contDiffOn (n := n)).continuousOn.comp_continuous
              (continuous_id.prodMk continuous_const) fun _ => hσ_pos
          exact (hdt_y.mul (hH0_cont.comp
            ((continuous_const.sub continuous_id).prodMk continuous_const))).sub
            (hk0.mul (hHt_cont.comp
              ((continuous_const.sub continuous_id).prodMk continuous_const)))
        exact hc.aestronglyMeasurable
      · refine Eventually.of_forall fun y r hr => ?_
        rw [mem_ball, Real.dist_eq, abs_lt] at hr
        have hr_pos : 0 < r := by simp only [δ] at hr; linarith
        by_cases hy : y ∈ Kx
        · simp only [bnd, indicator_of_mem hy]
          have hmemQ : (y, r) ∈ Q := ⟨hy, ⟨by linarith, by linarith⟩⟩
          have h1 := hCQ (y, r) hmemQ
          rw [Real.norm_eq_abs] at h1 ⊢
          have htri : |deriv (fun s => heatKernel n y s) r * H0 (x - y, t - r) -
                heatKernel n y r * Ht (x - y, t - r)| ≤
              |deriv (fun s => heatKernel n y s) r| * MH0 + heatKernel n y r * MHt := by
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hH0_bdd _) (abs_nonneg _)
            · rw [abs_mul, abs_of_nonneg (heatKernel_nonneg y hr_pos)]
              exact mul_le_mul_of_nonneg_left (hHt_bdd _) (heatKernel_nonneg y hr_pos)
          have hnn_rhs : 0 ≤ |deriv (fun s => heatKernel n y s) r| * MH0 +
              heatKernel n y r * MHt :=
            add_nonneg (mul_nonneg (abs_nonneg _) hMH0_nn)
              (mul_nonneg (heatKernel_nonneg y hr_pos) hMHt_nn)
          rw [abs_of_nonneg hnn_rhs] at h1
          exact htri.trans (h1.trans (le_max_right 0 CQ))
        · have hyR : Rx ≤ ‖y‖ := le_of_lt (by simpa [Kx, mem_closedBall_zero_iff] using hy)
          obtain ⟨hz0, hzt⟩ := hH0_vanish y r hyR
          simp [bnd, indicator_of_notMem hy, hz0, hzt]
      · refine Eventually.of_forall fun y r hr => ?_
        rw [mem_ball, Real.dist_eq, abs_lt] at hr
        have hr_pos : 0 < r := by simp only [δ] at hr; linarith
        have hk_diff : DifferentiableAt ℝ (fun s => heatKernel n y s) r := by
          have hd := ((heatKernel_contDiffOn (n := n)).differentiableOn
            (by simp)).differentiableAt (x := (y, r))
              ((isOpen_lt continuous_const continuous_snd).mem_nhds hr_pos)
          exact (hd.hasFDerivAt.comp_hasDerivAt r
            ((hasDerivAt_const r y).prodMk (hasDerivAt_id r))).differentiableAt
        have hsub : HasDerivAt (fun s : ℝ => t - s) (-1) r := (hasDerivAt_id r).const_sub t
        have hh_raw := ((hasDerivAt_fTimeExt hft (x - y) (t - r)).comp r hsub).congr_of_eventuallyEq
          (Eventually.of_forall fun s => show H0 (x - y, t - s) = _ from rfl)
        have hprod := hk_diff.hasDerivAt.mul hh_raw
        convert hprod using 1
        dsimp only [Ht]
        ring
    have hcongr_pos : (fun r => duhamelSlice H0 x t r) =ᶠ[𝓝 σ]
        fun r => ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n y r * H0 (x - y, t - r) := by
      filter_upwards [isOpen_Ioi.mem_nhds hσ_pos] with r hr
      exact duhamelSlice_of_pos H0 x t hr
    have hd_val : (∫ y : EuclideanSpace ℝ (Fin n),
          (deriv (fun s => heatKernel n y s) σ * H0 (x - y, t - σ) -
            heatKernel n y σ * Ht (x - y, t - σ))) = -D σ := by
      have htσ_nn : 0 ≤ t - σ := sub_nonneg.mpr hσ_le
      have hint_a : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
          deriv (fun s => heatKernel n y s) σ * f (x - y) (t - σ)) volume := by
        have hc : Continuous fun y : EuclideanSpace ℝ (Fin n) =>
            deriv (fun s => heatKernel n y s) σ * f (x - y) (t - σ) := by
          have hk1 := ((heatKernel_contDiffOn (n := n)).fderiv_of_isOpen
            (isOpen_lt continuous_const continuous_snd) (m := 0) (by simp)).continuousOn
          have hdt_y : Continuous fun y : EuclideanSpace ℝ (Fin n) =>
              deriv (fun s => heatKernel n y s) σ := by
            have hcomp := (hk1.clm_apply
              (continuousOn_const (c := ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))))).comp_continuous
                (continuous_id.prodMk continuous_const) fun _ => hσ_pos
            refine hcomp.congr fun y => ?_
            have hdiff := ((heatKernel_contDiffOn (n := n)).differentiableOn
              (by simp)).differentiableAt (x := (y, σ))
                ((isOpen_lt continuous_const continuous_snd).mem_nhds hσ_pos)
            have hcurve : HasDerivAt (fun r : ℝ => (y, r))
                ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) σ :=
              (hasDerivAt_const σ y).prodMk (hasDerivAt_id σ)
            exact (hdiff.hasFDerivAt.comp_hasDerivAt σ hcurve).deriv.symm
          exact hdt_y.mul ((hfx (t - σ) htσ_nn).continuous.comp
            (continuous_const.sub continuous_id))
        refine integrable_of_continuous_ball_vanish hc (R := max 0 R + ‖x‖) fun y hy => ?_
        have hxy : R < ‖x - y‖ := by
          have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
            calc
              ‖y‖ = ‖x - (x - y)‖ := by congr 1; abel
              _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
              _ = ‖x - y‖ + ‖x‖ := add_comm _ _
          linarith [le_max_right 0 R]
        rw [hf_zero (x - y) (t - σ) htσ_nn (Or.inl hxy), mul_zero]
      have hint_b := integrable_heatKernel_mul_shifted hHt_cont hHt_bdd x t hσ_pos
      have heq_a : ∀ y, H0 (x - y, t - σ) = f (x - y) (t - σ) :=
        fun y => fTimeExt_of_nonneg f (x - y) htσ_nn
      simp_rw [heq_a]
      rw [integral_sub hint_a hint_b]
      rw [← integral_heatKernel_laplacian_shift (hfx (t - σ) htσ_nn)
        (fun z hz => hf_zero z (t - σ) htσ_nn (Or.inl hz)) x hσ_pos]
      have hlap_sum : (∫ y : EuclideanSpace ℝ (Fin n),
            heatKernel n y σ * ∑ i : Fin n,
              fderiv ℝ (fderiv ℝ (fun z => f z (t - σ))) (x - y)
                (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
          ∑ i : Fin n, duhamelSlice (Hxx i i) x t σ := by
        have hi_int : ∀ i : Fin n, Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
            heatKernel n y σ * Hxx i i (x - y, t - σ)) volume :=
          fun i => integrable_heatKernel_mul_shifted (hHxx_cont i i) (hHxx_bdd i i) x t hσ_pos
        have hlhs : (fun y : EuclideanSpace ℝ (Fin n) =>
            heatKernel n y σ * ∑ i : Fin n,
              fderiv ℝ (fderiv ℝ (fun z => f z (t - σ))) (x - y)
                (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
            fun y => ∑ i : Fin n, heatKernel n y σ * Hxx i i (x - y, t - σ) := by
          ext y
          simp [Finset.mul_sum, Hxx, max_eq_left htσ_nn]
        rw [hlhs, integral_finsetSum _ fun i _ => hi_int i]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [duhamelSlice_of_pos (Hxx i i) x t hσ_pos]
      rw [hlap_sum]
      simp only [D, duhamelSlice_of_pos Ht x t hσ_pos]
      ring
    rw [← hd_val]
    exact hderiv_int.congr_of_eventuallyEq hcongr_pos
  have h_for_eps : ∀ ε ∈ Ioo (0 : ℝ) t,
      duhamelSlice H0 x t t + (∫ σ in (0 : ℝ)..t, D σ) =
        duhamelSlice H0 x t ε + ∫ σ in (0 : ℝ)..ε, D σ := by
    intro ε hε
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hD_int 0 ε le_rfl hε.1.le) (hD_int ε t hε.1.le ht.le)).symm
    have hftc : ∫ σ in ε..t, D σ = duhamelSlice H0 x t ε - duhamelSlice H0 x t t := by
      have h1 : ∀ σ ∈ uIcc ε t,
          HasDerivAt (fun r => duhamelSlice H0 x t r) (-D σ) σ := by
        rw [uIcc_of_le hε.2.le]
        intro σ hσ
        exact hG_deriv (lt_of_lt_of_le hε.1 hσ.1) hσ.2
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
        (hD_int ε t hε.1.le ht.le).neg
      rw [intervalIntegral.integral_neg] at h2
      linarith
    linarith
  have hne : (𝓝[Ioo 0 t] (0 : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ht.ne]
    exact ⟨le_rfl, ht.le⟩
  have htend1 : Tendsto (fun ε : ℝ => duhamelSlice H0 x t ε) (𝓝[Ioo 0 t] 0)
      (𝓝 (f x t)) := by
    have hc : ContinuousOn (fun ε : ℝ => duhamelSlice H0 x t ε) (Ici 0) :=
      ContinuousOn.comp
        (g := fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ => duhamelSlice H0 q.1.1 q.1.2 q.2)
        (f := fun ε : ℝ => ((x, t), ε))
        (continuousOn_duhamelSlice hH0_cont hMH0_nn hH0_bdd)
        (continuousOn_const.prodMk continuousOn_id)
        (fun _ hε => hε)
    have hc0 : Tendsto (fun ε : ℝ => duhamelSlice H0 x t ε) (𝓝[Ici 0] 0)
        (𝓝 (duhamelSlice H0 x t 0)) := hc 0 (by simp : (0 : ℝ) ∈ Ici 0)
    have hval : duhamelSlice H0 x t 0 = f x t := by
      rw [duhamelSlice_of_nonpos H0 x t le_rfl]
      exact fTimeExt_of_nonneg f x ht.le
    rw [hval] at hc0
    exact hc0.mono_left (nhdsWithin_mono 0 fun ε hε => hε.1.le)
  have htend2 : Tendsto (fun ε : ℝ => ∫ σ in (0 : ℝ)..ε, D σ) (𝓝[Ioo 0 t] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    refine ⟨η / (MD + 1), by positivity, fun ε hε_mem hε_dist => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_mem.1] at hε_dist
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    calc
      ‖∫ σ in (0 : ℝ)..ε, D σ‖
        ≤ MD * |ε - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ _ => ?_
          rw [Real.norm_eq_abs]
          exact hD_bdd σ
      _ = MD * ε := by rw [sub_zero, abs_of_pos hε_mem.1]
      _ ≤ (MD + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε_mem.1.le
      _ < (MD + 1) * (η / (MD + 1)) := mul_lt_mul_of_pos_left hε_dist (by positivity)
      _ = η := mul_div_cancel₀ η (by positivity)
  have htend_rhs : Tendsto (fun ε : ℝ => duhamelSlice H0 x t ε + ∫ σ in (0 : ℝ)..ε, D σ)
      (𝓝[Ioo 0 t] 0) (𝓝 (f x t)) := by
    simpa using htend1.add htend2
  have hev_const : (fun ε : ℝ => duhamelSlice H0 x t ε + ∫ σ in (0 : ℝ)..ε, D σ) =ᶠ[𝓝[Ioo 0 t] 0]
      fun _ => duhamelSlice H0 x t t + ∫ σ in (0 : ℝ)..t, D σ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε using (h_for_eps ε hε).symm
  exact (tendsto_nhds_unique (Tendsto.congr' hev_const htend_rhs) tendsto_const_nhds).symm

private theorem contDiffOn_Ioi_of_deriv_continuousOn {g : ℝ → ℝ}
    (hd : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ g t)
    (hc : ContinuousOn (deriv g) (Ioi 0)) :
    ContDiffOn ℝ 1 g (Ioi 0) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun t ht => (hd t ht).differentiableWithinAt, by simp, contDiffOn_zero.mpr hc⟩

/-! ### Main theorem: Evans §2.3.1, Theorem 2 (Duhamel's formula) -/

/-- **Solution of the nonhomogeneous initial-value problem for the heat equation
(Duhamel's principle)** (L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.3.1,
Theorem 2, p. 50).

Assume `f ∈ C²₁(ℝⁿ × [0, ∞))` has compact support in `ℝⁿ × [0, ∞)`, and define
`u = heatDuhamel f` by
`u(x, t) = ∫₀ᵗ ∫_{ℝⁿ} Φ(x - y, t - s) f(y, s) dy ds`. Then:
1. For every `x ∈ ℝⁿ`, `t > 0`, and `s ∈ (0, t)`, `y ↦ Φ(x - y, t - s) f(y, s)` is Bochner
   integrable on `ℝⁿ`, and `s ↦ ∫_{ℝⁿ} Φ(x - y, t - s) f(y, s) dy` is interval integrable on
   `[0, t]`.
2. (i) `u ∈ C²₁(ℝⁿ × (0, ∞))`: `x ↦ u(x, t)` is `C²` on `ℝⁿ` for each `t > 0`, `t ↦ u(x, t)` is
   `C¹` on `(0, ∞)` for each `x ∈ ℝⁿ`, and `u`, `u_{x_i}`, `u_{x_i x_j}`, and `u_t` are jointly
   continuous on `ℝⁿ × (0, ∞)`.
3. (ii) `u_t(x, t) - Δu(x, t) = f(x, t)` for every `x ∈ ℝⁿ` and `t > 0`.
4. (iii) `lim_{(x, t) → (x⁰, 0), t > 0} u(x, t) = 0` for every `x⁰ ∈ ℝⁿ`. -/
theorem heatDuhamel_nonhomogeneous_problem {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hfx : ∀ t : ℝ, 0 ≤ t → ContDiff ℝ 2 (fun x => f x t))
    (hft : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => f x t) (Ici 0))
    (hf_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => f p.1 p.2) {p | 0 ≤ p.2})
    (hfx_cont : ∀ i : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fun y => f y p.2) p.1 (EuclideanSpace.single i 1))
        {p | 0 ≤ p.2})
    (hfxx_cont : ∀ i j : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fderiv ℝ (fun y => f y p.2)) p.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        {p | 0 ≤ p.2})
    (hft_cont :
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          derivWithin (fun s => f p.1 s) (Ici 0) p.2)
        {p | 0 ≤ p.2})
    (hsupp : IsCompact (closure {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ p.2 ∧ f p.1 p.2 ≠ 0})) :
    (∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 < t →
      (∀ s ∈ Ioo 0 t,
        Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
          heatKernel n (x - y) (t - s) * f y s) volume) ∧
      IntervalIntegrable
        (fun s => ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n (x - y) (t - s) * f y s)
        volume 0 t) ∧
    ((∀ t : ℝ, 0 < t → ContDiff ℝ 2 (fun x => heatDuhamel f x t)) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => heatDuhamel f x t) (Ioi 0)) ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatDuhamel f p.1 p.2)
        {p | 0 < p.2} ∧
      (∀ i : Fin n,
        ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
            fderiv ℝ (fun y => heatDuhamel f y p.2) p.1 (EuclideanSpace.single i 1))
          {p | 0 < p.2}) ∧
      (∀ i j : Fin n,
        ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
            fderiv ℝ (fderiv ℝ (fun y => heatDuhamel f y p.2)) p.1
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          {p | 0 < p.2}) ∧
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          deriv (fun s => heatDuhamel f p.1 s) p.2)
        {p | 0 < p.2}) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 < t →
      deriv (fun s => heatDuhamel f x s) t -
        ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => heatDuhamel f y t)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = f x t) ∧
    (∀ x₀ : EuclideanSpace ℝ (Fin n),
      Tendsto (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatDuhamel f p.1 p.2)
        (𝓝[{p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2}] (x₀, 0)) (𝓝 0)) := by
  obtain ⟨R, hR_pos, hf_zero⟩ := exists_radius_and_bound_of_compact_support hsupp
  obtain ⟨hfx_zero, hfxx_zero, hft_zero⟩ := partials_vanish_outside_support hf_zero
  obtain ⟨Mf, hMf_nn, hMf⟩ := exists_bound_of_continuousOn_vanish hf_cont hR_pos hf_zero
  obtain ⟨Mft, hMft_nn, hMft⟩ := exists_bound_of_continuousOn_vanish hft_cont hR_pos hft_zero
  choose Mfx hMfx_nn hMfx using
    fun i => exists_bound_of_continuousOn_vanish (hfx_cont i) hR_pos (hfx_zero i)
  choose Mfxx hMfxx_nn hMfxx using
    fun i j => exists_bound_of_continuousOn_vanish (hfxx_cont i j) hR_pos (hfxx_zero i j)
  let H0 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => fTimeExt f p.1 p.2
  let Ht : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => ftTimeExt f p.1 p.2
  let Hx : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun i p => fderiv ℝ (fun y => f y (max p.2 0)) p.1 (EuclideanSpace.single i 1)
  let Hxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun i j p => fderiv ℝ (fderiv ℝ (fun y => f y (max p.2 0))) p.1
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hH0_cont : Continuous H0 := continuous_fTimeExt hf_cont hft_cont
  have hHt_cont : Continuous Ht := continuous_ftTimeExt hft_cont
  have hHx_cont : ∀ i, Continuous (Hx i) := fun i =>
    (hfx_cont i).comp_continuous (continuous_fst.prodMk (continuous_snd.max continuous_const))
      fun p => le_max_right p.2 0
  have hHxx_cont : ∀ i j, Continuous (Hxx i j) := fun i j =>
    (hfxx_cont i j).comp_continuous (continuous_fst.prodMk (continuous_snd.max continuous_const))
      fun p => le_max_right p.2 0
  set MH0 : ℝ := Mf + Mft
  have hMH0_nn : 0 ≤ MH0 := add_nonneg hMf_nn hMft_nn
  have hH0_bdd : ∀ p, |H0 p| ≤ MH0 := by
    intro p
    simp only [H0, fTimeExt]
    have h1 : |f p.1 (max p.2 0)| ≤ Mf := hMf p.1 (max p.2 0) (le_max_right _ _)
    have h2 : |Real.sin (min p.2 0) * derivWithin (fun s => f p.1 s) (Ici 0) 0| ≤ Mft := by
      rw [abs_mul]
      calc
        |Real.sin (min p.2 0)| * |derivWithin (fun s => f p.1 s) (Ici 0) 0|
          ≤ 1 * Mft := mul_le_mul (Real.abs_sin_le_one _) (hMft p.1 0 le_rfl)
              (abs_nonneg _) zero_le_one
        _ = Mft := one_mul _
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  set MHt : ℝ := 3 * Mft
  have hMHt_nn : 0 ≤ MHt := by positivity
  have hHt_bdd : ∀ p, |Ht p| ≤ MHt := by
    intro p
    simp only [Ht, ftTimeExt]
    have h1 : |derivWithin (fun s => f p.1 s) (Ici 0) (max p.2 0)| ≤ Mft :=
      hMft p.1 (max p.2 0) (le_max_right _ _)
    have hcos : |Real.cos (min p.2 0) - 1| ≤ 2 := by
      have hc := Real.abs_cos_le_one (min p.2 0)
      rw [abs_le] at hc ⊢
      constructor <;> linarith
    have h2 : |(Real.cos (min p.2 0) - 1) * derivWithin (fun s => f p.1 s) (Ici 0) 0| ≤
        2 * Mft := by
      rw [abs_mul]
      exact mul_le_mul hcos (hMft p.1 0 le_rfl) (abs_nonneg _) zero_le_two
    calc
      |derivWithin (fun s => f p.1 s) (Ici 0) (max p.2 0) +
          (Real.cos (min p.2 0) - 1) * derivWithin (fun s => f p.1 s) (Ici 0) 0|
        ≤ Mft + 2 * Mft := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = MHt := by simp only [MHt]; ring
  have hHx_bdd : ∀ i p, |Hx i p| ≤ Mfx i :=
    fun i p => hMfx i p.1 (max p.2 0) (le_max_right _ _)
  have hHxx_bdd : ∀ i j p, |Hxx i j p| ≤ Mfxx i j :=
    fun i j p => hMfxx i j p.1 (max p.2 0) (le_max_right _ _)
  have h_eq := fun x {t : ℝ} (ht : 0 < t) =>
    heatDuhamel_eq_slice_integral hH0_cont hMH0_nn hH0_bdd x ht
  have h_c2 := fun {t : ℝ} (ht : 0 < t) =>
    heatDuhamel_spatial_c2 hfx hH0_cont hMH0_nn hH0_bdd hHx_cont hMfx_nn hHx_bdd
      hHxx_cont hMfxx_nn hHxx_bdd ht
  have h_dt := fun x {t : ℝ} (ht : 0 < t) =>
    heatDuhamel_hasDerivAt_time hft hH0_cont hMH0_nn hH0_bdd hHt_cont hMHt_nn hHt_bdd x ht
  have hut_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ => deriv (fun s => heatDuhamel f p.1 s) p.2)
      {p | 0 < p.2} := by
    have hc1 : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ => duhamelSlice H0 p.1 p.2 p.2) {p | 0 < p.2} :=
      ContinuousOn.comp
        (g := fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ => duhamelSlice H0 q.1.1 q.1.2 q.2)
        (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ => (p, p.2))
        (continuousOn_duhamelSlice hH0_cont hMH0_nn hH0_bdd)
        (continuousOn_id.prodMk continuousOn_snd)
        fun p (hp : 0 < p.2) => hp.le
    have hc2 := continuousOn_integral_duhamelSlice hHt_cont hMHt_nn hHt_bdd
    exact (hc1.add hc2).congr fun p hp => (h_dt p.1 hp).deriv
  have hut_c1 : ∀ x : EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 1 (fun t => heatDuhamel f x t) (Ioi 0) := by
    intro x
    refine contDiffOn_Ioi_of_deriv_continuousOn (fun t ht => (h_dt x ht).differentiableAt) ?_
    exact ContinuousOn.comp
      (g := fun p : EuclideanSpace ℝ (Fin n) × ℝ => deriv (fun s => heatDuhamel f p.1 s) p.2)
      (f := fun t : ℝ => (x, t))
      hut_cont (continuousOn_const.prodMk continuousOn_id) fun _ ht => ht
  have hpde : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 < t →
      deriv (fun s => heatDuhamel f x s) t -
        ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => heatDuhamel f y t)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = f x t := by
    intro x t ht
    rw [(h_dt x ht).deriv]
    simp_rw [(h_c2 ht).2.2 x]
    exact heatDuhamel_pde_identity hfx hft hf_zero hft_zero hH0_cont hMH0_nn hH0_bdd
      hHt_cont hMHt_nn hHt_bdd hHxx_cont hMfxx_nn hHxx_bdd x ht
  have hu_tendsto : ∀ x₀ : EuclideanSpace ℝ (Fin n),
      Tendsto (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatDuhamel f p.1 p.2)
        (𝓝[{p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2}] (x₀, 0)) (𝓝 0) := by
    intro x₀
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨ε / (MH0 + 1), by positivity, fun p hp_pos hp_dist => ?_⟩
    have ht_pos : 0 < p.2 := hp_pos
    rw [Prod.dist_eq] at hp_dist
    have ht_lt : p.2 < ε / (MH0 + 1) := by
      have h := lt_of_le_of_lt (le_max_right _ _) hp_dist
      rwa [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at h
    rw [Real.dist_eq, sub_zero, (h_eq p.1 ht_pos).2.2, ← Real.norm_eq_abs]
    calc
      ‖∫ σ in (0 : ℝ)..p.2, duhamelSlice H0 p.1 p.2 σ‖
        ≤ MH0 * |p.2 - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ _ => ?_
          rw [Real.norm_eq_abs]
          exact abs_duhamelSlice_le hH0_cont hMH0_nn hH0_bdd p.1 p.2 σ
      _ = MH0 * p.2 := by rw [sub_zero, abs_of_pos ht_pos]
      _ ≤ (MH0 + 1) * p.2 := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
      _ < (MH0 + 1) * (ε / (MH0 + 1)) := mul_lt_mul_of_pos_left ht_lt (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  refine ⟨fun x t ht => ⟨(h_eq x ht).1, (h_eq x ht).2.1⟩,
    ⟨fun t ht => (h_c2 ht).1,
      hut_c1,
      (continuousOn_integral_duhamelSlice hH0_cont hMH0_nn hH0_bdd).congr
        (fun p hp => (h_eq p.1 hp).2.2),
      fun i => (continuousOn_integral_duhamelSlice (hHx_cont i) (hMfx_nn i)
        (hHx_bdd i)).congr (fun p hp => (h_c2 hp).2.1 p.1 i),
      fun i j => (continuousOn_integral_duhamelSlice (hHxx_cont i j) (hMfxx_nn i j)
        (hHxx_bdd i j)).congr (fun p hp => (h_c2 hp).2.2 p.1 i j),
      hut_cont⟩,
    hpde,
    hu_tendsto⟩

end PDEBase.Parabolic
