/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Interface.LaplacianProduct
import PDEBase.Parabolic.LocalSubsolutionEstimates.Cutoffs
import PDEBase.Parabolic.LocalSubsolutionEstimates.HeatKernelFacts

/-!
# Backward heat kernel test function for the local mean-value inequality

The test function `mvTestFunc = spatialCutoff * timeCutoff * (backward heat kernel)` and the bound
`∂ₜψ + d Δψ ≤ C_mv`, uniform in the regularization `ε > 0`, the center `(x₀, t₀)` and the point
`(y, t)`.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace Gradient Laplacian

noncomputable section

namespace PDEBase.Parabolic.LocalSubsolutionEstimates

/-- Uniform bound on `(4 π τ)^(-n/2) exp(-1 / (8 τ))` for all `τ > 0`. -/
theorem exists_rpow_mul_exp_neg_inv_le (n : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 0 < τ →
      (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-(1 : ℝ) / (8 * τ)) ≤ C := by
  refine ⟨(4 * Real.pi) ^ (-(n : ℝ) / 2) * (n.factorial : ℝ) * (8 : ℝ) ^ n + 1,
    by positivity, fun τ hτ ↦ ?_⟩
  have hexp_inv : τ ^ (-(n : ℝ) / 2) * Real.exp (-1 / (8 * τ)) ≤
      ((n.factorial : ℝ) * (8 : ℝ) ^ n) := by
    by_cases hτ1 : 1 ≤ τ
    · have h1 : τ ^ (-(n : ℝ) / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hτ1
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (by norm_num))
      have h2 : Real.exp (-1 / (8 * τ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
      have h3 : (1 : ℝ) ≤ (n.factorial : ℝ) * (8 : ℝ) ^ n := by
        have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
        have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        nlinarith
      exact (mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans (by linarith)
    · push Not at hτ1
      have hτ_le : τ ^ (-(n : ℝ) / 2) ≤ (τ⁻¹) ^ n := by
        have h1 : τ ^ (-(n : ℝ) / 2) = (τ⁻¹) ^ ((n : ℝ) / 2) := by
          rw [show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, Real.rpow_neg hτ.le,
            ← Real.inv_rpow hτ.le]
        have h2 : (τ⁻¹) ^ ((n : ℝ) / 2) ≤ (τ⁻¹) ^ (n : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hτ).mpr hτ1.le) (by linarith)
        calc τ ^ (-(n : ℝ) / 2) = (τ⁻¹) ^ ((n : ℝ) / 2) := h1
          _ ≤ (τ⁻¹) ^ (n : ℝ) := h2
          _ = (τ⁻¹) ^ n := Real.rpow_natCast _ _
      have hneg : Real.exp (-1 / (8 * τ)) = (Real.exp (τ⁻¹ / 8))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hneg]
      calc τ ^ (-(n : ℝ) / 2) * (Real.exp (τ⁻¹ / 8))⁻¹
          ≤ (τ⁻¹) ^ n * (Real.exp (τ⁻¹ / 8))⁻¹ :=
            mul_le_mul_of_nonneg_right hτ_le (inv_nonneg.mpr (Real.exp_pos _).le)
        _ ≤ (n.factorial : ℝ) * (8 : ℝ) ^ n := by
            rw [mul_comm, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
            have h1 := Real.pow_div_factorial_le_exp (τ⁻¹ / 8) (by positivity) n
            rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h1
            have h3 : (8 : ℝ) ^ n * (n.factorial : ℝ) * Real.exp (τ⁻¹ / 8) =
                Real.exp (τ⁻¹ / 8) * ((n.factorial : ℝ) * (8 : ℝ) ^ n) := by ring
            linarith
  have hpi : (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) =
      (4 * Real.pi) ^ (-(n : ℝ) / 2) * τ ^ (-(n : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hτ.le]
  rw [hpi, mul_assoc]
  have hmain := mul_le_mul_of_nonneg_left hexp_inv
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi) (-(n : ℝ) / 2))
  have hassoc : (4 * Real.pi) ^ (-(n : ℝ) / 2) * ((n.factorial : ℝ) * (8 : ℝ) ^ n) =
      (4 * Real.pi) ^ (-(n : ℝ) / 2) * (n.factorial : ℝ) * (8 : ℝ) ^ n := by ring
  linarith [hmain, hassoc]

lemma heatKernel_annulus_bound (n : ℕ) :
    ∃ C_k : ℝ, 0 < C_k ∧ ∀ {L₀ s : ℝ}, 0 < L₀ → 0 < s → ∀ u : EuclideanSpace ℝ (Fin n), L₀ ≤ ‖u‖ →
      hk s u ≤ L₀ ^ (-(n : ℝ)) * C_k ∧
        (‖u‖ / (2 * s)) * hk s u ≤ (4 / L₀) * L₀ ^ (-(n : ℝ)) * C_k := by
  obtain ⟨C_k, hC_pos, hC⟩ := exists_rpow_mul_exp_neg_inv_le n
  refine ⟨C_k, hC_pos, fun {L₀ s} hL₀ hs u hu ↦ ?_⟩
  have hsq : L₀ ^ 2 ≤ ‖u‖ ^ 2 := sq_le_sq' (by linarith) hu
  have hexp_le : Real.exp (-‖u‖ ^ 2 / (8 * s)) ≤ Real.exp (-L₀ ^ 2 / (8 * s)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))
  set τ : ℝ := s / L₀ ^ 2
  have hτ : 0 < τ := div_pos hs (sq_pos_of_pos hL₀)
  have hrpow : (4 * Real.pi * s) ^ (-(n : ℝ) / 2) =
      L₀ ^ (-(n : ℝ)) * (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) := by
    have h4ps : 4 * Real.pi * s = L₀ ^ 2 * (4 * Real.pi * τ) := by
      dsimp only [τ]; field_simp [hL₀.ne']
    rw [h4ps, Real.mul_rpow (sq_nonneg L₀) (by positivity), ← Real.rpow_natCast L₀ 2,
      ← Real.rpow_mul hL₀.le]
    ring_nf
  have hexp_τ : -L₀ ^ 2 / (8 * s) = -(1 : ℝ) / (8 * τ) := by
    dsimp only [τ]; field_simp [hL₀.ne', hs.ne']
  have htail_bd : (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / (8 * s)) ≤
      L₀ ^ (-(n : ℝ)) * C_k := by
    calc (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / (8 * s))
        ≤ (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-L₀ ^ 2 / (8 * s)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = L₀ ^ (-(n : ℝ)) *
            ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-(1 : ℝ) / (8 * τ))) := by
          rw [hrpow, hexp_τ]; ring
      _ ≤ L₀ ^ (-(n : ℝ)) * C_k :=
          mul_le_mul_of_nonneg_left (hC τ hτ) (Real.rpow_nonneg hL₀.le _)
  have hsplit_exp : Real.exp (-‖u‖ ^ 2 / (4 * s)) =
      Real.exp (-‖u‖ ^ 2 / (8 * s)) * Real.exp (-‖u‖ ^ 2 / (8 * s)) := by
    rw [← Real.exp_add]
    congr 1; ring
  have hx_exp : (‖u‖ ^ 2 / (8 * s)) * Real.exp (-‖u‖ ^ 2 / (8 * s)) ≤ 1 := by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp (‖u‖ ^ 2 / (8 * s))])
  have h1 : hk s u ≤ L₀ ^ (-(n : ℝ)) * C_k := by
    rw [hk_apply, hsplit_exp]
    calc (4 * Real.pi * s) ^ (-(n : ℝ) / 2) *
          (Real.exp (-‖u‖ ^ 2 / (8 * s)) * Real.exp (-‖u‖ ^ 2 / (8 * s)))
        ≤ (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * (1 * Real.exp (-‖u‖ ^ 2 / (8 * s))) := by
          gcongr
          exact Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      _ ≤ L₀ ^ (-(n : ℝ)) * C_k := by simpa [one_mul] using htail_bd
  have hnorm_pos : 0 < ‖u‖ := lt_of_lt_of_le hL₀ hu
  have h2 : (‖u‖ / (2 * s)) * hk s u ≤ (4 / L₀) * L₀ ^ (-(n : ℝ)) * C_k := by
    rw [hk_apply, hsplit_exp]
    have hfac : ‖u‖ / (2 * s) * Real.exp (-‖u‖ ^ 2 / (8 * s)) =
        (4 / ‖u‖) * ((‖u‖ ^ 2 / (8 * s)) * Real.exp (-‖u‖ ^ 2 / (8 * s))) := by
      field_simp [hnorm_pos.ne', hs.ne']; ring
    have h4L : (4 / ‖u‖) * ((‖u‖ ^ 2 / (8 * s)) * Real.exp (-‖u‖ ^ 2 / (8 * s))) ≤ 4 / L₀ := by
      calc (4 / ‖u‖) * ((‖u‖ ^ 2 / (8 * s)) * Real.exp (-‖u‖ ^ 2 / (8 * s)))
          ≤ (4 / ‖u‖) * 1 := mul_le_mul_of_nonneg_left hx_exp (by positivity)
        _ = 4 / ‖u‖ := mul_one _
        _ ≤ 4 / L₀ := div_le_div_of_nonneg_left (by norm_num) hL₀ hu
    calc (‖u‖ / (2 * s)) * ((4 * Real.pi * s) ^ (-(n : ℝ) / 2) *
          (Real.exp (-‖u‖ ^ 2 / (8 * s)) * Real.exp (-‖u‖ ^ 2 / (8 * s))))
        = (‖u‖ / (2 * s) * Real.exp (-‖u‖ ^ 2 / (8 * s))) *
            ((4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / (8 * s))) := by ring
      _ ≤ (4 / L₀) * (L₀ ^ (-(n : ℝ)) * C_k) :=
          mul_le_mul (hfac ▸ h4L) htail_bd (by positivity) (by positivity)
      _ = (4 / L₀) * L₀ ^ (-(n : ℝ)) * C_k := by ring
  exact ⟨h1, h2⟩


/-- The backwards heat kernel `y ↦ Φ(y - x₀, d (t₀ + ε - t))` used as test function. -/
def mvKernel {n : ℕ} (d t₀ ε : ℝ) (x₀ y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  hk (n := n) (d * (t₀ + ε - t)) (y - x₀)

lemma contDiff_mvKernel {n : ℕ} (d t₀ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ContDiff ℝ 2 (fun y ↦ mvKernel d t₀ ε x₀ y t) :=
  (contDiff_hk _).comp (contDiff_id.sub contDiff_const)

lemma hasDerivAt_mvKernel {n : ℕ} {d t₀ ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (x₀ y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ≤ t₀) :
    HasDerivAt (mvKernel d t₀ ε x₀ y)
      (-d * Laplacian.laplacian (hk (n := n) (d * (t₀ + ε - t))) (y - x₀))
      t := by
  have hs : 0 < d * (t₀ + ε - t) := mul_pos hd (by linarith)
  have hlin : HasDerivAt (fun τ ↦ d * (t₀ + ε - τ)) (-d) t := by
    convert (((hasDerivAt_const t (t₀ + ε)).sub (hasDerivAt_id' t)).const_mul d) using 1
    ring
  have h := (hasDerivAt_hk_time (n := n) (y - x₀) hs).comp t hlin
  refine h.congr_deriv ?_
  rw [laplacian_hk hs]
  ring

/-- The mean-value test function: space cutoff times time cutoff times backwards heat kernel. -/
def mvTestFunc {n : ℕ} (d t₀ ρ_t ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (L : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  spatialCutoff x₀ L y * timeCutoff t₀ ρ_t t * mvKernel d t₀ ε x₀ y t

/-- The time derivative of `mvTestFunc`. -/
def mvTestFuncDt {n : ℕ} (d t₀ ρ_t ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (L : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  spatialCutoff x₀ L y * timeCutoffDeriv t₀ ρ_t t * mvKernel d t₀ ε x₀ y t +
    spatialCutoff x₀ L y * timeCutoff t₀ ρ_t t *
      (-d * Laplacian.laplacian (hk (n := n) (d * (t₀ + ε - t))) (y - x₀))

lemma hasDerivAt_mvTestFunc {n : ℕ} {d t₀ ρ_t ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin n)) (L : ℝ) (y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ≤ t₀) :
    HasDerivAt (mvTestFunc d t₀ ρ_t ε x₀ L y) (mvTestFuncDt d t₀ ρ_t ε x₀ L y t) t := by
  have h1 := ((hasDerivAt_timeCutoff (t₀ := t₀) (ρ_t := ρ_t) t).const_mul (spatialCutoff x₀ L y))
  have h2 := h1.mul (hasDerivAt_mvKernel hd hε x₀ y ht)
  rw [show mvTestFunc d t₀ ρ_t ε x₀ L y = fun s ↦
      (spatialCutoff x₀ L y * timeCutoff t₀ ρ_t s) * mvKernel d t₀ ε x₀ y s from rfl]
  refine h2.congr_deriv ?_
  dsimp only [mvTestFuncDt]

lemma continuousOn_mvKernel {n : ℕ} {d t₀ ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin n)) {t_a t_b : ℝ} (ht_b : t_b ≤ t₀) :
    ContinuousOn (Function.uncurry fun y t ↦ mvKernel d t₀ ε x₀ y t)
      (Set.univ ×ˢ Icc t_a t_b) := by
  have harg_pos : ∀ p ∈ (Set.univ ×ˢ Icc t_a t_b : Set (EuclideanSpace ℝ (Fin n) × ℝ)),
      0 < d * (t₀ + ε - p.2) := fun p hp ↦ mul_pos hd (by linarith [hp.2.2])
  have hfun : (Function.uncurry fun y t ↦ mvKernel d t₀ ε x₀ y t) =
      fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (4 * Real.pi * (d * (t₀ + ε - p.2))) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖p.1 - x₀‖ ^ 2 / (4 * (d * (t₀ + ε - p.2)))) := by
    ext p; rw [Function.uncurry_apply_pair, mvKernel, hk_apply]
  rw [hfun]
  have hpow : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      (4 * Real.pi * (d * (t₀ + ε - p.2))) ^ (-(n : ℝ) / 2)) (Set.univ ×ˢ Icc t_a t_b) :=
    ContinuousOn.rpow_const
      (continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.sub continuousOn_snd)))
      fun p hp ↦ Or.inl (by have := harg_pos p hp; positivity)
  have hexp : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      Real.exp (-‖p.1 - x₀‖ ^ 2 / (4 * (d * (t₀ + ε - p.2))))) (Set.univ ×ˢ Icc t_a t_b) :=
    Real.continuous_exp.comp_continuousOn (ContinuousOn.div
      (((continuous_fst.sub continuous_const).norm.pow 2).neg.continuousOn)
      (continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.sub continuousOn_snd)))
      fun p hp ↦ by have := harg_pos p hp; positivity)
  exact hpow.mul hexp

lemma continuousOn_mvTestFunc {n : ℕ} {d t₀ ρ_t ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin n)) (L : ℝ) {t_a t_b : ℝ} (ht_b : t_b ≤ t₀) :
    ContinuousOn (Function.uncurry (mvTestFunc d t₀ ρ_t ε x₀ L))
      (Set.univ ×ˢ Icc t_a t_b) := by
  have hcut : Continuous
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ spatialCutoff x₀ L p.1 * timeCutoff t₀ ρ_t p.2) :=
    ((contDiff_spatialCutoff x₀ L).continuous.comp continuous_fst).mul
      ((continuous_timeCutoff t₀ ρ_t).comp continuous_snd)
  exact (hcut.continuousOn).mul (continuousOn_mvKernel hd hε x₀ ht_b)

lemma continuousOn_mvTestFuncDt {n : ℕ} {d t₀ ρ_t ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin n)) (L : ℝ) {t_a t_b : ℝ} (ht_b : t_b ≤ t₀) :
    ContinuousOn (Function.uncurry (mvTestFuncDt d t₀ ρ_t ε x₀ L))
      (Set.univ ×ˢ Icc t_a t_b) := by
  have hsc : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ spatialCutoff x₀ L p.1) :=
    (contDiff_spatialCutoff x₀ L).continuous.comp continuous_fst
  have htc : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ timeCutoff t₀ ρ_t p.2) :=
    (continuous_timeCutoff t₀ ρ_t).comp continuous_snd
  have htcd : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ timeCutoffDeriv t₀ ρ_t p.2) :=
    (continuous_timeCutoffDeriv t₀ ρ_t).comp continuous_snd
  have hhk := continuousOn_mvKernel (n := n) hd hε x₀ (t_a := t_a) (t_b := t_b) ht_b
  have harg_pos : ∀ p ∈ (Set.univ ×ˢ Icc t_a t_b : Set (EuclideanSpace ℝ (Fin n) × ℝ)),
      0 < d * (t₀ + ε - p.2) := fun p hp ↦ mul_pos hd (by linarith [hp.2.2])
  have hlap : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      Laplacian.laplacian (hk (n := n) (d * (t₀ + ε - p.2))) (p.1 - x₀))
      (Set.univ ×ˢ Icc t_a t_b) := by
    have hq1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ‖p.1 - x₀‖ ^ 2 / (4 * (d * (t₀ + ε - p.2)) ^ 2)) (Set.univ ×ˢ Icc t_a t_b) :=
      ContinuousOn.div ((continuous_fst.sub continuous_const).norm.pow 2).continuousOn
        (continuousOn_const.mul
          ((continuousOn_const.mul (continuousOn_const.sub continuousOn_snd)).pow 2))
        fun p hp ↦ by have := harg_pos p hp; positivity
    have hq2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (n : ℝ) / (2 * (d * (t₀ + ε - p.2)))) (Set.univ ×ˢ Icc t_a t_b) :=
      ContinuousOn.div continuousOn_const
        (continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.sub continuousOn_snd)))
        fun p hp ↦ by have := harg_pos p hp; positivity
    exact ((hq1.sub hq2).mul hhk).congr fun p hp ↦ by
      rw [laplacian_hk (harg_pos p hp)]
      try rfl
  have hterm1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      spatialCutoff x₀ L p.1 * timeCutoffDeriv t₀ ρ_t p.2 * mvKernel d t₀ ε x₀ p.1 p.2)
      (Set.univ ×ˢ Icc t_a t_b) :=
    (hsc.continuousOn.mul htcd.continuousOn).mul hhk
  have hterm2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      spatialCutoff x₀ L p.1 * timeCutoff t₀ ρ_t p.2 *
        (-d * Laplacian.laplacian (hk (n := n) (d * (t₀ + ε - p.2)))
          (p.1 - x₀))) (Set.univ ×ˢ Icc t_a t_b) :=
    (hsc.continuousOn.mul htc.continuousOn).mul (continuousOn_const.mul hlap)
  exact hterm1.add hterm2

lemma mvTestFunc_uniform_bound {n : ℕ} (_hn : 0 < n) {d L ρ_t : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hρ : 0 < ρ_t) :
    ∃ C_mv > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ ε : ℝ), 0 < ε →
      ∀ (y : EuclideanSpace ℝ (Fin n)) {t : ℝ}, t ∈ Icc (t₀ - ρ_t) t₀ →
        mvTestFuncDt d t₀ ρ_t ε x₀ L y t +
          d * Laplacian.laplacian (fun z ↦ mvTestFunc d t₀ ρ_t ε x₀ L z t) y ≤ C_mv := by
  obtain ⟨M₁, M₂, hM₁, hM₂, hderiv_bd⟩ := spatialCutoff_deriv_bounds n
  obtain ⟨C_k, hCk_pos, hCk⟩ := heatKernel_annulus_bound n
  set L₀ : ℝ := L / 2
  have hL₀ : 0 < L₀ := half_pos hL
  set B₁ : ℝ := (60 / ρ_t) * (4 * Real.pi * (d * ρ_t / 2)) ^ (-(n : ℝ) / 2)
  set B₂ : ℝ := 2 * d * (L⁻¹ * M₁) * ((4 / L₀) * L₀ ^ (-(n : ℝ)) * C_k)
  set B₃ : ℝ := d * (L⁻¹ ^ 2 * M₂) * (L₀ ^ (-(n : ℝ)) * C_k)
  set C_mv : ℝ := B₁ + B₂ + B₃ + 1
  have hC_pos : 0 < C_mv := by positivity
  refine ⟨C_mv, hC_pos, fun x₀ t₀ ε hε y {t} ht ↦ ?_⟩
  set s : ℝ := d * (t₀ + ε - t)
  have hs : 0 < s := mul_pos hd (by linarith [ht.2])
  have hη_cd : ContDiffAt ℝ 2 (spatialCutoff x₀ L) y := (contDiff_spatialCutoff x₀ L).contDiffAt
  have hK_cd : ContDiffAt ℝ 2 (fun z ↦ mvKernel d t₀ ε x₀ z t) y :=
    (contDiff_mvKernel d t₀ ε x₀ t).contDiffAt
  have hprod_lap : Laplacian.laplacian (fun z ↦ mvTestFunc d t₀ ρ_t ε x₀ L z t) y =
      timeCutoff t₀ ρ_t t *
        (spatialCutoff x₀ L y * Laplacian.laplacian (fun z ↦ mvKernel d t₀ ε x₀ z t) y +
          2 * ⟪gradient (spatialCutoff x₀ L) y,
            gradient (fun z ↦ mvKernel d t₀ ε x₀ z t) y⟫_ℝ +
          mvKernel d t₀ ε x₀ y t * Laplacian.laplacian (spatialCutoff x₀ L) y) := by
    have hmul_c : (fun z ↦ mvTestFunc d t₀ ρ_t ε x₀ L z t) =
        fun z ↦ timeCutoff t₀ ρ_t t • (spatialCutoff x₀ L z * mvKernel d t₀ ε x₀ z t) := by
      ext z; dsimp only [mvTestFunc, smul_eq_mul]; ring
    rw [hmul_c]
    have hmul_cd : ContDiffAt ℝ 2 (fun z ↦ spatialCutoff x₀ L z * mvKernel d t₀ ε x₀ z t) y :=
      hη_cd.mul hK_cd
    have hsm_cd : ContDiffAt ℝ 2
        (fun z ↦ timeCutoff t₀ ρ_t t • (spatialCutoff x₀ L z * mvKernel d t₀ ε x₀ z t)) y :=
      hmul_cd.const_smul _
    have h1 : Laplacian.laplacian (fun z ↦ timeCutoff t₀ ρ_t t •
        (spatialCutoff x₀ L z * mvKernel d t₀ ε x₀ z t)) y =
        timeCutoff t₀ ρ_t t * Laplacian.laplacian
          (fun z ↦ spatialCutoff x₀ L z * mvKernel d t₀ ε x₀ z t) y :=
      InnerProductSpace.laplacian_smul (timeCutoff t₀ ρ_t t) hmul_cd
    rw [h1, PDEBase.Elliptic.laplacian_fun_mul hη_cd hK_cd]
  have hK_aff := contDiff_grad_laplacian_comp_affine (g := hk (n := n) s)
    (1 : ℝ) (-x₀) (y := y) ((contDiff_hk s).contDiffAt)
  have hK_eq : (fun z ↦ mvKernel d t₀ ε x₀ z t) =
      fun z ↦ hk (n := n) s ((1 : ℝ) • z + (-x₀)) := by
    ext z; simp [mvKernel, s, sub_eq_add_neg]
  have hK_lap : Laplacian.laplacian (fun z ↦ mvKernel d t₀ ε x₀ z t) y =
      Laplacian.laplacian (hk (n := n) s) (y - x₀) := by
    rw [hK_eq, hK_aff.2.2]
    simp only [one_pow, one_mul, one_smul, ← sub_eq_add_neg]
  have hK_grad : gradient (fun z ↦ mvKernel d t₀ ε x₀ z t) y =
      (-(2 * s)⁻¹ * hk s (y - x₀)) • (y - x₀) := by
    rw [hK_eq, hK_aff.2.1, one_smul, show (1 : ℝ) • y + -x₀ = y - x₀ by simp [sub_eq_add_neg],
      gradient_hk hs (y - x₀)]
  rw [hprod_lap, hK_lap]
  dsimp only [mvTestFuncDt]
  rw [show d * (t₀ + ε - t) = s from rfl]
  have hcancel : spatialCutoff x₀ L y * timeCutoffDeriv t₀ ρ_t t * mvKernel d t₀ ε x₀ y t +
      spatialCutoff x₀ L y * timeCutoff t₀ ρ_t t *
        (-d * Laplacian.laplacian (hk (n := n) s) (y - x₀)) +
      d * (timeCutoff t₀ ρ_t t *
        (spatialCutoff x₀ L y * Laplacian.laplacian (hk (n := n) s) (y - x₀) +
          2 * ⟪gradient (spatialCutoff x₀ L) y,
            gradient (fun z ↦ mvKernel d t₀ ε x₀ z t) y⟫_ℝ +
          mvKernel d t₀ ε x₀ y t * Laplacian.laplacian (spatialCutoff x₀ L) y)) =
      spatialCutoff x₀ L y * timeCutoffDeriv t₀ ρ_t t * mvKernel d t₀ ε x₀ y t +
        2 * d * timeCutoff t₀ ρ_t t *
          ⟪gradient (spatialCutoff x₀ L) y, gradient (fun z ↦ mvKernel d t₀ ε x₀ z t) y⟫_ℝ +
        d * timeCutoff t₀ ρ_t t * mvKernel d t₀ ε x₀ y t *
          Laplacian.laplacian (spatialCutoff x₀ L) y := by
    ring
  rw [hcancel]
  have hT1 : spatialCutoff x₀ L y * timeCutoffDeriv t₀ ρ_t t * mvKernel d t₀ ε x₀ y t ≤ B₁ := by
    rcases le_or_gt (t₀ - ρ_t / 2) t with ht_hi | ht_lo
    · rw [timeCutoffDeriv_zero_right hρ ht_hi, mul_zero, zero_mul]
      dsimp only [B₁]; positivity
    · have hs_lo : d * ρ_t / 2 ≤ s := by dsimp only [s]; nlinarith
      have hK_le : mvKernel d t₀ ε x₀ y t ≤ (4 * Real.pi * (d * ρ_t / 2)) ^ (-(n : ℝ) / 2) := by
        have h1 := hk_le hs (y - x₀)
        have h2 : (4 * Real.pi * s) ^ (-(n : ℝ) / 2) ≤
            (4 * Real.pi * (d * ρ_t / 2)) ^ (-(n : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) zero_le_two)
        exact h1.trans h2
      have hη_b := spatialCutoff_bounds x₀ L y
      have htcd_b := timeCutoffDeriv_bounds (t₀ := t₀) hρ t
      have hm1 : spatialCutoff x₀ L y * timeCutoffDeriv t₀ ρ_t t ≤ 60 / ρ_t := by
        calc spatialCutoff x₀ L y * timeCutoffDeriv t₀ ρ_t t
            ≤ 1 * timeCutoffDeriv t₀ ρ_t t := mul_le_mul_of_nonneg_right hη_b.2 htcd_b.1
          _ = timeCutoffDeriv t₀ ρ_t t := one_mul _
          _ ≤ 60 / ρ_t := htcd_b.2
      exact mul_le_mul hm1 hK_le (hk_pos hs _).le (by positivity)
  have ⟨hgrad_η_bd, hlap_η_bd⟩ := hderiv_bd hL x₀ y
  have hT23 : 2 * d * timeCutoff t₀ ρ_t t *
        ⟪gradient (spatialCutoff x₀ L) y, gradient (fun z ↦ mvKernel d t₀ ε x₀ z t) y⟫_ℝ +
      d * timeCutoff t₀ ρ_t t * mvKernel d t₀ ε x₀ y t *
          Laplacian.laplacian (spatialCutoff x₀ L) y ≤
      B₂ + B₃ := by
    by_cases hin : ∀ i : Fin n, |y i - x₀ i| < L / 2
    · obtain ⟨hg0, hl0⟩ := spatialCutoff_zero_deriv_inner hL hin
      rw [hg0, hl0, inner_zero_left, mul_zero, mul_zero, add_zero]
      dsimp only [B₂, B₃]; positivity
    · push Not at hin
      obtain ⟨i₀, hi₀⟩ := hin
      have hnorm_ge : L₀ ≤ ‖y - x₀‖ :=
        hi₀.trans (by simpa [PiLp.sub_apply] using euc_coord_abs_le_norm (y - x₀) i₀)
      obtain ⟨hK_bd, hgK_bd⟩ := hCk hL₀ hs (y - x₀) hnorm_ge
      have ht_b := timeCutoff_bounds t₀ ρ_t t
      have hgrad_K_norm : ‖gradient (fun z ↦ mvKernel d t₀ ε x₀ z t) y‖ ≤
          (4 / L₀) * L₀ ^ (-(n : ℝ)) * C_k := by
        rw [hK_grad, norm_smul, Real.norm_eq_abs]
        have hab : |-(2 * s)⁻¹ * hk s (y - x₀)| * ‖y - x₀‖ =
            (‖y - x₀‖ / (2 * s)) * hk s (y - x₀) := by
          rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (by positivity)),
            abs_of_pos (hk_pos hs _)]
          ring
        rw [hab]
        exact hgK_bd
      have hT2 : 2 * d * timeCutoff t₀ ρ_t t *
          ⟪gradient (spatialCutoff x₀ L) y,
            gradient (fun z ↦ mvKernel d t₀ ε x₀ z t) y⟫_ℝ ≤ B₂ := by
        calc _ ≤ 2 * d * timeCutoff t₀ ρ_t t *
              (‖gradient (spatialCutoff x₀ L) y‖ *
                ‖gradient (fun z ↦ mvKernel d t₀ ε x₀ z t) y‖) := by
              exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by nlinarith [ht_b.1])
          _ ≤ 2 * d * 1 * ((L⁻¹ * M₁) * ((4 / L₀) * L₀ ^ (-(n : ℝ)) * C_k)) := by
              gcongr
              linarith [ht_b.2]
          _ = B₂ := by dsimp only [B₂]; ring
      have hT3 : d * timeCutoff t₀ ρ_t t * mvKernel d t₀ ε x₀ y t *
          Laplacian.laplacian (spatialCutoff x₀ L) y ≤ B₃ := by
        calc _ ≤ d * timeCutoff t₀ ρ_t t * mvKernel d t₀ ε x₀ y t *
              |Laplacian.laplacian (spatialCutoff x₀ L) y| := by
              exact mul_le_mul_of_nonneg_left (le_abs_self _)
                (mul_nonneg (mul_nonneg hd.le ht_b.1) (hk_pos hs _).le)
          _ ≤ d * 1 * (L₀ ^ (-(n : ℝ)) * C_k) * (L⁻¹ ^ 2 * M₂) := by
              have _ := (hk_pos hs (y - x₀)).le
              dsimp only [mvKernel]
              rw [show d * (t₀ + ε - t) = s from rfl]
              gcongr
              linarith [ht_b.2]
          _ = B₃ := by dsimp only [B₃]; ring
      exact add_le_add hT2 hT3
  linarith [hT1, hT23]


end PDEBase.Parabolic.LocalSubsolutionEstimates

end
