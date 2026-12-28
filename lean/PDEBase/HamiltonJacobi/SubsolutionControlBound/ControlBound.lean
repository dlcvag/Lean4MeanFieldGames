/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import AnalysisBase.Domains.TorusWeakDerivative
import PDEBase.Parabolic.HeatKernel
import PDEBase.Parabolic.HeatCauchy
import PDEBase.HamiltonJacobi.SubsolutionControlBound.GaussianBounds

/-!
# The corrected Proposition 3.12

Second part of `PDEBase.HamiltonJacobi.SubsolutionControlBound`: the Gaussian moment bound and
the corrected Proposition 3.12, `subsolution_control_bound`.
-/

open MeasureTheory Real Set Filter Topology Metric ContinuousLinearMap Function
  AnalysisBase.Domains PDEBase.Parabolic
open scoped BigOperators ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private theorem gaussian_moment_bound {d : ℕ} {γ' : ℝ} (hγ' : 1 < γ') :
    ∃ C_mom : ℝ, 0 < C_mom ∧ ∀ {σ : ℝ}, 0 < σ →
      Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
        ‖y‖ ^ γ' * heatKernel d y (σ ^ 2 / 2)) volume ∧
      ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ γ' * heatKernel d y (σ ^ 2 / 2) ≤
        C_mom * σ ^ γ' := by
  let k : ℕ := Nat.ceil γ'
  have hk_ge : γ' ≤ k := Nat.le_ceil γ'
  let C_mom : ℝ := 2 ^ γ' * (k.factorial : ℝ) * rexp 1 * 2 ^ ((d : ℝ) / 2)
  have hCmom_pos : 0 < C_mom := by
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    positivity
  refine ⟨C_mom, hCmom_pos, fun {σ} hσ => ?_⟩
  have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖y‖ ^ γ' * heatKernel d y (σ ^ 2 / 2) ≤
        (C_mom * σ ^ γ') * heatKernel d y (σ ^ 2) := by
    intro y
    let r : ℝ := ‖y‖ / (2 * σ)
    have hr_nn : 0 ≤ r := by positivity
    have hr_pow : r ^ γ' ≤ (1 + r ^ 2) ^ k := by
      have h1 : r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1 / 2)]
      have h2 : r ^ γ' ≤ (1 + r ^ 2) ^ γ' :=
        Real.rpow_le_rpow hr_nn h1 (zero_lt_one.trans hγ').le
      have h3 : (1 + r ^ 2) ^ γ' ≤ (1 + r ^ 2) ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith) hk_ge
      rw [Real.rpow_natCast] at h3
      exact h2.trans h3
    have hexp_fac : (1 + r ^ 2) ^ k ≤ (k.factorial : ℝ) * rexp (1 + r ^ 2) := by
      have h := Real.pow_div_factorial_le_exp (1 + r ^ 2) (by positivity) k
      have hpos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
      rwa [div_le_iff₀ hpos, mul_comm] at h
    have hr_exp : r ^ γ' * rexp (-(2 * r ^ 2)) ≤
        (k.factorial : ℝ) * rexp 1 * rexp (-(r ^ 2)) := by
      have hsplit : rexp (-(2 * r ^ 2)) = rexp (-(r ^ 2)) * rexp (-(r ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hcancel : rexp (1 + r ^ 2) * rexp (-(r ^ 2)) = rexp 1 := by
        rw [← Real.exp_add]; congr 1; ring
      calc r ^ γ' * rexp (-(2 * r ^ 2))
          ≤ ((k.factorial : ℝ) * rexp (1 + r ^ 2)) * (rexp (-(r ^ 2)) * rexp (-(r ^ 2))) := by
            rw [← hsplit]
            exact mul_le_mul_of_nonneg_right (hr_pow.trans hexp_fac) (Real.exp_pos _).le
        _ = (k.factorial : ℝ) * (rexp (1 + r ^ 2) * rexp (-(r ^ 2))) * rexp (-(r ^ 2)) := by ring
        _ = (k.factorial : ℝ) * rexp 1 * rexp (-(r ^ 2)) := by rw [hcancel]
    have hy_eq : ‖y‖ ^ γ' = 2 ^ γ' * σ ^ γ' * r ^ γ' := by
      have h1 : ‖y‖ = (2 * σ) * r := by dsimp [r]; field_simp [hσ.ne']
      rw [h1, Real.mul_rpow (by positivity) hr_nn, Real.mul_rpow zero_le_two hσ.le]
    have harg1 : -‖y‖ ^ 2 / (4 * (σ ^ 2 / 2)) = -(2 * r ^ 2) := by
      dsimp [r]; field_simp [hσ.ne']; ring
    have harg2 : -‖y‖ ^ 2 / (4 * σ ^ 2) = -(r ^ 2) := by
      dsimp [r]; field_simp [hσ.ne']; ring
    have h4p : (4 * π * (σ ^ 2 / 2)) ^ (-(d : ℝ) / 2) =
        2 ^ ((d : ℝ) / 2) * (4 * π * σ ^ 2) ^ (-(d : ℝ) / 2) := by
      have hmul : 4 * π * σ ^ 2 = 2 * (4 * π * (σ ^ 2 / 2)) := by ring
      rw [hmul, Real.mul_rpow zero_le_two (by positivity : 0 ≤ 4 * π * (σ ^ 2 / 2)),
        ← mul_assoc (2 ^ ((d : ℝ) / 2)), ← Real.rpow_add zero_lt_two]
      have h0 : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
      rw [h0, Real.rpow_zero, one_mul]
    unfold heatKernel
    rw [hy_eq, harg1, harg2, h4p]
    calc (2 ^ γ' * σ ^ γ' * r ^ γ') *
          (2 ^ ((d : ℝ) / 2) * (4 * π * σ ^ 2) ^ (-(d : ℝ) / 2) * rexp (-(2 * r ^ 2)))
        = (2 ^ γ' * σ ^ γ' * 2 ^ ((d : ℝ) / 2) * (4 * π * σ ^ 2) ^ (-(d : ℝ) / 2)) *
            (r ^ γ' * rexp (-(2 * r ^ 2))) := by ring
      _ ≤ (2 ^ γ' * σ ^ γ' * 2 ^ ((d : ℝ) / 2) * (4 * π * σ ^ 2) ^ (-(d : ℝ) / 2)) *
            ((k.factorial : ℝ) * rexp 1 * rexp (-(r ^ 2))) := by
          gcongr
      _ = (C_mom * σ ^ γ') * ((4 * π * σ ^ 2) ^ (-(d : ℝ) / 2) * rexp (-(r ^ 2))) := by
          dsimp only [C_mom]; ring
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      (C_mom * σ ^ γ') * heatKernel d y (σ ^ 2)) volume :=
    (integrable_heatKernel (n := d) (sq_pos_of_pos hσ)).const_mul _
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ γ' * heatKernel d y (σ ^ 2 / 2)) volume := by
    refine hdom.mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact ((continuous_norm.rpow_const fun _ => Or.inr (zero_lt_one.trans hγ').le).mul
        (by unfold heatKernel; fun_prop)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg y) _)
        (heatKernel_nonneg y (by positivity)))]
      exact hpt y
  refine ⟨hint, ?_⟩
  calc ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ γ' * heatKernel d y (σ ^ 2 / 2)
      ≤ ∫ y : EuclideanSpace ℝ (Fin d), (C_mom * σ ^ γ') * heatKernel d y (σ ^ 2) :=
        integral_mono hint hdom hpt
    _ = C_mom * σ ^ γ' := by
        rw [integral_const_mul, integral_heatKernel (n := d) (sq_pos_of_pos hσ), mul_one]

private theorem integral_periodic_rescaled_gaussian_le {d : ℕ} {σ α p : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hp : 1 < p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_per : IsPeriodic f) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d), f (x + α • y) * heatKernel d y (σ ^ 2 / 2) ≤
      (1 + 2 * (2 * π) ^ (-(1 : ℝ) / (2 * p)) * (σ * α) ^ (-(1 : ℝ) / p)) ^ d *
        (∫ z in euclideanCell d, f z ^ p) ^ (1 / p) := by
  have hchange : (∫ y : EuclideanSpace ℝ (Fin d), f (x + α • y) * heatKernel d y (σ ^ 2 / 2)) =
      ∫ w : EuclideanSpace ℝ (Fin d), f (x + w) * heatKernel d w ((σ * α) ^ 2 / 2) := by
    have hsmul := Measure.integral_comp_smul volume
      (fun w : EuclideanSpace ℝ (Fin d) => f (x + w) * heatKernel d w ((σ * α) ^ 2 / 2)) α
    rw [finrank_euclideanSpace, Fintype.card_fin,
      abs_of_pos (inv_pos.mpr (pow_pos hα d))] at hsmul
    have hscaled : ∀ y : EuclideanSpace ℝ (Fin d),
        heatKernel d (α • y) ((σ * α) ^ 2 / 2) =
          α ^ (-(d : ℝ)) * heatKernel d y (σ ^ 2 / 2) := by
      intro y
      unfold heatKernel
      have h4 : 4 * π * ((σ * α) ^ 2 / 2) = α ^ 2 * (4 * π * (σ ^ 2 / 2)) := by ring
      have harg : -‖α • y‖ ^ 2 / (4 * ((σ * α) ^ 2 / 2)) = -‖y‖ ^ 2 / (4 * (σ ^ 2 / 2)) := by
        rw [norm_smul, Real.norm_of_nonneg hα.le, mul_pow]
        field_simp [hα.ne', hσ.ne']
      rw [h4, harg, Real.mul_rpow (sq_nonneg α) (by positivity),
        show α ^ 2 = α ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hα.le]
      have hexp : (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) := by ring
      rw [hexp]
      ring
    simp_rw [hscaled] at hsmul
    have hpull : (∫ y : EuclideanSpace ℝ (Fin d),
        f (x + α • y) * (α ^ (-(d : ℝ)) * heatKernel d y (σ ^ 2 / 2))) =
        α ^ (-(d : ℝ)) * ∫ y : EuclideanSpace ℝ (Fin d),
          f (x + α • y) * heatKernel d y (σ ^ 2 / 2) := by
      rw [← integral_const_mul]
      congr 1; ext y; ring
    rw [hpull, smul_eq_mul] at hsmul
    have heq : α ^ (-(d : ℝ)) = (α ^ d)⁻¹ := by
      rw [Real.rpow_neg hα.le, Real.rpow_natCast]
    rw [heq] at hsmul
    exact mul_left_cancel₀ (inv_ne_zero (pow_pos hα d).ne') hsmul
  rw [hchange]
  exact integral_periodic_mul_gaussian_le (mul_pos hσ hα) hp hf_cont hf_nn hf_per x

/-- **Corrected Proposition 3.12 of GPV §3.4 (pp. 27–28):**
Let `T > 0`, `γ > 1`, `p > d + 1`, and `M_T ≥ 0`. Let `γ' = γ / (γ - 1)`. There exists a constant
`C > 0`, depending only on `M_T`, `γ`, `p`, `T`, and `d`, such that for every `u ∈ C²(ℝ × ℝ^d)`
and continuous `V : ℝ × ℝ^d → ℝ`, both spatially integer-periodic on `[0, T] × ℝ^d`, with
`u ≥ 0` on `[0, T] × ℝ^d`, `u(T, x) ≤ M_T` for all `x`, and solving (3.28)
`-u_t + (1 / γ) |Du|^γ + V(t, x) ≤ 0` on `[0, T] × ℝ^d`, we have for all `t ∈ [0, T]` and
`x ∈ ℝ^d`:
`u(t, x) ≤ C + C * ‖V‖_{L^p(𝕋^d × [0, T])}^{γ' p / (d + γ' p)} + C * ‖V‖_{L^p(𝕋^d × [0, T])}`.

See `gpv_prop_3_12_printed_false` for the counterexample showing that the linear `+ C * ‖V‖_{L^p}`
term (coming from the `+ 1` in the `L^{p'}(𝕋^d)` norm of the periodized Gaussian) is necessary on
the torus. -/
theorem subsolution_control_bound
    {d : ℕ} {T γ p M_T : ℝ} (hT : 0 < T) (hγ : 1 < γ) (hp : (d : ℝ) + 1 < p) (hMT : 0 ≤ M_T) :
    let γ' : ℝ := γ / (γ - 1)
    ∃ C : ℝ, 0 < C ∧
      ∀ (u V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
        ContDiff ℝ 2 u →
        ContinuousOn V (Set.Icc 0 T ×ˢ Set.univ) →
        (∀ t ∈ Set.Icc 0 T, IsPeriodic (fun x => u (t, x))) →
        (∀ t ∈ Set.Icc 0 T, IsPeriodic (fun x => V (t, x))) →
        (∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ u (t, x)) →
        (∀ x, u (T, x) ≤ M_T) →
        (∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
          -deriv (fun s => u (s, x)) t +
              (1 / γ) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ γ + V (t, x) ≤ 0) →
        ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
          let NV : ℝ := (∫ s in Set.Ioc 0 T, ∫ y in euclideanCell d, |V (s, y)| ^ p) ^ (1 / p)
          u (t, x) ≤ C + C * NV ^ (γ' * p / ((d : ℝ) + γ' * p)) + C * NV := by
  intro γ'
  have hp_gt_1 : 1 < p := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hp_pos : 0 < p := zero_lt_one.trans hp_gt_1
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ'_gt_1 : 1 < γ' := by
    dsimp [γ']; rw [one_lt_div (sub_pos.mpr hγ)]; linarith
  have hγ'_pos : 0 < γ' := zero_lt_one.trans hγ'_gt_1
  let p' : ℝ := p / (p - 1)
  have hp'_gt_1 : 1 < p' := by
    dsimp [p']; rw [one_lt_div (sub_pos.mpr hp_gt_1)]; linarith
  have hp'_pos : 0 < p' := zero_lt_one.trans hp'_gt_1
  have hp_conj : p.HolderConjugate p' := Real.holderConjugate_iff.mpr ⟨hp_gt_1, by
    dsimp [p']; field_simp [sub_ne_zero.mpr hp_gt_1.ne']; ring⟩
  have hdp_lt_1 : (d : ℝ) * p' / p < 1 := by
    have h1 : (d : ℝ) * p' / p = (d : ℝ) / (p - 1) := by
      dsimp [p']; field_simp [hp_pos.ne', (sub_pos.mpr hp_gt_1).ne']
    rw [h1, div_lt_one (sub_pos.mpr hp_gt_1)]
    linarith
  have h1mdp_pos : 0 < 1 - (d : ℝ) * p' / p := sub_pos.mpr hdp_lt_1
  obtain ⟨C_mom, hCmom_pos, hCmom⟩ := gaussian_moment_bound (d := d) hγ'_gt_1
  let C_1 : ℝ := (1 / γ') * C_mom
  let C_g : ℝ := (2 * (2 * π) ^ (-(1 : ℝ) / (2 * p))) ^ d
  let C_2 : ℝ := 2 ^ d * T ^ (1 / p')
  let C_3 : ℝ := 2 ^ d * C_g * (1 - (d : ℝ) * p' / p) ^ (-(1 : ℝ) / p')
  let α_T : ℝ := (γ' / p' - (γ' - 1) * ((d : ℝ) / p)) / (γ' + (d : ℝ) / p)
  have hα_T_pos : 0 < α_T := by
    have h1p' : 1 / p' = 1 - 1 / p := by
      have h := hp_conj.inv_add_inv_eq_one
      linarith [one_div p, one_div p']
    have hnum : 0 < γ' / p' - (γ' - 1) * ((d : ℝ) / p) := by
      rw [show γ' / p' = γ' * (1 / p') by ring, h1p']
      have h1 : (d : ℝ) / p < 1 - 1 / p := by
        rw [div_lt_iff₀ hp_pos, sub_mul, one_mul, one_div_mul_cancel hp_pos.ne']
        linarith
      nlinarith [hγ'_gt_1, h1, div_nonneg (Nat.cast_nonneg (α := ℝ) d) hp_pos.le]
    exact div_pos hnum (by positivity)
  let C : ℝ := max (M_T + 1) (max ((C_1 + C_3) * T ^ α_T) C_2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C, hC_pos, fun u V hu hV_cont hu_per hV_per hu_nn hu_T hsub t ht x => ?_⟩
  intro NV
  have hNV_nn : 0 ≤ NV := Real.rpow_nonneg
    (setIntegral_nonneg measurableSet_Ioc fun s _ =>
      setIntegral_nonneg
        ((MeasurableSet.univ_pi' fun _ : Fin d =>
          (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))).preimage
          (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable)
        fun y _ => Real.rpow_nonneg (abs_nonneg _) p) _
  by_cases ht_eq : t = T
  · subst t
    have h1 : u (T, x) ≤ M_T := hu_T x
    have h2 : M_T ≤ C := le_trans (by linarith) (le_max_left _ _)
    have h3 : 0 ≤ C * NV ^ (γ' * p / ((d : ℝ) + γ' * p)) :=
      mul_nonneg hC_pos.le (Real.rpow_nonneg hNV_nn _)
    have h4 : 0 ≤ C * NV := mul_nonneg hC_pos.le hNV_nn
    linarith
  · have ht_lt : t < T := lt_of_le_of_ne ht.2 ht_eq
    have hTt_pos : 0 < T - t := sub_pos.mpr ht_lt
    -- Key inequality for any σ > 0
    have hσ_bound : ∀ σ : ℝ, 0 < σ →
        u (t, x) ≤ M_T + C_1 * (T - t) ^ (1 - γ') * σ ^ γ' +
          C_2 * NV + C_3 * (T - t) ^ (1 / p') * σ ^ (-(d : ℝ) / p) * NV := by
      intro σ hσ
      have hG_int := integrable_heatKernel (n := d) (by positivity : 0 < σ ^ 2 / 2)
      have hG_one := integral_heatKernel (n := d) (by positivity : 0 < σ ^ 2 / 2)
      have hV_bdd : ∃ M_V : ℝ, 0 ≤ M_V ∧ ∀ s ∈ Set.Icc 0 T, ∀ y : EuclideanSpace ℝ (Fin d),
          |V (s, y)| ≤ M_V := by
        let Kx : Set (EuclideanSpace ℝ (Fin d)) :=
          (WithLp.toLp 2) '' Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1)
        have hKx_comp : IsCompact Kx :=
          (isCompact_univ_pi fun _ => isCompact_Icc).image
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous
        obtain ⟨Mv, hMv⟩ := (isCompact_Icc.prod hKx_comp).bddAbove_image
          (hV_cont.abs.mono (Set.prod_mono Subset.rfl (subset_univ _)))
        refine ⟨max Mv 0, le_max_right _ _, fun s hs y => ?_⟩
        let k : Fin d → ℤ := fun i => ⌈y i⌉ - 1
        let z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => y i - (k i : ℝ))
        have hz_mem : z ∈ Kx := ⟨fun i => y i - (k i : ℝ), fun i _ => by
          simp only [k, Set.mem_Icc]; push_cast
          have h1 := Int.ceil_lt_add_one (y i)
          have h2 := Int.le_ceil (y i)
          constructor <;> linarith, rfl⟩
        have hy_eq : y = z + WithLp.toLp 2 (fun i => (k i : ℝ)) := by ext i; simp [z]
        have hVy : V (s, y) = V (s, z) := by
          rw [hy_eq]
          exact hV_per s hs k z
        rw [hVy]
        exact (hMv ⟨(s, z), ⟨hs, hz_mem⟩, rfl⟩).trans (le_max_left _ _)
      obtain ⟨M_V, hMV_nn, hMV⟩ := hV_bdd
      -- Integrate the straight-line bound against G_σ(y)
      have hline : ∀ y : EuclideanSpace ℝ (Fin d),
          u (t, x) * heatKernel d y (σ ^ 2 / 2) ≤
            (M_T + (1 / γ') * (T - t) ^ (1 - γ') * ‖y‖ ^ γ' +
              ∫ s in Set.Ioc t T, |V (s, x + ((s - t) / (T - t)) • y)|) *
            heatKernel d y (σ ^ 2 / 2) := by
        intro y
        have h1 : u (t, x) ≤ u (T, x + y) +
            (1 / γ') * (T - t) ^ (1 - γ') * ‖y‖ ^ γ' -
            ∫ s in t..T, V (s, x + ((s - t) / (T - t)) • y) :=
          straight_line_control_bound hT hγ hu hV_cont hsub ht.1 ht_lt x y
        have h2 : u (T, x + y) ≤ M_T := hu_T (x + y)
        have h3 : -(∫ s in t..T, V (s, x + ((s - t) / (T - t)) • y)) ≤
            ∫ s in Set.Ioc t T, |V (s, x + ((s - t) / (T - t)) • y)| := by
          rw [intervalIntegral.integral_of_le ht_lt.le, ← integral_neg]
          have hcont_V :
              ContinuousOn (fun s => V (s, x + ((s - t) / (T - t)) • y)) (Set.Icc t T) := by
            have hp_map : Continuous (fun s : ℝ => (s, x + ((s - t) / (T - t)) • y)) :=
              continuous_id.prodMk (continuous_const.add
                (((continuous_id.sub continuous_const).div_const (T - t)).smul continuous_const))
            exact hV_cont.comp hp_map.continuousOn fun s hs => ⟨⟨ht.1.trans hs.1, hs.2⟩, trivial⟩
          have hint_V : IntegrableOn (fun s => V (s, x + ((s - t) / (T - t)) • y)) (Set.Ioc t T) :=
            (hcont_V.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
          exact integral_mono hint_V.neg hint_V.abs fun s => neg_le_abs _
        exact mul_le_mul_of_nonneg_right (by linarith only [h1, h2, h3])
          (heatKernel_nonneg y (by positivity))
      -- Bound each integrated term
      have hint_u : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
          u (t, x) * heatKernel d y (σ ^ 2 / 2)) volume := hG_int.const_mul _
      have hint_MT : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
          M_T * heatKernel d y (σ ^ 2 / 2)) volume := hG_int.const_mul _
      have hint_vel : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
          ((1 / γ') * (T - t) ^ (1 - γ')) * (‖y‖ ^ γ' * heatKernel d y (σ ^ 2 / 2))) volume :=
        (hCmom hσ).1.const_mul _
      -- Tonelli on (Ioc t T) × ℝ^d for |V| * G_σ
      have hV_prod_int : Integrable
          (Function.uncurry fun (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) =>
            |V (s, x + ((s - t) / (T - t)) • y)| * heatKernel d y (σ ^ 2 / 2))
          ((volume.restrict (Set.Ioc t T)).prod volume) := by
        have hdom_prod : Integrable
            (Function.uncurry fun (_ : ℝ) (y : EuclideanSpace ℝ (Fin d)) =>
              M_V * heatKernel d y (σ ^ 2 / 2))
            ((volume.restrict (Set.Ioc t T)).prod volume) := by
          have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc t T)) :=
            integrableOn_const (by simp [Real.volume_Ioc])
          have h2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
              M_V * heatKernel d y (σ ^ 2 / 2)) volume := hG_int.const_mul M_V
          refine (h1.mul_prod h2).congr (Eventually.of_forall fun ⟨_, _⟩ => ?_)
          simp [Function.uncurry]
        have hmeas_V : AEStronglyMeasurable
            (Function.uncurry fun (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) =>
              |V (s, x + ((s - t) / (T - t)) • y)| * heatKernel d y (σ ^ 2 / 2))
            ((volume.restrict (Set.Ioc t T)).prod volume) := by
          have hmap : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
              (p.1, x + ((p.1 - t) / (T - t)) • p.2)) :=
            continuous_fst.prodMk (continuous_const.add
              (((continuous_fst.sub continuous_const).div_const (T - t)).smul continuous_snd))
          have hcont_on : ContinuousOn
              (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
                |V (q.1, x + ((q.1 - t) / (T - t)) • q.2)| * heatKernel d q.2 (σ ^ 2 / 2))
              (Set.Ioc t T ×ˢ Set.univ) :=
            (hV_cont.abs.comp hmap.continuousOn fun q (hq : q ∈ Set.Ioc t T ×ˢ Set.univ) =>
              ⟨⟨ht.1.trans hq.1.1.le, hq.1.2⟩, trivial⟩).mul
              ((by unfold heatKernel; fun_prop : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
                heatKernel d q.2 (σ ^ 2 / 2)).continuousOn)
          have hmeas_set :
              MeasurableSet (Set.Ioc t T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
            measurableSet_Ioc.prod MeasurableSet.univ
          have hrest :
              (volume.restrict (Set.Ioc t T)).prod (volume : Measure (EuclideanSpace ℝ (Fin d))) =
              (volume.prod volume).restrict (Set.Ioc t T ×ˢ Set.univ) := by
            rw [Measure.restrict_prod_eq_prod_univ]
          rw [hrest]
          exact hcont_on.aestronglyMeasurable hmeas_set
        refine hdom_prod.mono' hmeas_V ?_
        have hrest :
            (volume.restrict (Set.Ioc t T)).prod (volume : Measure (EuclideanSpace ℝ (Fin d))) =
            (volume.prod volume).restrict (Set.Ioc t T ×ˢ Set.univ) := by
          rw [Measure.restrict_prod_eq_prod_univ]
        rw [hrest]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with ⟨s, y⟩ hsy
        dsimp only [Function.uncurry]
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (heatKernel_nonneg y (by positivity)))]
        exact mul_le_mul_of_nonneg_right (hMV s ⟨ht.1.trans hsy.1.1.le, hsy.1.2⟩ _)
          (heatKernel_nonneg y (by positivity))
      have hint_V_y : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
          (∫ s in Set.Ioc t T, |V (s, x + ((s - t) / (T - t)) • y)|) *
            heatKernel d y (σ ^ 2 / 2)) volume := by
        have h1 := hV_prod_int.integral_prod_right
        refine h1.congr (Eventually.of_forall fun y => ?_)
        dsimp only [Function.uncurry]
        rw [integral_mul_const]
      have hint_rhs : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
          (M_T + (1 / γ') * (T - t) ^ (1 - γ') * ‖y‖ ^ γ' +
            ∫ s in Set.Ioc t T, |V (s, x + ((s - t) / (T - t)) • y)|) *
          heatKernel d y (σ ^ 2 / 2)) volume := by
        have heq : (fun y : EuclideanSpace ℝ (Fin d) =>
            (M_T + (1 / γ') * (T - t) ^ (1 - γ') * ‖y‖ ^ γ' +
              ∫ s in Set.Ioc t T, |V (s, x + ((s - t) / (T - t)) • y)|) *
            heatKernel d y (σ ^ 2 / 2)) =
            fun y => M_T * heatKernel d y (σ ^ 2 / 2) +
              ((1 / γ') * (T - t) ^ (1 - γ')) * (‖y‖ ^ γ' * heatKernel d y (σ ^ 2 / 2)) +
              (∫ s in Set.Ioc t T, |V (s, x + ((s - t) / (T - t)) • y)|) *
                heatKernel d y (σ ^ 2 / 2) := by ext y; ring
        rw [heq]
        exact (hint_MT.add hint_vel).add hint_V_y
      have hint_all := integral_mono hint_u hint_rhs hline
      rw [integral_const_mul, hG_one, mul_one] at hint_all
      have hrhs_split : (∫ y : EuclideanSpace ℝ (Fin d),
          (M_T + (1 / γ') * (T - t) ^ (1 - γ') * ‖y‖ ^ γ' +
            ∫ s in Set.Ioc t T, |V (s, x + ((s - t) / (T - t)) • y)|) *
          heatKernel d y (σ ^ 2 / 2)) =
          M_T + ((1 / γ') * (T - t) ^ (1 - γ')) *
            (∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ γ' * heatKernel d y (σ ^ 2 / 2)) +
          ∫ s in Set.Ioc t T, ∫ y : EuclideanSpace ℝ (Fin d),
            |V (s, x + ((s - t) / (T - t)) • y)| * heatKernel d y (σ ^ 2 / 2) := by
        have heq : (fun y : EuclideanSpace ℝ (Fin d) =>
            (M_T + (1 / γ') * (T - t) ^ (1 - γ') * ‖y‖ ^ γ' +
              ∫ s in Set.Ioc t T, |V (s, x + ((s - t) / (T - t)) • y)|) *
            heatKernel d y (σ ^ 2 / 2)) =
            fun y => M_T * heatKernel d y (σ ^ 2 / 2) +
              ((1 / γ') * (T - t) ^ (1 - γ')) * (‖y‖ ^ γ' * heatKernel d y (σ ^ 2 / 2)) +
              (∫ s in Set.Ioc t T, |V (s, x + ((s - t) / (T - t)) • y)|) *
                heatKernel d y (σ ^ 2 / 2) := by ext y; ring
        have hint_MT_vel : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
            M_T * heatKernel d y (σ ^ 2 / 2) +
              ((1 / γ') * (T - t) ^ (1 - γ')) * (‖y‖ ^ γ' * heatKernel d y (σ ^ 2 / 2))) volume :=
          hint_MT.add hint_vel
        rw [heq, integral_add hint_MT_vel hint_V_y, integral_add hint_MT hint_vel,
          integral_const_mul, hG_one, mul_one, integral_const_mul]
        congr 1
        have hswap := integral_integral_swap hV_prod_int
        rw [hswap]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [← integral_mul_const]
      rw [hrhs_split] at hint_all
      -- Bound the velocity integral
      have hvel_bd : ((1 / γ') * (T - t) ^ (1 - γ')) *
          (∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ γ' * heatKernel d y (σ ^ 2 / 2)) ≤
          C_1 * (T - t) ^ (1 - γ') * σ ^ γ' := by
        have h1 := mul_le_mul_of_nonneg_left (hCmom hσ).2
          (mul_nonneg (one_div_nonneg.mpr hγ'_pos.le) (Real.rpow_nonneg hTt_pos.le (1 - γ')))
        dsimp only [C_1]
        linarith
      -- Bound the potential integral using integral_periodic_rescaled_gaussian_le + Hölder in s
      let vnorm : ℝ → ℝ := fun s => (∫ y in euclideanCell d, |V (s, y)| ^ p) ^ (1 / p)
      have hvnorm_nn : ∀ s, 0 ≤ vnorm s := fun s =>
        Real.rpow_nonneg (setIntegral_nonneg
          ((MeasurableSet.univ_pi' fun _ : Fin d =>
            (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))).preimage
            (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable)
          fun y _ => Real.rpow_nonneg (abs_nonneg _) p) _
      have hs_pt : ∀ s ∈ Set.Ioc t T,
          (∫ y : EuclideanSpace ℝ (Fin d),
            |V (s, x + ((s - t) / (T - t)) • y)| * heatKernel d y (σ ^ 2 / 2)) ≤
          2 ^ d * vnorm s +
            (2 ^ d * C_g * σ ^ (-(d : ℝ) / p)) *
              (((s - t) / (T - t)) ^ (-(d : ℝ) / p) * vnorm s) := by
        intro s hs
        have hα_pos : 0 < (s - t) / (T - t) := div_pos (sub_pos.mpr hs.1) hTt_pos
        have hs_Icc : s ∈ Set.Icc 0 T := ⟨ht.1.trans hs.1.le, hs.2⟩
        have hVs_cont : Continuous (fun y : EuclideanSpace ℝ (Fin d) => |V (s, y)|) := by
          have h1 : ContinuousOn (fun y : EuclideanSpace ℝ (Fin d) => |V (s, y)|) Set.univ :=
            hV_cont.abs.comp (continuous_const.prodMk continuous_id).continuousOn
              fun y _ => ⟨hs_Icc, trivial⟩
          exact continuousOn_univ.mp h1
        have hVs_per : IsPeriodic (fun y : EuclideanSpace ℝ (Fin d) => |V (s, y)|) := fun k y =>
          congrArg abs (hV_per s hs_Icc k y)
        have hbd := integral_periodic_rescaled_gaussian_le hσ hα_pos hp_gt_1
          hVs_cont (fun _ => abs_nonneg _) hVs_per x
        -- Bound (1 + a)^d ≤ 2^d * (1 + a^d)
        let a : ℝ := 2 * (2 * π) ^ (-(1 : ℝ) / (2 * p)) * (σ * ((s - t) / (T - t))) ^ (-(1 : ℝ) / p)
        have ha_nn : 0 ≤ a := by positivity
        have hpow_le : (1 + a) ^ d ≤ 2 ^ d * (1 + a ^ d) := by
          have hmax : 1 + a ≤ 2 * max 1 a := by
            have h1 := le_max_left 1 a
            have h2 := le_max_right 1 a
            linarith
          have h1 : (1 + a) ^ d ≤ (2 * max 1 a) ^ d := pow_le_pow_left₀ (by positivity) hmax d
          rw [mul_pow] at h1
          have h2 : (max 1 a) ^ d ≤ 1 + a ^ d := by
            rcases le_total 1 a with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h, one_pow]; linarith [pow_nonneg ha_nn d]
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        have ha_pow : a ^ d = C_g * σ ^ (-(d : ℝ) / p) * ((s - t) / (T - t)) ^ (-(d : ℝ) / p) := by
          dsimp only [a, C_g]
          rw [mul_pow, ← Real.rpow_natCast (_ ^ _) d, ← Real.rpow_mul (by positivity),
            Real.mul_rpow hσ.le hα_pos.le]
          have hexp : -(1 : ℝ) / p * (d : ℝ) = -(d : ℝ) / p := by ring
          rw [hexp]
          ring
        calc (∫ y : EuclideanSpace ℝ (Fin d),
              |V (s, x + ((s - t) / (T - t)) • y)| * heatKernel d y (σ ^ 2 / 2))
            ≤ (1 + a) ^ d * vnorm s := hbd
          _ ≤ (2 ^ d * (1 + a ^ d)) * vnorm s :=
              mul_le_mul_of_nonneg_right hpow_le (hvnorm_nn s)
          _ = 2 ^ d * vnorm s +
                (2 ^ d * C_g * σ ^ (-(d : ℝ) / p)) *
                  (((s - t) / (T - t)) ^ (-(d : ℝ) / p) * vnorm s) := by
              rw [ha_pow]; ring
      -- Integrate over s ∈ (t, T] in ℝ≥0∞ via Hölder
      have hvnorm_lint : (∫⁻ s in Set.Ioc t T, ENNReal.ofReal (vnorm s) ^ p) ^ (1 / p) ≤
          ENNReal.ofReal NV := by
        have hpt_p : ∀ s ∈ Set.Ioc t T, ENNReal.ofReal (vnorm s) ^ p =
            ENNReal.ofReal (∫ y in euclideanCell d, |V (s, y)| ^ p) := fun s _ => by
          have hnn : 0 ≤ ∫ y in euclideanCell d, |V (s, y)| ^ p :=
            setIntegral_nonneg
              ((MeasurableSet.univ_pi' fun _ : Fin d =>
                (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))).preimage
                (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable)
              fun y _ => Real.rpow_nonneg (abs_nonneg _) p
          rw [ENNReal.ofReal_rpow_of_nonneg (hvnorm_nn s) hp_pos.le,
            ← Real.rpow_mul hnn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        have hsub : Set.Ioc t T ⊆ Set.Ioc 0 T := fun s hs => ⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩
        have hmono := lintegral_mono_set (μ := volume) hsub (f := fun s =>
          ENNReal.ofReal (∫ y in euclideanCell d, |V (s, y)| ^ p))
        have hint_Vp : IntegrableOn (fun s => ∫ y in euclideanCell d, |V (s, y)| ^ p)
            (Set.Ioc 0 T) := by
          -- Bounded by M_V^p on Ioc 0 T
          have hcont_s : ContinuousOn (fun s => ∫ y in euclideanCell d, |V (s, y)| ^ p)
              (Set.Icc 0 T) := by
            refine continuousOn_iff_continuous_domRestrict.mpr ?_
            -- Use dominated convergence on the compact cell
            rw [continuous_iff_continuousAt]
            intro ⟨s₀, hs₀⟩
            refine continuousAt_of_dominated (bound := fun _ => M_V ^ p) ?_ ?_ ?_ ?_
            · refine Eventually.of_forall fun ⟨s, hs⟩ => ?_
              have hc : Continuous (fun y : EuclideanSpace ℝ (Fin d) => |V (s, y)| ^ p) :=
                ((continuousOn_univ.mp
                  (hV_cont.abs.comp (continuous_const.prodMk continuous_id).continuousOn
                    fun y _ => ⟨hs, trivial⟩))).rpow_const fun _ => Or.inr hp_pos.le
              exact hc.aestronglyMeasurable
            · refine Eventually.of_forall fun ⟨s, hs⟩ => ?_
              filter_upwards with y
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
              exact Real.rpow_le_rpow (abs_nonneg _) (hMV s hs y) hp_pos.le
            · exact integrableOn_euclideanCell continuous_const
            · filter_upwards with y
              have hc : Continuous (fun q : Set.Icc 0 T => |V (q.1, y)| ^ p) := by
                have h1 : Continuous (fun q : Set.Icc 0 T => V (q.1, y)) :=
                  continuousOn_univ.mp
                    (hV_cont.comp (continuous_subtype_val.prodMk continuous_const).continuousOn
                      fun q _ => ⟨q.2, trivial⟩)
                exact (h1.abs).rpow_const fun _ => Or.inr hp_pos.le
              exact hc.continuousAt
          exact hcont_s.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        have hlint_eq : ∫⁻ s in Set.Ioc t T, ENNReal.ofReal (vnorm s) ^ p =
            ∫⁻ s in Set.Ioc t T, ENNReal.ofReal (∫ y in euclideanCell d, |V (s, y)| ^ p) :=
          setLIntegral_congr_fun measurableSet_Ioc hpt_p
        rw [hlint_eq]
        refine (ENNReal.rpow_le_rpow hmono (one_div_nonneg.mpr hp_pos.le)).trans_eq ?_
        have hcell_m : MeasurableSet (euclideanCell d) :=
          (MeasurableSet.univ_pi' fun _ : Fin d =>
            (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))).preimage
            (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
        have hint_Vp_nn : 0 ≤ ∫ s in Set.Ioc 0 T, ∫ y in euclideanCell d, |V (s, y)| ^ p :=
          setIntegral_nonneg measurableSet_Ioc fun s _ =>
            setIntegral_nonneg hcell_m fun y _ => Real.rpow_nonneg (abs_nonneg _) p
        rw [← ofReal_integral_eq_lintegral_ofReal hint_Vp
          (Eventually.of_forall fun s =>
            setIntegral_nonneg hcell_m fun y _ => Real.rpow_nonneg (abs_nonneg _) p),
          ENNReal.ofReal_rpow_of_nonneg hint_Vp_nn (one_div_nonneg.mpr hp_pos.le)]
      -- Compute the two 1D time integrals in ℝ≥0∞
      have hvnorm_aem : AEMeasurable (fun s => ENNReal.ofReal (vnorm s))
          (volume.restrict (Set.Ioc t T)) := by
        have hcont_s : ContinuousOn (fun s => ∫ y in euclideanCell d, |V (s, y)| ^ p)
            (Set.Icc 0 T) := by
          refine continuousOn_iff_continuous_domRestrict.mpr ?_
          rw [continuous_iff_continuousAt]
          intro ⟨s₀, hs₀⟩
          refine continuousAt_of_dominated (bound := fun _ => M_V ^ p) ?_ ?_ ?_ ?_
          · refine Eventually.of_forall fun ⟨s, hs⟩ => ?_
            have hc : Continuous (fun y : EuclideanSpace ℝ (Fin d) => |V (s, y)| ^ p) :=
              ((continuousOn_univ.mp
                (hV_cont.abs.comp (continuous_const.prodMk continuous_id).continuousOn
                  fun y _ => ⟨hs, trivial⟩))).rpow_const fun _ => Or.inr hp_pos.le
            exact hc.aestronglyMeasurable
          · refine Eventually.of_forall fun ⟨s, hs⟩ => ?_
            filter_upwards with y
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
            exact Real.rpow_le_rpow (abs_nonneg _) (hMV s hs y) hp_pos.le
          · exact integrableOn_euclideanCell continuous_const
          · filter_upwards with y
            have h1 : Continuous (fun q : Set.Icc 0 T => V (q.1, y)) :=
              continuousOn_univ.mp
                (hV_cont.comp (continuous_subtype_val.prodMk continuous_const).continuousOn
                  fun q _ => ⟨q.2, trivial⟩)
            exact (h1.abs.rpow_const fun _ => Or.inr hp_pos.le).continuousAt
        have hcont_v : ContinuousOn vnorm (Set.Ioc t T) :=
          (hcont_s.mono fun s (hs : s ∈ Set.Ioc t T) => ⟨ht.1.trans hs.1.le, hs.2⟩).rpow_const
            fun _ _ => Or.inr (one_div_nonneg.mpr hp_pos.le)
        exact (ENNReal.continuous_ofReal.comp_continuousOn hcont_v).aemeasurable measurableSet_Ioc
      have htime1 : ∫⁻ s in Set.Ioc t T, ENNReal.ofReal (vnorm s) ≤
          ENNReal.ofReal ((T - t) ^ (1 / p') * NV) := by
        have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Ioc t T)) hp_conj
          hvnorm_aem (aemeasurable_const : AEMeasurable (fun _ : ℝ => (1 : ℝ≥0∞)) _)
        simp only [Pi.mul_apply, mul_one, one_mul, ENNReal.one_rpow, setLIntegral_const,
          Real.volume_Ioc] at h1
        calc ∫⁻ s in Set.Ioc t T, ENNReal.ofReal (vnorm s)
            ≤ (∫⁻ s in Set.Ioc t T, ENNReal.ofReal (vnorm s) ^ p) ^ (1 / p) *
                (ENNReal.ofReal (T - t)) ^ (1 / p') := h1
          _ ≤ ENNReal.ofReal NV * ENNReal.ofReal ((T - t) ^ (1 / p')) := by
              rw [ENNReal.ofReal_rpow_of_nonneg hTt_pos.le (one_div_nonneg.mpr hp'_pos.le)]
              gcongr
          _ = ENNReal.ofReal ((T - t) ^ (1 / p') * NV) := by
              rw [← ENNReal.ofReal_mul hNV_nn, mul_comm]
      have htime2 : ∫⁻ s in Set.Ioc t T,
          ENNReal.ofReal (((s - t) / (T - t)) ^ (-(d : ℝ) / p) * vnorm s) ≤
          ENNReal.ofReal ((1 - (d : ℝ) * p' / p) ^ (-(1 : ℝ) / p') * (T - t) ^ (1 / p') * NV) := by
        have hpow_aem : AEMeasurable
            (fun s => ENNReal.ofReal (((s - t) / (T - t)) ^ (-(d : ℝ) / p)))
            (volume.restrict (Set.Ioc t T)) := by
          have hc : ContinuousOn (fun s => ((s - t) / (T - t)) ^ (-(d : ℝ) / p)) (Set.Ioc t T) :=
            ((continuous_id.sub continuous_const).div_const (T - t)).continuousOn.rpow_const
              fun s hs => Or.inl (div_pos (sub_pos.mpr hs.1) hTt_pos).ne'
          exact (ENNReal.continuous_ofReal.comp_continuousOn hc).aemeasurable measurableSet_Ioc
        have hmul_eq : ∀ s ∈ Set.Ioc t T,
            ENNReal.ofReal (((s - t) / (T - t)) ^ (-(d : ℝ) / p) * vnorm s) =
              ENNReal.ofReal (vnorm s) *
                ENNReal.ofReal (((s - t) / (T - t)) ^ (-(d : ℝ) / p)) := fun s hs => by
          rw [mul_comm, ENNReal.ofReal_mul (hvnorm_nn s)]
        rw [setLIntegral_congr_fun measurableSet_Ioc hmul_eq]
        have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Ioc t T)) hp_conj
          hvnorm_aem hpow_aem
        -- Evaluate ∫_{t}^{T} ((s - t) / (T - t)) ^ (-d * p' / p) ds = (T - t) / (1 - d * p' / p)
        have hrpow_val : ∫ s in t..T, ((s - t) / (T - t)) ^ (-(d : ℝ) * p' / p) =
            (T - t) / (1 - (d : ℝ) * p' / p) := by
          have hsub_int : ∫ s in t..T, ((s - t) / (T - t)) ^ (-(d : ℝ) * p' / p) =
              (T - t) * ∫ u in (0 : ℝ)..1, u ^ (-(d : ℝ) * p' / p) := by
            have h1 := intervalIntegral.integral_comp_sub_right
              (fun s => (s / (T - t)) ^ (-(d : ℝ) * p' / p)) t (a := t) (b := T)
            rw [sub_self] at h1
            have h2 := intervalIntegral.integral_comp_div
              (f := fun u => u ^ (-(d : ℝ) * p' / p)) hTt_pos.ne' (a := 0) (b := T - t)
            rw [zero_div, div_self hTt_pos.ne', smul_eq_mul] at h2
            rw [h1, h2]
          have hneg_eq : -(d : ℝ) * p' / p = -((d : ℝ) * p' / p) := by ring
          have hgt : (-1 : ℝ) < -(d : ℝ) * p' / p := by linarith only [hdp_lt_1, hneg_eq]
          have hne : -(d : ℝ) * p' / p + 1 ≠ 0 := by linarith only [hdp_lt_1, hneg_eq]
          rw [hsub_int, integral_rpow (Or.inl hgt), Real.one_rpow, Real.zero_rpow hne]
          ring
        have hrpow_int : IntegrableOn (fun s => ((s - t) / (T - t)) ^ (-(d : ℝ) * p' / p))
            (Set.Ioc t T) := by
          by_contra hnot
          have h0 : ∫ s in t..T, ((s - t) / (T - t)) ^ (-(d : ℝ) * p' / p) = 0 := by
            rw [intervalIntegral.integral_of_le ht_lt.le, integral_undef hnot]
          rw [hrpow_val] at h0
          exact (div_pos hTt_pos h1mdp_pos).ne' h0
        have hlint_pow : ∫⁻ s in Set.Ioc t T,
            ENNReal.ofReal (((s - t) / (T - t)) ^ (-(d : ℝ) / p)) ^ p' =
            ENNReal.ofReal ((T - t) / (1 - (d : ℝ) * p' / p)) := by
          have heq : ∀ s ∈ Set.Ioc t T,
              ENNReal.ofReal (((s - t) / (T - t)) ^ (-(d : ℝ) / p)) ^ p' =
                ENNReal.ofReal (((s - t) / (T - t)) ^ (-(d : ℝ) * p' / p)) := fun s hs => by
            have hpos : 0 ≤ (s - t) / (T - t) := (div_pos (sub_pos.mpr hs.1) hTt_pos).le
            rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hpos _) hp'_pos.le,
              ← Real.rpow_mul hpos]
            congr 2; ring
          have hae_nn : ∀ᵐ s ∂(volume.restrict (Set.Ioc t T)),
              0 ≤ ((s - t) / (T - t)) ^ (-(d : ℝ) * p' / p) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            exact Real.rpow_nonneg (div_pos (sub_pos.mpr hs.1) hTt_pos).le _
          rw [setLIntegral_congr_fun measurableSet_Ioc heq,
            ← ofReal_integral_eq_lintegral_ofReal hrpow_int hae_nn,
            ← intervalIntegral.integral_of_le ht_lt.le, hrpow_val]
        calc (∫⁻ s in Set.Ioc t T, ENNReal.ofReal (vnorm s) *
                ENNReal.ofReal (((s - t) / (T - t)) ^ (-(d : ℝ) / p)))
            ≤ (∫⁻ s in Set.Ioc t T, ENNReal.ofReal (vnorm s) ^ p) ^ (1 / p) *
                (∫⁻ s in Set.Ioc t T,
                  ENNReal.ofReal (((s - t) / (T - t)) ^ (-(d : ℝ) / p)) ^ p') ^ (1 / p') := h1
          _ ≤ ENNReal.ofReal NV *
                (ENNReal.ofReal ((T - t) / (1 - (d : ℝ) * p' / p))) ^ (1 / p') := by
              rw [hlint_pow]; gcongr
          _ = ENNReal.ofReal ((1 - (d : ℝ) * p' / p) ^ (-(1 : ℝ) / p') *
                (T - t) ^ (1 / p') * NV) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg hTt_pos.le h1mdp_pos.le)
                (one_div_nonneg.mpr hp'_pos.le), ← ENNReal.ofReal_mul hNV_nn]
              congr 1
              rw [Real.div_rpow hTt_pos.le h1mdp_pos.le,
                show (-(1 : ℝ) / p') = -(1 / p') by ring,
                Real.rpow_neg h1mdp_pos.le, div_eq_mul_inv]
              ring
      -- Combine htime1 and htime2 to bound the potential integral
      have hpot_bd : (∫ s in Set.Ioc t T, ∫ y : EuclideanSpace ℝ (Fin d),
            |V (s, x + ((s - t) / (T - t)) • y)| * heatKernel d y (σ ^ 2 / 2)) ≤
          C_2 * NV + C_3 * (T - t) ^ (1 / p') * σ ^ (-(d : ℝ) / p) * NV := by
        have hint_pot : IntegrableOn (fun s => ∫ y : EuclideanSpace ℝ (Fin d),
            |V (s, x + ((s - t) / (T - t)) • y)| * heatKernel d y (σ ^ 2 / 2)) (Set.Ioc t T) :=
          hV_prod_int.integral_prod_left
        have hofReal := ofReal_integral_eq_lintegral_ofReal hint_pot
          (Eventually.of_forall fun s => integral_nonneg fun y =>
            mul_nonneg (abs_nonneg _) (heatKernel_nonneg y (by positivity)))
        have hle_enn : ENNReal.ofReal (∫ s in Set.Ioc t T, ∫ y : EuclideanSpace ℝ (Fin d),
              |V (s, x + ((s - t) / (T - t)) • y)| * heatKernel d y (σ ^ 2 / 2)) ≤
            ENNReal.ofReal (C_2 * NV + C_3 * (T - t) ^ (1 / p') * σ ^ (-(d : ℝ) / p) * NV) := by
          rw [hofReal]
          have h1 : (∫⁻ s in Set.Ioc t T, ENNReal.ofReal (∫ y : EuclideanSpace ℝ (Fin d),
                |V (s, x + ((s - t) / (T - t)) • y)| * heatKernel d y (σ ^ 2 / 2))) ≤
              ∫⁻ s in Set.Ioc t T,
                (ENNReal.ofReal (2 ^ d) * ENNReal.ofReal (vnorm s) +
                  ENNReal.ofReal (2 ^ d * C_g * σ ^ (-(d : ℝ) / p)) *
                    ENNReal.ofReal (((s - t) / (T - t)) ^ (-(d : ℝ) / p) * vnorm s)) := by
            refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
            refine (ENNReal.ofReal_le_ofReal (hs_pt s hs)).trans_eq ?_
            rw [ENNReal.ofReal_add (by positivity)
                (mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg
                  (div_pos (sub_pos.mpr hs.1) hTt_pos).le _) (hvnorm_nn s))),
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          refine h1.trans ?_
          rw [lintegral_add_left', lintegral_const_mul', lintegral_const_mul']
          · have hTt_le : (T - t) ^ (1 / p') ≤ T ^ (1 / p') :=
              Real.rpow_le_rpow hTt_pos.le (by linarith [ht.1]) (one_div_nonneg.mpr hp'_pos.le)
            calc ENNReal.ofReal (2 ^ d) * (∫⁻ s in Set.Ioc t T, ENNReal.ofReal (vnorm s)) +
                  ENNReal.ofReal (2 ^ d * C_g * σ ^ (-(d : ℝ) / p)) *
                    (∫⁻ s in Set.Ioc t T,
                      ENNReal.ofReal (((s - t) / (T - t)) ^ (-(d : ℝ) / p) * vnorm s))
                ≤ ENNReal.ofReal (2 ^ d) * ENNReal.ofReal ((T - t) ^ (1 / p') * NV) +
                  ENNReal.ofReal (2 ^ d * C_g * σ ^ (-(d : ℝ) / p)) *
                    ENNReal.ofReal ((1 - (d : ℝ) * p' / p) ^ (-(1 : ℝ) / p') *
                      (T - t) ^ (1 / p') * NV) := by gcongr
              _ = ENNReal.ofReal (2 ^ d * ((T - t) ^ (1 / p') * NV) +
                    (2 ^ d * C_g * σ ^ (-(d : ℝ) / p)) *
                      ((1 - (d : ℝ) * p' / p) ^ (-(1 : ℝ) / p') * (T - t) ^ (1 / p') * NV)) := by
                  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                    ← ENNReal.ofReal_add (by positivity) (by positivity)]
              _ ≤ ENNReal.ofReal (C_2 * NV + C_3 * (T - t) ^ (1 / p') *
                    σ ^ (-(d : ℝ) / p) * NV) := by
                  refine ENNReal.ofReal_le_ofReal ?_
                  dsimp only [C_2, C_3]
                  have hle1 : 2 ^ d * ((T - t) ^ (1 / p') * NV) ≤ 2 ^ d * T ^ (1 / p') * NV := by
                    rw [← mul_assoc]
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hTt_le (by positivity)) hNV_nn
                  linarith
          · exact ENNReal.ofReal_ne_top
          · exact ENNReal.ofReal_ne_top
          · exact hvnorm_aem.const_mul _
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
      linarith
    -- Minimize over σ > 0
    rcases eq_or_lt_of_le hNV_nn with hNV0 | hNV_pos
    · -- NV = 0: let σ → 0⁺
      have hu_le_MT : u (t, x) ≤ M_T := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        let σ : ℝ := (ε / (C_1 * (T - t) ^ (1 - γ'))) ^ (1 / γ')
        have hσ_pos : 0 < σ := Real.rpow_pos_of_pos (by positivity) _
        have hbd := hσ_bound σ hσ_pos
        rw [← hNV0, mul_zero, mul_zero, add_zero, add_zero] at hbd
        have hσ_pow : σ ^ γ' = ε / (C_1 * (T - t) ^ (1 - γ')) := by
          dsimp [σ]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ'_pos.ne', Real.rpow_one]
        rw [hσ_pow, mul_div_cancel₀ _ (by positivity)] at hbd
        exact hbd
      have h1 : M_T ≤ C := le_trans (by linarith) (le_max_left _ _)
      have h2 : 0 ≤ C * NV ^ (γ' * p / ((d : ℝ) + γ' * p)) :=
        mul_nonneg hC_pos.le (Real.rpow_nonneg hNV_nn _)
      have h3 : 0 ≤ C * NV := mul_nonneg hC_pos.le hNV_nn
      linarith
    · -- NV > 0: choose optimal σ
      let den : ℝ := γ' + (d : ℝ) / p
      have hden_pos : 0 < den := by positivity
      let σ : ℝ := ((T - t) ^ (γ' - 1 + 1 / p') * NV) ^ (1 / den)
      have hσ_pos : 0 < σ := Real.rpow_pos_of_pos (by positivity) _
      have hbd := hσ_bound σ hσ_pos
      have hθ_eq : γ' / den = γ' * p / ((d : ℝ) + γ' * p) := by
        dsimp [den]; field_simp [hp_pos.ne']; ring
      have hterm1 : (T - t) ^ (1 - γ') * σ ^ γ' =
          (T - t) ^ α_T * NV ^ (γ' * p / ((d : ℝ) + γ' * p)) := by
        dsimp only [σ]
        rw [← Real.rpow_mul (by positivity),
          Real.mul_rpow (Real.rpow_nonneg hTt_pos.le _) hNV_nn,
          ← Real.rpow_mul hTt_pos.le, ← mul_assoc, ← Real.rpow_add hTt_pos,
          one_div_mul_eq_div, hθ_eq]
        congr 2
        dsimp only [α_T, den]
        field_simp [hden_pos.ne', hp'_pos.ne', hp_pos.ne']
        ring
      have hterm2 : (T - t) ^ (1 / p') * σ ^ (-(d : ℝ) / p) * NV =
          (T - t) ^ α_T * NV ^ (γ' * p / ((d : ℝ) + γ' * p)) := by
        dsimp only [σ]
        rw [← Real.rpow_mul (by positivity),
          Real.mul_rpow (Real.rpow_nonneg hTt_pos.le _) hNV_nn,
          ← Real.rpow_mul hTt_pos.le]
        have hcombine : (T - t) ^ (1 / p') *
            ((T - t) ^ ((γ' - 1 + 1 / p') * (1 / den * (-(d : ℝ) / p))) *
              NV ^ (1 / den * (-(d : ℝ) / p))) * NV =
            ((T - t) ^ (1 / p') * (T - t) ^ ((γ' - 1 + 1 / p') * (1 / den * (-(d : ℝ) / p)))) *
              (NV ^ (1 / den * (-(d : ℝ) / p)) * NV ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
        rw [hcombine, ← Real.rpow_add hTt_pos, ← Real.rpow_add hNV_pos]
        congr 1
        · congr 1
          dsimp only [α_T, den]
          field_simp [hden_pos.ne', hp'_pos.ne', hp_pos.ne']
          ring
        · congr 1
          dsimp only [den]
          field_simp [hden_pos.ne', hp_pos.ne']
          ring
      have hTt_α : (T - t) ^ α_T ≤ T ^ α_T :=
        Real.rpow_le_rpow hTt_pos.le (by linarith [ht.1]) hα_T_pos.le
      have hMT_le : M_T ≤ C := le_trans (by linarith) (le_max_left _ _)
      have hC13_le : (C_1 + C_3) * T ^ α_T ≤ C :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hC2_le : C_2 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
      rw [mul_assoc C_1, hterm1, mul_assoc C_3, mul_assoc C_3, hterm2] at hbd
      have h1 : C_1 * ((T - t) ^ α_T * NV ^ (γ' * p / ((d : ℝ) + γ' * p))) +
          C_3 * ((T - t) ^ α_T * NV ^ (γ' * p / ((d : ℝ) + γ' * p))) ≤
          C * NV ^ (γ' * p / ((d : ℝ) + γ' * p)) := by
        have hsum : C_1 * ((T - t) ^ α_T * NV ^ (γ' * p / ((d : ℝ) + γ' * p))) +
            C_3 * ((T - t) ^ α_T * NV ^ (γ' * p / ((d : ℝ) + γ' * p))) =
            ((C_1 + C_3) * (T - t) ^ α_T) * NV ^ (γ' * p / ((d : ℝ) + γ' * p)) := by ring
        rw [hsum]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNV_nn _)
        exact (mul_le_mul_of_nonneg_left hTt_α (by positivity)).trans hC13_le
      have h2 : C_2 * NV ≤ C * NV := mul_le_mul_of_nonneg_right hC2_le hNV_nn
      linarith

/-- **Proposition 3.12 of GPV §3.4 (pp. 27–28) at the endpoint `p = ∞`:**
if `γ > 1`, `u ∈ C²(ℝ × ℝ^d)` solves (3.28) `-u_t + (1 / γ) |Du|^γ + V(t, x) ≤ 0` on
`[0, T] × ℝ^d`, `u(T, x) ≤ M_T` for all `x`, and `|V| ≤ M` on `[0, T] × ℝ^d` (so `M` bounds
`‖V‖_{L^∞}`), then `u(t, x) ≤ M_T + (T - t) M` for all `t ∈ [0, T]` and `x`. Here the bound is
linear in `‖V‖_{L^∞}`, with constant `max M_T T`; the constant potential `V = -M`,
`u = M (T - t)` attains it. -/
theorem subsolution_control_bound_top
    {d : ℕ} {T γ M_T M : ℝ} (hγ : 1 < γ)
    {u V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (hV : ∀ t ∈ Set.Icc 0 T, ∀ x, |V (t, x)| ≤ M)
    (huT : ∀ x, u (T, x) ≤ M_T)
    (hsub : ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => u (s, x)) t +
          (1 / γ) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ γ + V (t, x) ≤ 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d), u (t, x) ≤ M_T + (T - t) * M := by
  intro t ht x
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hg : Differentiable ℝ (fun s => u (s, x)) :=
    (hu.differentiable (by norm_num)).comp (differentiable_id.prodMk (differentiable_const x))
  have hlin : Differentiable ℝ (fun s : ℝ => M * s) := differentiable_id.const_mul M
  have hder : ∀ s ∈ Set.Icc 0 T, -M ≤ deriv (fun s => u (s, x)) s := by
    intro s hs
    have h1 := hsub s hs x
    have h2 : 0 ≤ (1 / γ) * ‖fderiv ℝ (fun y => u (s, y)) x‖ ^ γ :=
      mul_nonneg (one_div_nonneg.mpr hγ0.le) (Real.rpow_nonneg (norm_nonneg _) _)
    have h3 := (abs_le.mp (hV s hs x)).1
    linarith
  have hmono : MonotoneOn (fun s => u (s, x) + M * s) (Set.Icc t T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t T)
    · exact (hg.add hlin).continuous.continuousOn
    · exact (hg.add hlin).differentiableOn
    · intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Set.Icc 0 T := ⟨ht.1.trans hs.1.le, hs.2.le⟩
      have hd : deriv (fun s => u (s, x) + M * s) s = deriv (fun s => u (s, x)) s + M := by
        have h := ((hg s).hasDerivAt.add ((hasDerivAt_id s).const_mul M)).deriv
        simp only [id, mul_one] at h
        exact h
      rw [hd]
      linarith [hder s hs']
  have hTt := hmono ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
  simp only at hTt
  linarith [huT x]

end PDEBase.HamiltonJacobi
