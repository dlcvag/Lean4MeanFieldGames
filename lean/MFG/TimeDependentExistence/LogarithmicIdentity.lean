/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import PDEBase.FokkerPlanck.EntropyDissipation
import AnalysisBase.Domains.TorusCellCalculus

/-!
# Time Derivative Identity for the Logarithmic Mean-Field Game Problem

This file formalizes Chapter 9, §9.1, Lemma 9.1 (printed p. 83) of Gomes, Pimentel, and Voskanyan,
*Regularity Theory for Mean-Field Game Systems* (2016), together with the underlying `1 / m`
dissipation inequality from Proposition 4.5, equation (4.7) (printed p. 36):

- `MFG.TimeDependentExistence.fokker_planck_inv_density_deriv_le`: Proposition 4.5, equation (4.7)
  (p. 36), `HasDerivAt` for `s ↦ ∫ (m(x, s))⁻¹ dx` and the differential inequality
  `d/dt ∫ m⁻¹ ≤ ∫ ‖b‖² / m - ∫ ‖∇m‖² / m³`.
- `MFG.TimeDependentExistence.logarithmic_mfg_log_inv_density_deriv_le`: Lemma 9.1 (p. 83),
  `HasDerivAt` for `s ↦ Real.log (∫ (m(x, s))⁻¹ dx)` and the upper bound
  `d/dt (ln ∫ m⁻¹) ≤ M_grad ^ (γ - 1)`.
-/

namespace MFG.TimeDependentExistence

open MeasureTheory Set Topology
open AnalysisBase.Domains.CellCalculus
  (isCompact_closedCell integral_one_euclideanCell)

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Private helpers -/

private lemma integral_inv_pos_of_continuous_pos {d : ℕ} {f : E d → ℝ}
    (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x) :
    0 < ∫ x in AnalysisBase.Domains.euclideanCell d, (f x)⁻¹ := by
  let K : Set (E d) := {x : E d | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1}
  have hK : IsCompact K := isCompact_closedCell d
  have hK_ne : K.Nonempty := ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨x_max, _, hmax⟩ := hK.exists_isMaxOn hK_ne hf_cont.continuousOn
  have hM_pos : 0 < f x_max := hf_pos x_max
  have hsub : AnalysisBase.Domains.euclideanCell d ⊆ K :=
    fun x hx i => Ioc_subset_Icc_self (hx i)
  have hmeas_cell : MeasurableSet (AnalysisBase.Domains.euclideanCell d) :=
    (MeasurableSet.univ_pi' fun _ : Fin d => measurableSet_Ioc).preimage
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
  have hint_inv : IntegrableOn (fun x => (f x)⁻¹) (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell (hf_cont.inv₀ fun x => (hf_pos x).ne')
  have hint_c : IntegrableOn (fun _ : E d => (f x_max)⁻¹) (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell continuous_const
  have hle : (f x_max)⁻¹ ≤ ∫ x in AnalysisBase.Domains.euclideanCell d, (f x)⁻¹ := by
    calc (f x_max)⁻¹
        = ∫ _x in AnalysisBase.Domains.euclideanCell d, (f x_max)⁻¹ := by
          rw [show (fun _ : E d => (f x_max)⁻¹) = fun _ => (f x_max)⁻¹ * 1 by ext; ring,
            integral_const_mul, integral_one_euclideanCell, mul_one]
      _ ≤ ∫ x in AnalysisBase.Domains.euclideanCell d, (f x)⁻¹ :=
          setIntegral_mono_on hint_c hint_inv hmeas_cell fun x hx =>
            inv_anti₀ (hf_pos x) (hmax (hsub hx))
  exact lt_of_lt_of_le (inv_pos.mpr hM_pos) hle

/-! ### Public theorems -/

/-- **GPV §4.2, Proposition 4.5, equation (4.7)** (printed p. 36; used in Lemma 9.1, p. 83):
For a `C^{2,1}` spatially periodic positive solution `m` of `m_t + div(b m) = Δm` on `ℝ^d × [0, T]`
and `t ∈ (0, T)`, `s ↦ ∫ (m(x, s))⁻¹ dx` is differentiable at `t` with derivative `d'` satisfying
`d' ≤ (∫ ‖b(x, t)‖² / m(x, t) dx) - (∫ ‖∇m(x, t)‖² / m(x, t)³ dx)`. -/
theorem fokker_planck_inv_density_deriv_le {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t)))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hFP : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    ∃ d' : ℝ,
      HasDerivAt (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, (m (x, s))⁻¹) d' t ∧
      d' ≤ (∫ x in AnalysisBase.Domains.euclideanCell d, ‖b (x, t)‖ ^ 2 / m (x, t)) -
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          ‖gradient (fun y => m (y, t)) x‖ ^ 2 / m (x, t) ^ 3) := by
  have ht_cc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  let φ : ℝ → ℝ := fun z => z⁻¹
  have hφ : ContDiffOn ℝ 2 φ (Ioi 0) := fun z hz =>
    (contDiffAt_id.inv (mem_Ioi.mp hz).ne').contDiffWithinAt
  have hφ'' : ∀ z ∈ Ioi (0 : ℝ), deriv (deriv (fun w : ℝ => w⁻¹)) z = 2 / z ^ 3 := by
    intro z hz
    have h1 : deriv (fun w : ℝ => w⁻¹) =ᶠ[𝓝 z] fun w : ℝ => -(w ^ 2)⁻¹ := by
      filter_upwards [Ioi_mem_nhds hz] with w hw
      exact (hasDerivAt_inv (mem_Ioi.mp hw).ne').deriv
    rw [h1.deriv_eq]
    have h2 : HasDerivAt (fun w : ℝ => -(w ^ 2)⁻¹) (-(-(2 * z) / (z ^ 2) ^ 2)) z := by
      have hsq : HasDerivAt (fun w : ℝ => w ^ 2) (2 * z) z := by
        simpa using hasDerivAt_pow 2 z
      have hinv := hsq.inv (pow_ne_zero 2 (mem_Ioi.mp hz).ne')
      exact hinv.neg
    rw [h2.deriv]
    field_simp [(mem_Ioi.mp hz).ne']
  obtain ⟨hF_cd, hids⟩ :=
    PDEBase.FokkerPlanck.fokker_planck_entropy_dissipation hT hm hmx hm_per hm_pos hb hb_per hφ hFP
  let F : ℝ → ℝ := fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, (m (x, s))⁻¹
  have hF_derivWithin : HasDerivWithinAt F (derivWithin F (Icc 0 T) t) (Icc 0 T) t :=
    (hF_cd.differentiableOn one_ne_zero t ht_cc).hasDerivWithinAt
  have hF_derivAt : HasDerivAt F (derivWithin F (Icc 0 T) t) t :=
    hF_derivWithin.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨derivWithin F (Icc 0 T) t, hF_derivAt, ?_⟩
  have hid := (hids t ht_cc).2
  have hm_cont : Continuous (fun x => m (x, t)) := (hmx t ht_cc).continuous
  have hb_cont : Continuous (fun x => b (x, t)) :=
    hb.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ => ⟨trivial, ht_cc⟩
  have hgrad_cont : Continuous (gradient (fun y => m (y, t))) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
      ((hmx t ht_cc).continuous_fderiv (by norm_num))
  -- Pointwise Young inequality:
  -- m * φ''(m) * ⟨∇m, b⟩ - φ''(m) * ‖∇m‖² ≤ ‖b‖² / m - ‖∇m‖² / m³
  have hpt : ∀ x : E d,
      m (x, t) * deriv (deriv φ) (m (x, t)) *
        inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t)) -
      deriv (deriv φ) (m (x, t)) * ‖gradient (fun y => m (y, t)) x‖ ^ 2 ≤
      ‖b (x, t)‖ ^ 2 / m (x, t) - ‖gradient (fun y => m (y, t)) x‖ ^ 2 / m (x, t) ^ 3 := by
    intro x
    have hpos : 0 < m (x, t) := hm_pos x t ht_cc
    dsimp only [φ]
    rw [hφ'' (m (x, t)) hpos]
    have hcs : inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t)) ≤
        ‖gradient (fun y => m (y, t)) x‖ * ‖b (x, t)‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have h1 : m (x, t) * (2 / m (x, t) ^ 3) *
        inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t)) ≤
        m (x, t) * (2 / m (x, t) ^ 3) * (‖gradient (fun y => m (y, t)) x‖ * ‖b (x, t)‖) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have hsq : 0 ≤ (‖gradient (fun y => m (y, t)) x‖ / m (x, t) - ‖b (x, t)‖) ^ 2 / m (x, t) :=
      div_nonneg (sq_nonneg _) hpos.le
    have halg :
        (‖gradient (fun y => m (y, t)) x‖ / m (x, t) - ‖b (x, t)‖) ^ 2 / m (x, t) =
        ‖b (x, t)‖ ^ 2 / m (x, t) + ‖gradient (fun y => m (y, t)) x‖ ^ 2 / m (x, t) ^ 3 -
          m (x, t) * (2 / m (x, t) ^ 3) * (‖gradient (fun y => m (y, t)) x‖ * ‖b (x, t)‖) := by
      field_simp [hpos.ne']
      ring
    have halg2 : 2 / m (x, t) ^ 3 * ‖gradient (fun y => m (y, t)) x‖ ^ 2 =
        2 * (‖gradient (fun y => m (y, t)) x‖ ^ 2 / m (x, t) ^ 3) := by ring
    linarith
  have hint_t1 : IntegrableOn
      (fun x => m (x, t) * deriv (deriv φ) (m (x, t)) *
        inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t)))
      (AnalysisBase.Domains.euclideanCell d) := by
    have hcont : Continuous (fun x => m (x, t) * (2 / m (x, t) ^ 3) *
        inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t))) :=
      (hm_cont.mul (continuous_const.div (hm_cont.pow 3)
        fun x => pow_ne_zero 3 (hm_pos x t ht_cc).ne')).mul (hgrad_cont.inner hb_cont)
    refine (AnalysisBase.Domains.integrableOn_euclideanCell hcont).congr_fun (fun x _ => ?_)
      ((MeasurableSet.univ_pi' fun _ : Fin d => measurableSet_Ioc).preimage
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable)
    dsimp only [φ]
    rw [hφ'' (m (x, t)) (hm_pos x t ht_cc)]
  have hint_t2 : IntegrableOn
      (fun x => deriv (deriv φ) (m (x, t)) * ‖gradient (fun y => m (y, t)) x‖ ^ 2)
      (AnalysisBase.Domains.euclideanCell d) := by
    have hcont : Continuous
        (fun x => (2 / m (x, t) ^ 3) * ‖gradient (fun y => m (y, t)) x‖ ^ 2) :=
      (continuous_const.div (hm_cont.pow 3)
        fun x => pow_ne_zero 3 (hm_pos x t ht_cc).ne').mul (hgrad_cont.norm.pow 2)
    refine (AnalysisBase.Domains.integrableOn_euclideanCell hcont).congr_fun (fun x _ => ?_)
      ((MeasurableSet.univ_pi' fun _ : Fin d => measurableSet_Ioc).preimage
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable)
    dsimp only [φ]
    rw [hφ'' (m (x, t)) (hm_pos x t ht_cc)]
  have hint_r1 : IntegrableOn (fun x => ‖b (x, t)‖ ^ 2 / m (x, t))
      (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell
      ((hb_cont.norm.pow 2).div hm_cont fun x => (hm_pos x t ht_cc).ne')
  have hint_r2 : IntegrableOn (fun x => ‖gradient (fun y => m (y, t)) x‖ ^ 2 / m (x, t) ^ 3)
      (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell
      ((hgrad_cont.norm.pow 2).div (hm_cont.pow 3)
        fun x => pow_ne_zero 3 (hm_pos x t ht_cc).ne')
  have hmono :
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        m (x, t) * deriv (deriv φ) (m (x, t)) *
          inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t))) -
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        deriv (deriv φ) (m (x, t)) * ‖gradient (fun y => m (y, t)) x‖ ^ 2) ≤
      (∫ x in AnalysisBase.Domains.euclideanCell d, ‖b (x, t)‖ ^ 2 / m (x, t)) -
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        ‖gradient (fun y => m (y, t)) x‖ ^ 2 / m (x, t) ^ 3) := by
    rw [← integral_sub hint_t1 hint_t2, ← integral_sub hint_r1 hint_r2]
    exact integral_mono (hint_t1.sub hint_t2) (hint_r1.sub hint_r2) hpt
  have heq : derivWithin F (Icc 0 T) t =
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        m (x, t) * deriv (deriv φ) (m (x, t)) *
          inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t))) -
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        deriv (deriv φ) (m (x, t)) * ‖gradient (fun y => m (y, t)) x‖ ^ 2) := by
    dsimp only [F, φ] at hid ⊢
    linarith
  linarith

/-- **GPV §9.1, Lemma 9.1** (printed p. 83):
For a `C^{2,1}` spatially periodic positive solution `(u, m)` of (9.1) on `ℝ^d × [0, T]` with
`1 < γ` and drift `b(x, t) = -‖∇u(x, t)‖^(γ - 2) • ∇u(x, t)`, at any `t ∈ (0, T)` where
`‖∇u(·, t)‖² ≤ M_grad` (`0 ≤ M_grad`), `s ↦ Real.log (∫ (m(x, s))⁻¹ dx)` is differentiable at `t`
with derivative `d' ≤ M_grad ^ (γ - 1)`. -/
theorem logarithmic_mfg_log_inv_density_deriv_le {d : ℕ} {T γ M_grad : ℝ}
    (hT : 0 < T) (hγ : 1 < γ) (hM : 0 ≤ M_grad)
    {u m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t)))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hb_eq : ∀ x, ∀ t ∈ Set.Icc 0 T,
      b (x, t) =
        -(‖gradient (fun y => u (y, t)) x‖ ^ (γ - 2)) • gradient (fun y => u (y, t)) x)
    (hFP : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T)
    (hgrad_bdd : ∀ x, ‖gradient (fun y => u (y, t)) x‖ ^ 2 ≤ M_grad) :
    ∃ d' : ℝ,
      HasDerivAt
        (fun s => Real.log (∫ x in AnalysisBase.Domains.euclideanCell d, (m (x, s))⁻¹)) d' t ∧
      d' ≤ M_grad ^ (γ - 1) := by
  have ht_cc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  obtain ⟨dF, hF_deriv, hdF_le⟩ :=
    fokker_planck_inv_density_deriv_le hT hm hmx hm_per hm_pos hb hb_per hFP ht
  let F : ℝ → ℝ := fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, (m (x, s))⁻¹
  have hFt_pos : 0 < F t :=
    integral_inv_pos_of_continuous_pos (hmx t ht_cc).continuous (fun x => hm_pos x t ht_cc)
  have _ := hM
  have hlog_deriv : HasDerivAt (fun s => Real.log (F s)) (dF / F t) t := by
    have h := (Real.hasDerivAt_log hFt_pos.ne').comp t hF_deriv
    have heq : (F t)⁻¹ * dF = dF / F t := by rw [inv_mul_eq_div]
    rw [← heq]
    exact h
  refine ⟨dF / F t, hlog_deriv, ?_⟩
  -- Bound ‖b(x, t)‖² ≤ M_grad ^ (γ - 1) pointwise
  have hb_norm_sq : ∀ x : E d, ‖b (x, t)‖ ^ 2 ≤ M_grad ^ (γ - 1) := by
    intro x
    rw [hb_eq x t ht_cc, norm_smul, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_pow]
    set g : ℝ := ‖gradient (fun y => u (y, t)) x‖
    have hg_nn : 0 ≤ g := norm_nonneg _
    have hpow : (g ^ (γ - 2)) ^ 2 * g ^ 2 = (g ^ 2) ^ (γ - 1) := by
      rcases eq_or_lt_of_le hg_nn with hg0 | hg_pos
      · rw [← hg0, zero_pow two_ne_zero, mul_zero, Real.zero_rpow (by linarith : γ - 1 ≠ 0)]
      · rw [← Real.rpow_natCast g 2, ← Real.rpow_natCast (g ^ (γ - 2)) 2,
          ← Real.rpow_mul hg_pos.le, ← Real.rpow_mul hg_pos.le, ← Real.rpow_add hg_pos]
        congr 1; push_cast; ring
    rw [hpow]
    exact Real.rpow_le_rpow (sq_nonneg _) (hgrad_bdd x) (by linarith)
  have hm_cont : Continuous (fun x => m (x, t)) := (hmx t ht_cc).continuous
  have hb_cont : Continuous (fun x => b (x, t)) :=
    hb.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ => ⟨trivial, ht_cc⟩
  have hint_bm : IntegrableOn (fun x => ‖b (x, t)‖ ^ 2 / m (x, t))
      (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell
      ((hb_cont.norm.pow 2).div hm_cont fun x => (hm_pos x t ht_cc).ne')
  have hint_inv : IntegrableOn (fun x => (m (x, t))⁻¹)
      (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell
      (hm_cont.inv₀ fun x => (hm_pos x t ht_cc).ne')
  have hbm_le :
      (∫ x in AnalysisBase.Domains.euclideanCell d, ‖b (x, t)‖ ^ 2 / m (x, t)) ≤
      M_grad ^ (γ - 1) * F t := by
    calc (∫ x in AnalysisBase.Domains.euclideanCell d, ‖b (x, t)‖ ^ 2 / m (x, t))
        ≤ ∫ x in AnalysisBase.Domains.euclideanCell d, M_grad ^ (γ - 1) * (m (x, t))⁻¹ :=
          integral_mono hint_bm (hint_inv.const_mul _) fun x => by
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right (hb_norm_sq x) (inv_pos.mpr (hm_pos x t ht_cc)).le
      _ = M_grad ^ (γ - 1) * F t := integral_const_mul _ _
  have hdiss_nn : 0 ≤ ∫ x in AnalysisBase.Domains.euclideanCell d,
      ‖gradient (fun y => m (y, t)) x‖ ^ 2 / m (x, t) ^ 3 :=
    integral_nonneg fun x => div_nonneg (sq_nonneg _) (pow_pos (hm_pos x t ht_cc) 3).le
  have hdF_bound : dF ≤ M_grad ^ (γ - 1) * F t := by linarith
  exact (div_le_iff₀ hFt_pos).mpr hdF_bound

end MFG.TimeDependentExistence
