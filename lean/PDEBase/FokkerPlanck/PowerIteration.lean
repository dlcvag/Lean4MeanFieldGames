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
# Power Iteration Estimates for the Fokker–Planck Equation on the Torus

This file formalizes Chapter 4, §4.4.2 (printed pp. 41–43) of Gomes, Pimentel, and Voskanyan,
*Regularity Theory for Mean-Field Game Systems* (2016):

- Exponent relations (4.21)–(4.26) and Remark 4.16 (`powerIteration_kappa_eq`,
  `powerIteration_kappa_bounds`, `powerIteration_exponents_valid`, `powerIteration_exponents_exist`)
- Power entropy identity obtained by specializing Proposition 4.4 to `φ(z) = z ^ β`
  (`fokker_planck_power_identity`)
- Proposition 4.12 (`fokker_planck_power_diff_ineq`, with the endpoint exponent pairs in
  `fokker_planck_power_diff_ineq_one_top` and `fokker_planck_power_diff_ineq_top_one`)
- Lemma 4.14 (`fokker_planck_power_interpolation`, `fokker_planck_power_sobolev_interpolation`)
- Proposition 4.15 (`fokker_planck_power_iteration`)

In Lemma 4.14 and Proposition 4.15, the sub-quadratic torus Sobolev inequality (GPV Proposition
4.10) is not yet in `AnalysisBase.Sobolev`, so it is taken as an explicit hypothesis with its
constant `C_S > 0`.
-/

namespace PDEBase.FokkerPlanck

open MeasureTheory Set Topology
open AnalysisBase.Domains.CellCalculus
  (isCompact_closedCell)

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Private helpers -/

private lemma memLp_euclideanCell_of_continuous' {d : ℕ} {f : E d → ℝ}
    (hf : Continuous f) (p : ENNReal) :
    MemLp f p (volume.restrict (AnalysisBase.Domains.euclideanCell d)) := by
  let K : Set (E d) := {x : E d | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1}
  have hK : IsCompact K := isCompact_closedCell d
  have hsub : AnalysisBase.Domains.euclideanCell d ⊆ K :=
    fun x hx i => Ioc_subset_Icc_self (hx i)
  have hfin : Fact (volume (AnalysisBase.Domains.euclideanCell d) < ⊤) :=
    ⟨lt_of_le_of_lt (measure_mono hsub) hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hmeas_cell : MeasurableSet (AnalysisBase.Domains.euclideanCell d) :=
    (MeasurableSet.univ_pi' fun _ : Fin d => measurableSet_Ioc).preimage
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' hmeas_cell]
  exact Filter.Eventually.of_forall fun x hx => hC x (hsub hx)

private lemma memLp_euclideanCell_of_continuous {d : ℕ} {f : E d → ℝ}
    (hf : Continuous f) (p : ℝ) :
    MemLp f (ENNReal.ofReal p) (volume.restrict (AnalysisBase.Domains.euclideanCell d)) :=
  memLp_euclideanCell_of_continuous' hf _

/-- Endpoint Hölder inequality on the cell: `∫ f g ≤ (∫ f) ‖g‖_{L^∞}` for continuous `f ≥ 0`
and continuous `g`. -/
private lemma integral_mul_le_integral_mul_eLpNorm_top {d : ℕ} {f g : E d → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ x, 0 ≤ f x) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, f x * g x) ≤
      (∫ x in AnalysisBase.Domains.euclideanCell d, f x) *
        (eLpNorm g ⊤ (volume.restrict (AnalysisBase.Domains.euclideanCell d))).toReal := by
  set μ := volume.restrict (AnalysisBase.Domains.euclideanCell d)
  have hS : eLpNorm g ⊤ μ ≠ ⊤ := (memLp_euclideanCell_of_continuous' hg ⊤).eLpNorm_ne_top
  have hae : ∀ᵐ x ∂μ, f x * g x ≤ f x * (eLpNorm g ⊤ μ).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
    rw [← eLpNorm_exponent_top hg.aestronglyMeasurable] at hx
    have hgx : ‖g x‖ ≤ (eLpNorm g ⊤ μ).toReal := by
      have h := ENNReal.toReal_mono hS hx
      rwa [toReal_enorm] at h
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hgx) (hf0 x)
  calc (∫ x, f x * g x ∂μ) ≤ ∫ x, f x * (eLpNorm g ⊤ μ).toReal ∂μ :=
        integral_mono_ae (AnalysisBase.Domains.integrableOn_euclideanCell (hf.mul hg))
          (AnalysisBase.Domains.integrableOn_euclideanCell (hf.mul continuous_const)) hae
    _ = (∫ x, f x ∂μ) * (eLpNorm g ⊤ μ).toReal := integral_mul_const _ _

private lemma gradient_rpow_half_norm_sq {d : ℕ} {g : E d → ℝ} {β : ℝ}
    (hg : Differentiable ℝ g) (hg_pos : ∀ y, 0 < g y) (x : E d) :
    ‖gradient (fun y => g y ^ (β / 2)) x‖ ^ 2 =
      (β ^ 2 / 4) * g x ^ (β - 2) * ‖gradient g x‖ ^ 2 := by
  have hd : HasDerivAt (fun z : ℝ => z ^ (β / 2)) ((β / 2) * g x ^ (β / 2 - 1)) (g x) :=
    Real.hasDerivAt_rpow_const (Or.inl (hg_pos x).ne')
  have hfd : HasFDerivAt (fun y => g y ^ (β / 2))
      (((β / 2) * g x ^ (β / 2 - 1)) • fderiv ℝ g x) x :=
    hd.comp_hasFDerivAt x (hg x).hasFDerivAt
  have hgrad : gradient (fun y => g y ^ (β / 2)) x =
      ((β / 2) * g x ^ (β / 2 - 1)) • gradient g x := by
    unfold gradient
    rw [hfd.fderiv, map_smul]
  rw [hgrad, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hpow : (g x ^ (β / 2 - 1)) ^ 2 = g x ^ (β - 2) := by
    rw [sq, ← Real.rpow_add (hg_pos x)]
    congr 1
    ring
  calc ((β / 2) * g x ^ (β / 2 - 1)) ^ 2 * ‖gradient g x‖ ^ 2
      = (β ^ 2 / 4) * (g x ^ (β / 2 - 1)) ^ 2 * ‖gradient g x‖ ^ 2 := by ring
    _ = (β ^ 2 / 4) * g x ^ (β - 2) * ‖gradient g x‖ ^ 2 := by rw [hpow]

/-! ### Exponent lemmas (GPV §4.4.2, equations (4.21)–(4.26) and Remark 4.16) -/

/-- **GPV §4.4.2, equation (4.23)** (printed p. 42):
Equivalence between the interpolation identity
`1 / (q β_{n+1}) = κ / β_n + 2 (1 - κ) / (2* β_{n+1})`
(with `β_{n+1} = θ β_n` and `2* = 2 d / (d - 2)`) and the explicit formula
`κ = (d + 2 q - d q) / (q ((θ - 1) d + 2))`. -/
theorem powerIteration_kappa_eq {d : ℕ} {θ q βn βnext κ : ℝ}
    (hd : 2 < (d : ℝ)) (hθ : 1 < θ) (hq : 1 < q) (hβn : 0 < βn)
    (hβnext : βnext = θ * βn) :
    1 / (q * βnext) = κ / βn + 2 * (1 - κ) / ((2 * (d : ℝ) / ((d : ℝ) - 2)) * βnext) ↔
      κ = ((d : ℝ) + 2 * q - (d : ℝ) * q) / (q * ((θ - 1) * (d : ℝ) + 2)) := by
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
  have hθ0 : θ ≠ 0 := by linarith
  have hq0 : q ≠ 0 := by linarith
  have hβn0 : βn ≠ 0 := hβn.ne'
  have hden : (θ - 1) * (d : ℝ) + 2 ≠ 0 := by
    have : 0 < (θ - 1) * (d : ℝ) := mul_pos (by linarith) (by linarith)
    linarith
  subst hβnext
  constructor
  · intro h
    have hmul : (d : ℝ) * (q * (θ * βn)) * (1 / (q * (θ * βn))) =
        (d : ℝ) * (q * (θ * βn)) *
          (κ / βn + 2 * (1 - κ) / ((2 * (d : ℝ) / ((d : ℝ) - 2)) * (θ * βn))) :=
      congr_arg ((d : ℝ) * (q * (θ * βn)) * ·) h
    have hlhs : (d : ℝ) * (q * (θ * βn)) * (1 / (q * (θ * βn))) = (d : ℝ) := by
      field_simp [hq0, hθ0, hβn0]
    have hrhs : (d : ℝ) * (q * (θ * βn)) *
        (κ / βn + 2 * (1 - κ) / ((2 * (d : ℝ) / ((d : ℝ) - 2)) * (θ * βn))) =
        q * ((θ - 1) * (d : ℝ) + 2) * κ + q * ((d : ℝ) - 2) := by
      field_simp [hd0, hd2, hq0, hθ0, hβn0]
      ring
    rw [hlhs, hrhs] at hmul
    have hlin : q * ((θ - 1) * (d : ℝ) + 2) * κ = (d : ℝ) + 2 * q - (d : ℝ) * q := by linarith
    exact eq_div_of_mul_eq (mul_ne_zero hq0 hden) (by linarith)
  · intro h
    rw [h]
    field_simp [hd0, hd2, hq0, hθ0, hβn0, hden]
    ring

/-- **GPV §4.4.2, equations (4.22)–(4.23)** (printed p. 42):
For `d > 2`, `θ > 1`, and `1 < q < d / (d - 2)`, the interpolation exponent `κ` of (4.23)
satisfies `0 < κ < 1`. -/
theorem powerIteration_kappa_bounds {d : ℕ} {θ q κ : ℝ}
    (hd : 2 < (d : ℝ)) (hθ : 1 < θ) (hq1 : 1 < q) (hq2 : q < (d : ℝ) / ((d : ℝ) - 2))
    (hκ : κ = ((d : ℝ) + 2 * q - (d : ℝ) * q) / (q * ((θ - 1) * (d : ℝ) + 2))) :
    0 < κ ∧ κ < 1 := by
  have hd2 : 0 < (d : ℝ) - 2 := by linarith
  have hnum : 0 < (d : ℝ) + 2 * q - (d : ℝ) * q := by
    have hq' : q * ((d : ℝ) - 2) < (d : ℝ) := (lt_div_iff₀ hd2).mp hq2
    linarith
  have hden : 0 < q * ((θ - 1) * (d : ℝ) + 2) := by
    have h1 : 0 < (θ - 1) * (d : ℝ) := mul_pos (by linarith) (by linarith)
    have h2 : 0 < (θ - 1) * (d : ℝ) + 2 := by linarith
    exact mul_pos (by linarith) h2
  rw [hκ]
  refine ⟨div_pos hnum hden, (div_lt_one hden).mpr ?_⟩
  have hθq : 1 < θ * q := one_lt_mul_of_lt_of_le hθ hq1.le
  nlinarith

/-- **GPV §4.4.2, equations (4.22), (4.23), (4.26)** (printed p. 42):
Under (4.22), (4.23), and (4.26) (`1 / p + 1 / q = 1`, `r * κ = 1`), the conjugate exponents
satisfy `1 < p`, `d / 2 < p`, `1 < r`, `1 < 1 / (1 - κ)`, and `1 / r + (1 - κ) = 1`. -/
theorem powerIteration_exponents_valid {d : ℕ} {θ q κ p r : ℝ}
    (hd : 2 < (d : ℝ)) (hθ : 1 < θ) (hq1 : 1 < q) (hq2 : q < (d : ℝ) / ((d : ℝ) - 2))
    (hκ : κ = ((d : ℝ) + 2 * q - (d : ℝ) * q) / (q * ((θ - 1) * (d : ℝ) + 2)))
    (hpq : 1 / p + 1 / q = 1) (hrκ : r * κ = 1) :
    1 < p ∧ (d : ℝ) / 2 < p ∧ 1 < r ∧ 1 < 1 / (1 - κ) ∧ 1 / r + (1 - κ) = 1 := by
  obtain ⟨hκ0, hκ1⟩ := powerIteration_kappa_bounds hd hθ hq1 hq2 hκ
  have hq0 : 0 < q := by linarith
  have h1p : 1 / p = (q - 1) / q := by
    have : 1 / p = 1 - 1 / q := by linarith
    rw [this]
    field_simp [hq0.ne']
  have hp_eq : p = q / (q - 1) := by
    have hq1_pos : 0 < q - 1 := by linarith
    have hp_ne : p ≠ 0 := by
      intro hp0
      rw [hp0, div_zero] at h1p
      have : 0 < (q - 1) / q := div_pos hq1_pos hq0
      linarith
    have := congr_arg (· * p) h1p
    simp only [one_div_mul_cancel hp_ne] at this
    exact eq_div_of_mul_eq hq1_pos.ne' (by
      have := congr_arg (· * q) this
      field_simp [hq0.ne'] at this
      linarith)
  have hp1 : 1 < p := by
    rw [hp_eq]
    exact (one_lt_div (by linarith : 0 < q - 1)).mpr (by linarith)
  have hpd : (d : ℝ) / 2 < p := by
    rw [hp_eq]
    have hq' : q * ((d : ℝ) - 2) < (d : ℝ) := (lt_div_iff₀ (by linarith : 0 < (d : ℝ) - 2)).mp hq2
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < q - 1)]
    linarith
  have hr_eq : r = 1 / κ := eq_div_of_mul_eq hκ0.ne' hrκ
  have hr1 : 1 < r := by
    rw [hr_eq]
    exact (one_lt_div hκ0).mpr hκ1
  have hr'1 : 1 < 1 / (1 - κ) := (one_lt_div (by linarith)).mpr (by linarith)
  have hconj : 1 / r + (1 - κ) = 1 := by
    rw [hr_eq, one_div_one_div]
    ring
  exact ⟨hp1, hpd, hr1, hr'1, hconj⟩

/-- **GPV §4.4.2, Remark 4.16** (printed p. 43):
For `d > 2`, `p > d / 2`, and `r > 2 p / (2 p - d)`, there exist `θ > 1`, `q`, and `κ`
satisfying (4.22), (4.23), and (4.26) simultaneously. -/
theorem powerIteration_exponents_exist {d : ℕ} {p r : ℝ}
    (hd : 2 < (d : ℝ)) (hp : (d : ℝ) / 2 < p)
    (hr : 2 * p / (2 * p - (d : ℝ)) < r) :
    ∃ θ q κ : ℝ,
      1 < θ ∧ 1 < q ∧ q < (d : ℝ) / ((d : ℝ) - 2) ∧
      κ = ((d : ℝ) + 2 * q - (d : ℝ) * q) / (q * ((θ - 1) * (d : ℝ) + 2)) ∧
      1 / p + 1 / q = 1 ∧ r * κ = 1 := by
  have h2pd : 0 < 2 * p - (d : ℝ) := by linarith
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hr_pos : 0 < r := lt_trans (div_pos (by linarith) h2pd) hr
  let q : ℝ := p / (p - 1)
  let κ : ℝ := 1 / r
  let θ : ℝ := 1 + (r * (2 * p - (d : ℝ)) / p - 2) / (d : ℝ)
  have hq1 : 1 < q := (one_lt_div hp1_pos).mpr (by linarith)
  have hq2 : q < (d : ℝ) / ((d : ℝ) - 2) := by
    dsimp only [q]
    rw [div_lt_div_iff₀ hp1_pos (by linarith : 0 < (d : ℝ) - 2)]
    linarith
  have hθ1 : 1 < θ := by
    dsimp only [θ]
    have hgt : 2 < r * (2 * p - (d : ℝ)) / p := by
      have hr' : 2 * p < r * (2 * p - (d : ℝ)) := (div_lt_iff₀ h2pd).mp hr
      exact (lt_div_iff₀ hp0).mpr hr'
    have : 0 < (r * (2 * p - (d : ℝ)) / p - 2) / (d : ℝ) :=
      div_pos (by linarith) (by linarith)
    linarith
  have hpq : 1 / p + 1 / q = 1 := by
    dsimp only [q]
    field_simp [hp0.ne', hp1_pos.ne']
    ring
  have hrκ : r * κ = 1 := by
    dsimp only [κ]
    field_simp [hr_pos.ne']
  have hκ_eq : κ = ((d : ℝ) + 2 * q - (d : ℝ) * q) / (q * ((θ - 1) * (d : ℝ) + 2)) := by
    dsimp only [κ, θ, q]
    have hd0 : (d : ℝ) ≠ 0 := by linarith
    have hden_ne : (r * (2 * p - (d : ℝ)) / p - 2) / (d : ℝ) * (d : ℝ) + 2 ≠ 0 := by
      rw [div_mul_cancel₀ _ hd0]
      have : 0 < r * (2 * p - (d : ℝ)) / p := div_pos (mul_pos hr_pos h2pd) hp0
      linarith
    field_simp [hd0, hp0.ne', hp1_pos.ne', hr_pos.ne', h2pd.ne']
    ring
  exact ⟨θ, q, κ, hθ1, hq1, hq2, hκ_eq, hpq, hrκ⟩

/-! ### Power entropy identity and Proposition 4.12 (printed p. 41) -/

/-- **Power entropy identity for the Fokker–Planck equation** (GPV §4.4.2, proof of Proposition
4.12, printed p. 41; specialization of Proposition 4.4 to `φ(z) = z ^ β`):
For a `C^{2,1}` spatially periodic positive solution `m` of `m_t + div(b m) = Δ m` on `ℝ^d × [0, T]`
and `β > 1`, `t ↦ ∫ m(x, t)^β dx` is `C¹` on `[0, T]` and satisfies
`d/dt ∫ m^β = β (β - 1) ∫ m^(β - 1) ⟨∇m, b⟩ - (4 (β - 1) / β) ∫ ‖∇(m^(β/2))‖²`. -/
theorem fokker_planck_power_identity {d : ℕ} {T β : ℝ} (hT : 0 < T) (hβ : 1 < β)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t)))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hpde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x) :
    ContDiffOn ℝ 1
        (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ β)
        (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T,
        derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ β)
            (Set.Icc 0 T) t =
          β * (β - 1) *
            (∫ x in AnalysisBase.Domains.euclideanCell d,
              m (x, t) ^ (β - 1) * inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t))) -
          (4 * (β - 1) / β) *
            (∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2) := by
  have hβ0 : β ≠ 0 := by linarith
  let φ : ℝ → ℝ := fun z => z ^ β
  have hφ : ContDiffOn ℝ 2 φ (Ioi 0) := fun z hz =>
    (Real.contDiffAt_rpow_const_of_ne (mem_Ioi.mp hz).ne').contDiffWithinAt
  have hφ'' : ∀ z ∈ Ioi (0 : ℝ),
      deriv (deriv (fun w : ℝ => w ^ β)) z = β * (β - 1) * z ^ (β - 2) := by
    intro z hz
    have h1 : deriv (fun w : ℝ => w ^ β) =ᶠ[𝓝 z] fun w : ℝ => β * w ^ (β - 1) := by
      filter_upwards [Ioi_mem_nhds hz] with w hw
      exact (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hw).ne')).deriv
    rw [h1.deriv_eq]
    have h2 : HasDerivAt (fun w : ℝ => β * w ^ (β - 1))
        (β * ((β - 1) * z ^ (β - 1 - 1))) z :=
      (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hz).ne')).const_mul β
    rw [h2.deriv]
    have : β - 1 - 1 = β - 2 := by ring
    rw [this]
    ring
  obtain ⟨hcd, hids⟩ :=
    fokker_planck_entropy_dissipation hT hm hmx hm_per hm_pos hb hb_per hφ hpde
  refine ⟨hcd, fun t ht => ?_⟩
  have hid := (hids t ht).2
  have hterm1 :
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        m (x, t) * deriv (deriv φ) (m (x, t)) *
          inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t))) =
      β * (β - 1) *
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          m (x, t) ^ (β - 1) * inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hpos : 0 < m (x, t) := hm_pos x t ht
    dsimp only [φ]
    rw [hφ'' (m (x, t)) hpos]
    have hpow : m (x, t) * m (x, t) ^ (β - 2) = m (x, t) ^ (β - 1) := by
      calc m (x, t) * m (x, t) ^ (β - 2)
          = m (x, t) ^ (1 : ℝ) * m (x, t) ^ (β - 2) := by rw [Real.rpow_one]
        _ = m (x, t) ^ (1 + (β - 2)) := (Real.rpow_add hpos _ _).symm
        _ = m (x, t) ^ (β - 1) := by congr 1; ring
    calc m (x, t) * (β * (β - 1) * m (x, t) ^ (β - 2)) *
          inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t))
        = β * (β - 1) * (m (x, t) * m (x, t) ^ (β - 2)) *
            inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t)) := by ring
      _ = β * (β - 1) * (m (x, t) ^ (β - 1) *
            inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t))) := by rw [hpow]; ring
  have hterm2 :
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        deriv (deriv φ) (m (x, t)) * ‖gradient (fun y => m (y, t)) x‖ ^ 2) =
      (4 * (β - 1) / β) *
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hpos : 0 < m (x, t) := hm_pos x t ht
    dsimp only [φ]
    rw [hφ'' (m (x, t)) hpos,
      gradient_rpow_half_norm_sq ((hmx t ht).differentiable (by norm_num))
        (fun y => hm_pos y t ht) x]
    field_simp [hβ0]
  rw [hterm1, hterm2] at hid
  linarith

/-- The step of Proposition 4.12 before Hölder's inequality: Young's inequality in the power
identity keeps half of the dissipation, leaving `(β (β - 1) / 2) ∫ |b|² m^β`. -/
private theorem fokker_planck_power_diff_ineq_aux {d : ℕ} {T β : ℝ} (hT : 0 < T) (hβ : 1 < β)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t)))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hpde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x) :
    ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ β)
          (Set.Icc 0 T) t ≤
        (β * (β - 1) / 2) *
          (∫ x in AnalysisBase.Domains.euclideanCell d, ‖b (x, t)‖ ^ 2 * m (x, t) ^ β) -
        (2 * (β - 1) / β) *
          (∫ x in AnalysisBase.Domains.euclideanCell d,
            ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2) := by
  have hβ0 : 0 < β := by linarith
  have hβ1 : 0 < β - 1 := by linarith
  obtain ⟨_, hpow_id⟩ :=
    fokker_planck_power_identity hT hβ hm hmx hm_per hm_pos hb hb_per hpde
  intro t ht
  have hid := hpow_id t ht
  have hm_cont : Continuous (fun x => m (x, t)) := (hmx t ht).continuous
  have hb_cont : Continuous (fun x => b (x, t)) :=
    hb.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, ht⟩
  have hgrad_m_cont : Continuous (gradient (fun y => m (y, t))) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
      ((hmx t ht).continuous_fderiv (by norm_num))
  have hmhalf_cd : ContDiff ℝ 1 (fun y => m (y, t) ^ (β / 2)) :=
    contDiff_iff_contDiffAt.mpr fun y =>
      (Real.contDiffAt_rpow_const_of_ne (hm_pos y t ht).ne').comp y
        ((hmx t ht).of_le (by norm_num)).contDiffAt
  have hgrad_half_cont : Continuous (gradient (fun y => m (y, t) ^ (β / 2))) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
      (hmhalf_cd.continuous_fderiv one_ne_zero)
  -- Pointwise Cauchy-Schwarz + Young:
  -- m^(β-1) ⟨∇m, b⟩ ≤ (1/2) |b|² m^β + (2 / β²) ‖∇(m^(β/2))‖²
  have hpt : ∀ x : E d,
      m (x, t) ^ (β - 1) * inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t)) ≤
        (1 / 2) * (‖b (x, t)‖ ^ 2 * m (x, t) ^ β) +
          (2 / β ^ 2) * ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2 := by
    intro x
    have hpos : 0 < m (x, t) := hm_pos x t ht
    have hcs : inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t)) ≤
        ‖gradient (fun y => m (y, t)) x‖ * ‖b (x, t)‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have h1 : m (x, t) ^ (β - 1) * inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t)) ≤
        m (x, t) ^ (β - 1) * (‖gradient (fun y => m (y, t)) x‖ * ‖b (x, t)‖) :=
      mul_le_mul_of_nonneg_left hcs (Real.rpow_pos_of_pos hpos _).le
    have hsplit : m (x, t) ^ (β - 1) = m (x, t) ^ (β / 2 - 1) * m (x, t) ^ (β / 2) := by
      rw [← Real.rpow_add hpos]; congr 1; ring
    have hsq1 : (m (x, t) ^ (β / 2 - 1)) ^ 2 = m (x, t) ^ (β - 2) := by
      rw [sq, ← Real.rpow_add hpos]; congr 1; ring
    have hsq2 : (m (x, t) ^ (β / 2)) ^ 2 = m (x, t) ^ β := by
      rw [sq, ← Real.rpow_add hpos]; congr 1; ring
    have hyoung :
        (m (x, t) ^ (β / 2 - 1) * ‖gradient (fun y => m (y, t)) x‖) *
          (m (x, t) ^ (β / 2) * ‖b (x, t)‖) ≤
        (1 / 2) * (m (x, t) ^ (β / 2 - 1) * ‖gradient (fun y => m (y, t)) x‖) ^ 2 +
          (1 / 2) * (m (x, t) ^ (β / 2) * ‖b (x, t)‖) ^ 2 := by
      have := sq_nonneg (m (x, t) ^ (β / 2 - 1) * ‖gradient (fun y => m (y, t)) x‖ -
        m (x, t) ^ (β / 2) * ‖b (x, t)‖)
      linarith
    have hgrad_sq := gradient_rpow_half_norm_sq (β := β)
      ((hmx t ht).differentiable (by norm_num)) (fun y => hm_pos y t ht) x
    have h2 : (1 / 2) * (m (x, t) ^ (β / 2 - 1) * ‖gradient (fun y => m (y, t)) x‖) ^ 2 =
        (2 / β ^ 2) * ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2 := by
      rw [mul_pow, hsq1, hgrad_sq]
      field_simp [hβ0.ne']
      ring
    have h3 : (1 / 2) * (m (x, t) ^ (β / 2) * ‖b (x, t)‖) ^ 2 =
        (1 / 2) * (‖b (x, t)‖ ^ 2 * m (x, t) ^ β) := by
      rw [mul_pow, hsq2]; ring
    have hreord :
        m (x, t) ^ (β / 2 - 1) * m (x, t) ^ (β / 2) *
          (‖gradient (fun y => m (y, t)) x‖ * ‖b (x, t)‖) =
        (m (x, t) ^ (β / 2 - 1) * ‖gradient (fun y => m (y, t)) x‖) *
          (m (x, t) ^ (β / 2) * ‖b (x, t)‖) := by ring
    rw [hsplit] at h1 ⊢
    linarith
  have hint_lhs : IntegrableOn
      (fun x => m (x, t) ^ (β - 1) * inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t)))
      (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell
      ((hm_cont.rpow_const fun y => Or.inl (hm_pos y t ht).ne').mul
        (hgrad_m_cont.inner hb_cont))
  have hint_bm : IntegrableOn
      (fun x => ‖b (x, t)‖ ^ 2 * m (x, t) ^ β)
      (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell
      ((hb_cont.norm.pow 2).mul (hm_cont.rpow_const fun y => Or.inl (hm_pos y t ht).ne'))
  have hint_grad : IntegrableOn
      (fun x => ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2)
      (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell (hgrad_half_cont.norm.pow 2)
  have hint_ineq :
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        m (x, t) ^ (β - 1) * inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t))) ≤
      (1 / 2) * (∫ x in AnalysisBase.Domains.euclideanCell d, ‖b (x, t)‖ ^ 2 * m (x, t) ^ β) +
        (2 / β ^ 2) * (∫ x in AnalysisBase.Domains.euclideanCell d,
          ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2) := by
    calc (∫ x in AnalysisBase.Domains.euclideanCell d,
            m (x, t) ^ (β - 1) * inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t)))
        ≤ ∫ x in AnalysisBase.Domains.euclideanCell d,
            ((1 / 2) * (‖b (x, t)‖ ^ 2 * m (x, t) ^ β) +
              (2 / β ^ 2) * ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2) :=
          integral_mono hint_lhs ((hint_bm.const_mul _).add (hint_grad.const_mul _)) hpt
      _ = (1 / 2) * (∫ x in AnalysisBase.Domains.euclideanCell d, ‖b (x, t)‖ ^ 2 * m (x, t) ^ β) +
            (2 / β ^ 2) * (∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2) := by
          rw [integral_add (hint_bm.const_mul _) (hint_grad.const_mul _),
            integral_const_mul, integral_const_mul]
  have hβ_fac : 0 < β * (β - 1) := mul_pos hβ0 hβ1
  have hstep1 :
      β * (β - 1) *
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          m (x, t) ^ (β - 1) * inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t))) ≤
      (β * (β - 1) / 2) *
          (∫ x in AnalysisBase.Domains.euclideanCell d, ‖b (x, t)‖ ^ 2 * m (x, t) ^ β) +
        (2 * (β - 1) / β) *
          (∫ x in AnalysisBase.Domains.euclideanCell d,
            ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hint_ineq hβ_fac.le
    have hsimp : β * (β - 1) *
        ((1 / 2) * (∫ x in AnalysisBase.Domains.euclideanCell d, ‖b (x, t)‖ ^ 2 * m (x, t) ^ β) +
          (2 / β ^ 2) * (∫ x in AnalysisBase.Domains.euclideanCell d,
            ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2)) =
        (β * (β - 1) / 2) *
            (∫ x in AnalysisBase.Domains.euclideanCell d, ‖b (x, t)‖ ^ 2 * m (x, t) ^ β) +
          (2 * (β - 1) / β) *
            (∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2) := by
      field_simp [hβ0.ne']
    linarith
  have hcoeff :
      (2 * (β - 1) / β) *
          (∫ x in AnalysisBase.Domains.euclideanCell d,
            ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2) -
        (4 * (β - 1) / β) *
          (∫ x in AnalysisBase.Domains.euclideanCell d,
            ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2) =
      -(2 * (β - 1) / β) *
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2) := by ring
  linarith

/-- **GPV §4.4.2, Proposition 4.12** (printed p. 41):
For a `C^{2,1}` spatially periodic positive solution `m` of `m_t + div(b m) = Δ m` on
`ℝ^d × [0, T]`, `β > 1`, and conjugate exponents `p, q > 1` with `1 / p + 1 / q = 1`, we have for
all `t ∈ [0, T]` `d/dt ∫ m^β ≤ (β (β - 1) / 2) ‖|b|²‖_{L^p} ‖m^β‖_{L^q} -
(2 (β - 1) / β) ∫ ‖∇(m^(β/2))‖²`. -/
theorem fokker_planck_power_diff_ineq {d : ℕ} {T β p q : ℝ} (hT : 0 < T) (hβ : 1 < β)
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t)))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hpde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x) :
    ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ β)
          (Set.Icc 0 T) t ≤
        (β * (β - 1) / 2) *
          (∫ x in AnalysisBase.Domains.euclideanCell d, (‖b (x, t)‖ ^ 2) ^ p) ^ (1 / p) *
          (∫ x in AnalysisBase.Domains.euclideanCell d, (m (x, t) ^ β) ^ q) ^ (1 / q) -
        (2 * (β - 1) / β) *
          (∫ x in AnalysisBase.Domains.euclideanCell d,
            ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2) := by
  intro t ht
  have _ : 0 < q := by linarith
  have hcore := fokker_planck_power_diff_ineq_aux hT hβ hm hmx hm_per hm_pos hb hb_per hpde t ht
  have hm_cont : Continuous (fun x => m (x, t)) := (hmx t ht).continuous
  have hb_cont : Continuous (fun x => b (x, t)) :=
    hb.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, ht⟩
  have hconj : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
    simpa [one_div] using hpq
  have hholder :
      (∫ x in AnalysisBase.Domains.euclideanCell d, ‖b (x, t)‖ ^ 2 * m (x, t) ^ β) ≤
        (∫ x in AnalysisBase.Domains.euclideanCell d, (‖b (x, t)‖ ^ 2) ^ p) ^ (1 / p) *
        (∫ x in AnalysisBase.Domains.euclideanCell d, (m (x, t) ^ β) ^ q) ^ (1 / q) :=
    integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.Eventually.of_forall fun x => (Real.rpow_pos_of_pos (hm_pos x t ht) β).le)
      (memLp_euclideanCell_of_continuous (hb_cont.norm.pow 2) p)
      (memLp_euclideanCell_of_continuous
        (hm_cont.rpow_const fun y => Or.inl (hm_pos y t ht).ne') q)
  have hc : 0 ≤ β * (β - 1) / 2 := by
    have : 0 < β - 1 := by linarith
    positivity
  have := mul_le_mul_of_nonneg_left hholder hc
  rw [← mul_assoc] at this
  linarith

/-- **GPV §4.4.2, Proposition 4.12, endpoint `p = 1`, `q = ∞`** (printed p. 41):
under the hypotheses of `fokker_planck_power_diff_ineq`, for all `t ∈ [0, T]`
`d/dt ∫ m^β ≤ (β (β - 1) / 2) ‖|b|²‖_{L^1} ‖m^β‖_{L^∞} - (2 (β - 1) / β) ∫ ‖∇(m^(β/2))‖²`,
with the `L^∞` norm the essential supremum over the cell `(0, 1]^d`. -/
theorem fokker_planck_power_diff_ineq_one_top {d : ℕ} {T β : ℝ} (hT : 0 < T) (hβ : 1 < β)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t)))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hpde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x) :
    ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ β)
          (Set.Icc 0 T) t ≤
        (β * (β - 1) / 2) *
          (∫ x in AnalysisBase.Domains.euclideanCell d, ‖b (x, t)‖ ^ 2) *
          (eLpNorm (fun x => m (x, t) ^ β) ⊤
            (volume.restrict (AnalysisBase.Domains.euclideanCell d))).toReal -
        (2 * (β - 1) / β) *
          (∫ x in AnalysisBase.Domains.euclideanCell d,
            ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2) := by
  intro t ht
  have hcore := fokker_planck_power_diff_ineq_aux hT hβ hm hmx hm_per hm_pos hb hb_per hpde t ht
  have hm_cont : Continuous (fun x => m (x, t)) := (hmx t ht).continuous
  have hb_cont : Continuous (fun x => b (x, t)) :=
    hb.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, ht⟩
  have hholder := integral_mul_le_integral_mul_eLpNorm_top (f := fun x => ‖b (x, t)‖ ^ 2)
    (g := fun x => m (x, t) ^ β) (hb_cont.norm.pow 2)
    (hm_cont.rpow_const fun y => Or.inl (hm_pos y t ht).ne') (fun x => sq_nonneg ‖b (x, t)‖)
  have hc : 0 ≤ β * (β - 1) / 2 := by
    have : 0 < β - 1 := by linarith
    positivity
  have := mul_le_mul_of_nonneg_left hholder hc
  rw [← mul_assoc] at this
  linarith

/-- **GPV §4.4.2, Proposition 4.12, endpoint `p = ∞`, `q = 1`** (printed p. 41):
under the hypotheses of `fokker_planck_power_diff_ineq`, for all `t ∈ [0, T]`
`d/dt ∫ m^β ≤ (β (β - 1) / 2) ‖|b|²‖_{L^∞} ‖m^β‖_{L^1} - (2 (β - 1) / β) ∫ ‖∇(m^(β/2))‖²`,
with the `L^∞` norm the essential supremum over the cell `(0, 1]^d`. -/
theorem fokker_planck_power_diff_ineq_top_one {d : ℕ} {T β : ℝ} (hT : 0 < T) (hβ : 1 < β)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t)))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hpde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x) :
    ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ β)
          (Set.Icc 0 T) t ≤
        (β * (β - 1) / 2) *
          (eLpNorm (fun x => ‖b (x, t)‖ ^ 2) ⊤
            (volume.restrict (AnalysisBase.Domains.euclideanCell d))).toReal *
          (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t) ^ β) -
        (2 * (β - 1) / β) *
          (∫ x in AnalysisBase.Domains.euclideanCell d,
            ‖gradient (fun y => m (y, t) ^ (β / 2)) x‖ ^ 2) := by
  intro t ht
  have hcore := fokker_planck_power_diff_ineq_aux hT hβ hm hmx hm_per hm_pos hb hb_per hpde t ht
  have hm_cont : Continuous (fun x => m (x, t)) := (hmx t ht).continuous
  have hb_cont : Continuous (fun x => b (x, t)) :=
    hb.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, ht⟩
  have hholder := integral_mul_le_integral_mul_eLpNorm_top (f := fun x => m (x, t) ^ β)
    (g := fun x => ‖b (x, t)‖ ^ 2)
    (hm_cont.rpow_const fun y => Or.inl (hm_pos y t ht).ne') (hb_cont.norm.pow 2)
    (fun x => (Real.rpow_pos_of_pos (hm_pos x t ht) β).le)
  simp only [mul_comm (m (_, t) ^ β) (‖b (_, t)‖ ^ 2)] at hholder
  have hc : 0 ≤ β * (β - 1) / 2 := by
    have : 0 < β - 1 := by linarith
    positivity
  have := mul_le_mul_of_nonneg_left hholder hc
  have hS : 0 ≤ (eLpNorm (fun x => ‖b (x, t)‖ ^ 2) ⊤
      (volume.restrict (AnalysisBase.Domains.euclideanCell d))).toReal := ENNReal.toReal_nonneg
  linarith

/-! ### Lemma 4.14 (printed p. 42) -/

/-- **GPV §4.4.2, equation (4.24) in Lemma 4.14** (printed p. 42):
Hölder interpolation on `euclideanCell d` between `L^{β_n}` and `L^{2* β_{n+1} / 2}`:
`(∫ (m^βnext)^q)^(1/q) ≤ (∫ m^βn)^(θ κ) * (∫ (m^(βnext/2))^(2*))^(2 (1 - κ) / 2*)`. -/
theorem fokker_planck_power_interpolation {d : ℕ} {θ q βn βnext κ : ℝ}
    (hd : 2 < (d : ℝ)) (hθ : 1 < θ) (hq1 : 1 < q) (hq2 : q < (d : ℝ) / ((d : ℝ) - 2))
    (hβn : 0 < βn) (hβnext : βnext = θ * βn)
    (hκ : κ = ((d : ℝ) + 2 * q - (d : ℝ) * q) / (q * ((θ - 1) * (d : ℝ) + 2)))
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_cont : Continuous m) (hm_nonneg : ∀ x, 0 ≤ m x) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, (m x ^ βnext) ^ q) ^ (1 / q) ≤
      (∫ x in AnalysisBase.Domains.euclideanCell d, m x ^ βn) ^ (θ * κ) *
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          (m x ^ (βnext / 2)) ^ (2 * (d : ℝ) / ((d : ℝ) - 2))) ^
          (2 * (1 - κ) / (2 * (d : ℝ) / ((d : ℝ) - 2))) := by
  obtain ⟨hκ0, hκ1⟩ := powerIteration_kappa_bounds hd hθ hq1 hq2 hκ
  have hinterp := (powerIteration_kappa_eq hd hθ hq1 hβn hβnext).mpr hκ
  set twoStar : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 2)
  have htwoStar_pos : 0 < twoStar := div_pos (by linarith) (by linarith)
  have hq0 : 0 < q := by linarith
  have hθ0 : 0 < θ := by linarith
  have hβnext_pos : 0 < βnext := by rw [hβnext]; exact mul_pos hθ0 hβn
  -- Conjugate exponents s₁ = 1 / (q θ κ), s₂ = twoStar / (2 q (1 - κ))
  let s₁ : ℝ := 1 / (q * θ * κ)
  let s₂ : ℝ := twoStar / (2 * q * (1 - κ))
  have hs₁_inv : 1 / s₁ = q * θ * κ := by dsimp only [s₁]; rw [one_div_one_div]
  have hs₂_inv : 1 / s₂ = 2 * q * (1 - κ) / twoStar := by
    dsimp only [s₂]; rw [one_div_div]
  have hs_sum : 1 / s₁ + 1 / s₂ = 1 := by
    rw [hs₁_inv, hs₂_inv]
    have hmul := congr_arg (q * βnext * ·) hinterp
    have hlhs : q * βnext * (1 / (q * βnext)) = 1 :=
      mul_one_div_cancel (mul_ne_zero hq0.ne' hβnext_pos.ne')
    have hrhs : q * βnext * (κ / βn + 2 * (1 - κ) / (twoStar * βnext)) =
        q * θ * κ + 2 * q * (1 - κ) / twoStar := by
      rw [hβnext]
      field_simp [hβn.ne', hθ0.ne', htwoStar_pos.ne']
    linarith
  have hs₁_pos : 0 < 1 / s₁ := by rw [hs₁_inv]; positivity
  have hs₂_pos : 0 < 1 / s₂ := by
    rw [hs₂_inv]
    exact div_pos (mul_pos (mul_pos two_pos hq0) (by linarith)) htwoStar_pos
  have hs₁_gt1 : 1 < s₁ := by
    have : 1 / s₁ < 1 := by linarith
    dsimp only [s₁] at this ⊢
    rw [one_div_one_div] at this
    exact (one_lt_div (by positivity)).mpr this
  have hconj : s₁.HolderConjugate s₂ := by
    refine Real.holderConjugate_iff.mpr ⟨hs₁_gt1, ?_⟩
    simpa [one_div] using hs_sum
  -- Factor (m x ^ βnext) ^ q = f x * g x
  let f : E d → ℝ := fun x => m x ^ (q * κ * βnext)
  let g : E d → ℝ := fun x => m x ^ (q * (1 - κ) * βnext)
  have hf_exp : 0 < q * κ * βnext := by positivity
  have hg_exp : 0 < q * (1 - κ) * βnext := mul_pos (mul_pos hq0 (by linarith)) hβnext_pos
  have hfg : ∀ x : E d, (m x ^ βnext) ^ q = f x * g x := fun x => by
    dsimp only [f, g]
    rw [← Real.rpow_mul (hm_nonneg x)]
    rcases eq_or_lt_of_le (hm_nonneg x) with hm0 | hm_pos
    · rw [← hm0, Real.zero_rpow (mul_pos hβnext_pos hq0).ne',
        Real.zero_rpow hf_exp.ne', zero_mul]
    · rw [← Real.rpow_add hm_pos]
      congr 1; ring
  have hfp : ∀ x : E d, f x ^ s₁ = m x ^ βn := fun x => by
    dsimp only [f, s₁]
    rw [← Real.rpow_mul (hm_nonneg x)]
    congr 1
    rw [hβnext]
    field_simp [hq0.ne', hθ0.ne', hκ0.ne']
  have hgp : ∀ x : E d, g x ^ s₂ = (m x ^ (βnext / 2)) ^ twoStar := fun x => by
    dsimp only [g, s₂]
    rw [← Real.rpow_mul (hm_nonneg x), ← Real.rpow_mul (hm_nonneg x)]
    congr 1
    have h1κ : 1 - κ ≠ 0 := by linarith
    field_simp [hq0.ne', h1κ]
  have hf_cont : Continuous f := hm_cont.rpow_const fun _ => Or.inr hf_exp.le
  have hg_cont : Continuous g := hm_cont.rpow_const fun _ => Or.inr hg_exp.le
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hm_nonneg x) _)
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hm_nonneg x) _)
    (memLp_euclideanCell_of_continuous hf_cont s₁)
    (memLp_euclideanCell_of_continuous hg_cont s₂)
  have hholder' :
      (∫ x in AnalysisBase.Domains.euclideanCell d, (m x ^ βnext) ^ q) ≤
        (∫ x in AnalysisBase.Domains.euclideanCell d, m x ^ βn) ^ (q * θ * κ) *
        (∫ x in AnalysisBase.Domains.euclideanCell d, (m x ^ (βnext / 2)) ^ twoStar) ^
          (2 * q * (1 - κ) / twoStar) := by
    have h1 : (∫ x in AnalysisBase.Domains.euclideanCell d, (m x ^ βnext) ^ q) =
        ∫ x in AnalysisBase.Domains.euclideanCell d, f x * g x :=
      integral_congr_ae (Filter.Eventually.of_forall hfg)
    have h2 : (∫ x in AnalysisBase.Domains.euclideanCell d, f x ^ s₁) =
        ∫ x in AnalysisBase.Domains.euclideanCell d, m x ^ βn :=
      integral_congr_ae (Filter.Eventually.of_forall hfp)
    have h3 : (∫ x in AnalysisBase.Domains.euclideanCell d, g x ^ s₂) =
        ∫ x in AnalysisBase.Domains.euclideanCell d, (m x ^ (βnext / 2)) ^ twoStar :=
      integral_congr_ae (Filter.Eventually.of_forall hgp)
    rw [h1, ← h2, ← h3, ← hs₁_inv, ← hs₂_inv]
    exact hholder
  -- Raise both sides to 1 / q
  have hI1_nonneg : 0 ≤ ∫ x in AnalysisBase.Domains.euclideanCell d, m x ^ βn :=
    integral_nonneg fun x => Real.rpow_nonneg (hm_nonneg x) βn
  have hI2_nonneg : 0 ≤ ∫ x in AnalysisBase.Domains.euclideanCell d,
      (m x ^ (βnext / 2)) ^ twoStar :=
    integral_nonneg fun x => Real.rpow_nonneg (Real.rpow_nonneg (hm_nonneg x) _) _
  have hI0_nonneg : 0 ≤ ∫ x in AnalysisBase.Domains.euclideanCell d, (m x ^ βnext) ^ q :=
    integral_nonneg fun x => Real.rpow_nonneg (Real.rpow_nonneg (hm_nonneg x) _) _
  have hrpow := Real.rpow_le_rpow hI0_nonneg hholder' (div_nonneg zero_le_one hq0.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hI1_nonneg _) (Real.rpow_nonneg hI2_nonneg _),
    ← Real.rpow_mul hI1_nonneg, ← Real.rpow_mul hI2_nonneg] at hrpow
  have he1 : q * θ * κ * (1 / q) = θ * κ := by field_simp [hq0.ne']
  have he2 : 2 * q * (1 - κ) / twoStar * (1 / q) = 2 * (1 - κ) / twoStar := by
    field_simp [hq0.ne', htwoStar_pos.ne']
  rw [he1, he2] at hrpow
  exact hrpow

/-- **GPV §4.4.2, Lemma 4.14** (printed p. 42):
Combining the Hölder interpolation (4.24) with the torus Sobolev inequality (GPV Proposition 4.10,
passed as `hsob` with constant `C_S > 0` since Proposition 4.10 is not yet in
`AnalysisBase.Sobolev`), we obtain, for continuous `m ≥ 0` such that `f = m^(βnext/2)` is
differentiable and `‖∇f‖²` is integrable on the cell, so that `∫ ‖∇f‖²` is a finite energy,
`(∫ (m^βnext)^q)^(1/q) ≤ C_S^(1 - κ) * (∫ m^βn)^(θ κ) * (1 + (∫ ‖∇(m^(βnext/2))‖²)^(1 - κ))`. -/
theorem fokker_planck_power_sobolev_interpolation {d : ℕ} {θ q βn βnext κ C_S : ℝ}
    (hd : 2 < (d : ℝ)) (hθ : 1 < θ) (hq1 : 1 < q) (hq2 : q < (d : ℝ) / ((d : ℝ) - 2))
    (hβn : 0 < βn) (hβnext : βnext = θ * βn)
    (hκ : κ = ((d : ℝ) + 2 * q - (d : ℝ) * q) / (q * ((θ - 1) * (d : ℝ) + 2)))
    (hCS : 0 < C_S)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_cont : Continuous m) (hm_nonneg : ∀ x, 0 ≤ m x)
    (hf_diff : Differentiable ℝ (fun y => m y ^ (βnext / 2)))
    (hf_grad : IntegrableOn (fun x => ‖gradient (fun y => m y ^ (βnext / 2)) x‖ ^ 2)
      (AnalysisBase.Domains.euclideanCell d))
    (hsob : (∫ x in AnalysisBase.Domains.euclideanCell d,
        (m x ^ (βnext / 2)) ^ (2 * (d : ℝ) / ((d : ℝ) - 2))) ^
        (2 / (2 * (d : ℝ) / ((d : ℝ) - 2))) ≤
      C_S * ((∫ x in AnalysisBase.Domains.euclideanCell d,
        ‖gradient (fun y => m y ^ (βnext / 2)) x‖ ^ 2) + 1)) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, (m x ^ βnext) ^ q) ^ (1 / q) ≤
      C_S ^ (1 - κ) *
        (∫ x in AnalysisBase.Domains.euclideanCell d, m x ^ βn) ^ (θ * κ) *
        (1 + (∫ x in AnalysisBase.Domains.euclideanCell d,
          ‖gradient (fun y => m y ^ (βnext / 2)) x‖ ^ 2) ^ (1 - κ)) := by
  -- `hf_diff` and `hf_grad` make the energy genuine; the proof does not need them.
  have _ := hf_diff
  have _ := hf_grad
  obtain ⟨hκ0, hκ1⟩ := powerIteration_kappa_bounds hd hθ hq1 hq2 hκ
  have h1κ_pos : 0 < 1 - κ := by linarith
  have h1κ_le1 : 1 - κ ≤ 1 := by linarith
  set twoStar : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 2)
  have hI1_nonneg : 0 ≤ ∫ x in AnalysisBase.Domains.euclideanCell d, m x ^ βn :=
    integral_nonneg fun x => Real.rpow_nonneg (hm_nonneg x) βn
  have hI2_nonneg : 0 ≤ ∫ x in AnalysisBase.Domains.euclideanCell d,
      (m x ^ (βnext / 2)) ^ twoStar :=
    integral_nonneg fun x => Real.rpow_nonneg (Real.rpow_nonneg (hm_nonneg x) _) _
  have hG_nonneg : 0 ≤ ∫ x in AnalysisBase.Domains.euclideanCell d,
      ‖gradient (fun y => m y ^ (βnext / 2)) x‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hinterp := fokker_planck_power_interpolation hd hθ hq1 hq2 hβn hβnext hκ hm_cont hm_nonneg
  have hsob_pow :
      (∫ x in AnalysisBase.Domains.euclideanCell d, (m x ^ (βnext / 2)) ^ twoStar) ^
        (2 * (1 - κ) / twoStar) ≤
      C_S ^ (1 - κ) *
        (1 + (∫ x in AnalysisBase.Domains.euclideanCell d,
          ‖gradient (fun y => m y ^ (βnext / 2)) x‖ ^ 2) ^ (1 - κ)) := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hI2_nonneg _) hsob h1κ_pos.le
    rw [← Real.rpow_mul hI2_nonneg] at hr
    have hexp : 2 / twoStar * (1 - κ) = 2 * (1 - κ) / twoStar := by ring
    rw [hexp, Real.mul_rpow hCS.le (by linarith)] at hr
    have hadd := Real.rpow_add_le_add_rpow hG_nonneg zero_le_one h1κ_pos.le h1κ_le1
    rw [Real.one_rpow] at hadd
    calc (∫ x in AnalysisBase.Domains.euclideanCell d, (m x ^ (βnext / 2)) ^ twoStar) ^
            (2 * (1 - κ) / twoStar)
        ≤ C_S ^ (1 - κ) *
            ((∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => m y ^ (βnext / 2)) x‖ ^ 2) + 1) ^ (1 - κ) := hr
      _ ≤ C_S ^ (1 - κ) *
            ((∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => m y ^ (βnext / 2)) x‖ ^ 2) ^ (1 - κ) + 1) :=
          mul_le_mul_of_nonneg_left hadd (Real.rpow_pos_of_pos hCS _).le
      _ = C_S ^ (1 - κ) *
            (1 + (∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => m y ^ (βnext / 2)) x‖ ^ 2) ^ (1 - κ)) := by ring
  calc (∫ x in AnalysisBase.Domains.euclideanCell d, (m x ^ βnext) ^ q) ^ (1 / q)
      ≤ (∫ x in AnalysisBase.Domains.euclideanCell d, m x ^ βn) ^ (θ * κ) *
          (∫ x in AnalysisBase.Domains.euclideanCell d, (m x ^ (βnext / 2)) ^ twoStar) ^
            (2 * (1 - κ) / twoStar) := hinterp
    _ ≤ (∫ x in AnalysisBase.Domains.euclideanCell d, m x ^ βn) ^ (θ * κ) *
          (C_S ^ (1 - κ) *
            (1 + (∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => m y ^ (βnext / 2)) x‖ ^ 2) ^ (1 - κ))) :=
        mul_le_mul_of_nonneg_left hsob_pow (Real.rpow_nonneg hI1_nonneg _)
    _ = C_S ^ (1 - κ) *
          (∫ x in AnalysisBase.Domains.euclideanCell d, m x ^ βn) ^ (θ * κ) *
          (1 + (∫ x in AnalysisBase.Domains.euclideanCell d,
            ‖gradient (fun y => m y ^ (βnext / 2)) x‖ ^ 2) ^ (1 - κ)) := by ring

/-! ### Proposition 4.15 (printed pp. 42–43) -/

/-- **GPV §4.4.2, Proposition 4.15** (equations (4.21)–(4.26), printed pp. 42–43):
For a `C^{2,1}` spatially periodic positive solution `m` of `m_t + div(b m) = Δ m` on `ℝ^d × [0, T]`
(`d > 2`), with exponents `θ > 1`, `1 < q < d / (d - 2)`, `β_n > 1`, `β_{n+1} = θ β_n`, `κ` as in
(4.23), `1 / p + 1 / q = 1`, `r κ = 1`, and assuming the torus Sobolev inequality (GPV Proposition
4.10) with constant `C_S > 0` at every `t ∈ [0, T]`, there exists a constant `C > 0` (independent
of `t`) such that for all `t ∈ [0, T]`,
`d/dt ∫ m(x, t)^{β_{n+1}} dx ≤ C * (1 + ‖|b(·, t)|²‖_{L^p}^r * (∫ m(x, t)^{β_n} dx)^θ)`. -/
theorem fokker_planck_power_iteration {d : ℕ} {T θ q βn βnext κ p r C_S : ℝ}
    (hT : 0 < T) (hd : 2 < (d : ℝ)) (hθ : 1 < θ) (hq1 : 1 < q)
    (hq2 : q < (d : ℝ) / ((d : ℝ) - 2)) (hβn : 1 < βn) (hβnext : βnext = θ * βn)
    (hκ : κ = ((d : ℝ) + 2 * q - (d : ℝ) * q) / (q * ((θ - 1) * (d : ℝ) + 2)))
    (hpq : 1 / p + 1 / q = 1) (hrκ : r * κ = 1) (hCS : 0 < C_S)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t)))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hpde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x)
    (hsob : ∀ t ∈ Set.Icc 0 T,
      (∫ x in AnalysisBase.Domains.euclideanCell d,
          (m (x, t) ^ (βnext / 2)) ^ (2 * (d : ℝ) / ((d : ℝ) - 2))) ^
          (2 / (2 * (d : ℝ) / ((d : ℝ) - 2))) ≤
        C_S * ((∫ x in AnalysisBase.Domains.euclideanCell d,
          ‖gradient (fun y => m (y, t) ^ (βnext / 2)) x‖ ^ 2) + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ βnext)
          (Set.Icc 0 T) t ≤
        C * (1 +
          ((∫ x in AnalysisBase.Domains.euclideanCell d, (‖b (x, t)‖ ^ 2) ^ p) ^ (1 / p)) ^ r *
            (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t) ^ βn) ^ θ) := by
  obtain ⟨hκ0, hκ1⟩ := powerIteration_kappa_bounds hd hθ hq1 hq2 hκ
  obtain ⟨hp1, _, hr1, _, _⟩ := powerIteration_exponents_valid hd hθ hq1 hq2 hκ hpq hrκ
  have h1κ : 0 < 1 - κ := by linarith
  have hβnext1 : 1 < βnext := by
    rw [hβnext]
    exact one_lt_mul_of_lt_of_le hθ hβn.le
  have hβnext0 : 0 < βnext := by linarith
  let C₁ : ℝ := βnext * (βnext - 1) / 2
  let c : ℝ := 2 * (βnext - 1) / βnext
  let A : ℝ := C₁ * C_S ^ (1 - κ)
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  have hc : 0 < c := by
    dsimp only [c]
    exact div_pos (by linarith) hβnext0
  have hA : 0 < A := mul_pos hC₁ (Real.rpow_pos_of_pos hCS _)
  let C : ℝ := max (1 - κ) (κ * ((A / c ^ (1 - κ)) ^ r + A ^ r))
  have hC_pos : 0 < C := lt_of_lt_of_le h1κ (le_max_left _ _)
  have hdiff := fokker_planck_power_diff_ineq hT hβnext1 hp1 hq1 hpq
    hm hmx hm_per hm_pos hb hb_per hpde
  refine ⟨C, hC_pos, fun t ht => ?_⟩
  let B : ℝ := (∫ x in AnalysisBase.Domains.euclideanCell d, (‖b (x, t)‖ ^ 2) ^ p) ^ (1 / p)
  let M : ℝ := ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t) ^ βn
  let Y : ℝ := ∫ x in AnalysisBase.Domains.euclideanCell d,
    ‖gradient (fun y => m (y, t) ^ (βnext / 2)) x‖ ^ 2
  have hB : 0 ≤ B := Real.rpow_nonneg
    (integral_nonneg fun x => Real.rpow_nonneg (sq_nonneg _) p) _
  have hM : 0 ≤ M := integral_nonneg fun x => (Real.rpow_pos_of_pos (hm_pos x t ht) βn).le
  have hY : 0 ≤ Y := integral_nonneg fun _ => sq_nonneg _
  let X : ℝ := B * M ^ (θ * κ)
  have hX : 0 ≤ X := mul_nonneg hB (Real.rpow_nonneg hM _)
  have hstep1 :
      derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ βnext)
          (Set.Icc 0 T) t ≤
        A * X * (1 + Y ^ (1 - κ)) - c * Y := by
    have h1 : derivWithin
        (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ βnext)
        (Set.Icc 0 T) t ≤
        C₁ * B *
          (∫ x in AnalysisBase.Domains.euclideanCell d, (m (x, t) ^ βnext) ^ q) ^ (1 / q) -
        c * Y := hdiff t ht
    have hmhalf_cd : ContDiff ℝ 1 (fun y => m (y, t) ^ (βnext / 2)) :=
      contDiff_iff_contDiffAt.mpr fun y =>
        (Real.contDiffAt_rpow_const_of_ne (hm_pos y t ht).ne').comp y
          ((hmx t ht).of_le (by norm_num)).contDiffAt
    have hgrad_half_cont : Continuous (gradient (fun y => m (y, t) ^ (βnext / 2))) := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
        (hmhalf_cd.continuous_fderiv one_ne_zero)
    have h2 := fokker_planck_power_sobolev_interpolation hd hθ hq1 hq2 (by linarith : 0 < βn)
      hβnext hκ hCS (hmx t ht).continuous (fun x => (hm_pos x t ht).le)
      (hmhalf_cd.differentiable one_ne_zero)
      (AnalysisBase.Domains.integrableOn_euclideanCell (hgrad_half_cont.norm.pow 2)) (hsob t ht)
    have h3 : C₁ * B *
        (∫ x in AnalysisBase.Domains.euclideanCell d, (m (x, t) ^ βnext) ^ q) ^ (1 / q) ≤
        C₁ * B * (C_S ^ (1 - κ) * M ^ (θ * κ) * (1 + Y ^ (1 - κ))) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hC₁.le hB)
    have h4 : C₁ * B * (C_S ^ (1 - κ) * M ^ (θ * κ) * (1 + Y ^ (1 - κ))) =
        A * X * (1 + Y ^ (1 - κ)) := by
      dsimp only [A, X]; ring
    linarith
  -- Weighted Young inequality for A * X * Y^(1 - κ) with weights κ and 1 - κ
  have hyoung1 : A * X * Y ^ (1 - κ) ≤
      κ * (A / c ^ (1 - κ)) ^ r * X ^ r + c * Y := by
    have ham := Real.geom_mean_le_arith_mean2_weighted hκ0.le h1κ.le
      (mul_nonneg (Real.rpow_nonneg (div_nonneg hA.le (Real.rpow_pos_of_pos hc (1 - κ)).le) r)
        (Real.rpow_nonneg hX r))
      (mul_nonneg hc.le hY) (by ring : κ + (1 - κ) = 1)
    have hlhs : ((A / c ^ (1 - κ)) ^ r * X ^ r) ^ κ * (c * Y) ^ (1 - κ) =
        A * X * Y ^ (1 - κ) := by
      rw [Real.mul_rpow
          (Real.rpow_nonneg (div_nonneg hA.le (Real.rpow_pos_of_pos hc (1 - κ)).le) r)
          (Real.rpow_nonneg hX r),
        ← Real.rpow_mul (div_nonneg hA.le (Real.rpow_pos_of_pos hc (1 - κ)).le),
        ← Real.rpow_mul hX, hrκ, Real.rpow_one, Real.rpow_one,
        Real.mul_rpow hc.le hY]
      have hc_ne : c ^ (1 - κ) ≠ 0 := (Real.rpow_pos_of_pos hc (1 - κ)).ne'
      field_simp [hc_ne]
    rw [hlhs] at ham
    have hcy : (1 - κ) * (c * Y) ≤ c * Y := by nlinarith [mul_nonneg hc.le hY]
    linarith
  -- Weighted Young inequality for A * X with weights κ and 1 - κ
  have hyoung2 : A * X ≤ κ * A ^ r * X ^ r + (1 - κ) := by
    have ham := Real.geom_mean_le_arith_mean2_weighted hκ0.le h1κ.le
      (mul_nonneg (Real.rpow_nonneg hA.le r) (Real.rpow_nonneg hX r))
      zero_le_one (by ring : κ + (1 - κ) = 1)
    have hlhs : (A ^ r * X ^ r) ^ κ * (1 : ℝ) ^ (1 - κ) = A * X := by
      rw [Real.one_rpow, mul_one,
        Real.mul_rpow (Real.rpow_nonneg hA.le r) (Real.rpow_nonneg hX r),
        ← Real.rpow_mul hA.le, ← Real.rpow_mul hX, hrκ, Real.rpow_one, Real.rpow_one]
    rw [hlhs, mul_one] at ham
    linarith
  have hXr : X ^ r = B ^ r * M ^ θ := by
    dsimp only [X]
    rw [Real.mul_rpow hB (Real.rpow_nonneg hM _), ← Real.rpow_mul hM]
    congr 2
    calc θ * κ * r = θ * (r * κ) := by ring
      _ = θ * 1 := by rw [hrκ]
      _ = θ := mul_one θ
  have hXr_nonneg : 0 ≤ B ^ r * M ^ θ :=
    mul_nonneg (Real.rpow_nonneg hB r) (Real.rpow_nonneg hM θ)
  have hC1 : 1 - κ ≤ C := le_max_left _ _
  have hC2 : κ * ((A / c ^ (1 - κ)) ^ r + A ^ r) ≤ C := le_max_right _ _
  have hbound :
      (1 - κ) + κ * ((A / c ^ (1 - κ)) ^ r + A ^ r) * (B ^ r * M ^ θ) ≤
        C * (1 + B ^ r * M ^ θ) := by
    nlinarith
  have hexpand : A * X * (1 + Y ^ (1 - κ)) - c * Y =
      A * X * Y ^ (1 - κ) + A * X - c * Y := by ring
  rw [hXr] at hyoung1 hyoung2
  linarith

end PDEBase.FokkerPlanck
