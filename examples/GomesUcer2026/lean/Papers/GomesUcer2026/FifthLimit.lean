/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.FifthBound

/-!
# `conditional_fifth_bound` (`main.tex` lines 2127-2141)

See `FifthBound.lean` for the outline. The limit is taken along a further subsequence of the one of
`extract_limits` (the paper's "after passing to a subsequence"); the conclusion concerns only the
limits `Du` and `τ`, which do not depend on the subsequence.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Sobolev.CylinderGreen
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Fifth

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- **The fifth bound** (`main.tex` 2127-2141), on the limit of `extract_limits`. -/
theorem conditional_fifth_bound [Fact (1 ≤ ENNReal.ofReal α)] [Fact (1 ≤ ENNReal.ofReal (bp β))]
    (hAB : Alternative D) (hdev : DensityDeviation D) (ε : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n ∧ ε n ≤ 1) (hε0 : Tendsto ε atTop (𝓝 0))
    (mn : ℕ → CylinderLp d T b) (un : ℕ → SobolevGraph d T g)
    (hsol : ∀ n, Regularized D (ε n) (mn n) (un n)) (L : Limits D mn un) :
    FifthBound T β D.H (L.grad : Q d → E d) L.τ := by
  have hα1 := D.hα
  have hβ1 := D.hβ
  haveI hcj : (ENNReal.ofReal (bp β)).HolderConjugate (ENNReal.ofReal β) :=
    (holder_bp D.hβ).symm
  haveI hcja : (ENNReal.ofReal α).HolderConjugate (ENNReal.ofReal α.conjExponent) :=
    (Real.HolderConjugate.conjExponent D.hα).ennrealOfReal
  haveI : Fact (1 ≤ ENNReal.ofReal α.conjExponent) :=
    ⟨by rw [ENNReal.one_le_ofReal]; exact (Real.HolderConjugate.conjExponent D.hα).symm.lt.le⟩
  haveI : IsSeparable (cylinderMeasure d T) := isSeparable_of_sigmaFinite _
  haveI hfβ : Fact (1 ≤ ENNReal.ofReal β) := fact_one_le_ofReal_of D D.hβ.le
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (bp β) := Fact.out
  have hgm : MemLp (L.grad : Q d → E d) (ENNReal.ofReal α) (cylinderMeasure d T) := Lp.memLp _
  have hHint := integrable_H_zero D hgm
  refine ⟨hHint, ?_⟩
  set μ := cylinderMeasure d T with hμ
  set Hf : Q d → ℝ := fun z => D.H z (L.grad z) 0 with hHf
  set Gz : Q d → E d := fun z => D.G z (L.grad z) 0 with hGzdef
  have hGz : MemLp Gz (ENNReal.ofReal α.conjExponent) μ := memLp_G_zero D hgm
  -- the sequences of the paper
  set hn : ℕ → Q d → ℝ := fun n z => -(dt (un (L.k n)) z) + Hf z +
    inner ℝ (Gz z) (dx (un (L.k n)) z - L.grad z) with hhn
  set pn : ℕ → Q d → ℝ := fun n z => max (hn n z) 0 with hpn
  -- the chain of inequalities `h_ε ≤ g_ε`
  have hpt : ∀ n, ∀ᵐ z ∂μ, pn n z ≤ gdom D (un (L.k n)) (mn (L.k n)) z := fun n => by
    filter_upwards [H_zero_tangent D, hj_complementarity D (hsol (L.k n)), hdev,
      (Lp.coeFn_nonneg (mn (L.k n))).2 (hsol (L.k n)).1, D.potential_one]
      with z htan hj hd hm hV
    have hjz : 0 ≤ dt (un (L.k n)) z -
        D.H z (dx (un (L.k n)) z) (Real.toNNReal (mn (L.k n) z)) := hj.1
    have hdz := hd (dx (un (L.k n)) z) (Real.toNNReal (mn (L.k n) z))
    rw [Real.coe_toNNReal _ hm] at hdz
    have htz := htan (L.grad z) (dx (un (L.k n)) z)
    have hg0 := gdom_nonneg D (un (L.k n)) (mn (L.k n)) z (by linarith)
    have hgd : gdom D (un (L.k n)) (mn (L.k n)) z =
        D.C * (‖dx (un (L.k n)) z‖ ^ (α * ((β - 1) / β)) + (mn (L.k n) z) ^ (β - 1) + D.V z) := by
      unfold gdom; rw [Real.norm_of_nonneg hm]
    rw [hgd] at hg0 ⊢
    refine max_le ?_ hg0
    have habs := (abs_le.1 hdz).1
    simp only [hhn, hHf, hGzdef]
    linarith
  -- measurability and membership of `h_ε` and `h_ε^+`
  have hhm : ∀ n, AEStronglyMeasurable (hn n) μ := fun n => by
    have h1 : AEStronglyMeasurable (dt (un (L.k n))) μ := (integrable_dt D _).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (dx (un (L.k n))) μ := (memLp_dx D _).aestronglyMeasurable
    exact ((h1.neg).add hHint.aestronglyMeasurable).add
      (hGz.aestronglyMeasurable.inner (h3.sub hgm.aestronglyMeasurable))
  have hpm : ∀ n, MemLp (pn n) (ENNReal.ofReal (bp β)) μ := fun n => by
    refine MemLp.mono' (memLp_gdom D (un (L.k n)) (mn (L.k n)))
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable (hhm n)) ?_
    filter_upwards [hpt n, D.potential_one] with z hz hV
    have : 0 ≤ pn n z := le_max_right _ _
    rw [Real.norm_of_nonneg this]
    exact hz
  have hpn0 : ∀ n, 0 ≤ pn n := fun n z => le_max_right _ _
  set posL : ℕ → CylinderLp d T (ENNReal.ofReal (bp β)) := fun n => (hpm n).toLp (pn n) with hposL
  have hposL_ae : ∀ n, (posL n : Q d → ℝ) =ᵐ[μ] pn n := fun n => MemLp.coeFn_toLp _
  -- the uniform bound of `h_ε^+` in `L^{β′}`
  obtain ⟨C₀, hC₀, hb⟩ := uniform_bounds D hAB
  have hbp0 : 0 < bp β := bp_pos D.hβ
  have hnorm : ∀ n, ‖posL n‖ ≤ ((3 * D.C) ^ bp β * (C₀ + C₀ + D.C)) ^ (1 / bp β) := fun n => by
    refine norm_le_of_integral_le hbp0 (posL n) ?_
    obtain ⟨h1, h2, -⟩ := hb (ε (L.k n)) (hε _).1 (hε _).2 (mn (L.k n)) (un (L.k n)) (hsol _)
    have hG := integral_gdom_le D (un (L.k n)) (mn (L.k n)) h2 h1 (hsol (L.k n)).1
    have hgi : Integrable (fun z => ‖gdom D (un (L.k n)) (mn (L.k n)) z‖ ^ bp β) μ := by
      have := (memLp_gdom D (un (L.k n)) (mn (L.k n))).integrable_norm_rpow'
      rwa [ENNReal.toReal_ofReal hbp0.le] at this
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z =>
      Real.rpow_nonneg (norm_nonneg _) _) hgi ?_) ?_
    · filter_upwards [hposL_ae n, hpt n] with z h1 h2
      rw [h1]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hbp0.le
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact h2.trans (le_abs_self _)
    · refine le_trans (le_of_eq (integral_congr_ae ?_)) hG
      filter_upwards [D.potential_one] with z hV
      rw [Real.norm_of_nonneg (gdom_nonneg D _ _ z (by linarith))]
  -- weak extraction of the limit `g` of the positive parts
  obtain ⟨k', Gl, hk', hGl⟩ := exists_weak_subseq μ (p := ENNReal.ofReal (bp β))
    (ENNReal.one_lt_ofReal.2 (bp_gt_one D.hβ)) ENNReal.ofReal_ne_top posL hnorm
  have hposL0 : ∀ n, 0 ≤ᵐ[μ] posL n := fun n => by
    filter_upwards [hposL_ae n] with z hz
    rw [hz]; exact hpn0 n z
  have hGl0 : 0 ≤ᵐ[μ] Gl := ae_nonneg_of_weak (p := ENNReal.ofReal (bp β)) (ENNReal.ofReal β)
    (μ := μ) (g := fun n => posL (k' n)) (v := Gl) hGl (fun n => hposL0 _)
  -- the test functions against `D_pH(Du,0)`
  have hΨ : ∀ φ : C1PeriodicTest d,
      MemLp (fun z => φ.toCylinder z • Gz z) (ENNReal.ofReal α.conjExponent) μ := fun φ => by
    obtain ⟨K, hK⟩ := exists_ae_bound_of_memLp_top (φ.toCylinder_memLp_top T)
    refine MemLp.mono' (hGz.norm.const_mul K)
      ((φ.toCylinder_memLp_top T).aestronglyMeasurable.smul hGz.aestronglyMeasurable) ?_
    filter_upwards [hK] with z hz
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  have mulφ : ∀ (φ : C1PeriodicTest d) {f : Q d → ℝ}, Integrable f μ →
      Integrable (fun z => f z * φ.toCylinder z) μ := fun φ f hf => by
    obtain ⟨K, hK⟩ := exists_ae_bound_of_memLp_top (φ.toCylinder_memLp_top T)
    exact (hf.bdd_mul (φ.toCylinder_memLp_top T).aestronglyMeasurable hK).congr
      (Eventually.of_forall fun z => mul_comm _ _)
  -- the sequence `N_ε` and its limit `N = g - H(Du,0)`
  set Nn : ℕ → Q d → ℝ := fun n z => pn (k' n) z - Hf z -
    inner ℝ (Gz z) (dx (un (L.k (k' n))) z - L.grad z) with hNn
  set N : Q d → ℝ := fun z => Gl z - Hf z with hN
  have hGlint : Integrable Gl μ := (Lp.memLp Gl).integrable hq1
  have hNi : Integrable N μ := hGlint.sub hHint
  have hinner_int : ∀ n, Integrable (fun z => inner ℝ (Gz z) (dx (un (L.k n)) z - L.grad z)) μ :=
    fun n => integrable_inner_of_memLp hGz ((memLp_dx_alpha D _).sub hgm) D.hα
  have hNni : ∀ n, Integrable (Nn n) μ := fun n =>
    (((hpm _).integrable hq1).sub hHint).sub (hinner_int _)
  have hnn : ∀ n, ∀ᵐ z ∂μ, 0 ≤ dt (un (L.k (k' n))) z + Nn n z := fun n =>
    Eventually.of_forall fun z => by
      have := le_max_left (hn (k' n) z) 0
      simp only [hNn, hhn, hpn] at this ⊢
      linarith
  have h2 : ∀ φ : C1PeriodicTest d, Tendsto (fun n => ∫ z, Nn n z * φ.toCylinder z ∂μ) atTop
      (𝓝 (∫ z, N z * φ.toCylinder z ∂μ)) := by
    intro φ
    have hφm : MemLp φ.toCylinder (ENNReal.ofReal β) μ :=
      (φ.toCylinder_memLp_top T).mono_exponent le_top
    have t1 := tendsto_pairing_of_weak (p := ENNReal.ofReal (bp β)) (q := ENNReal.ofReal β)
      (g := fun n => posL (k' n)) (v := Gl) hGl hφm
    have t1' : Tendsto (fun n => ∫ z, pn (k' n) z * φ.toCylinder z ∂μ) atTop
        (𝓝 (∫ z, Gl z * φ.toCylinder z ∂μ)) :=
      t1.congr (fun n => integral_congr_ae (by
        filter_upwards [hposL_ae (k' n)] with z hz
        rw [hz]))
    have t2 := tendsto_inner_pairing_of_weak (p := ENNReal.ofReal α)
      (q := ENNReal.ofReal α.conjExponent) (g := fun n => dxL D (un (L.k (k' n))))
      (v := L.grad) (fun ℓ => (L.gradient_weak ℓ).comp hk'.tendsto_atTop) (hΨ φ)
    have t2' : Tendsto (fun n => ∫ z, inner ℝ (dx (un (L.k (k' n))) z) (φ.toCylinder z • Gz z) ∂μ)
        atTop (𝓝 (∫ z, inner ℝ (L.grad z) (φ.toCylinder z • Gz z) ∂μ)) :=
      t2.congr (fun n => integral_congr_ae (by
        filter_upwards [dxL_ae D (un (L.k (k' n)))] with z hz
        rw [hz]))
    have hI1 : ∀ n, Integrable (fun z => pn (k' n) z * φ.toCylinder z) μ := fun n =>
      mulφ φ ((hpm _).integrable hq1)
    have hI2 : Integrable (fun z => Hf z * φ.toCylinder z) μ := mulφ φ hHint
    have hI3 : ∀ n, Integrable (fun z => inner ℝ (dx (un (L.k (k' n))) z)
        (φ.toCylinder z • Gz z)) μ := fun n =>
      (integrable_inner_of_memLp (hΨ φ) (memLp_dx_alpha D _) D.hα).congr
        (Eventually.of_forall fun z => real_inner_comm _ _)
    have hI4 : Integrable (fun z => inner ℝ (L.grad z) (φ.toCylinder z • Gz z)) μ :=
      (integrable_inner_of_memLp (hΨ φ) hgm D.hα).congr
        (Eventually.of_forall fun z => real_inner_comm _ _)
    have key : ∀ n, ∫ z, Nn n z * φ.toCylinder z ∂μ =
        ((∫ z, pn (k' n) z * φ.toCylinder z ∂μ) - ∫ z, Hf z * φ.toCylinder z ∂μ) -
        ((∫ z, inner ℝ (dx (un (L.k (k' n))) z) (φ.toCylinder z • Gz z) ∂μ) -
          ∫ z, inner ℝ (L.grad z) (φ.toCylinder z • Gz z) ∂μ) := fun n => by
      have j1 : Integrable (fun z => pn (k' n) z * φ.toCylinder z - Hf z * φ.toCylinder z) μ :=
        (hI1 n).sub hI2
      have j2 : Integrable (fun z => inner ℝ (dx (un (L.k (k' n))) z) (φ.toCylinder z • Gz z) -
          inner ℝ (L.grad z) (φ.toCylinder z • Gz z)) μ := (hI3 n).sub hI4
      rw [← integral_sub (hI1 n) hI2, ← integral_sub (hI3 n) hI4, ← integral_sub j1 j2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hNn, inner_smul_right, inner_sub_right]
      rw [real_inner_comm (dx (un (L.k (k' n))) z) (Gz z), real_inner_comm (L.grad z) (Gz z)]
      ring
    have hlimeq : ∫ z, N z * φ.toCylinder z ∂μ =
        ((∫ z, Gl z * φ.toCylinder z ∂μ) - ∫ z, Hf z * φ.toCylinder z ∂μ) -
        ((∫ z, inner ℝ (L.grad z) (φ.toCylinder z • Gz z) ∂μ) -
          ∫ z, inner ℝ (L.grad z) (φ.toCylinder z • Gz z) ∂μ) := by
      rw [sub_self, sub_zero, ← integral_sub (mulφ φ hGlint) hI2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hN]
      ring
    rw [hlimeq]
    exact (((t1'.sub (tendsto_const_nhds (x := ∫ z, Hf z * φ.toCylinder z ∂μ))).sub
      (t2'.sub (tendsto_const_nhds (x := ∫ z, inner ℝ (L.grad z) (φ.toCylinder z • Gz z) ∂μ)))).congr
      (fun n => (key n).symm))
  -- the domination `-τ + H(Du,0) dz ≤ g dz`
  have hdom0 := time_domination_of_limit D.hT L.τ L.bv.2.2.2.1
    (fun φ hφ => (L.bv.2.2.2.2.1 φ hφ).1) N hNi (fun n => dt (un (L.k (k' n)))) Nn
    (fun n => integrable_dt D _) hNni hnn
    (fun φ hφ => (L.time_tests φ hφ).comp hk'.tendsto_atTop) h2
  have hdom : (-L.τ + μ.withDensityᵥ Hf) ≤ μ.withDensityᵥ Gl := by
    rw [VectorMeasure.le_iff]
    intro A hA
    have h := (VectorMeasure.le_iff.1 hdom0) A hA
    have hsub : μ.withDensityᵥ N = μ.withDensityᵥ Gl - μ.withDensityᵥ Hf :=
      withDensityᵥ_sub' hGlint hHint
    rw [hsub] at h
    simp only [VectorMeasure.coe_zero, Pi.zero_apply, VectorMeasure.coe_add, Pi.add_apply,
      VectorMeasure.coe_sub, Pi.sub_apply, VectorMeasure.coe_neg, Pi.neg_apply] at h ⊢
    linarith
  obtain ⟨h, hh, hmem, hpos⟩ := positive_density_of_domination hq1
    (-L.τ + μ.withDensityᵥ Hf) (Gl : Q d → ℝ) (Lp.memLp Gl) hGl0 hdom
  exact ⟨h, hh.mono fun z hz => hz.1, hmem, hpos⟩

end Fifth

end

end Papers.GomesUcer2026
