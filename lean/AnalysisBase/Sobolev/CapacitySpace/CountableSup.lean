/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.SobolevLines
import AnalysisBase.Sobolev.SobolevInequalitiesC1
import AnalysisBase.Lp.Mollification
import AnalysisBase.Lp.MollifierSequence
import AnalysisBase.Lp.DualitySigmaFinite
import AnalysisBase.Sobolev.CapacitySpace.Basic
import AnalysisBase.Sobolev.CapacitySpace.Lattice

/-!
# Countable suprema

Third part of `AnalysisBase.Sobolev.CapacitySpace`: closure of $K^p$ under countable suprema
with $L^p$-dominated gradients (Theorem 4.13(iii)).
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter Function ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Topology Convolution

namespace AnalysisBase.Sobolev

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Section 4: Countable suprema in $K^p$ (Theorem 4.13(iii)) -/

private lemma ae_nonneg_of_forall_integral_c1_nonneg {n : ℕ} {u : Euc n → ℝ}
    (hu_loc : LocallyIntegrable u volume)
    (hpos : ∀ φ : Euc n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x, u x * φ x) :
    ∀ᵐ x ∂volume, 0 ≤ u x := by
  suffices hball : ∀ k : ℕ, ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Euc n) ((k : ℝ) + 1))),
      0 ≤ u x by
    have hcov : (⋃ k : ℕ, Metric.ball (0 : Euc n) ((k : ℝ) + 1)) = univ := by
      ext x; simp only [mem_iUnion, mem_ball_zero_iff, mem_univ, iff_true]
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      exact ⟨k, by linarith⟩
    have hnull : ∀ k : ℕ, volume (Metric.ball (0 : Euc n) ((k : ℝ) + 1) ∩ {x | ¬ 0 ≤ u x}) = 0 := by
      intro k
      have hk := hball k
      rw [ae_restrict_iff' isOpen_ball.measurableSet, ae_iff] at hk
      convert hk using 2
      ext x; simp [not_imp]
    rw [ae_iff]
    have hsub : {x | ¬ 0 ≤ u x} ⊆ ⋃ k : ℕ, Metric.ball (0 : Euc n) ((k : ℝ) + 1) ∩ {x | ¬ 0 ≤ u
        x} := by
      intro x hx
      have : x ∈ ⋃ k : ℕ, Metric.ball (0 : Euc n) ((k : ℝ) + 1) := by rw [hcov]; trivial
      rcases mem_iUnion.mp this with ⟨k, hxk⟩
      exact mem_iUnion.mpr ⟨k, hxk, hx⟩
    exact measure_mono_null hsub (measure_iUnion_null hnull)
  intro k
  let R : ℝ := (k : ℝ) + 1
  let B : Set (Euc n) := Metric.ball (0 : Euc n) (R + 1)
  let uB : Euc n → ℝ := B.indicator u
  have huB_int : Integrable uB volume := by
    rw [integrable_indicator_iff isOpen_ball.measurableSet]
    exact (hu_loc.integrableOn_isCompact (isCompact_closedBall (0 : Euc n) (R + 1))).mono_set
      ball_subset_closedBall
  have huB_mem : MemLp uB 1 volume := memLp_one_iff_integrable.mpr huB_int
  obtain ⟨hρ_sm, hρ_supp, hρ_int, hρ_nn⟩ := capStdMollifier_props n
  let ρ : ℕ → Euc n → ℝ := fun m => (capStdBump n m).normed volume
  obtain ⟨h_sm, _, _, h_tend⟩ :=
    AnalysisBase.Lp.mollifier_tendsto_lp (le_refl 1) (by simp) hρ_sm hρ_supp hρ_int hρ_nn huB_mem
  have hconv_nn : ∀ m : ℕ, ∀ x ∈ Metric.ball (0 : Euc n) R,
      0 ≤ (ρ m ⋆[lsmul ℝ ℝ, volume] uB) x := by
    intro m x hx
    have heq : (ρ m ⋆[lsmul ℝ ℝ, volume] uB) x = ∫ y, u y * ρ m (x - y) := by
      rw [convolution_def]
      have hchg := integral_sub_left_eq_self
        (fun t => ρ m t * uB (x - t)) (volume : Measure (Euc n)) x
      rw [show (∫ t, (lsmul ℝ ℝ) (ρ m t) (uB (x - t))) = ∫ t, ρ m t * uB (x - t) by rfl,
        ← hchg]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ B
      · simp [uB, hy, mul_comm]
      · have hzero : ρ m (x - y) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hmem
          have hle := hρ_supp m hmem
          rw [mem_closedBall_zero_iff] at hle
          have hx_lt : ‖x‖ < R := by simpa [mem_ball_zero_iff] using hx
          have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          have hy_lt : ‖y‖ < R + 1 := by
            calc ‖y‖ = ‖x - (x - y)‖ := by abel_nf
              _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
              _ < R + 1 := by linarith
          exact hy (by simpa [B, mem_ball_zero_iff] using hy_lt)
        simp [uB, hy, hzero]
    rw [heq]
    have hφ_cd : ContDiff ℝ 1 (fun y => ρ m (x - y)) :=
      ((hρ_sm m).of_le (by simp)).comp (contDiff_const.sub contDiff_id)
    have hφ_supp : HasCompactSupport (fun y => ρ m (x - y)) := by
      refine (isCompact_closedBall x (capStdBump n m).rOut).of_isClosed_subset
        (isClosed_tsupport _) ?_
      refine closure_minimal ?_ isClosed_closedBall
      intro z hz
      have hz' : x - z ∈ Function.support (ρ m) := hz
      rw [(capStdBump n m).support_normed_eq, mem_ball_zero_iff] at hz'
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact hz'.le
    exact hpos _ hφ_cd hφ_supp fun y => hρ_nn m (x - y)
  have h_tend_tm : TendstoInMeasure volume
      (fun m => ρ m ⋆[lsmul ℝ ℝ, volume] uB) atTop uB :=
    tendstoInMeasure_of_tendsto_eLpNorm (by simp : (1 : ℝ≥0∞) ≠ 0) h_tend
  obtain ⟨ns, _, hns_ae⟩ := h_tend_tm.exists_seq_tendsto_ae
  rw [ae_restrict_iff' isOpen_ball.measurableSet]
  filter_upwards [hns_ae] with x hx hxR
  have hxB : x ∈ B := by rw [mem_ball_zero_iff] at hxR ⊢; linarith
  have hnn : 0 ≤ uB x := ge_of_tendsto' hx fun m => hconv_nn (ns m) x hxR
  simpa [uB, hxB] using hnn

/-- Weighted `L¹(h · dx)` Hahn–Banach + `L¹`-duality helper for one coordinate weak derivative. -/
private lemma exists_weighted_weakDeriv {n : ℕ} {fSup hPos : Euc n → ℝ}
    (hfSup_loc : LocallyIntegrable fSup volume)
    (hhPos_loc : LocallyIntegrable hPos volume)
    (hhPos_nn : ∀ x, 0 ≤ hPos x)
    (hhPos_aem : AEStronglyMeasurable hPos volume)
    (i : Fin n)
    (hbound : ∀ φ : Euc n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      |∫ x, fSup x * fderiv ℝ φ x (EuclideanSpace.single i 1)| ≤
        ∫ x, |φ x| ∂(volume.withDensity fun x => ENNReal.ofReal (hPos x))) :
    ∃ w : Euc n → ℝ, Measurable w ∧
      (∀ᵐ x ∂(volume.withDensity fun x => ENNReal.ofReal (hPos x)), |w x| ≤ 1) ∧
      ∀ φ : Euc n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, fSup x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x, (hPos x * w x) * φ x := by
  let ν : Measure (Euc n) := volume.withDensity (fun x => ENNReal.ofReal (hPos x))
  have hhPos_e : AEMeasurable (fun x => ENNReal.ofReal (hPos x)) volume :=
    hhPos_aem.aemeasurable.ennreal_ofReal
  have hν_sigma : SigmaFinite ν := by
    refine ⟨⟨{
      set := fun k => Metric.ball (0 : Euc n) ((k : ℝ) + 1)
      set_mem := fun _ => trivial
      finite := fun k => by
        rw [withDensity_apply _ isOpen_ball.measurableSet]
        have hint : IntegrableOn hPos (Metric.ball (0 : Euc n) ((k : ℝ) + 1)) volume :=
          (hhPos_loc.integrableOn_isCompact (isCompact_closedBall (0 : Euc n) ((k : ℝ) +
              1))).mono_set
            ball_subset_closedBall
        have hlt := hint.2
        rw [HasFiniteIntegral] at hlt
        have heq : (∫⁻ x in Metric.ball (0 : Euc n) ((k : ℝ) + 1), ENNReal.ofReal (hPos x)) =
            ∫⁻ x in Metric.ball (0 : Euc n) ((k : ℝ) + 1), ‖hPos x‖ₑ :=
          setLIntegral_congr_fun isOpen_ball.measurableSet fun x _ =>
            (Real.enorm_eq_ofReal (hhPos_nn x)).symm
        rwa [heq]
      spanning := by
        ext x; simp only [mem_iUnion, mem_ball_zero_iff, mem_univ, iff_true]
        obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
        exact ⟨k, by linarith⟩ }⟩⟩
  have hφ_mem : ∀ φ : Euc n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → MemLp φ 1 ν := by
    intro φ hφ hφ_supp
    rw [memLp_one_iff_integrable]
    have hnn_aem : AEMeasurable (fun x => Real.toNNReal (hPos x)) volume :=
      hhPos_aem.aemeasurable.real_toNNReal
    change Integrable φ (volume.withDensity (fun x => ((Real.toNNReal (hPos x) : ℝ≥0) : ℝ≥0∞)))
    rw [integrable_withDensity_iff_integrable_smul₀ hnn_aem]
    have h1 := hhPos_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφ_supp
    refine h1.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hhPos_nn x), smul_eq_mul]
  let S : Submodule ℝ (Lp ℝ 1 ν) :=
    { carrier := {u | ∃ (φ : Euc n → ℝ) (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ),
        u = (hφ_mem φ hφ hφs).toLp φ}
      add_mem' := by
        rintro _ _ ⟨φ₁, h1, hs1, rfl⟩ ⟨φ₂, h2, hs2, rfl⟩
        refine ⟨fun x => φ₁ x + φ₂ x, h1.add h2, hs1.add hs2, ?_⟩
        apply Lp.ext
        filter_upwards [Lp.coeFn_add ((hφ_mem φ₁ h1 hs1).toLp φ₁) ((hφ_mem φ₂ h2 hs2).toLp φ₂),
          (hφ_mem φ₁ h1 hs1).coeFn_toLp, (hφ_mem φ₂ h2 hs2).coeFn_toLp,
          (hφ_mem _ (h1.add h2) (hs1.add hs2)).coeFn_toLp] with x hadd h1x h2x h12x
        rw [hadd, Pi.add_apply, h1x, h2x, h12x]
      zero_mem' := by
        refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_⟩
        apply Lp.ext
        filter_upwards [Lp.coeFn_zero ℝ 1 ν,
          (hφ_mem 0 contDiff_const HasCompactSupport.zero).coeFn_toLp] with x h0 h0'
        rw [h0, h0']
      smul_mem' := by
        rintro c _ ⟨φ, h1, hs1, rfl⟩
        refine ⟨fun x => c * φ x, contDiff_const.mul h1, hs1.mul_left, ?_⟩
        apply Lp.ext
        filter_upwards [Lp.coeFn_smul c ((hφ_mem φ h1 hs1).toLp φ),
          (hφ_mem φ h1 hs1).coeFn_toLp,
          (hφ_mem _ (contDiff_const.mul h1) hs1.mul_left).coeFn_toLp] with x hsm h1x hcx
        rw [hsm, Pi.smul_apply, smul_eq_mul, h1x, hcx] }
  have hnorm_eq : ∀ (φ : Euc n → ℝ) (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ),
      ‖(hφ_mem φ hφ hφs).toLp φ‖ = ∫ x, |φ x| ∂ν := by
    intro φ hφ hφs
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [(hφ_mem φ hφ hφs).coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs]
  have hwd : ∀ (φ₁ φ₂ : Euc n → ℝ) (h1 : ContDiff ℝ 1 φ₁) (hs1 : HasCompactSupport φ₁)
      (h2 : ContDiff ℝ 1 φ₂) (hs2 : HasCompactSupport φ₂),
      (hφ_mem φ₁ h1 hs1).toLp φ₁ = (hφ_mem φ₂ h2 hs2).toLp φ₂ →
      (-∫ x, fSup x * fderiv ℝ φ₁ x (EuclideanSpace.single i 1)) =
        (-∫ x, fSup x * fderiv ℝ φ₂ x (EuclideanSpace.single i 1)) := by
    intro φ₁ φ₂ h1 hs1 h2 hs2 heq
    have hdiff0 : (hφ_mem (fun x => φ₁ x - φ₂ x) (h1.sub h2) (hs1.sub hs2)).toLp
        (fun x => φ₁ x - φ₂ x) = 0 := by
      apply Lp.ext
      filter_upwards [(hφ_mem _ (h1.sub h2) (hs1.sub hs2)).coeFn_toLp,
        (hφ_mem φ₁ h1 hs1).coeFn_toLp, (hφ_mem φ₂ h2 hs2).coeFn_toLp,
        Lp.coeFn_zero ℝ 1 ν] with x hsub h1x h2x h0
      rw [hsub, h0, Pi.zero_apply, ← h1x, ← h2x, heq, sub_self]
    have hbd := hbound (fun x => φ₁ x - φ₂ x) (h1.sub h2) (hs1.sub hs2)
    rw [← hnorm_eq _ (h1.sub h2) (hs1.sub hs2), hdiff0, norm_zero] at hbd
    have hzero : (∫ x, fSup x * fderiv ℝ (fun y => φ₁ y - φ₂ y) x (EuclideanSpace.single i 1)) =
        0 :=
      abs_nonpos_iff.mp hbd
    have hfd_sub : ∀ x, fderiv ℝ (fun y => φ₁ y - φ₂ y) x (EuclideanSpace.single i 1) =
        fderiv ℝ φ₁ x (EuclideanSpace.single i 1) - fderiv ℝ φ₂ x (EuclideanSpace.single i 1) := by
      intro x
      have h3 : HasFDerivAt (fun y => φ₁ y - φ₂ y) (fderiv ℝ φ₁ x - fderiv ℝ φ₂ x) x :=
        ((h1.differentiable one_ne_zero) x).hasFDerivAt.sub
          ((h2.differentiable one_ne_zero) x).hasFDerivAt
      rw [h3.fderiv]; simp
    have hint1 := integrable_mul_fderiv_apply hfSup_loc h1 hs1 (EuclideanSpace.single i 1)
    have hint2 := integrable_mul_fderiv_apply hfSup_loc h2 hs2 (EuclideanSpace.single i 1)
    simp_rw [hfd_sub, mul_sub] at hzero
    rw [integral_sub hint1 hint2] at hzero
    linarith
  let L₀_fun : S → ℝ := fun u =>
    let φ := Classical.choose u.2
    (-(∫ x, fSup x * fderiv ℝ φ x (EuclideanSpace.single i 1)))
  have hL₀_apply : ∀ (φ : Euc n → ℝ) (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ),
      L₀_fun ⟨(hφ_mem φ hφ hφs).toLp φ, ⟨φ, hφ, hφs, rfl⟩⟩ =
        -∫ x, fSup x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    intro φ hφ hφs
    dsimp only [L₀_fun]
    set u : S := ⟨(hφ_mem φ hφ hφs).toLp φ, ⟨φ, hφ, hφs, rfl⟩⟩
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec u.2
    exact hwd _ φ h1 h2 hφ hφs h3.symm
  let L₀_lin : S →ₗ[ℝ] ℝ :=
    { toFun := L₀_fun
      map_add' := by
        rintro ⟨_, φ₁, h1, hs1, rfl⟩ ⟨_, φ₂, h2, hs2, rfl⟩
        have hadd_eq : (⟨(hφ_mem φ₁ h1 hs1).toLp φ₁, ⟨φ₁, h1, hs1, rfl⟩⟩ : S) +
            ⟨(hφ_mem φ₂ h2 hs2).toLp φ₂, ⟨φ₂, h2, hs2, rfl⟩⟩ =
            ⟨(hφ_mem (fun x => φ₁ x + φ₂ x) (h1.add h2) (hs1.add hs2)).toLp
              (fun x => φ₁ x + φ₂ x), ⟨_, h1.add h2, hs1.add hs2, rfl⟩⟩ := by
          apply Subtype.ext; apply Lp.ext
          change ((hφ_mem φ₁ h1 hs1).toLp φ₁ + (hφ_mem φ₂ h2 hs2).toLp φ₂ : Lp ℝ 1 ν) =ᵐ[ν] _
          filter_upwards [Lp.coeFn_add ((hφ_mem φ₁ h1 hs1).toLp φ₁) ((hφ_mem φ₂ h2 hs2).toLp φ₂),
            (hφ_mem φ₁ h1 hs1).coeFn_toLp, (hφ_mem φ₂ h2 hs2).coeFn_toLp,
            (hφ_mem _ (h1.add h2) (hs1.add hs2)).coeFn_toLp] with x ha h1x h2x h12x
          rw [ha, Pi.add_apply, h1x, h2x, h12x]
        rw [hadd_eq, hL₀_apply _ (h1.add h2) (hs1.add hs2), hL₀_apply _ h1 hs1, hL₀_apply _ h2 hs2]
        have hfd_add : ∀ x, fderiv ℝ (fun y => φ₁ y + φ₂ y) x (EuclideanSpace.single i 1) =
            fderiv ℝ φ₁ x (EuclideanSpace.single i 1) + fderiv ℝ φ₂ x (EuclideanSpace.single i 1) :=
                by
          intro x
          have h3 : HasFDerivAt (fun y => φ₁ y + φ₂ y) (fderiv ℝ φ₁ x + fderiv ℝ φ₂ x) x :=
            ((h1.differentiable one_ne_zero) x).hasFDerivAt.add
              ((h2.differentiable one_ne_zero) x).hasFDerivAt
          rw [h3.fderiv]; simp
        have hint1 := integrable_mul_fderiv_apply hfSup_loc h1 hs1 (EuclideanSpace.single i 1)
        have hint2 := integrable_mul_fderiv_apply hfSup_loc h2 hs2 (EuclideanSpace.single i 1)
        simp_rw [hfd_add, mul_add]
        rw [integral_add hint1 hint2]; ring
      map_smul' := by
        rintro c ⟨_, φ, h1, hs1, rfl⟩
        have hsm_eq : c • (⟨(hφ_mem φ h1 hs1).toLp φ, ⟨φ, h1, hs1, rfl⟩⟩ : S) =
            ⟨(hφ_mem (fun x => c * φ x) (contDiff_const.mul h1) hs1.mul_left).toLp
              (fun x => c * φ x), ⟨_, contDiff_const.mul h1, hs1.mul_left, rfl⟩⟩ := by
          apply Subtype.ext; apply Lp.ext
          change (c • (hφ_mem φ h1 hs1).toLp φ : Lp ℝ 1 ν) =ᵐ[ν] _
          filter_upwards [Lp.coeFn_smul c ((hφ_mem φ h1 hs1).toLp φ),
            (hφ_mem φ h1 hs1).coeFn_toLp,
            (hφ_mem _ (contDiff_const.mul h1) hs1.mul_left).coeFn_toLp] with x hsm h1x hcx
          rw [hsm, Pi.smul_apply, smul_eq_mul, h1x, hcx]
        rw [hsm_eq, hL₀_apply _ (contDiff_const.mul h1) hs1.mul_left, hL₀_apply _ h1 hs1]
        have hfd_sm : ∀ x, fderiv ℝ (fun y => c * φ y) x (EuclideanSpace.single i 1) =
            c * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
          intro x
          have h3 : HasFDerivAt (fun y => c * φ y) (c • fderiv ℝ φ x) x :=
            ((h1.differentiable one_ne_zero) x).hasFDerivAt.const_mul c
          rw [h3.fderiv]; simp
        simp_rw [hfd_sm, show ∀ x, fSup x * (c * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
          c * (fSup x * fderiv ℝ φ x (EuclideanSpace.single i 1)) by intro x; ring,
          integral_const_mul]
        simp [smul_eq_mul] }
  let L₀ : S →L[ℝ] ℝ := L₀_lin.mkContinuous 1 fun u => by
    rcases u with ⟨_, φ, hφ, hφs, rfl⟩
    rw [one_mul]
    change |L₀_fun _| ≤ ‖(hφ_mem φ hφ hφs).toLp φ‖
    rw [hL₀_apply _ hφ hφs, abs_neg, hnorm_eq φ hφ hφs]
    exact hbound φ hφ hφs
  have hL₀_norm : ‖L₀‖ ≤ 1 := LinearMap.mkContinuous_norm_le L₀_lin zero_le_one _
  obtain ⟨L, hL_ext, hL_norm⟩ := exists_extension_norm_eq S L₀
  obtain ⟨wLp, hw_norm, hw_repr, _⟩ :=
    AnalysisBase.Lp.exists_representer_of_sigmaFinite (μ := ν) (p := 1) (q := ⊤) (by simp) L
  have hw_le1 : ‖wLp‖ ≤ 1 := hw_norm.le.trans (hL_norm.le.trans hL₀_norm)
  have hw_ae : ∀ᵐ x ∂ν, |wLp x| ≤ 1 := by
    have h2 : eLpNorm (wLp : Euc n → ℝ) ⊤ ν ≤ 1 := by
      rw [← Lp.enorm_def, ← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal hw_le1).trans_eq ENNReal.ofReal_one
    have h3 : ∀ᵐ x ∂ν, ‖wLp x‖ₑ ≤ eLpNorm (wLp : Euc n → ℝ) ⊤ ν := by
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable wLp)]
      exact ae_le_eLpNormEssSup
    filter_upwards [h3] with x hx
    have h4 : ‖wLp x‖ₑ ≤ 1 := hx.trans h2
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one] at h4
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h4
  refine ⟨(wLp : Euc n → ℝ), (Lp.stronglyMeasurable wLp).measurable, hw_ae, ?_⟩
  intro φ hφ hφs
  have h1 := hw_repr ((hφ_mem φ hφ hφs).toLp φ)
  have h2 : L ((hφ_mem φ hφ hφs).toLp φ) =
      -∫ x, fSup x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    have htmp := hL_ext ⟨(hφ_mem φ hφ hφs).toLp φ, ⟨φ, hφ, hφs, rfl⟩⟩
    change L ((hφ_mem φ hφ hφs).toLp φ) =
      L₀_fun ⟨(hφ_mem φ hφ hφs).toLp φ, ⟨φ, hφ, hφs, rfl⟩⟩ at htmp
    rw [htmp, hL₀_apply _ hφ hφs]
  rw [h2] at h1
  have h3 : (∫ x, wLp x * (hφ_mem φ hφ hφs).toLp φ x ∂ν) =
      ∫ x, (hPos x * wLp x) * φ x := by
    have hcongr : (∫ x, wLp x * (hφ_mem φ hφ hφs).toLp φ x ∂ν) =
        ∫ x, wLp x * φ x ∂ν :=
      integral_congr_ae ((hφ_mem φ hφ hφs).coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
    rw [hcongr, integral_withDensity_eq_integral_toReal_smul₀ hhPos_e
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hhPos_nn x), smul_eq_mul]
    ring
  rw [h3] at h1
  linarith

private lemma iSup_rpow_of_monotone {a : ℕ → ℝ≥0∞} (hmono : Monotone a) {r : ℝ} (hr : 0 < r) :
    (⨆ l, a l) ^ r = ⨆ l, (a l) ^ r := by
  refine le_antisymm ?_ (iSup_le fun l => ENNReal.rpow_le_rpow (le_iSup a l) hr.le)
  have h1 : Tendsto (fun l => (a l) ^ r) atTop (𝓝 ((⨆ l, a l) ^ r)) :=
    (ENNReal.continuous_rpow_const (y := r)).continuousAt.tendsto.comp (tendsto_atTop_iSup hmono)
  have h2 : Tendsto (fun l => (a l) ^ r) atTop (𝓝 (⨆ l, (a l) ^ r)) :=
    tendsto_atTop_iSup fun i j hij => ENNReal.rpow_le_rpow (hmono hij) hr.le
  exact (tendsto_nhds_unique h1 h2).le

/-- **Theorem 4.13(iii) (Countable suprema in $K^p$)** (Evans–Gariepy, `evansgariepy2015`,
Section 4.7.1, printed p. 173). Let $(f_k, g_k)_{k \in \mathbb{N}}$ be a sequence in
$K^p(\mathbb{R}^n)$ ($1 \le p < n$) and let $h \in L^p(\mathbb{R}^n)$ satisfy
$|g_k| \le h$ a.e. for every $k$. Then $f(x) := \sup_k f_k(x)$ belongs to $K^p(\mathbb{R}^n)$
with weak gradient $g$ satisfying $|g| \le h$ almost everywhere. -/
theorem inCapacitySpace_iSup {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ k, InCapacitySpace p (f k) (g k))
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_mem : MemLp h (ENNReal.ofReal p) volume)
    (hh_bound : ∀ k, ∀ᵐ x ∂volume, ‖g k x‖ ≤ h x) :
    ∃ gSup : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      InCapacitySpace p (fun x => ⨆ k, f k x) gSup ∧
      ∀ᵐ x ∂volume, ‖gSup x‖ ≤ h x := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hpStar_pos : 0 < (n : ℝ) * p / ((n : ℝ) - p) :=
    div_pos (mul_pos (by linarith) hp_pos) (sub_pos.mpr hpn)
  have hpS_ne0 : ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpStar_pos).ne'
  have hpS_ne_top : ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)) ≠ ⊤ := ENNReal.ofReal_ne_top
  -- 1. Build finite partial suprema `F l = max_{k ≤ l} f k` with weak gradients `G l`, `‖G l‖ ≤ h`
  -- a.e.
  have hpart : ∀ l : ℕ, ∃ G : Euc n → Euc n,
      InCapacitySpace p (fun x => (Finset.range (l + 1)).sup' Finset.nonempty_range_add_one
        (fun k => f k x)) G ∧
      ∀ᵐ x ∂volume, ‖G x‖ ≤ h x := by
    intro l
    induction l with
    | zero =>
      refine ⟨g 0, ?_, hh_bound 0⟩
      simpa using hf 0
    | succ l ih =>
      obtain ⟨Gl, hFl, hGl_bd⟩ := ih
      obtain ⟨Gl', hFl', hmax1, hmax2⟩ := inCapacitySpace_max hp hpn hFl (hf (l + 1))
      refine ⟨Gl', ?_, ?_⟩
      · have heq : (fun x => (Finset.range (l + 1 + 1)).sup' Finset.nonempty_range_add_one
            (fun k => f k x)) =
            fun x => max ((Finset.range (l + 1)).sup' Finset.nonempty_range_add_one
              (fun k => f k x)) (f (l + 1) x) := by
          ext x
          refine le_antisymm ?_ ?_
          · refine Finset.sup'_le _ _ fun k hk => ?_
            rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hk) with hlt | rfl
            · exact le_max_of_le_left (Finset.le_sup' (fun j => f j x) (Finset.mem_range.mpr hlt))
            · exact le_max_right _ _
          · refine max_le (Finset.sup'_le _ _ fun k hk => ?_) ?_
            · exact Finset.le_sup' (fun j => f j x)
                (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
            · exact Finset.le_sup' (fun j => f j x) (Finset.mem_range.mpr (Nat.lt_succ_self _))
        rwa [heq]
      · filter_upwards [hGl_bd, hh_bound (l + 1), hmax1, hmax2] with x hx1 hx2 hm1 hm2
        rcases le_total (f (l + 1) x)
            ((Finset.range (l + 1)).sup' Finset.nonempty_range_add_one (fun k => f k x)) with hle |
                hle
        · rw [hm1 hle]; exact hx1
        · rw [hm2 hle]; exact hx2
  choose G hFG hG_bd using hpart
  let F : ℕ → Euc n → ℝ := fun l x =>
    (Finset.range (l + 1)).sup' Finset.nonempty_range_add_one (fun k => f k x)
  have hF_mono : ∀ l₁ l₂, l₁ ≤ l₂ → ∀ x, F l₁ x ≤ F l₂ x := by
    intro l₁ l₂ hle x
    refine Finset.sup'_le _ _ fun k hk => ?_
    exact Finset.le_sup' (fun j => f j x)
      (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.add_le_add_right hle 1)))
  have hF_nn : ∀ l x, 0 ≤ F l x := fun l x => (hFG l).1 x
  -- 2. Uniform `L^{p*}` bound via GNS
  obtain ⟨C, _, hGNS⟩ := inCapacitySpace_gagliardo_nirenberg (n := n) hp hpn
  have hF_eLp : ∀ l : ℕ,
      eLpNorm (F l) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume ≤
        ENNReal.ofReal C * eLpNorm h (ENNReal.ofReal p) volume := by
    intro l
    have h1 := hGNS (hFG l)
    have h2 : eLpNorm (G l) (ENNReal.ofReal p) volume ≤ eLpNorm h (ENNReal.ofReal p) volume := by
      refine eLpNorm_mono_ae (hFG l).2.2.1.aestronglyMeasurable ?_
      filter_upwards [hG_bd l] with x hx
      exact hx.trans (le_abs_self _)
    exact h1.trans (mul_le_mul' le_rfl h2)
  -- 3. Monotone convergence in `ℝ≥0∞`
  let F_e : Euc n → ℝ≥0∞ := fun x => ⨆ l : ℕ, ENNReal.ofReal (F l x)
  have hF_e_lint : (∫⁻ x, (F_e x) ^ ((n : ℝ) * p / ((n : ℝ) - p))) ^
      (1 / ((n : ℝ) * p / ((n : ℝ) - p))) ≤
      ENNReal.ofReal C * eLpNorm h (ENNReal.ofReal p) volume := by
    have h_mct : (∫⁻ x, (F_e x) ^ ((n : ℝ) * p / ((n : ℝ) - p))) =
        ⨆ l : ℕ, ∫⁻ x, (ENNReal.ofReal (F l x)) ^ ((n : ℝ) * p / ((n : ℝ) - p)) := by
      have heq_f : (fun x => (F_e x) ^ ((n : ℝ) * p / ((n : ℝ) - p))) =
          fun x => ⨆ l : ℕ, (ENNReal.ofReal (F l x)) ^ ((n : ℝ) * p / ((n : ℝ) - p)) := by
        ext x
        exact iSup_rpow_of_monotone
          (fun a b hab => ENNReal.ofReal_le_ofReal (hF_mono a b hab x)) hpStar_pos
      rw [heq_f]
      refine lintegral_iSup' (fun l => ?_) ?_
      · exact ((hFG l).2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal.pow_const _)
      · refine ae_of_all _ fun x l₁ l₂ hle =>
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hF_mono l₁ l₂ hle x)) hpStar_pos.le
    rw [h_mct]
    have hmono_int : Monotone
        (fun l : ℕ => ∫⁻ x, (ENNReal.ofReal (F l x)) ^ ((n : ℝ) * p / ((n : ℝ) - p))) :=
      fun a b hab => lintegral_mono fun x =>
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hF_mono a b hab x)) hpStar_pos.le
    rw [iSup_rpow_of_monotone hmono_int (one_div_pos.mpr hpStar_pos)]
    refine iSup_le fun l => ?_
    have hfl := hF_eLp l
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpS_ne0 hpS_ne_top (hFG l).2.1.aestronglyMeasurable,
      ENNReal.toReal_ofReal hpStar_pos.le] at hfl
    have heq_enorm : ∀ x, ‖F l x‖ₑ = ENNReal.ofReal (F l x) := fun x =>
      Real.enorm_eq_ofReal (hF_nn l x)
    have hcongr_l : (∫⁻ x, ENNReal.ofReal (F l x) ^ ((n : ℝ) * p / ((n : ℝ) - p))) =
        ∫⁻ x, ‖F l x‖ₑ ^ ((n : ℝ) * p / ((n : ℝ) - p)) :=
      lintegral_congr fun x => by rw [heq_enorm x]
    rw [hcongr_l]
    exact hfl
  have hF_e_lt_top : ∀ᵐ x ∂volume, F_e x < ⊤ := by
    have hfin_pow : ∫⁻ x, (F_e x) ^ ((n : ℝ) * p / ((n : ℝ) - p)) < ⊤ := by
      have h1 : (∫⁻ x, (F_e x) ^ ((n : ℝ) * p / ((n : ℝ) - p))) ^
          (1 / ((n : ℝ) * p / ((n : ℝ) - p))) < ⊤ :=
        hF_e_lint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh_mem.eLpNorm_lt_top)
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hpStar_pos)] at h1
      exact lt_irrefl ⊤ h1
    have hae_pow := ae_lt_top'
      ((AEMeasurable.iSup fun l => (hFG
          l).2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal).pow_const _)
      hfin_pow.ne
    filter_upwards [hae_pow] with x hx
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hpow_top : (F_e x) ^ ((n : ℝ) * p / ((n : ℝ) - p)) = ⊤ := by
      rw [htop, ENNReal.top_rpow_of_pos hpStar_pos]
    exact lt_irrefl ⊤ (hpow_top ▸ hx)
  let fSup : Euc n → ℝ := fun x => ⨆ k, f k x
  have hF_tend_ae : ∀ᵐ x ∂volume, Tendsto (fun l => F l x) atTop (𝓝 (fSup x)) ∧
      (∀ l, F l x ≤ fSup x) := by
    filter_upwards [hF_e_lt_top] with x hx_fin
    have hbdd : BddAbove (Set.range fun k => f k x) := by
      refine ⟨(F_e x).toReal, ?_⟩
      rintro _ ⟨k, rfl⟩
      have h1 : ENNReal.ofReal (f k x) ≤ F_e x :=
        le_iSup_of_le k (ENNReal.ofReal_le_ofReal
          (Finset.le_sup' (fun j => f j x) (Finset.mem_range.mpr (Nat.lt_succ_self k))))
      exact (ENNReal.ofReal_le_iff_le_toReal hx_fin.ne).mp h1
    have hle_sup : ∀ l, F l x ≤ fSup x := fun l =>
      Finset.sup'_le _ _ fun k _ => le_ciSup hbdd k
    refine ⟨?_, hle_sup⟩
    have hsup_eq : fSup x = ⨆ l : ℕ, F l x := by
      refine le_antisymm ?_ (ciSup_le hle_sup)
      refine ciSup_le fun k => ?_
      have hbddF : BddAbove (Set.range fun l => F l x) :=
        ⟨fSup x, by rintro _ ⟨l, rfl⟩; exact hle_sup l⟩
      exact le_ciSup_of_le hbddF k
        (Finset.le_sup' (fun j => f j x) (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    rw [hsup_eq]
    exact tendsto_atTop_ciSup (fun a b hab => hF_mono a b hab x)
      ⟨fSup x, by rintro _ ⟨l, rfl⟩; exact hle_sup l⟩
  have hfSup_nn : ∀ x, 0 ≤ fSup x := fun x => Real.iSup_nonneg fun k => (hf k).1 x
  have hfSup_ae_eq : ∀ᵐ x ∂volume, ‖fSup x‖ₑ = F_e x := by
    filter_upwards [hF_e_lt_top, hF_tend_ae] with x _ ⟨htend, _⟩
    rw [Real.enorm_eq_ofReal (hfSup_nn x)]
    have h1 : Tendsto (fun l => ENNReal.ofReal (F l x)) atTop (𝓝 (ENNReal.ofReal (fSup x))) :=
      (ENNReal.continuous_ofReal.tendsto (fSup x)).comp htend
    have h2 : Tendsto (fun l => ENNReal.ofReal (F l x)) atTop (𝓝 (F_e x)) :=
      tendsto_atTop_iSup fun a b hab => ENNReal.ofReal_le_ofReal (hF_mono a b hab x)
    exact tendsto_nhds_unique h1 h2
  have hfSup_aem : AEStronglyMeasurable fSup volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun l => (hFG l).2.1.aestronglyMeasurable) (hF_tend_ae.mono fun x hx => hx.1)
  have hfSup_mem : MemLp fSup (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume := by
    change eLpNorm fSup (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume < ⊤
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpS_ne0 hpS_ne_top hfSup_aem,
      ENNReal.toReal_ofReal hpStar_pos.le]
    have hcongr : (∫⁻ x, ‖fSup x‖ₑ ^ ((n : ℝ) * p / ((n : ℝ) - p))) =
        ∫⁻ x, (F_e x) ^ ((n : ℝ) * p / ((n : ℝ) - p)) :=
      lintegral_congr_ae (hfSup_ae_eq.mono fun x hx => by dsimp only; rw [hx])
    rw [hcongr]
    exact hF_e_lint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh_mem.eLpNorm_lt_top)
  -- 4. Weighted measure `ν = hPos · volume` and coordinate weak derivatives via
  -- `exists_weighted_weakDeriv`
  have hh_nn : ∀ᵐ x ∂volume, 0 ≤ h x := (hh_bound 0).mono fun x hx => (norm_nonneg _).trans hx
  let hPos : Euc n → ℝ := fun x => max (h x) 0
  have hhPos_ae : hPos =ᵐ[volume] h := hh_nn.mono fun x hx => max_eq_left hx
  have hhPos_mem : MemLp hPos (ENNReal.ofReal p) volume := hh_mem.ae_eq hhPos_ae.symm
  have hhPos_loc : LocallyIntegrable hPos volume := locallyIntegrable_of_memLp_p hp hhPos_mem
  let ν : Measure (Euc n) := volume.withDensity (fun x => ENNReal.ofReal (hPos x))
  have hbound_test : ∀ (i : Fin n) (φ : Euc n → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      |∫ x, fSup x * fderiv ℝ φ x (EuclideanSpace.single i 1)| ≤ ∫ x, |φ x| ∂ν := by
    intro i φ hφ hφ_supp
    have hcont_dφ : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdom : Integrable (fun x => fSup x * |fderiv ℝ φ x (EuclideanSpace.single i 1)|) volume :=
      (locallyIntegrable_of_memLp_pStar hp hpn hfSup_mem).integrable_smul_right_of_hasCompactSupport
        hcont_dφ.abs (hasCompactSupport_fderiv_apply hφ_supp (EuclideanSpace.single i 1)).abs
    have htend_int : Tendsto
        (fun l => ∫ x, F l x * fderiv ℝ φ x (EuclideanSpace.single i 1))
        atTop (𝓝 (∫ x, fSup x * fderiv ℝ φ x (EuclideanSpace.single i 1))) := by
      refine tendsto_integral_of_dominated_convergence _ (fun l =>
        (hFG l).2.1.aestronglyMeasurable.mul hcont_dφ.aestronglyMeasurable) hdom (fun l => ?_) ?_
      · filter_upwards [hF_tend_ae] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn l x)]
        exact mul_le_mul_of_nonneg_right (hx.2 l) (abs_nonneg _)
      · filter_upwards [hF_tend_ae] with x hx
        exact hx.1.mul_const _
    have hstep_l : ∀ l, |∫ x, F l x * fderiv ℝ φ x (EuclideanSpace.single i 1)| ≤
        ∫ x, |φ x| * hPos x := by
      intro l
      rw [(hFG l).2.2.2 i φ hφ hφ_supp, abs_neg]
      calc |∫ x, G l x i * φ x| ≤ ∫ x, |G l x i * φ x| := abs_integral_le_integral_abs
        _ ≤ ∫ x, |φ x| * hPos x := by
            refine integral_mono_ae ?_ ?_ ?_
            · exact ((locallyIntegrable_of_memLp_p hp
                (memLp_coord (hFG l).2.2.1 i)).integrable_smul_right_of_hasCompactSupport
                hφ.continuous hφ_supp).abs
            · have h1 := hhPos_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous.abs
                hφ_supp.abs
              exact h1.congr (Eventually.of_forall fun x => by simp [smul_eq_mul, mul_comm])
            · filter_upwards [hG_bd l, hhPos_ae] with x hxG hxh
              rw [abs_mul, mul_comm, hxh]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hcoord_le : |G l x i| ≤ ‖G l x‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (G l x) i
              exact hcoord_le.trans hxG
    have hν_eq : (∫ x, |φ x| ∂ν) = ∫ x, |φ x| * hPos x := by
      rw [integral_withDensity_eq_integral_toReal_smul₀
        hhPos_mem.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (le_max_right (h x) 0), smul_eq_mul, mul_comm]
    rw [hν_eq]
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp htend_int)
      (Eventually.of_forall hstep_l)
  have hexist_coord : ∀ i : Fin n, ∃ w : Euc n → ℝ, Measurable w ∧ (∀ᵐ x ∂ν, |w x| ≤ 1) ∧
      ∀ φ : Euc n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, fSup x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x, (hPos x * w x) * φ x :=
    fun i => exists_weighted_weakDeriv (locallyIntegrable_of_memLp_pStar hp hpn hfSup_mem)
      hhPos_loc (fun x => le_max_right _ _) hhPos_mem.aestronglyMeasurable i (hbound_test i)
  choose w hw_meas hw_bd hw_weak using hexist_coord
  let gSup : Euc n → Euc n := fun x => WithLp.toLp 2 (fun i : Fin n => hPos x * w i x)
  have hgSup_weak : HasWeakGradient fSup gSup := fun i φ hφ hφs => by
    simpa [gSup] using hw_weak i φ hφ hφs
  -- 5. Pointwise Euclidean norm bound `∀ᵐ x ∂volume, ‖gSup x‖ ≤ h x`
  have hcoord_dom : ∀ i : Fin n, ∀ᵐ x ∂volume, ‖hPos x * w i x‖ ≤ hPos x := by
    intro i
    set B : Set (Euc n) := {x | ¬ |w i x| ≤ 1}
    have hB_meas : MeasurableSet B := (measurableSet_le (hw_meas i).abs measurable_const).compl
    have hνB : ν B = 0 := ae_iff.mp (hw_bd i)
    rw [withDensity_apply _ hB_meas] at hνB
    have hB_zero : ∀ᵐ x ∂(volume.restrict B), ENNReal.ofReal (hPos x) = 0 :=
      (lintegral_eq_zero_iff'
        (hhPos_mem.aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict)).mp hνB
    rw [ae_restrict_iff' hB_meas] at hB_zero
    filter_upwards [hB_zero] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _)]
    by_cases hmem : x ∈ B
    · have h0 : hPos x = 0 :=
        le_antisymm (ENNReal.ofReal_eq_zero.mp (hx hmem)) (le_max_right _ _)
      simp [h0]
    · exact mul_le_of_le_one_right (le_max_right _ _) (not_not.mp hmem)
  have hcoord_loc : ∀ i : Fin n, LocallyIntegrable (fun x => hPos x * w i x) volume := by
    intro i
    rw [locallyIntegrable_iff]
    intro K hK
    refine (hhPos_loc.integrableOn_isCompact hK).mono'
      ((hhPos_mem.aestronglyMeasurable.mul (hw_meas i).aestronglyMeasurable).restrict) ?_
    exact ae_restrict_of_ae (hcoord_dom i)
  have hgSup_ae_bound_q : ∀ q : Fin n → ℚ,
      ∀ᵐ x ∂volume, inner ℝ (gSup x) (WithLp.toLp 2 (fun i => (q i : ℝ))) ≤
        ‖WithLp.toLp 2 (fun i => (q i : ℝ))‖ * hPos x := by
    intro q
    let v : Euc n := WithLp.toLp 2 (fun i => (q i : ℝ))
    have hinner_loc : LocallyIntegrable (fun x => inner ℝ (gSup x) v) volume := by
      have heq : (fun x => inner ℝ (gSup x) v) =
          fun x => ∑ i : Fin n, v i • (hPos x * w i x) := by
        ext x; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ => ?_
        simp [gSup, smul_eq_mul, mul_comm]
      rw [heq]
      exact locallyIntegrable_finsetSum Finset.univ fun i _ => (hcoord_loc i).smul (v i)
    let u : Euc n → ℝ := fun x => ‖v‖ * hPos x - inner ℝ (gSup x) v
    have hu_loc : LocallyIntegrable u volume := (hhPos_loc.smul ‖v‖).sub hinner_loc
    have hu_pos : ∀ φ : Euc n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
        0 ≤ ∫ x, u x * φ x := by
      intro φ hφ hφs hφ_nn
      have h1_int : Integrable (fun x => (‖v‖ * hPos x) * φ x) volume :=
        (hhPos_loc.smul ‖v‖).integrable_smul_right_of_hasCompactSupport hφ.continuous hφs
      have h2_int : Integrable (fun x => inner ℝ (gSup x) v * φ x) volume :=
        hinner_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφs
      have hsub_eq : (∫ x, u x * φ x) =
          (∫ x, (‖v‖ * hPos x) * φ x) - ∫ x, inner ℝ (gSup x) v * φ x := by
        have he : (fun x => u x * φ x) =
            fun x => (‖v‖ * hPos x) * φ x - inner ℝ (gSup x) v * φ x := by
          ext x; simp [u, sub_mul]
        rw [he, integral_sub h1_int h2_int]
      rw [hsub_eq, sub_nonneg]
      have htend_i : ∀ i : Fin n, Tendsto
          (fun l => ∫ x, G l x i * φ x) atTop (𝓝 (∫ x, gSup x i * φ x)) := by
        intro i
        have heq_l : ∀ l, (∫ x, G l x i * φ x) =
            -∫ x, F l x * fderiv ℝ φ x (EuclideanSpace.single i 1) := fun l => by
          have := (hFG l).2.2.2 i φ hφ hφs; linarith
        have heq_lim : (∫ x, gSup x i * φ x) =
            -∫ x, fSup x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
          have := hgSup_weak i φ hφ hφs; linarith
        simp_rw [heq_l, heq_lim]
        refine Tendsto.neg ?_
        have hdom : Integrable (fun x => fSup x * |fderiv ℝ φ x (EuclideanSpace.single i 1)|)
            volume :=
          (locallyIntegrable_of_memLp_pStar hp hpn
              hfSup_mem).integrable_smul_right_of_hasCompactSupport
            ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).abs
            (hasCompactSupport_fderiv_apply hφs (EuclideanSpace.single i 1)).abs
        refine tendsto_integral_of_dominated_convergence _ (fun l =>
          (hFG l).2.1.aestronglyMeasurable.mul
            ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable)
          hdom (fun l => ?_) ?_
        · filter_upwards [hF_tend_ae] with x hx
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn l x)]
          exact mul_le_mul_of_nonneg_right (hx.2 l) (abs_nonneg _)
        · filter_upwards [hF_tend_ae] with x hx
          exact hx.1.mul_const _
      have htend_inner : Tendsto
          (fun l => ∫ x, inner ℝ (G l x) v * φ x) atTop
          (𝓝 (∫ x, inner ℝ (gSup x) v * φ x)) := by
        have hsum_l : ∀ l, (∫ x, inner ℝ (G l x) v * φ x) =
            ∑ i : Fin n, v i * ∫ x, G l x i * φ x := by
          intro l
          have heq : (fun x => inner ℝ (G l x) v * φ x) =
              fun x => ∑ i : Fin n, v i * (G l x i * φ x) := by
            ext x; rw [PiLp.inner_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by simp; ring
          rw [heq, integral_finsetSum]
          · refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
          · intro i _
            exact ((locallyIntegrable_of_memLp_p hp
              (memLp_coord (hFG l).2.2.1 i)).integrable_smul_right_of_hasCompactSupport
              hφ.continuous hφs).const_mul (v i)
        have hsum_lim : (∫ x, inner ℝ (gSup x) v * φ x) =
            ∑ i : Fin n, v i * ∫ x, gSup x i * φ x := by
          have heq : (fun x => inner ℝ (gSup x) v * φ x) =
              fun x => ∑ i : Fin n, v i * (gSup x i * φ x) := by
            ext x; rw [PiLp.inner_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by simp; ring
          rw [heq, integral_finsetSum]
          · refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
          · intro i _
            exact ((hcoord_loc i).integrable_smul_right_of_hasCompactSupport
              hφ.continuous hφs).const_mul (v i)
        simp_rw [hsum_l, hsum_lim]
        exact tendsto_finsetSum Finset.univ fun i _ => (htend_i i).const_mul (v i)
      refine le_of_tendsto htend_inner (Eventually.of_forall fun l => ?_)
      refine integral_mono_ae ?_ h1_int ?_
      · have hloc_l : LocallyIntegrable (fun x => inner ℝ (G l x) v) volume := by
          have heq : (fun x => inner ℝ (G l x) v) = fun x => ∑ i : Fin n, v i • G l x i := by
            ext x; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ => by
              simp [smul_eq_mul, mul_comm]
          rw [heq]
          exact locallyIntegrable_finsetSum Finset.univ fun i _ =>
            (locallyIntegrable_of_memLp_p hp (memLp_coord (hFG l).2.2.1 i)).smul (v i)
        exact hloc_l.integrable_smul_right_of_hasCompactSupport hφ.continuous hφs
      · filter_upwards [hG_bd l, hhPos_ae] with x hxG hxh
        refine mul_le_mul_of_nonneg_right ?_ (hφ_nn x)
        calc inner ℝ (G l x) v ≤ |inner ℝ (G l x) v| := le_abs_self _
          _ ≤ ‖G l x‖ * ‖v‖ := abs_real_inner_le_norm _ _
          _ ≤ hPos x * ‖v‖ := by
              rw [hxh]; exact mul_le_mul_of_nonneg_right hxG (norm_nonneg _)
          _ = ‖v‖ * hPos x := mul_comm _ _
    filter_upwards [ae_nonneg_of_forall_integral_c1_nonneg hu_loc hu_pos] with x hx
    exact sub_nonneg.mp hx
  have hgSup_ae_bound : ∀ᵐ x ∂volume, ‖gSup x‖ ≤ h x := by
    have hall_q : ∀ᵐ x ∂volume, ∀ q : Fin n → ℚ,
        inner ℝ (gSup x) (WithLp.toLp 2 (fun i => (q i : ℝ))) ≤
          ‖WithLp.toLp 2 (fun i => (q i : ℝ))‖ * hPos x :=
      ae_all_iff.mpr hgSup_ae_bound_q
    filter_upwards [hall_q, hhPos_ae] with x hxq hxh
    have hreal : ∀ v : Euc n, inner ℝ (gSup x) v ≤ ‖v‖ * hPos x := by
      intro v
      have happrox : ∀ m : ℕ, ∃ q : Fin n → ℚ,
          ∀ i : Fin n, |(q i : ℝ) - v i| < ((m : ℝ) + 1)⁻¹ := by
        intro m
        have hi : ∀ i : Fin n, ∃ q : ℚ, |(q : ℝ) - v i| < ((m : ℝ) + 1)⁻¹ := by
          intro i
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
            (sub_lt_self (v i) (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹))
          exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        choose q hq using hi
        exact ⟨q, hq⟩
      choose q hq using happrox
      let vm : ℕ → Euc n := fun m => WithLp.toLp 2 (fun i => (q m i : ℝ))
      have hvm_tend : Tendsto vm atTop (𝓝 v) := by
        have hpi : Tendsto (fun m (i : Fin n) => (q m i : ℝ)) atTop (𝓝 fun i => v i) := by
          rw [tendsto_pi_nhds]
          intro i
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
          refine ⟨N, fun m hm => ?_⟩
          rw [Real.dist_eq]
          calc |(q m i : ℝ) - v i| < ((m : ℝ) + 1)⁻¹ := hq m i
            _ < ε := by
                have hm' : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
                exact (inv_lt_iff_one_lt_mul₀' (by positivity)).mpr
                  (by rw [← div_lt_iff₀ hε, one_div]; linarith)
        have hcont_toLp : Continuous (fun f : Fin n → ℝ => (WithLp.toLp 2 f : Euc n)) :=
          (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
        exact (hcont_toLp.tendsto (fun i => v i)).comp hpi
      have h1 : Tendsto (fun m => inner ℝ (gSup x) (vm m)) atTop (𝓝 (inner ℝ (gSup x) v)) :=
        (continuous_const.inner continuous_id).continuousAt.tendsto.comp hvm_tend
      have h2 : Tendsto (fun m => ‖vm m‖ * hPos x) atTop (𝓝 (‖v‖ * hPos x)) :=
        ((continuous_norm.mul continuous_const).continuousAt.tendsto).comp hvm_tend
      exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun m => hxq (q m))
    have hsq := hreal (gSup x)
    rw [real_inner_self_eq_norm_sq, sq] at hsq
    by_cases h0 : ‖gSup x‖ = 0
    · rw [h0, ← hxh]; exact le_max_right _ _
    · have hpos : 0 < ‖gSup x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hle : ‖gSup x‖ ≤ hPos x := le_of_mul_le_mul_left hsq hpos
      rwa [hxh] at hle
  have hgSup_aem : AEStronglyMeasurable gSup volume := by
    have heq : gSup = fun x => ∑ i : Fin n, (hPos x * w i x) • EuclideanSpace.single i (1 : ℝ) := by
      ext x j; simp [gSup, Pi.single_apply]
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
      (hhPos_mem.aestronglyMeasurable.mul (hw_meas i).aestronglyMeasurable).smul
        aestronglyMeasurable_const
  have hgSup_mem : MemLp gSup (ENNReal.ofReal p) volume :=
    hh_mem.mono' hgSup_aem hgSup_ae_bound
  exact ⟨gSup, ⟨hfSup_nn, hfSup_mem, hgSup_mem, hgSup_weak⟩, hgSup_ae_bound⟩

end
end AnalysisBase.Sobolev
