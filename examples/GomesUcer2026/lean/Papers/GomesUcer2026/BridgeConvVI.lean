/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.CubeTorusCylinderRn
import Papers.GomesUcer2026.BridgeVI
import Papers.GomesUcer2026.BridgeConvBV
import Papers.GomesUcer2026.BridgeConvReg
import Papers.GomesUcer2026.MintyForm
import Papers.GomesUcer2026.Spec.Definitions

/-!
# The variational inequality: from the challenge's `IsVISolution` to `FiniteVI`

The Challenge-to-Lean direction of `BridgeVI.lean`, for the restrictions through the section.
Given `IsVISolution` and `SolutionRegularity` for the data `Data.ofChallenge`:

* a library comparison pair `(ρ, φ)` (`ρ` continuous on the closed cylinder only) is a challenge
  admissible pair `(μ, υ)`: `μ(t,x) = ρ(clamp₀ᵀ t, [x])` is the **extension of `ρ` outside
  `[0,T]`**, continuous and periodic on all of `ℝ × ℝ^d` and equal to `ρ` for `t ∈ [0,T]`;
  `υ` is the challenge test with `chalTest υ = φ` (`exists_chalTest_eq`);
* the integrand `F` of `FiniteVI` is integrable by Hölder (`integrable_F_of_bounds`): the pieces
  `ρ - m ∈ L^β` against `φ_t - H(·,Dφ,ρ) ∈ L^{β'}` (`memLp_hfun`) and `ρ D_pH ∈ L^{α'}`
  (`memLp_kfun`) against `Dφ - Du ∈ L^α`. The challenge's weaker information (measurability and
  integrability of the negative part of its integrand) is therefore not needed for integrability;
* the integrand of the challenge is `F ∘ cylSecIco` on the cell, and each term of the
  inequality is the corresponding term of `FiniteVI`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

open TimeDependentMFGChallenge TimeDependentMFGChallenge.Cylinder
open TimeDependentMFGChallenge.Periodic TimeDependentMFGChallenge.Hamiltonian

variable {d : ℕ}

theorem cubeQ_add_int (x : Fin d → ℝ) (k : Fin d → ℤ) :
    cubeQ d (x + fun i => (k i : ℝ)) = cubeQ d x := by
  funext i
  have h : ((k i : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k i, by simp⟩
  simp only [cubeQ, Pi.add_apply]
  rw [AddCircle.coe_add, h, add_zero]

section Integrability

variable {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)] (D : Data d T α β b g)

include D

/-- **The integrand of `FiniteVI` is integrable** against a density in `L^β` and a gradient in
`L^α`, for a comparison pair with `ρ` continuous on the closed cylinder. -/
theorem integrable_F_of_bounds {ρ : Q d → ℝ} {φ : C1PeriodicTest d} {m : Q d → ℝ}
    {gr : Q d → E d} (hρc : ContinuousOn ρ (closedQ d T))
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hgr : MemLp gr (ENNReal.ofReal α) (cylinderMeasure d T)) :
    Integrable (fun z => (ρ z - m z) *
        (φ.timeDeriv z - D.H z (testGradient φ z) (Real.toNNReal (ρ z))) +
      ρ z * inner ℝ (D.G z (testGradient φ z) (Real.toNNReal (ρ z)))
        (testGradient φ z - gr z)) (cylinderMeasure d T) := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (bp β) := by
    rw [ENNReal.one_le_ofReal]; exact (bp_gt_one D.hβ).le
  have hconj : (ENNReal.ofReal β).HolderConjugate (ENNReal.ofReal (bp β)) := holder_bp D.hβ
  have hh : Integrable (hfun D ρ φ) (cylinderMeasure d T) :=
    (memLp_hfun D hρc).integrable hq1
  have j1 : Integrable (fun z => ρ z * hfun D ρ φ z) (cylinderMeasure d T) :=
    integrable_rho_mul hρc hh
  have j2 : Integrable (fun z => m z * hfun D ρ φ z) (cylinderMeasure d T) :=
    hm.integrable_mul (memLp_hfun D hρc)
  have i3 : Integrable (fun z => inner ℝ (kfun D ρ φ z) (testGradient φ z))
      (cylinderMeasure d T) :=
    integrable_inner_of_memLp (memLp_kfun D hρc)
      ((memLp_top_testGradient φ).mono_exponent le_top) D.hα
  have i4 : Integrable (fun z => inner ℝ (kfun D ρ φ z) (gr z)) (cylinderMeasure d T) :=
    integrable_inner_of_memLp (memLp_kfun D hρc) hgr D.hα
  refine ((j1.sub j2).add (i3.sub i4)).congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, hfun, kfun, inner_smul_left, inner_sub_right,
    conj_trivial]
  ring

end Integrability

/-- **`IsVISolution ⇒ FiniteVI`** for the restrictions through the section, given the bounds
`SolutionRegularity`. -/
theorem finiteVI_of_chal {T : ℝ} (Hc : SpaceTime d → Point d → ℝ → ℝ)
    (DpH : SpaceTime d → Point d → ℝ → Point d) (m₀ uT : Field d)
    (hset : ProblemSetting T Hc DpH m₀ uT) (hmon : HypothesisMonotone T Hc DpH)
    (hpow : HypothesisPowerGrowth T Hc DpH)
    [Fact (1 ≤ ENNReal.ofReal hpow.β)] [Fact (1 ≤ ENNReal.ofReal (gamma hpow.α hpow.β))]
    {m u : STField d} {Du : STGradient d} {ν : SignedMeasure (SpaceTime d)} {u0 uEnd : Field d}
    (hvi : IsVISolution T Hc DpH m₀ uT m u Du ν u0 uEnd)
    (hreg : SolutionRegularity T hpow.α hpow.β m Du ν) :
    FiniteVI T (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).H
      (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).G
      (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).m₀
      (terminalValue (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow))
      (fun w => m (cylSecIco d w)) (fun w => u (cylSecIco d w))
      (fun w => WithLp.toLp 2 (fun i => Du (cylSecIco d w) i)) (signedToTorus d ν)
      (fun x => u0 (cubeSecIco d x)) (fun x => uEnd (cubeSecIco d x)) := by
  set D := Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow with hD
  have hT : 0 < T := hset.horizon_pos
  have hcar : CarriedByCell T ν := hvi.value_bv.timeDeriv_carried
  have hτ := variation_signedToTorus_eq_zero hcar
  have hνeq : signedToCube d (signedToTorus d ν) = ν := signedToCube_signedToTorus hcar
  set τ := signedToTorus d ν with hτdef
  have hm0 : ∀ᵐ z ∂cylMeasure T d, 0 ≤ m z := hvi.density_nonneg
  have hα0 : 0 ≤ hpow.α := by linarith [hpow.hα]
  obtain ⟨hmL, hgL, -, -⟩ := fourBounds_of_chal hα0 hcar hm0 hreg
  have hBV := hasAnisotropicBV_of_chal hT hvi.value_bv
  have htr := hasTimeTraces_of_chal hT hvi.value_bv
  refine ⟨(cylSecIco_integrable_iff (T := T) m).2 hvi.density_integrable,
    (cylSecIco_ae_iff (T := T) (fun z => 0 ≤ m z)).2 hm0, hBV, htr, ?_⟩
  intro ρ φ hρc hρ0 hρm hφT
  obtain ⟨ψ, rfl⟩ := exists_chalTest_eq φ
  -- the extension of `ρ` outside `[0,T]`
  set μ : STField d := fun z => ρ (max 0 (min z.1 T), cubeQ d z.2) with hμ
  have hcl : Continuous (fun z : ℝ × (Fin d → ℝ) =>
      ((max 0 (min z.1 T), cubeQ d z.2) : Q d)) :=
    (continuous_const.max (continuous_fst.min continuous_const)).prodMk
      ((cubeQ_isOpenQuotientMap d).continuous.comp continuous_snd)
  have hmem : ∀ z : ℝ × (Fin d → ℝ), ((max 0 (min z.1 T), cubeQ d z.2) : Q d) ∈ closedQ d T :=
    fun z => ⟨⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩, trivial⟩
  have hμc : Continuous μ := hρc.comp_continuous hcl hmem
  have hμin : ∀ t x, 0 ≤ t → t ≤ T → μ (t, x) = ρ (t, cubeQ d x) := by
    intro t x h0 h1
    simp only [hμ, min_eq_left h1, max_eq_right h0]
  have hμe : ∀ w : Q d, 0 ≤ w.1 → w.1 ≤ T → μ (cylSecIco d w) = ρ w := by
    intro w h0 h1
    rw [cylSecIco_apply, hμin _ _ h0 h1, cubeQ_cubeSecIco]
  have hpair : IsVITestPair T m₀ uT μ ψ := by
    refine ⟨hμc, ?_, ?_, ?_, ?_⟩
    · intro t x k
      simp only [hμ, cubeQ_add_int]
    · intro t x h0 h1
      rw [hμin t x h0 h1]
      exact hρ0 _ ⟨⟨h0, h1⟩, trivial⟩
    · intro x
      rw [hμin 0 x le_rfl hT.le, hρm, hD, Data.ofChallenge_m₀]
      exact periodic_secIco_cubeQ hset.initial_periodic x
    · intro x
      have h1 := hφT (cubeQ d x)
      rw [terminalValue_ofChallenge, periodic_secIco_cubeQ hset.terminal_periodic] at h1
      exact (chalTest_toCylinder_cylQ ψ (T, x)).symm.trans h1
  obtain ⟨hmeas, hneg, himp⟩ := hvi.variational μ ψ hpair
  have hae_t : ∀ᵐ w ∂cylinderMeasure d T, w.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hF := integrable_F_of_bounds D (φ := chalTest ψ) hρc hmL hgL
  intro F
  have hFdef : F = fun z => (ρ z - m (cylSecIco d z)) *
        ((chalTest ψ).timeDeriv z - D.H z (testGradient (chalTest ψ) z) (Real.toNNReal (ρ z))) +
      ρ z * inner ℝ (D.G z (testGradient (chalTest ψ) z) (Real.toNNReal (ρ z)))
        (testGradient (chalTest ψ) z -
          WithLp.toLp 2 (fun i => Du (cylSecIco d z) i)) := rfl
  have hRel : ∀ᵐ w ∂cylinderMeasure d T,
      viIntegrand Hc DpH m Du μ ψ (cylSecIco d w) = F w := by
    filter_upwards [hae_t] with w hw
    have hρw : 0 ≤ ρ w := hρ0 w ⟨⟨hw.1.le, hw.2.le⟩, trivial⟩
    have hμz : μ (cylSecIco d w) = ρ w := hμe w hw.1.le hw.2.le
    have e3 : testGradient (chalTest ψ) w =
        WithLp.toLp 2 (ψ.spaceGradient (cylSecIco d w)) := by
      unfold testGradient
      congr 1
      funext i
      exact chalTest_spaceDeriv ψ i w
    have e5 : testGradient (chalTest ψ) w -
        (WithLp.toLp 2 (fun i => Du (cylSecIco d w) i) : E d) =
        WithLp.toLp 2 (ψ.spaceGradient (cylSecIco d w) - fun i => Du (cylSecIco d w) i) := by
      rw [e3]
      ext i
      simp
    have eH : D.H w (WithLp.toLp 2 (ψ.spaceGradient (cylSecIco d w))) (Real.toNNReal (ρ w)) =
        Hc (cylSecIco d w) (ψ.spaceGradient (cylSecIco d w)) (μ (cylSecIco d w)) := by
      change Hc (cylSecIco d w) _ _ = _
      rw [Real.coe_toNNReal _ hρw, hμz]
    have eG : D.G w (WithLp.toLp 2 (ψ.spaceGradient (cylSecIco d w))) (Real.toNNReal (ρ w)) =
        WithLp.toLp 2 (DpH (cylSecIco d w) (ψ.spaceGradient (cylSecIco d w))
          (μ (cylSecIco d w))) := by
      change WithLp.toLp 2 (DpH (cylSecIco d w) _ _) = _
      rw [Real.coe_toNNReal _ hρw, hμz]
    rw [hFdef]
    simp only [viIntegrand]
    rw [chalTest_timeDeriv, e5, e3, eH, eG, ← dotProduct_eq_inner, hμz]
  have hint : Integrable (viIntegrand Hc DpH m Du μ ψ) (cylMeasure T d) := by
    have h1 : Integrable (fun w => viIntegrand Hc DpH m Du μ ψ (cylSecIco d w))
        (cylinderMeasure d T) := hF.congr (hRel.mono fun w hw => hw.symm)
    exact (cylSecIco_integrable_iff (T := T) (viIntegrand Hc DpH m Du μ ψ)).1 h1
  have ineq := himp hint
  -- `ρ` against `τ`
  have hvarae : ∀ᵐ w ∂τ.variation, w ∈ closedQ d T := by
    filter_upwards [mem_ae_iff.mpr hτ] with w hw
    exact ⟨⟨hw.1.1.le, hw.1.2.le⟩, trivial⟩
  obtain ⟨K, hK⟩ := isCompact_closedQ.exists_bound_of_continuousOn hρc
  have hτρ : τ.Integrable ρ := by
    have h1 : AEStronglyMeasurable ρ (τ.variation.restrict (closedQ d T)) :=
      hρc.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
    rw [Measure.restrict_eq_self_of_ae_mem hvarae] at h1
    exact integrable_of_bounded_signed τ h1 (M := K) (hvarae.mono fun z hz => hK z hz)
  have hρT : Continuous (fun x : UnitAddTorus (Fin d) => ρ (T, x)) :=
    hρc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨⟨hT.le, le_rfl⟩, trivial⟩)
  obtain ⟨KT, hKT⟩ := isCompact_univ.exists_bound_of_continuousOn hρT.continuousOn
  -- the terms of the inequality
  have t1 : (∫ z, viIntegrand Hc DpH m Du μ ψ z ∂cylMeasure T d) =
      ∫ w, F w ∂cylinderMeasure d T := by
    rw [integral_cell_eq (T := T) (viIntegrand Hc DpH m Du μ ψ)]
    exact integral_congr_ae hRel
  have t2 : integralSigned ν μ = ∫ᵛ w, ρ w ∂•τ := by
    obtain ⟨hjp, hjn⟩ := jordan_parts_carried (T := T) τ hτ
    rw [integral_signed_eq_jordan τ hτρ]
    conv_lhs => rw [← hνeq]
    unfold integralSigned signedToCube
    rw [jordan_integral_map τ (measurableEmbedding_cylSecIco d) μ]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [mem_ae_iff.mpr hjp] with w hw
      exact hμe w hw.1.1.le hw.1.2.le
    · refine integral_congr_ae ?_
      filter_upwards [mem_ae_iff.mpr hjn] with w hw
      exact hμe w hw.1.1.le hw.1.2.le
  have t3 : (∫ z, μ z * ψ.timeDeriv z ∂cylMeasure T d) =
      ∫ w, ρ w * (chalTest ψ).timeDeriv w ∂cylinderMeasure d T := by
    rw [integral_cell_eq (T := T) (fun z => μ z * ψ.timeDeriv z)]
    refine integral_congr_ae ?_
    filter_upwards [hae_t] with w hw
    change μ (cylSecIco d w) * ψ.timeDeriv (cylSecIco d w) = _
    rw [hμe w hw.1.le hw.2.le, chalTest_timeDeriv]
  have t4 : (∫ x, m₀ x * (ψ.toFun (0, x) - u0 x) ∂cubeMeasure d) =
      ∫ x, D.m₀ x * ((chalTest ψ).toCylinder (0, x) - u0 (cubeSecIco d x))
        ∂torusMeasure d := by
    rw [← cubeQ_integral (fun x => D.m₀ x * ((chalTest ψ).toCylinder (0, x) -
      u0 (cubeSecIco d x)))]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_cubeIco d)] with x hx
    have h1 : (chalTest ψ).toCylinder (0, cubeQ d x) = ψ.toFun (0, x) :=
      chalTest_toCylinder_cylQ ψ (0, x)
    change _ = m₀ (cubeSecIco d (cubeQ d x)) *
      ((chalTest ψ).toCylinder (0, cubeQ d x) - u0 (cubeSecIco d (cubeQ d x)))
    rw [h1, cubeSecIco_cubeQ_of_mem hx]
  have t5 : (∫ x, μ (T, x) * (uT x - uEnd x) ∂cubeMeasure d) =
      ∫ x, ρ (T, x) * (terminalValue D x - uEnd (cubeSecIco d x)) ∂torusMeasure d := by
    rw [← cubeQ_integral (fun x => ρ (T, x) * (terminalValue D x - uEnd (cubeSecIco d x)))]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_cubeIco d)] with x hx
    have h2 : terminalValue D (cubeQ d x) = uT x := by
      rw [terminalValue_ofChallenge, cubeSecIco_cubeQ_of_mem hx]
    change _ = ρ (T, cubeQ d x) * (terminalValue D (cubeQ d x) -
      uEnd (cubeSecIco d (cubeQ d x)))
    rw [h2, cubeSecIco_cubeQ_of_mem hx, hμin T x hT.le le_rfl]
  refine ⟨hF, hτρ, ?_, ?_, ?_, ?_⟩
  · exact integrable_rho_mul hρc
      (((chalTest ψ).timeDeriv_memLp_top T).integrable (by simp))
  · exact integrable_m₀_mul D ((integrable_test_face (chalTest ψ) 0).sub htr.2.2.1)
  · exact ((integrable_test_face D.uT T).sub htr.2.2.2.1).bdd_mul
      hρT.aestronglyMeasurable (Eventually.of_forall fun x => hKT x (mem_univ x))
  · rw [t1, t2, t3, t4, t5] at ineq
    exact ineq

end

end Papers.GomesUcer2026
