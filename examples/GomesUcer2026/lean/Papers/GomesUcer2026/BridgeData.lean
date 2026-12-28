/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.CubeTorusCylinder
import AnalysisBase.Sobolev.TorusDensity
import Papers.GomesUcer2026.Regularized
import Papers.GomesUcer2026.BulkBound
import Papers.GomesUcer2026.BridgePi
import Papers.GomesUcer2026.Spec.Definitions
import Papers.GomesUcer2026.BridgeMeasurable

/-!
# From the challenge's hypotheses to the proofs' standing data

`Data.ofChallenge` builds the proofs' `Data` on the cylinder `ℝ × 𝕋ᵈ` from the challenge's
`ProblemSetting`, `HypothesisMonotone` and `HypothesisPowerGrowth` on the cube model. Everything
is read through the section `cylSecIco` into `(0,T) × [0,1)^d` (library file
`AnalysisBase/Domains/CubeTorusCylinder.lean`), the momentum through `WithLp.toLp 2`, and the
constant is enlarged (`ofChallengeConstant`) to absorb the change from the supremum norm to the
Euclidean norm and to ensure `1 ≤ C`. This is piece D3 of `docs/proposals/GU-BRIDGE.md`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace Papers.GomesUcer2026

noncomputable section

open TimeDependentMFGChallenge TimeDependentMFGChallenge.Hamiltonian
open TimeDependentMFGChallenge.Cylinder TimeDependentMFGChallenge.Periodic

variable {d : ℕ}

/-- The constant of the proofs' data built from the challenge's hypotheses: the challenge's `C`
multiplied by `max 1 (max √d (√d)^α)` (the norm change) and then raised to at least `1`. -/
def ofChallengeConstant (d : ℕ) (α C : ℝ) : ℝ :=
  max 1 (max 1 (max (Real.sqrt d) (Real.sqrt d ^ α)) * C)

theorem one_le_ofChallengeConstant (d : ℕ) (α C : ℝ) : 1 ≤ ofChallengeConstant d α C :=
  le_max_left _ _

theorem le_ofChallengeConstant {d : ℕ} {α C : ℝ} (hC : 0 < C) :
    C ≤ ofChallengeConstant d α C := by
  refine le_trans ?_ (le_max_right _ _)
  nlinarith [le_max_left (1 : ℝ) (max (Real.sqrt d) (Real.sqrt d ^ α))]

theorem sqrt_mul_le_ofChallengeConstant {d : ℕ} {α C : ℝ} (hC : 0 < C) :
    Real.sqrt d * C ≤ ofChallengeConstant d α C := by
  refine le_trans ?_ (le_max_right _ _)
  exact mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) hC.le

theorem sqrt_rpow_mul_le_ofChallengeConstant {d : ℕ} {α C : ℝ} (hC : 0 < C) :
    Real.sqrt d ^ α * C ≤ ofChallengeConstant d α C := by
  refine le_trans ?_ (le_max_right _ _)
  exact mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) hC.le

/-- The pointwise growth inequalities, after the change of norm and of constant. -/
theorem growth_of_challenge {d : ℕ} {α β C C' Vz m Hz Hp : ℝ} (hC : 0 < C) (hα : 1 < α)
    (hCC' : C ≤ C') (h1' : Real.sqrt d * C ≤ C') (h2' : Real.sqrt d ^ α * C ≤ C')
    (hV : 1 ≤ Vz) (hm : 0 ≤ m) (p : E d) (w : Fin d → ℝ)
    (h1 : Hz ≤ -(m ^ (β - 1)) / C + C * Vz)
    (h2 : ‖w‖ ≤ C * (‖WithLp.ofLp p‖ ^ (α - 1) + m ^ (((α - 1) / α) * (β - 1)) +
      Vz ^ ((α - 1) / α)))
    (h3 : ‖WithLp.ofLp p‖ ^ α / C - C * (m ^ (β - 1) + Vz) ≤ Hp) :
    Hz ≤ -(m ^ (β - 1)) / C' + C' * Vz ∧
    ‖WithLp.toLp 2 w‖ ≤ C' * (‖p‖ ^ (α - 1) + m ^ (((α - 1) / α) * (β - 1)) +
      Vz ^ ((α - 1) / α)) ∧
    ‖p‖ ^ α / C' - C' * (m ^ (β - 1) + Vz) ≤ Hp := by
  have hC' : 0 < C' := lt_of_lt_of_le hC hCC'
  have hmN : 0 ≤ m ^ (β - 1) := Real.rpow_nonneg hm _
  have hV0 : 0 ≤ Vz := by linarith
  have hsq : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · have e1 : m ^ (β - 1) / C' ≤ m ^ (β - 1) / C := div_le_div_of_nonneg_left hmN hC hCC'
    have e3 : C * Vz ≤ C' * Vz := mul_le_mul_of_nonneg_right hCC' hV0
    have e5 : -(m ^ (β - 1)) / C = -(m ^ (β - 1) / C) := neg_div _ _
    have e6 : -(m ^ (β - 1)) / C' = -(m ^ (β - 1) / C') := neg_div _ _
    linarith
  · have hn : ‖WithLp.toLp 2 w‖ ≤ Real.sqrt d * ‖w‖ := by
      have := norm_le_sqrt_mul (WithLp.toLp 2 w)
      simpa using this
    have hbr : 0 ≤ ‖p‖ ^ (α - 1) + m ^ (((α - 1) / α) * (β - 1)) + Vz ^ ((α - 1) / α) := by
      positivity
    have hle : ‖WithLp.ofLp p‖ ^ (α - 1) ≤ ‖p‖ ^ (α - 1) :=
      norm_ofLp_rpow_le p (by linarith)
    have hb2 : C * (‖WithLp.ofLp p‖ ^ (α - 1) + m ^ (((α - 1) / α) * (β - 1)) +
        Vz ^ ((α - 1) / α)) ≤
        C * (‖p‖ ^ (α - 1) + m ^ (((α - 1) / α) * (β - 1)) + Vz ^ ((α - 1) / α)) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      linarith
    calc ‖WithLp.toLp 2 w‖ ≤ Real.sqrt d * ‖w‖ := hn
      _ ≤ Real.sqrt d * (C * (‖p‖ ^ (α - 1) + m ^ (((α - 1) / α) * (β - 1)) +
          Vz ^ ((α - 1) / α))) := mul_le_mul_of_nonneg_left (h2.trans hb2) hsq
      _ = (Real.sqrt d * C) * (‖p‖ ^ (α - 1) + m ^ (((α - 1) / α) * (β - 1)) +
          Vz ^ ((α - 1) / α)) := by ring
      _ ≤ C' * (‖p‖ ^ (α - 1) + m ^ (((α - 1) / α) * (β - 1)) + Vz ^ ((α - 1) / α)) :=
          mul_le_mul_of_nonneg_right h1' hbr
  · have hA := norm_rpow_le p (a := α) (by linarith)
    have hAn : 0 ≤ ‖WithLp.ofLp p‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have e4 : C * (m ^ (β - 1) + Vz) ≤ C' * (m ^ (β - 1) + Vz) :=
      mul_le_mul_of_nonneg_right hCC' (by linarith)
    have hdiv : ‖p‖ ^ α / C' ≤ ‖WithLp.ofLp p‖ ^ α / C := by
      rw [div_le_div_iff₀ hC' hC]
      calc ‖p‖ ^ α * C ≤ (Real.sqrt d ^ α * ‖WithLp.ofLp p‖ ^ α) * C :=
            mul_le_mul_of_nonneg_right hA hC.le
        _ = ‖WithLp.ofLp p‖ ^ α * (Real.sqrt d ^ α * C) := by ring
        _ ≤ ‖WithLp.ofLp p‖ ^ α * C' := mul_le_mul_of_nonneg_left h2' hAn
    linarith

/-- A periodic function on the cube is unchanged by taking fractional parts. -/
theorem isPeriodic_fract {X : Type*} (f : (Fin d → ℝ) → X) (hf : IsPeriodic f) (x : Fin d → ℝ) :
    f (fun i => Int.fract (x i)) = f x := by
  have := hf (fun i => -⌊x i⌋) x
  rw [← this]
  congr 1
  funext i
  rw [Pi.add_apply, Int.cast_neg]
  change x i - ⌊x i⌋ = x i + -(⌊x i⌋ : ℝ)
  ring

theorem cubeQ_isOpenQuotientMap (d : ℕ) : IsOpenQuotientMap (cubeQ d) := by
  exact (AnalysisBase.Sobolev.TorusDensity.torusQuotient_isOpenQuotientMap d).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toHomeomorph.isOpenQuotientMap

/-- A continuous periodic function on the cube descends to a continuous function on the torus,
read through the section. -/
theorem continuous_comp_cubeSecIco {X : Type*} [TopologicalSpace X] (f : (Fin d → ℝ) → X)
    (hf : IsPeriodic f) (hc : Continuous f) : Continuous (fun x => f (cubeSecIco d x)) := by
  apply (cubeQ_isOpenQuotientMap d).continuous_comp_iff.mp
  have : (fun x => f (cubeSecIco d x)) ∘ cubeQ d = f := by
    funext x
    simp only [Function.comp_apply, cubeSecIco_cubeQ]
    exact isPeriodic_fract f hf x
  rw [this]
  exact hc

/-- Almost-everywhere statements on the cube cylinder transfer to the torus cylinder. -/
theorem ae_cyl_transfer {T : ℝ} {P : SpaceTime d → Prop} (h : ∀ᵐ z ∂cylMeasure T d, P z) :
    ∀ᵐ z ∂cylinderMeasure d T, P (cylSecIco d z) :=
  (cylSecIco_ae_iff (T := T) P).2 h

/-- The challenge's hypotheses on the cube model, as the proofs' `Data` on the cylinder.
`H`, `DpH`, `V`, `m₀`, `uT` are read through the section into `[0,1)^d`; the constant is
`ofChallengeConstant`. -/
def Data.ofChallenge (T : ℝ)
    (Hc : SpaceTime d → Point d → ℝ → ℝ) (DpH : SpaceTime d → Point d → ℝ → Point d)
    (m₀ uT : TimeDependentMFGChallenge.Field d)
    (hset : ProblemSetting T Hc DpH m₀ uT) (hmon : HypothesisMonotone T Hc DpH)
    (hpow : HypothesisPowerGrowth T Hc DpH) :
    Data d T hpow.α hpow.β (ENNReal.ofReal hpow.β) (ENNReal.ofReal (gamma hpow.α hpow.β)) where
  hT := hset.horizon_pos
  hα := hpow.hα
  hβ := hpow.hβ
  hb := rfl
  hg := rfl
  C := ofChallengeConstant d hpow.α hpow.C
  hC := lt_of_lt_of_le one_pos (one_le_ofChallengeConstant d _ _)
  H := fun z p m => Hc (cylSecIco d z) (WithLp.ofLp p) (m : ℝ)
  G := fun z p m => WithLp.toLp 2 (DpH (cylSecIco d z) (WithLp.ofLp p) (m : ℝ))
  measurable_H := by
    obtain ⟨g, hg, hae⟩ := exists_measurable_version_H hset
    have hψ : Measurable (fun z : Q d × (E d × ℝ≥0) =>
        ((cylSecIco d z.1, WithLp.ofLp z.2.1, (⟨(z.2.2 : ℝ), z.2.2.2⟩ : {m : ℝ // 0 ≤ m})) :
          SpaceTime d × Point d × {m : ℝ // 0 ≤ m})) := by
      refine ((measurableEmbedding_cylSecIco d).measurable.comp measurable_fst).prodMk
        (((PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).measurable.comp
          (measurable_fst.comp measurable_snd)).prodMk ?_)
      exact (NNReal.continuous_coe.measurable.comp (measurable_snd.comp measurable_snd)).subtype_mk
    refine (hg.comp hψ).aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_cyl_transfer (T := T) hae)]
      with z hz
    exact hz _ _ _
  continuous_HG := by
    filter_upwards [ae_cyl_transfer (T := T)
      (hset.continuous_H_pm.and hset.continuous_DpH_pm)] with z hz
    have hf : Continuous (fun pm : E d × ℝ≥0 => ((WithLp.ofLp pm.1 : Point d), (pm.2 : ℝ))) :=
      ((PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).comp continuous_fst).prodMk
        (NNReal.continuous_coe.comp continuous_snd)
    have hm : ∀ pm : E d × ℝ≥0, ((WithLp.ofLp pm.1 : Point d), (pm.2 : ℝ)) ∈
        {pm : Point d × ℝ | 0 ≤ pm.2} := fun pm => NNReal.coe_nonneg pm.2
    exact ⟨hz.1.comp_continuous hf hm,
      (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp (hz.2.comp_continuous hf hm)⟩
  gradient_H := by
    filter_upwards [ae_cyl_transfer (T := T) hset.hasFDerivAt_H_p] with z hz p m
    exact hasGradientAt_of_hasFDerivAt_dotFunctional
      (f := fun q => Hc (cylSecIco d z) q (m : ℝ)) (hz (WithLp.ofLp p) m (NNReal.coe_nonneg m))
  monotone_HG := by
    filter_upwards [ae_cyl_transfer (T := T) hmon.monotone] with z hz p₁ p₂ m₁ m₂
    have h := hz (WithLp.ofLp p₁) (m₁ : ℝ) (WithLp.ofLp p₂) (m₂ : ℝ) (NNReal.coe_nonneg m₁)
      (NNReal.coe_nonneg m₂)
    have e : inner ℝ ((m₁ : ℝ) • WithLp.toLp 2 (DpH (cylSecIco d z) (WithLp.ofLp p₁) (m₁ : ℝ)) -
        (m₂ : ℝ) • WithLp.toLp 2 (DpH (cylSecIco d z) (WithLp.ofLp p₂) (m₂ : ℝ))) (p₁ - p₂) =
        ((m₁ : ℝ) • DpH (cylSecIco d z) (WithLp.ofLp p₁) (m₁ : ℝ) -
          (m₂ : ℝ) • DpH (cylSecIco d z) (WithLp.ofLp p₂) (m₂ : ℝ)) ⬝
          (WithLp.ofLp p₁ - WithLp.ofLp p₂) := by
      rw [dotProduct_eq_inner]
      rfl
    change 0 ≤ _ + inner ℝ _ _
    rw [e]
    exact h
  V := fun z => hpow.V (cylSecIco d z)
  potential := (cylSecIco_memLp_iff (T := T) hpow.V _).2 hpow.V_memLp
  potential_one := ae_cyl_transfer (T := T) hpow.V_ge_one
  potential_bound := by
    have h := cylSecIco_integral (T := T) (fun z => hpow.V z ^ betaConj hpow.β)
    calc (∫ z, hpow.V (cylSecIco d z) ^ bp hpow.β ∂cylinderMeasure d T)
        = ∫ z, hpow.V z ^ betaConj hpow.β ∂(cylMeasure T d) := h
      _ ≤ hpow.C := hpow.V_integral_le
      _ ≤ _ := le_ofChallengeConstant hpow.hC
  growth := by
    filter_upwards [ae_cyl_transfer (T := T) (hpow.H_zero_momentum_upper.and
      (hpow.DpH_upper.and (hpow.H_lower.and hpow.V_ge_one)))] with z hz p m
    obtain ⟨h1, h2, h3, hV⟩ := hz
    exact growth_of_challenge hpow.hC hpow.hα (le_ofChallengeConstant hpow.hC)
      (sqrt_mul_le_ofChallengeConstant hpow.hC) (sqrt_rpow_mul_le_ofChallengeConstant hpow.hC)
      hV (NNReal.coe_nonneg m) p _ (h1 m (NNReal.coe_nonneg m))
      (h2 (WithLp.ofLp p) m (NNReal.coe_nonneg m)) (h3 (WithLp.ofLp p) m (NNReal.coe_nonneg m))
  m₀ := fun x => m₀ (cubeSecIco d x)
  m₀_continuous := continuous_comp_cubeSecIco m₀ hset.initial_periodic hset.initial_continuous
  m₀_nonnegative := fun x => hset.initial_nonneg _
  uT :=
    { toFun := fun p => uT (WithLp.ofLp p.2)
      contDiff := hset.terminal_contDiff.comp
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).contDiff.comp contDiff_snd)
      periodic := fun t => (periodic_pi_iff uT).2 hset.terminal_periodic }
  uT_timeIndependent := fun _ _ => rfl

section Properties

variable (T : ℝ) (Hc : SpaceTime d → Point d → ℝ → ℝ) (DpH : SpaceTime d → Point d → ℝ → Point d)
  (m₀ uT : TimeDependentMFGChallenge.Field d)
  (hset : ProblemSetting T Hc DpH m₀ uT) (hmon : HypothesisMonotone T Hc DpH)
  (hpow : HypothesisPowerGrowth T Hc DpH)

theorem Data.ofChallenge_C :
    (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).C =
      ofChallengeConstant d hpow.α hpow.C := rfl

theorem Data.ofChallenge_one_le : 1 ≤ (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).C :=
  one_le_ofChallengeConstant d _ _

theorem Data.le_ofChallenge_C : hpow.C ≤ (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).C :=
  le_ofChallengeConstant hpow.hC

theorem Data.ofChallenge_H (z : Q d) (p : E d) (m : ℝ≥0) :
    (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).H z p m =
      Hc (cylSecIco d z) (WithLp.ofLp p) (m : ℝ) := rfl

theorem Data.ofChallenge_G (z : Q d) (p : E d) (m : ℝ≥0) :
    (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).G z p m =
      WithLp.toLp 2 (DpH (cylSecIco d z) (WithLp.ofLp p) (m : ℝ)) := rfl

theorem Data.ofChallenge_V (z : Q d) :
    (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).V z = hpow.V (cylSecIco d z) := rfl

theorem Data.ofChallenge_m₀ (x : UnitAddTorus (Fin d)) :
    (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).m₀ x = m₀ (cubeSecIco d x) := rfl

theorem Data.ofChallenge_uT (t : ℝ) (x : E d) :
    (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).uT (t, x) = uT (WithLp.ofLp x) := rfl

/-- The challenge's alternative `7A ∨ 7B` is the proofs' `Alternative`. -/
theorem Data.alternative_ofChallenge
    (hlow : HypothesisLagrangianLowerBound T Hc ∨ HypothesisPositiveInitialDensity m₀) :
    Alternative (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow) := by
  rcases hlow with h | h
  · obtain ⟨M, hM⟩ := h.bound
    refine Or.inl ⟨M, ?_⟩
    filter_upwards [ae_cyl_transfer (T := T) hM] with z hz
    rw [Data.ofChallenge_H]
    simpa using hz
  · exact Or.inr fun x => h.pos _

end Properties

end

end Papers.GomesUcer2026
