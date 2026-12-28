/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.GomesUcer2026.BridgeMaxHyp
import Papers.GomesUcer2026.BridgeMaxCongr
import Papers.GomesUcer2026.BridgeMaxOfLean
import Papers.GomesUcer2026.BridgeMaxToLean
import Papers.GomesUcer2026.MainResults

/-!
# The third and fourth theorems on the cube model

The assembly of `docs/proposals/GU-BRIDGE-4.md`, Section 4. The statements
`maximal_u_exists_chal` and `strong_exists_chal` are those of the challenge's
`Theorems.maximal_u_exists` and `Theorems.strong_exists`, with the instances
`Fact (1 ≤ ofReal β)`, `Fact (1 ≤ ofReal γ)` as arguments; `MainTheorems.lean` supplies them.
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

section Classes

variable {T : ℝ} (Hc : SpaceTime d → Point d → ℝ → ℝ)
  (DpH : SpaceTime d → Point d → ℝ → Point d) (m₀ uT : TimeDependentMFGChallenge.Field d)
  (hset : ProblemSetting T Hc DpH m₀ uT) (hmon : HypothesisMonotone T Hc DpH)
  (hpow : HypothesisPowerGrowth T Hc DpH)
  [Fact (1 ≤ ENNReal.ofReal hpow.β)] [Fact (1 ≤ ENNReal.ofReal (gamma hpow.α hpow.β))]

include hset hmon in
/-- **`𝒰(m) ⊆ 𝒰_Lean(m ∘ cylSecIco)`**, through the section. -/
theorem valueClass_to_lean {m u : STField d}
    (h : u ∈ ValueClassU T Hc DpH m₀ uT hpow.α hpow.β m) :
    (fun w => u (cylSecIco d w)) ∈ ValueClassCyl
      (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow) (fun w => m (cylSecIco d w)) := by
  obtain ⟨Du, ν, u0, uEnd, hs, hr, hj⟩ := h
  set D := Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow with hD
  have hcar : CarriedByCell T ν := hs.value_bv.timeDeriv_carried
  have hα0 : 0 ≤ hpow.α := by linarith [hpow.hα]
  exact ⟨_, _, _, _, isMFGSolutionCyl_of_chal Hc DpH m₀ uT hset hmon hpow hs,
    fourBounds_of_chal hα0 hcar hs.density_nonneg hr,
    fifthBound_of_chal Hc D.H (fun _ _ _ => rfl) hcar
      (integrable_chalH_zero hset hpow (fun i => (hr.gradient_memLp i).aestronglyMeasurable) hj)
      hj⟩

include hset hmon in
/-- **`𝒮(m) ⊆ 𝒮_Lean(m ∘ cylSecIco)`**, through the section, for `m ≥ 0` almost everywhere. -/
theorem subsolution_to_lean {m u : STField d}
    (hm0 : ∀ᵐ z ∂cylMeasure T d, 0 ≤ m z)
    (h : u ∈ SubsolutionClassS T Hc uT hpow.α hpow.β m) :
    (fun w => u (cylSecIco d w)) ∈ SubsolutionClassCyl
      (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow) (fun w => m (cylSecIco d w)) := by
  obtain ⟨Du, ν, u0, uEnd, hbv, hr, hj, hsing, hle, hterm⟩ := h
  set D := Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow with hD
  have hT : 0 < T := hset.horizon_pos
  have hcar : CarriedByCell T ν := hbv.timeDeriv_carried
  have hα0 : 0 ≤ hpow.α := by linarith [hpow.hα]
  have hm0' : ∀ᵐ w ∂cylinderMeasure d T, 0 ≤ m (cylSecIco d w) :=
    (cylSecIco_ae_iff (T := T) (fun z => 0 ≤ m z)).2 hm0
  refine ⟨_, _, _, _, hasAnisotropicBV_of_chal hT hbv, hasTimeTraces_of_chal hT hbv,
    fourBounds_of_chal hα0 hcar hm0 hr,
    fifthBound_of_chal Hc D.H (fun _ _ _ => rfl) hcar
      (integrable_chalH_zero hset hpow (fun i => (hr.gradient_memLp i).aestronglyMeasurable) hj)
      hj,
    singularPartNonneg_signedToTorus hcar hsing, ?_, ?_⟩
  · have h := (cylSecIco_ae_iff (T := T)
      (fun z => -(timeDerivAC ν z) + Hc z (Du z) (m z) ≤ 0)).2 hle
    filter_upwards [rnDeriv_signedToTorus_dict hcar, h, hm0'] with w h1 h2 h3
    rw [h1, ofChallenge_H_apply Hc DpH m₀ uT hset hmon hpow w _ h3]
    exact h2
  · have h := (cubeSecIco_ae_iff (fun x => uEnd x ≤ uT x)).2 hterm
    filter_upwards [h] with x hx
    rw [terminalValue_ofChallenge]
    exact hx

end Classes

section Maximal

variable {T : ℝ} (Hc : SpaceTime d → Point d → ℝ → ℝ)
  (DpH : SpaceTime d → Point d → ℝ → Point d) (m₀ uT : TimeDependentMFGChallenge.Field d)
  (hset : ProblemSetting T Hc DpH m₀ uT) (hmon : HypothesisMonotone T Hc DpH)
  (hpow : HypothesisPowerGrowth T Hc DpH)
  [Fact (1 ≤ ENNReal.ofReal hpow.β)] [Fact (1 ≤ ENNReal.ofReal (gamma hpow.α hpow.β))]

include hset hmon in
/-- Part (I) of `Theorems.maximal_u_exists`. -/
theorem maximal_u_exists_I (hhigh : HypothesisHighestOrderFree T Hc hpow)
    (hA3 : HypothesisNoDensityHighOrder T Hc hpow) (hA4 : HypothesisNoTimeSpaceHighOrder T Hc hpow)
    (m : STField d) (hm : IsDensity T hpow.β m)
    (hne : (ValueClassU T Hc DpH m₀ uT hpow.α hpow.β m).Nonempty) :
    ∃ ustar ∈ ValueClassU T Hc DpH m₀ uT hpow.α hpow.β m,
      (∀ u ∈ SubsolutionClassS T Hc uT hpow.α hpow.β m,
        ∀ᵐ z ∂cylMeasure T d, u z ≤ ustar z) ∧
      ∀ u : STField d, u ∈ ValueClassU T Hc DpH m₀ uT hpow.α hpow.β m ↔
        (u ∈ SubsolutionClassS T Hc uT hpow.α hpow.β m ∧
          (∀ᵐ z ∂cylMeasure T d, 0 < m z → u z = ustar z) ∧
          InitialTracesAgree T m₀ u ustar) := by
  set D := Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow with hD
  have hF : HighestOrderFree D := highestOrderFree_ofChallenge Hc DpH m₀ uT hset hmon hpow hhigh
  have hRem : RemedyBound D := remedyBound_ofChallenge hset hmon hpow hA4
  have hdev : ∃ C' : ℝ, 0 < C' ∧ DensityDeviationWith D C' :=
    ⟨D.C, D.hC, densityDeviation_ofChallenge Hc DpH m₀ uT hset hmon hpow hA3⟩
  obtain ⟨u₁, hu₁⟩ := hne
  obtain ⟨ustar, hust, hdom, hchar, -⟩ := maximal_u_exists D hF hRem hdev
    ⟨_, valueClass_to_lean Hc DpH m₀ uT hset hmon hpow hu₁⟩
  have hustc : (fun z => ustar (cylQ d z)) ∈ ValueClassU T Hc DpH m₀ uT hpow.α hpow.β m :=
    valueClass_of_lean Hc DpH m₀ uT hset hmon hpow hust Filter.EventuallyEq.rfl
  have hback : ∀ w, (fun z => ustar (cylQ d z)) (cylSecIco d w) = ustar w := fun w => by
    simp only [cylQ_cylSecIco]
  refine ⟨fun z => ustar (cylQ d z), hustc, fun u hu => ?_, fun u => ?_⟩
  · have h1 := hdom _ (subsolution_to_lean Hc DpH m₀ uT hset hmon hpow hm.nonneg hu)
    refine (cylSecIco_ae_iff (T := T) (fun z => u z ≤ ustar (cylQ d z))).1 ?_
    filter_upwards [h1] with w hw
    simpa only [cylQ_cylSecIco] using hw
  · constructor
    · intro hu
      obtain ⟨-, heq, htr⟩ := (hchar _).1 (valueClass_to_lean Hc DpH m₀ uT hset hmon hpow hu)
      obtain ⟨Du, ν, u0, uEnd, hs, hr, hj⟩ := hu
      refine ⟨⟨Du, ν, u0, uEnd, hs.value_bv, hr, hj, hs.hj_singular_nonneg, hs.hj_le,
        hs.terminal_le⟩, ?_, ?_⟩
      · refine (cylSecIco_ae_iff (T := T) (fun z => 0 < m z → u z = ustar (cylQ d z))).1 ?_
        filter_upwards [heq] with w hw hpos
        simpa only [cylQ_cylSecIco] using hw hpos
      · refine initialTracesAgree_of_lean hset hmon hpow ?_
        intro a a' bT bT' ha ha'
        have e : (fun z => (fun z => ustar (cylQ d z)) (cylSecIco d z)) = ustar :=
          funext hback
        rw [e] at ha'
        exact htr a a' bT bT' ha ha'
    · rintro ⟨hS, heq, htr⟩
      have hSL := subsolution_to_lean Hc DpH m₀ uT hset hmon hpow hm.nonneg hS
      obtain ⟨Du, ν, u0, uEnd, hbv, -⟩ := hS
      obtain ⟨Dw, νw, w0, wEnd, hs, -⟩ := hustc
      have htrL := initialTracesAgree_to_lean hset hmon hpow ⟨Du, ν, u0, uEnd, hbv⟩
        ⟨Dw, νw, w0, wEnd, hs.value_bv⟩ htr
      have e : (fun z => (fun z => ustar (cylQ d z)) (cylSecIco d z)) = ustar := funext hback
      have heqL : ∀ᵐ w ∂cylinderMeasure d T, 0 < m (cylSecIco d w) →
          u (cylSecIco d w) = ustar w := by
        have h := (cylSecIco_ae_iff (T := T)
          (fun z => 0 < m z → u z = ustar (cylQ d z))).2 heq
        filter_upwards [h] with w hw hpos
        simpa only [cylQ_cylSecIco] using hw hpos
      have hvL := (hchar _).2 ⟨hSL, heqL, fun a a' bT bT' ha ha' => by
        rw [← e] at ha'
        exact htrL a a' bT bT' ha ha'⟩
      refine valueClass_of_lean Hc DpH m₀ uT hset hmon hpow hvL ?_
      exact ae_eq_of_eq_on_slab fun z hz => congrArg u (cylSecIco_cylQ_of_snd_mem hz).symm

include hset hmon in
/-- Part (II) of `Theorems.maximal_u_exists`. -/
theorem maximal_u_exists_II (hmon' : HypothesisSemiStrictMonotone T Hc DpH)
    (hA6 : HypothesisJointHighOrderFree T Hc hpow) (m₁ m₂ : STField d)
    (h₁ : (ValueClassU T Hc DpH m₀ uT hpow.α hpow.β m₁).Nonempty)
    (h₂ : (ValueClassU T Hc DpH m₀ uT hpow.α hpow.β m₂).Nonempty) :
    ∀ᵐ z ∂cylMeasure T d, m₁ z = m₂ z := by
  obtain ⟨u₁, hu₁⟩ := h₁
  obtain ⟨u₂, hu₂⟩ := h₂
  have h := unique_density_classes (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow)
    (tripleDeviation_ofChallenge hset hmon hpow hA6)
    (Data.ofChallenge_one_le T Hc DpH m₀ uT hset hmon hpow)
    (strictMonotoneHG_ofChallenge hset hpow hmon')
    ⟨_, valueClass_to_lean Hc DpH m₀ uT hset hmon hpow hu₁⟩
    ⟨_, valueClass_to_lean Hc DpH m₀ uT hset hmon hpow hu₂⟩
  exact (cylSecIco_ae_iff (T := T) (fun z => m₁ z = m₂ z)).1 h

include hset in
/-- `Theorems.strong_exists`. -/
theorem strong_exists_chal (hmon' : HypothesisSemiStrictMonotone T Hc DpH)
    (hjoint : HypothesisJointHighOrderFree T Hc hpow)
    (hlow : HypothesisLagrangianLowerBound T Hc ∨ HypothesisPositiveInitialDensity m₀) :
    ∃ m u : STField d,
      IsRegularMFGPair T Hc DpH m₀ uT hpow.α hpow.β m u ∧
      ∀ m' u' : STField d, IsRegularMFGPair T Hc DpH m₀ uT hpow.α hpow.β m' u' →
        (∀ᵐ z ∂cylMeasure T d, m' z = m z) ∧
        (∀ᵐ z ∂cylMeasure T d, u' z ≤ u z) ∧
        (∀ᵐ z ∂cylMeasure T d, 0 < m z → u' z = u z) ∧
        InitialTracesAgree T m₀ u' u := by
  set D := Data.ofChallenge T Hc DpH m₀ uT hset hmon'.toHypothesisMonotone hpow with hD
  obtain ⟨mL, uL, hmem, hmax, -⟩ := strong_exists D
    (tripleDeviation_ofChallenge hset hmon'.toHypothesisMonotone hpow hjoint)
    (Data.ofChallenge_one_le T Hc DpH m₀ uT hset hmon'.toHypothesisMonotone hpow)
    (strictMonotoneHG_ofChallenge hset hpow hmon')
    (Data.alternative_ofChallenge T Hc DpH m₀ uT hset hmon'.toHypothesisMonotone hpow hlow)
  have e1 : (fun w => (fun z => mL (cylQ d z)) (cylSecIco d w)) = mL :=
    funext fun w => by simp only [cylQ_cylSecIco]
  have e2 : (fun z => (fun z => uL (cylQ d z)) (cylSecIco d z)) = uL :=
    funext fun w => by simp only [cylQ_cylSecIco]
  refine ⟨fun z => mL (cylQ d z), fun z => uL (cylQ d z), ?_, fun m' u' hr => ?_⟩
  · have hmem' : uL ∈ ValueClassCyl D (fun w => (fun z => mL (cylQ d z)) (cylSecIco d w)) := by
      rw [e1]
      exact hmem
    exact valueClass_of_lean Hc DpH m₀ uT hset hmon'.toHypothesisMonotone hpow hmem'
      Filter.EventuallyEq.rfl
  · obtain ⟨h1, h2, h3, h4⟩ := hmax _ _
      (valueClass_to_lean Hc DpH m₀ uT hset hmon'.toHypothesisMonotone hpow hr)
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (cylSecIco_ae_iff (T := T) (fun z => m' z = mL (cylQ d z))).1 ?_
      filter_upwards [h1] with w hw
      simpa only [cylQ_cylSecIco] using hw
    · refine (cylSecIco_ae_iff (T := T) (fun z => u' z ≤ uL (cylQ d z))).1 ?_
      filter_upwards [h2] with w hw
      simpa only [cylQ_cylSecIco] using hw
    · refine (cylSecIco_ae_iff (T := T) (fun z => 0 < mL (cylQ d z) → u' z = uL (cylQ d z))).1 ?_
      filter_upwards [h3] with w hw hpos
      simp only [cylQ_cylSecIco] at hpos ⊢
      exact hw hpos
    · refine initialTracesAgree_of_lean hset hmon'.toHypothesisMonotone hpow ?_
      intro a a' bT bT' ha ha'
      rw [e2] at ha'
      exact h4 a a' bT bT' ha ha'

end Maximal

end

end Papers.GomesUcer2026
