/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.GomesUcer2026.Spec.Definitions
import Papers.GomesUcer2026.RegExistWeak
import Papers.GomesUcer2026.BridgeData
import Papers.GomesUcer2026.BridgeDensity
import Papers.GomesUcer2026.BridgeVI
import Papers.GomesUcer2026.BridgeEnergy
import Papers.GomesUcer2026.StrongStep2Final
import Papers.GomesUcer2026.BridgeConvHigh
import Papers.GomesUcer2026.BridgeConvReg
import Papers.GomesUcer2026.BridgeConvHJ
import Papers.GomesUcer2026.BridgeConvVI
import Papers.GomesUcer2026.BridgeConvMFG
import Papers.GomesUcer2026.BridgeMaxMain

/-!
# The main theorems of Gomes and Üçer, in the challenge's statement

The solution module of the paper `GomesUcer2026`: it proves the theorems of the challenge
`Challenges.Papers.GomesUcer2026.MainTheorems` under exactly their names and signatures. It
imports the definitions of the challenge as `Papers.GomesUcer2026.Spec.Definitions` (an identical
copy) and never the challenge itself.

All four challenge theorems are proved here: `Theorems.weak_exists` (Theorem 1.5),
`Theorems.weak_is_strong` (Theorem 1.6), `Theorems.maximal_u_exists` (Theorem 1.8) and
`Theorems.strong_exists` (Corollary 1.9); the last two are assembled in `BridgeMaxMain.lean`.

`Theorems.weak_exists` is assembled from the proofs' `weak_exists` on the cylinder `ℝ × 𝕋ᵈ`
(`RegExistWeak.lean`), applied to the data `Data.ofChallenge` built from the challenge's
hypotheses (`BridgeData.lean`); its conclusions are carried back to the cube model by
`isVISolution_of_lean` (`BridgeVI.lean`), `solutionRegularity_of_lean` (`BridgeEnergy.lean`) and
`hjUpper_of_lean` (`BridgeRegularity.lean`), the witnesses being the periodic extensions
`m ∘ cylQ`, `u ∘ cylQ`, `g ∘ cylQ`, `a ∘ cubeQ`, `b ∘ cubeQ` and the pushforward
`signedToCube τ` of the time measure through the section into `[0,1)^d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace TimeDependentMFGChallenge

open Cylinder Periodic Hamiltonian

variable {d : ℕ}

/-- Paper Theorem 1.5 (`weak.exists`): existence of a VI-solution with the integrability
bounds, under Assumptions 1, 2 and one of 7A, 7B; the bound `integrability.further.H` holds
for the same solution if Assumption 3 also holds. -/
theorem Theorems.weak_exists [Fact (0 < d)] (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ) (DpH : SpaceTime d → Point d → ℝ → Point d)
    (m₀ uT : Field d)
    (hset : ProblemSetting T H DpH m₀ uT) (hmon : HypothesisMonotone T H DpH)
    (hpow : HypothesisPowerGrowth T H DpH)
    (hlow : HypothesisLagrangianLowerBound T H ∨ HypothesisPositiveInitialDensity m₀) :
    ∃ (m u : STField d) (Du : STGradient d) (ν : SignedMeasure (SpaceTime d))
      (u0 uEnd : Field d),
      IsVISolution T H DpH m₀ uT m u Du ν u0 uEnd ∧
      SolutionRegularity T hpow.α hpow.β m Du ν ∧
      (HypothesisNoDensityHighOrder T H hpow → HJUpperIntegrability T hpow.β H Du ν) := by
  classical
  set D := Papers.GomesUcer2026.Data.ofChallenge T H DpH m₀ uT hset hmon hpow with hD
  have hg1 : 1 < Papers.GomesUcer2026.gamma hpow.α hpow.β := by
    have := Papers.GomesUcer2026.bp_gt_one hpow.hβ
    unfold Papers.GomesUcer2026.gamma
    nlinarith [hpow.hα]
  have : Fact (1 ≤ ENNReal.ofReal hpow.β) := ⟨ENNReal.one_le_ofReal.2 hpow.hβ.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (Papers.GomesUcer2026.gamma hpow.α hpow.β)) :=
    ⟨ENNReal.one_le_ofReal.2 hg1.le⟩
  obtain ⟨m, u, g, τ, a, b, hfv, h4, h5⟩ := Papers.GomesUcer2026.weak_exists D
    (Papers.GomesUcer2026.Data.alternative_ofChallenge T H DpH m₀ uT hset hmon hpow hlow)
  exact ⟨fun z => m (AnalysisBase.Domains.cylQ d z), fun z => u (AnalysisBase.Domains.cylQ d z),
    fun z i => g (AnalysisBase.Domains.cylQ d z) i, AnalysisBase.Domains.signedToCube d τ,
    fun x => a (AnalysisBase.Domains.cubeQ d x), fun x => b (AnalysisBase.Domains.cubeQ d x),
    Papers.GomesUcer2026.isVISolution_of_lean H DpH m₀ uT hset hmon hpow hfv,
    Papers.GomesUcer2026.solutionRegularity_of_lean (by linarith [hpow.hα]) hfv.2.1 h4,
    fun hA3 => Papers.GomesUcer2026.hjUpper_of_lean H D.H (fun _ _ _ => rfl)
      (h5 (Papers.GomesUcer2026.densityDeviation_ofChallenge H DpH m₀ uT hset hmon hpow hA3))⟩

/-- Paper Theorem 1.6 (`weak.is.strong`): under Assumptions 1, 2 and 5, a VI-solution with
the five integrability bounds is an MFG-solution, with the same derivative data. -/
theorem Theorems.weak_is_strong [Fact (0 < d)] (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ) (DpH : SpaceTime d → Point d → ℝ → Point d)
    (m₀ uT : Field d)
    (hset : ProblemSetting T H DpH m₀ uT) (hmon : HypothesisMonotone T H DpH)
    (hpow : HypothesisPowerGrowth T H DpH) (hhigh : HypothesisHighestOrderFree T H hpow)
    (m u : STField d) (Du : STGradient d) (ν : SignedMeasure (SpaceTime d))
    (u0 uEnd : Field d)
    (hvi : IsVISolution T H DpH m₀ uT m u Du ν u0 uEnd)
    (hreg : SolutionRegularity T hpow.α hpow.β m Du ν)
    (hH : HJUpperIntegrability T hpow.β H Du ν) :
    IsMFGSolution T H DpH m₀ uT m u Du ν u0 uEnd := by
  classical
  set D := Papers.GomesUcer2026.Data.ofChallenge T H DpH m₀ uT hset hmon hpow with hD
  have hg1 : 1 < Papers.GomesUcer2026.gamma hpow.α hpow.β := by
    have := Papers.GomesUcer2026.bp_gt_one hpow.hβ
    unfold Papers.GomesUcer2026.gamma
    nlinarith [hpow.hα]
  have : Fact (1 ≤ ENNReal.ofReal hpow.β) := ⟨ENNReal.one_le_ofReal.2 hpow.hβ.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (Papers.GomesUcer2026.gamma hpow.α hpow.β)) :=
    ⟨ENNReal.one_le_ofReal.2 hg1.le⟩
  have hcar : AnalysisBase.Domains.CarriedByCell T ν := hvi.value_bv.timeDeriv_carried
  have hα0 : 0 ≤ hpow.α := by linarith [hpow.hα]
  have hR := Papers.GomesUcer2026.highestOrderFree_ofChallenge H DpH m₀ uT hset hmon hpow hhigh
  have hvi' := Papers.GomesUcer2026.finiteVI_of_chal H DpH m₀ uT hset hmon hpow hvi hreg
  have h4 := Papers.GomesUcer2026.fourBounds_of_chal hα0 hcar hvi.density_nonneg hreg
  have h5 := Papers.GomesUcer2026.fifthBound_of_chal H D.H (fun _ _ _ => rfl) hcar
    (Papers.GomesUcer2026.integrable_chalH_zero hset hpow
      (fun i => (hreg.gradient_memLp i).aestronglyMeasurable) hH) hH
  have hsol := Papers.GomesUcer2026.weak_is_strong D hR hvi' h4 h5
  exact Papers.GomesUcer2026.isMFGSolution_of_lean H DpH m₀ uT hset hmon hpow
    hvi.value_bv hsol

/-- Paper Theorem 1.8 (`maximal-u-exists`), under Assumptions 1, 2 and 5.
(I) Under Assumptions 3 and 4, if `m ∈ L^β(Q; [0,∞))` and `𝒰(m)` is nonempty, there is
`ustar ∈ 𝒰(m)` that dominates `𝒮(m)` almost everywhere, and `𝒰(m)` consists exactly of the
`u ∈ 𝒮(m)` equal to `ustar` almost everywhere on `{m > 0}` and at time `0` on `{m₀ > 0}`.
(II) Under Assumptions 1⁺ and 6, two densities in `L^β(Q; [0,∞))` with nonempty `𝒰` are equal
almost everywhere. -/
theorem Theorems.maximal_u_exists [Fact (0 < d)] (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ) (DpH : SpaceTime d → Point d → ℝ → Point d)
    (m₀ uT : Field d)
    (hset : ProblemSetting T H DpH m₀ uT) (hmon : HypothesisMonotone T H DpH)
    (hpow : HypothesisPowerGrowth T H DpH) (hhigh : HypothesisHighestOrderFree T H hpow) :
    (HypothesisNoDensityHighOrder T H hpow → HypothesisNoTimeSpaceHighOrder T H hpow →
      ∀ m : STField d, IsDensity T hpow.β m →
        (ValueClassU T H DpH m₀ uT hpow.α hpow.β m).Nonempty →
        ∃ ustar ∈ ValueClassU T H DpH m₀ uT hpow.α hpow.β m,
          (∀ u ∈ SubsolutionClassS T H uT hpow.α hpow.β m,
            ∀ᵐ z ∂cylMeasure T d, u z ≤ ustar z) ∧
          ∀ u : STField d, u ∈ ValueClassU T H DpH m₀ uT hpow.α hpow.β m ↔
            (u ∈ SubsolutionClassS T H uT hpow.α hpow.β m ∧
              (∀ᵐ z ∂cylMeasure T d, 0 < m z → u z = ustar z) ∧
              InitialTracesAgree T m₀ u ustar)) ∧
    (HypothesisSemiStrictMonotone T H DpH → HypothesisJointHighOrderFree T H hpow →
      ∀ m₁ m₂ : STField d, IsDensity T hpow.β m₁ → IsDensity T hpow.β m₂ →
        (ValueClassU T H DpH m₀ uT hpow.α hpow.β m₁).Nonempty →
        (ValueClassU T H DpH m₀ uT hpow.α hpow.β m₂).Nonempty →
        ∀ᵐ z ∂cylMeasure T d, m₁ z = m₂ z) := by
  classical
  have hg1 : 1 < Papers.GomesUcer2026.gamma hpow.α hpow.β := by
    have := Papers.GomesUcer2026.bp_gt_one hpow.hβ
    unfold Papers.GomesUcer2026.gamma
    nlinarith [hpow.hα]
  have : Fact (1 ≤ ENNReal.ofReal hpow.β) := ⟨ENNReal.one_le_ofReal.2 hpow.hβ.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (Papers.GomesUcer2026.gamma hpow.α hpow.β)) :=
    ⟨ENNReal.one_le_ofReal.2 hg1.le⟩
  refine ⟨fun hA3 hA4 m hm hne =>
    Papers.GomesUcer2026.maximal_u_exists_I H DpH m₀ uT hset hmon hpow hhigh hA3 hA4 m hm hne,
    fun hstr hA6 m₁ m₂ _ _ h₁ h₂ =>
    Papers.GomesUcer2026.maximal_u_exists_II H DpH m₀ uT hset hmon hpow hstr hA6 m₁ m₂ h₁ h₂⟩


/-- Paper Corollary 1.9 (`strong.exists`): under Assumptions 1⁺, 2, 6 and one of 7A, 7B there
is an MFG-solution `(m,u)` with the five integrability bounds that is maximal among all such
pairs. Uniqueness of the pair, up to null sets, follows by applying the last clause to two
such pairs in both orders. -/
theorem Theorems.strong_exists [Fact (0 < d)] (T : ℝ)
    (H : SpaceTime d → Point d → ℝ → ℝ) (DpH : SpaceTime d → Point d → ℝ → Point d)
    (m₀ uT : Field d)
    (hset : ProblemSetting T H DpH m₀ uT) (hmon : HypothesisSemiStrictMonotone T H DpH)
    (hpow : HypothesisPowerGrowth T H DpH) (hjoint : HypothesisJointHighOrderFree T H hpow)
    (hlow : HypothesisLagrangianLowerBound T H ∨ HypothesisPositiveInitialDensity m₀) :
    ∃ m u : STField d,
      IsRegularMFGPair T H DpH m₀ uT hpow.α hpow.β m u ∧
      ∀ m' u' : STField d, IsRegularMFGPair T H DpH m₀ uT hpow.α hpow.β m' u' →
        (∀ᵐ z ∂cylMeasure T d, m' z = m z) ∧
        (∀ᵐ z ∂cylMeasure T d, u' z ≤ u z) ∧
        (∀ᵐ z ∂cylMeasure T d, 0 < m z → u' z = u z) ∧
        InitialTracesAgree T m₀ u' u := by
  classical
  have hg1 : 1 < Papers.GomesUcer2026.gamma hpow.α hpow.β := by
    have := Papers.GomesUcer2026.bp_gt_one hpow.hβ
    unfold Papers.GomesUcer2026.gamma
    nlinarith [hpow.hα]
  have : Fact (1 ≤ ENNReal.ofReal hpow.β) := ⟨ENNReal.one_le_ofReal.2 hpow.hβ.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (Papers.GomesUcer2026.gamma hpow.α hpow.β)) :=
    ⟨ENNReal.one_le_ofReal.2 hg1.le⟩
  exact Papers.GomesUcer2026.strong_exists_chal H DpH m₀ uT hset hpow hmon hjoint hlow


end TimeDependentMFGChallenge
end
