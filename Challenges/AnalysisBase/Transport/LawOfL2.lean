/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Transport.Law

/-!
# Challenge: stability of laws of square-integrable random variables in the Wasserstein space

Target statements for `AnalysisBase.Transport.LawOfL2`:

* `AnalysisBase.Transport.lawOfFun_congr_ae`
* `AnalysisBase.Transport.dist_lawOfFun_sq_le`
* `AnalysisBase.Transport.dist_lawOfLp_le`
* `AnalysisBase.Transport.dist_pairLaw_sq_le`
* `AnalysisBase.Transport.marginalFst_pairLaw`
* `AnalysisBase.Transport.marginalSnd_pairLaw`
* `AnalysisBase.Transport.lipschitzWith_marginalFst`
* `AnalysisBase.Transport.lipschitzWith_marginalSnd`
* `AnalysisBase.Transport.dist_safeLaw_sq_le`
* `AnalysisBase.Transport.dist_safePairLaw_sq_le`
-/

open MeasureTheory TauCeti
open scoped ENNReal NNReal

namespace AnalysisBase.Transport

noncomputable section

/-- The law `ℒ(X)` depends only on the a.e. class of `X`. -/
theorem lawOfFun_congr_ae {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → E}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (h : X =ᵐ[P] Y) :
    lawOfFun P X hX = lawOfFun P Y hY := by
  sorry

/-- **`L²` stability of laws.** `W₂(ℒ(X), ℒ(Y))² ≤ E‖X - Y‖²`. -/
theorem dist_lawOfFun_sq_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → E}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    dist (lawOfFun P X hX) (lawOfFun P Y hY) ^ 2 ≤ ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P := by
  sorry

/-- The map `θ ↦ ℒ(θ)` from `L²(P; E)` to `𝒫₂(E)` is `1`-Lipschitz. -/
theorem dist_lawOfLp_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P] (θ₁ θ₂ : Lp E 2 P) :
    dist (lawOfLp P θ₁) (lawOfLp P θ₂) ≤ ‖θ₁ - θ₂‖ := by
  sorry

/-- **`L²` stability of joint laws.** `W₂(ℒ(X₁, Y₁), ℒ(X₂, Y₂))² ≤ E‖X₁ - X₂‖² + E‖Y₁ - Y₂‖²`. -/
theorem dist_pairLaw_sq_le {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [CompleteSpace F] (P : Measure Ω) [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → E} {Y₁ Y₂ : Ω → F}
    (hX₁ : MemLp X₁ 2 P) (hY₁ : MemLp Y₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hY₂ : MemLp Y₂ 2 P) :
    dist (pairLaw P X₁ Y₁ hX₁ hY₁) (pairLaw P X₂ Y₂ hX₂ hY₂) ^ 2 ≤
      (∫ ω, ‖X₁ ω - X₂ ω‖ ^ 2 ∂P) + ∫ ω, ‖Y₁ ω - Y₂ ω‖ ^ 2 ∂P := by
  sorry

/-- The first marginal of the joint law is the law of the first component. -/
theorem marginalFst_pairLaw {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [CompleteSpace F] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → F}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    marginalFst (pairLaw P X Y hX hY) = lawOfFun P X hX := by
  sorry

/-- The second marginal of the joint law is the law of the second component. -/
theorem marginalSnd_pairLaw {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [CompleteSpace F] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → F}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    marginalSnd (pairLaw P X Y hX hY) = lawOfFun P Y hY := by
  sorry

/-- The first marginal map `𝒫₂(E × F) → 𝒫₂(E)` is `1`-Lipschitz. -/
theorem lipschitzWith_marginalFst {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [CompleteSpace F] :
    LipschitzWith 1 (marginalFst (E := E) (F := F)) := by
  sorry

/-- The second marginal map `𝒫₂(E × F) → 𝒫₂(F)` is `1`-Lipschitz. -/
theorem lipschitzWith_marginalSnd {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [CompleteSpace F] :
    LipschitzWith 1 (marginalSnd (E := E) (F := F)) := by
  sorry

/-- **`L²` stability of the total law.** -/
theorem dist_safeLaw_sq_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → E}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    dist (safeLaw P X) (safeLaw P Y) ^ 2 ≤ ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P := by
  sorry

/-- **`L²` stability of the total joint law.** -/
theorem dist_safePairLaw_sq_le {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [CompleteSpace F] (P : Measure Ω) [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → E} {Y₁ Y₂ : Ω → F}
    (hX₁ : MemLp X₁ 2 P) (hY₁ : MemLp Y₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hY₂ : MemLp Y₂ 2 P) :
    dist (safePairLaw P X₁ Y₁) (safePairLaw P X₂ Y₂) ^ 2 ≤
      (∫ ω, ‖X₁ ω - X₂ ω‖ ^ 2 ∂P) + ∫ ω, ‖Y₁ ω - Y₂ ω‖ ^ 2 ∂P := by
  sorry

end

end AnalysisBase.Transport
