/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Transport.Law

/-!
# Laws of square-integrable random variables are 1-Lipschitz in `𝒫₂`

For a probability space `(Ω, P)` and `X ∈ L²(P; E)`, the law `ℒ(X)` lies in the Wasserstein space
`𝒫₂(E)` (`AnalysisBase.Transport.lawOfFun`), depends only on the a.e. class of `X`, and
`W₂(ℒ(X), ℒ(Y))² ≤ E‖X - Y‖²`. The same holds for pairs, and the marginal maps
`𝒫₂(E × F) → 𝒫₂(E)` are `1`-Lipschitz.

## Main declarations

* `AnalysisBase.Transport.lawOfFun_toMeasure`: the law is `P.map X`.
* `AnalysisBase.Transport.lawOfFun_congr_ae`: the law depends only on the a.e. class.
* `AnalysisBase.Transport.dist_lawOfFun_sq_le`: `W₂(ℒ(X), ℒ(Y))² ≤ ∫ ‖X - Y‖² ∂P`.
* `AnalysisBase.Transport.dist_pairLaw_sq_le`: the same for joint laws of pairs.
* `AnalysisBase.Transport.lipschitzWith_marginalFst`, `lipschitzWith_marginalSnd`.
* `AnalysisBase.Transport.dist_safeLaw_sq_le`, `dist_safePairLaw_sq_le`: total versions.
* `AnalysisBase.Transport.dist_lawOfLp_le`: `ℒ : L²(P; E) → 𝒫₂(E)` is `1`-Lipschitz.

The proofs use TauCeti's `wassersteinEDist_map_le_eLpNorm` with the diagonal coupling of `P`.
-/

open MeasureTheory TauCeti
open scoped ENNReal NNReal

namespace AnalysisBase.Transport

noncomputable section

section Basic

variable {Ω E F : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]


/-- The underlying measure of `ℒ(X)` is the pushforward `P.map X`. -/
theorem lawOfFun_toMeasure (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E)
    (hX : MemLp X 2 P) :
    ((lawOfFun P X hX : ProbabilityMeasure E) : Measure E) = P.map X :=
  Classical.choose_spec
    (exists_coe_eq_map_of_memLp (p := 2) (ν := (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)) hX)

/-- The joint law is the pushforward of `P` by the pair. -/
theorem pairLaw_toMeasure (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (Y : Ω → F)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ((pairLaw P X Y hX hY : ProbabilityMeasure (WithLp 2 (E × F))) :
      Measure (WithLp 2 (E × F))) = P.map (fun ω ↦ WithLp.toLp 2 (X ω, Y ω)) :=
  lawOfFun_toMeasure P _ (memLp_toLp_pair hX hY)

omit [MeasurableSpace E] [BorelSpace E] in
/-- For `f ∈ L²(P)`, the square of the real `L²` seminorm is the integral of `‖f‖²`. -/
theorem toReal_eLpNorm_two_sq {f : Ω → E} {P : Measure Ω} (hf : MemLp f 2 P) :
    (eLpNorm f 2 P).toReal ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  have hint : 0 ≤ ∫ ω, ‖f ω‖ ^ 2 ∂P := integral_nonneg fun ω ↦ by positivity
  have hI : ∫ ω, ‖f ω‖ ^ (2 : ℝ) ∂P = ∫ ω, ‖f ω‖ ^ 2 ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by simp only [Real.rpow_two])
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, hI]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hint _), ← Real.rpow_natCast,
    ← Real.rpow_mul hint]
  norm_num

end Basic

section Stability

variable {Ω E F : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E]
  [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
  [CompleteSpace F]


/-- The Wasserstein distance between the laws of `X` and `Y` is at most the `L²` seminorm of
`X - Y`: the diagonal coupling of `P` is a coupling of the two laws. -/
theorem dist_lawOfFun_le_eLpNorm (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → E}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    dist (lawOfFun P X hX) (lawOfFun P Y hY) ≤ (eLpNorm (X - Y) 2 P).toReal := by
  have hπ := P.isCoupling_diagonalCoupling
  have hb := wassersteinEDist_map_le_eLpNorm (p := 2) hπ hX.aestronglyMeasurable
    hY.aestronglyMeasurable
  have hXq : AEMeasurable (fun q : Ω × Ω ↦ X q.1) P.diagonalCoupling :=
    hX.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
      hπ.measurePreserving_fst.quasiMeasurePreserving
  have hYq : AEMeasurable (fun q : Ω × Ω ↦ Y q.2) P.diagonalCoupling :=
    hY.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
      hπ.measurePreserving_snd.quasiMeasurePreserving
  have hd : AEStronglyMeasurable (fun q : Ω × Ω ↦ edist (X q.1) (Y q.2))
      P.diagonalCoupling :=
    (measurable_edist.comp_aemeasurable (hXq.prodMk hYq)).aestronglyMeasurable
  have hE : eLpNorm (fun q : Ω × Ω ↦ edist (X q.1) (Y q.2)) 2 P.diagonalCoupling =
      eLpNorm (X - Y) 2 P := by
    rw [Measure.diagonalCoupling, eLpNorm_map_measure hd
      (measurable_id.prodMk measurable_id).aemeasurable, ← eLpNorm_enorm (f := X - Y)]
    · refine eLpNorm_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [Function.comp_apply, Pi.sub_apply, edist_eq_enorm_sub]
    · exact (hX.sub hY).aestronglyMeasurable
  rw [hE] at hb
  rw [WassersteinSpace.dist_def, lawOfFun_toMeasure, lawOfFun_toMeasure]
  exact ENNReal.toReal_mono (hX.sub hY).eLpNorm_ne_top hb

omit [SecondCountableTopology E] [CompleteSpace E] in
/-- A total version of `lawOfFun` agrees with it on `L²(P)`. -/
theorem safeLaw_eq (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → E} (hX : MemLp X 2 P) :
    safeLaw P X = lawOfFun P X hX := by
  simp only [safeLaw, hX, dite_true]

omit [SecondCountableTopology E] [CompleteSpace E] in
/-- Off `L²(P)` the total law is the Dirac mass at `0`. -/
theorem safeLaw_eq_diracZero (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → E}
    (hX : ¬ MemLp X 2 P) : safeLaw P X = diracZeroLaw E := by
  simp only [safeLaw, hX, dite_false]

omit [SecondCountableTopology E] [CompleteSpace E] [CompleteSpace F] in
/-- A total version of `pairLaw` agrees with it on `L²(P)`. -/
theorem safePairLaw_eq (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → F}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    safePairLaw P X Y = pairLaw P X Y hX hY := by
  simp only [safePairLaw, hX, hY, and_self, dite_true]

end Stability

/-- The law `ℒ(X)` depends only on the a.e. class of `X`. -/
theorem lawOfFun_congr_ae {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → E}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (h : X =ᵐ[P] Y) :
    lawOfFun P X hX = lawOfFun P Y hY := by
  refine WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
  rw [lawOfFun_toMeasure, lawOfFun_toMeasure]
  exact Measure.map_congr h

/-- **`L²` stability of laws.** `W₂(ℒ(X), ℒ(Y))² ≤ E‖X - Y‖²`. -/
theorem dist_lawOfFun_sq_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → E}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    dist (lawOfFun P X hX) (lawOfFun P Y hY) ^ 2 ≤ ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P := by
  have h := toReal_eLpNorm_two_sq (hX.sub hY)
  simp only [Pi.sub_apply] at h
  rw [← h]
  exact pow_le_pow_left₀ dist_nonneg (dist_lawOfFun_le_eLpNorm P hX hY) 2

/-- The map `θ ↦ ℒ(θ)` from `L²(P; E)` to `𝒫₂(E)` is `1`-Lipschitz. -/
theorem dist_lawOfLp_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P] (θ₁ θ₂ : Lp E 2 P) :
    dist (lawOfLp P θ₁) (lawOfLp P θ₂) ≤ ‖θ₁ - θ₂‖ := by
  refine (dist_lawOfFun_le_eLpNorm P (Lp.memLp θ₁) (Lp.memLp θ₂)).trans_eq ?_
  rw [Lp.norm_def, ← eLpNorm_congr_ae (Lp.coeFn_sub θ₁ θ₂)]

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
  have hd := dist_lawOfFun_sq_le P (memLp_toLp_pair hX₁ hY₁) (memLp_toLp_pair hX₂ hY₂)
  refine hd.trans_eq ?_
  have heq : (fun ω ↦ ‖WithLp.toLp 2 (X₁ ω, Y₁ ω) - WithLp.toLp 2 (X₂ ω, Y₂ ω)‖ ^ 2) =
      fun ω ↦ ‖X₁ ω - X₂ ω‖ ^ 2 + ‖Y₁ ω - Y₂ ω‖ ^ 2 := by
    ext ω
    have hsub : WithLp.toLp 2 (X₁ ω, Y₁ ω) - WithLp.toLp 2 (X₂ ω, Y₂ ω) =
        WithLp.toLp 2 (X₁ ω - X₂ ω, Y₁ ω - Y₂ ω) := rfl
    rw [hsub, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hiX : Integrable (fun ω ↦ ‖X₁ ω - X₂ ω‖ ^ 2) P := by
    simpa only [Pi.sub_apply] using (hX₁.sub hX₂).norm.integrable_sq
  have hiY : Integrable (fun ω ↦ ‖Y₁ ω - Y₂ ω‖ ^ 2) P := by
    simpa only [Pi.sub_apply] using (hY₁.sub hY₂).norm.integrable_sq
  rw [heq, integral_add hiX hiY]

/-- The first marginal of the joint law is the law of the first component. -/
theorem marginalFst_pairLaw {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [CompleteSpace F] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → F}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    marginalFst (pairLaw P X Y hX hY) = lawOfFun P X hX := by
  refine WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
  rw [marginalFst, WassersteinSpace.coe_map, ProbabilityMeasure.toMeasure_map,
    pairLaw_toMeasure, lawOfFun_toMeasure]
  rw [AEMeasurable.map_map_of_aemeasurable (g := fun z : WithLp 2 (E × F) ↦ (WithLp.ofLp z).1)
    ((measurable_fst.comp (WithLp.measurable_ofLp 2 (E × F))).aemeasurable)
    (memLp_toLp_pair hX hY).aestronglyMeasurable.aemeasurable]
  rfl

/-- The second marginal of the joint law is the law of the second component. -/
theorem marginalSnd_pairLaw {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [CompleteSpace F] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → F}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    marginalSnd (pairLaw P X Y hX hY) = lawOfFun P Y hY := by
  refine WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
  rw [marginalSnd, WassersteinSpace.coe_map, ProbabilityMeasure.toMeasure_map,
    pairLaw_toMeasure, lawOfFun_toMeasure]
  rw [AEMeasurable.map_map_of_aemeasurable (g := fun z : WithLp 2 (E × F) ↦ (WithLp.ofLp z).2)
    ((measurable_snd.comp (WithLp.measurable_ofLp 2 (E × F))).aemeasurable)
    (memLp_toLp_pair hX hY).aestronglyMeasurable.aemeasurable]
  rfl

/-- The first marginal map `𝒫₂(E × F) → 𝒫₂(E)` is `1`-Lipschitz. -/
theorem lipschitzWith_marginalFst {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [CompleteSpace F] :
    LipschitzWith 1 (marginalFst (E := E) (F := F)) :=
  WassersteinSpace.lipschitzWith_map (measurable_fst.comp (WithLp.measurable_ofLp 2 (E × F)))
    lipschitzWith_ofLp_fst

/-- The second marginal map `𝒫₂(E × F) → 𝒫₂(F)` is `1`-Lipschitz. -/
theorem lipschitzWith_marginalSnd {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [CompleteSpace F] :
    LipschitzWith 1 (marginalSnd (E := E) (F := F)) :=
  WassersteinSpace.lipschitzWith_map (measurable_snd.comp (WithLp.measurable_ofLp 2 (E × F)))
    lipschitzWith_ofLp_snd

/-- **`L²` stability of the total law.** -/
theorem dist_safeLaw_sq_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → E}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    dist (safeLaw P X) (safeLaw P Y) ^ 2 ≤ ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P := by
  rw [safeLaw_eq P hX, safeLaw_eq P hY]
  exact dist_lawOfFun_sq_le P hX hY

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
  rw [safePairLaw_eq P hX₁ hY₁, safePairLaw_eq P hX₂ hY₂]
  exact dist_pairLaw_sq_le P hX₁ hY₁ hX₂ hY₂

section Late

variable {Ω E F : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]


/-- The joint law depends only on the a.e. classes of the two components. -/
theorem pairLaw_congr_ae (P : Measure Ω) [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → E} {Y₁ Y₂ : Ω → F}
    (hX₁ : MemLp X₁ 2 P) (hY₁ : MemLp Y₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hY₂ : MemLp Y₂ 2 P)
    (hX : X₁ =ᵐ[P] X₂) (hY : Y₁ =ᵐ[P] Y₂) :
    pairLaw P X₁ Y₁ hX₁ hY₁ = pairLaw P X₂ Y₂ hX₂ hY₂ := by
  refine lawOfFun_congr_ae P _ _ ?_
  filter_upwards [hX, hY] with ω hx hy
  simp only [hx, hy]

theorem lawOfLp_toLp (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → E} (hX : MemLp X 2 P) :
    lawOfLp P (hX.toLp X) = lawOfFun P X hX :=
  lawOfFun_congr_ae P _ _ hX.coeFn_toLp

end Late

end

end AnalysisBase.Transport
