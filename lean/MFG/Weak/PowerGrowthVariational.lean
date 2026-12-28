/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Weak.PowerGrowthRegularized

/-!
# Consequences of the regularized variational inequality

Nonnegative density tests give the Hamilton–Jacobi inequality; removing the density
gives complementarity. Both signs of a Sobolev test give the transport equation.
Testing zero and twice the solution yields the energy identity, with integrability
of every term. These consequences of the variational inequality hold for every real
regularization parameter, and hence in particular for nonnegative parameters.

Everything is proved for the operator `A + ε J` with a general `J : X → X*`. The density-test
consequences (`hjb_*_of_regularizer`) need only that `J w` vanishes on pure density directions
`(η, 0)`; the transport and energy identities (`transport_of_vi_of_regularizer`,
`energy_identity_of_vi_of_regularizer`) need nothing on `J`. The statements for the value-function
regularizer `valueRegularizer` are corollaries.
-/

open MeasureTheory Filter Set
open MFG.Systems.PowerGrowth AnalysisBase.Domains

namespace MFG.Weak.PowerGrowth

noncomputable section

private instance cubeMeasure_finite_strong (d : ℕ) : IsFiniteMeasure (cubeMeasure d) :=
  ⟨by rw [cubeMeasure_univ]; exact ENNReal.one_lt_top⟩

section
variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH : Point d → Point d → ℝ → Point d} {V : Field d}

private theorem add_mem_K (hpow : HypothesisPowerGrowth H DpH)
    {w z : X hpow} (hw : w ∈ K hpow) (hz : z ∈ K hpow) : w + z ∈ K hpow := by
  filter_upwards [hw, hz, Lp.coeFn_add w.1 z.1] with x hx hy hxy
  change 0 ≤ (w.1 + z.1) x
  rw [hxy]
  exact add_nonneg hx hy

private theorem density_test_apply (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {J : X hpow → StrongDual ℝ (X hpow)} {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hJ0 : ∀ η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d), J w (η, 0) = 0)
    (η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d)) :
    (A hmon hpow hV + ε • J) w (η, 0) =
      ∫ x, (-valueRep hpow w x -
        Hfin H x (gradientRep hpow w x) (densityRep hpow w x) + V x) *
          densityRep hpow (η, 0) x ∂cubeMeasure d := by
  change A hmon hpow hV w (η, 0) + ε * J w (η, 0) = _
  rw [hJ0 η, mul_zero, add_zero, A_apply hmon hpow hV hw]
  have hu : valueRep hpow (η, 0) =ᵐ[cubeMeasure d] fun _ => 0 :=
    valueRep_basePoint hpow
  have hp : gradientRep hpow (η, 0) =ᵐ[cubeMeasure d] fun _ => 0 :=
    gradientRep_basePoint hpow
  apply integral_congr_ae
  filter_upwards [hu, hp] with x hu hp
  simp [hu, hp]

private theorem nonneg_density_pairing (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {J : X hpow → StrongDual ℝ (X hpow)} {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hJ0 : ∀ η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d), J w (η, 0) = 0)
    (hvi : ∀ v ∈ K hpow, 0 ≤ (A hmon hpow hV + ε • J) w (v - w))
    {η : Field d} (hη : MemLpPer (ENNReal.ofReal (betaBar hpow.β)) η)
    (hηnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ η x) :
    0 ≤ ∫ x, (-valueRep hpow w x -
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) + V x) * η x
        ∂cubeMeasure d := by
  let hηt := (cubeToTorus_memLp_iff η _).mpr hη
  let z : X hpow := (hηt.toLp (cubeToTorus η), 0)
  have hz : densityRep hpow z =ᵐ[cubeMeasure d] η := by
    apply (cubeToTorus_ae_eq_iff _ _).mp
    rw [cubeToTorus_densityRep]
    exact hηt.coeFn_toLp
  have hzK : z ∈ K hpow := by
    have hn := (cubeToTorus_ae_iff η (fun r => 0 ≤ r)).mpr hηnonneg
    filter_upwards [hηt.coeFn_toLp, hn] with x hx hn
    exact hx.symm ▸ hn
  have ht := hvi (w + z) (add_mem_K hpow hw hzK)
  rw [add_sub_cancel_left, density_test_apply hmon hpow hV hw hJ0] at ht
  convert ht using 1
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  rw [hx]

/-- A variational solution has nonpositive Hamilton–Jacobi residual almost everywhere. -/
theorem hjb_inequality_of_vi_of_regularizer (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {J : X hpow → StrongDual ℝ (X hpow)} {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hJ0 : ∀ η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d), J w (η, 0) = 0)
    (hvi : ∀ v ∈ K hpow, 0 ≤ (A hmon hpow hV + ε • J) w (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, valueRep hpow w x +
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) - V x ≤ 0 := by
  let f : Field d := fun x => -valueRep hpow w x -
    Hfin H x (gradientRep hpow w x) (densityRep hpow w x) + V x
  have hf : Integrable f (cubeMeasure d) :=
    (memLp_densityCoefficient hmon hpow hV hw).integrable
      (ENNReal.one_le_ofReal.mpr (betaBar'_gt_one hpow.hβ).le)
  have hn : 0 ≤ᵐ[cubeMeasure d] f := by
    apply ae_nonneg_of_forall_setIntegral_nonneg hf
    intro s hs _
    have hη : MemLpPer (ENNReal.ofReal (betaBar hpow.β))
        (s.indicator (fun _ => (1 : ℝ))) :=
      (memLp_const 1).indicator hs.nullMeasurableSet
    have hηnonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ s.indicator (fun _ => (1 : ℝ)) x := by
      filter_upwards with x
      exact indicator_nonneg (fun _ _ => zero_le_one) x
    have ht := nonneg_density_pairing hmon hpow hV hw hJ0 hvi hη hηnonneg
    have heq : (fun x => f x * s.indicator (fun _ => (1 : ℝ)) x) = s.indicator f := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    change 0 ≤ ∫ x, f x * s.indicator (fun _ => (1 : ℝ)) x ∂cubeMeasure d at ht
    rwa [heq, integral_indicator hs] at ht
  filter_upwards [hn] with x hx
  dsimp [f] at hx
  linarith

/-- The density times the Hamilton–Jacobi residual is integrable and vanishes. -/
theorem hjb_complementarity_of_vi_of_regularizer (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {J : X hpow → StrongDual ℝ (X hpow)} {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hJ0 : ∀ η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d), J w (η, 0) = 0)
    (hvi : ∀ v ∈ K hpow, 0 ≤ (A hmon hpow hV + ε • J) w (v - w)) :
    let f : Field d := fun x => densityRep hpow w x * (valueRep hpow w x +
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) - V x)
    Integrable f (cubeMeasure d) ∧ (∀ᵐ x ∂cubeMeasure d, f x = 0) ∧
      (∫ x, f x ∂cubeMeasure d) = 0 := by
  let g : Field d := fun x => (-valueRep hpow w x -
    Hfin H x (gradientRep hpow w x) (densityRep hpow w x) + V x) * densityRep hpow w x
  have hg : Integrable g (cubeMeasure d) :=
    (integrable_operator_terms hmon hpow hV hw w).1
  have hnonneg : 0 ≤ᵐ[cubeMeasure d] g := by
    filter_upwards [hjb_inequality_of_vi_of_regularizer hmon hpow hV hw hJ0 hvi,
      densityRep_nonneg hpow hw] with x hx hm
    exact mul_nonneg (by linarith) hm
  have hzeroK : (0, w.2) ∈ K hpow := by
    filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d)]
      with x hx
    change 0 ≤ (0 : Lp ℝ _ (torusMeasure d)) x
    rw [hx]
    exact le_refl 0
  have ht := hvi (0, w.2) hzeroK
  have heq : (0, w.2) - w = -(w.1, 0) := by ext <;> simp
  rw [heq, map_neg, density_test_apply hmon hpow hV hw hJ0] at ht
  have hsame : densityRep hpow (w.1, 0) = densityRep hpow w := rfl
  rw [hsame] at ht
  have hint : (∫ x, g x ∂cubeMeasure d) = 0 :=
    le_antisymm (by linarith) (integral_nonneg_of_ae hnonneg)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hg).mp hint
  have hf : (fun x => densityRep hpow w x * (valueRep hpow w x +
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) - V x)) = -g := by
    funext x
    dsimp [g]
    ring
  dsimp only
  rw [hf]
  refine ⟨hg.neg, ?_, ?_⟩
  · filter_upwards [hae] with x hx
    rw [congrFun hf x]
    change -g x = 0
    change g x = 0 at hx
    rw [hx, neg_zero]
  · change (∫ x, -g x ∂cubeMeasure d) = 0
    rw [integral_neg, hint, neg_zero]

/-- The Hamilton–Jacobi residual vanishes almost everywhere on positive density. -/
theorem hjb_eq_of_density_pos_of_vi_of_regularizer (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {J : X hpow → StrongDual ℝ (X hpow)} {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hJ0 : ∀ η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d), J w (η, 0) = 0)
    (hvi : ∀ v ∈ K hpow, 0 ≤ (A hmon hpow hV + ε • J) w (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, 0 < densityRep hpow w x → valueRep hpow w x +
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) - V x = 0 := by
  filter_upwards [(hjb_complementarity_of_vi_of_regularizer hmon hpow hV hw hJ0 hvi).2.1]
    with x hx
  intro hm
  exact (mul_eq_zero.mp hx).resolve_left hm.ne'

/-- Every Sobolev test satisfies the integrable regularized transport identity. -/
theorem transport_of_vi_of_regularizer (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {J : X hpow → StrongDual ℝ (X hpow)} {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ (A hmon hpow hV + ε • J) w (v - w))
    (ν : AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hpow.α hpow.β))) :
    let f : Field d := fun x =>
      (densityRep hpow w x - 1) * valueRep hpow (0, ν) x +
        dotProduct (simpleFlux DpH x (gradientRep hpow w x) (densityRep hpow w x))
          (gradientRep hpow (0, ν) x)
    Integrable f (cubeMeasure d) ∧ (∫ x, f x ∂cubeMeasure d) + ε * J w (0, ν) = 0 := by
  obtain ⟨_, hj, hm⟩ := integrable_operator_terms hmon hpow hV hw (0, ν)
  refine ⟨hm.add hj, ?_⟩
  have hp := hvi (w + (0, ν)) (show w + (0, ν) ∈ K hpow by simpa [K] using hw)
  have hn := hvi (w - (0, ν)) (show w - (0, ν) ∈ K hpow by simpa [K] using hw)
  rw [add_sub_cancel_left] at hp
  have hsub : w - (0, ν) - w = -(0, ν) := by abel
  rw [hsub, map_neg] at hn
  have hz : (A hmon hpow hV + ε • J) w (0, ν) = 0 := by linarith
  change A hmon hpow hV w (0, ν) + ε * J w (0, ν) = 0 at hz
  rw [A_apply hmon hpow hV hw] at hz
  convert hz using 2
  apply integral_congr_ae
  have hmzero : densityRep hpow (0, ν) =ᵐ[cubeMeasure d] fun _ => 0 := by
    apply (cubeToTorus_ae_eq_iff _ _).mp
    rw [cubeToTorus_densityRep]
    exact Lp.coeFn_zero ℝ _ _
  filter_upwards [hmzero] with x hx
  simp [hx, add_comm]

/-- Each of the four terms in the energy identity is integrable for every admissible pair. -/
theorem integrable_energy_terms (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : X hpow} (hw : w ∈ K hpow) :
    Integrable (valueRep hpow w) (cubeMeasure d) ∧
    Integrable (fun x => densityRep hpow w x *
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x)) (cubeMeasure d) ∧
    Integrable (fun x => dotProduct
      (simpleFlux DpH x (gradientRep hpow w x) (densityRep hpow w x))
        (gradientRep hpow w x)) (cubeMeasure d) ∧
    Integrable (fun x => V x * densityRep hpow w x) (cubeMeasure d) := by
  let := (ofReal_betaBar_holderConjugate hpow.hβ).symm
  refine ⟨(memLp_valueRep hpow w).integrable (gradientExponentFact hpow).out, ?_,
    (integrable_operator_terms hmon hpow hV hw w).2.1,
    hV.integrable_mul (memLp_densityRep hpow w)⟩
  simpa only [mul_comm] using integrable_Hfin_mul hmon hpow (memLp_densityRep hpow w)
    (memLp_gradientRep hpow w) (densityRep_nonneg hpow hw) (memLp_densityRep hpow w)

/-- The finite energy integral plus the regularizer energy `ε J w w` is zero. -/
theorem energy_identity_of_vi_of_regularizer (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {J : X hpow → StrongDual ℝ (X hpow)} {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ (A hmon hpow hV + ε • J) w (v - w)) :
    let f : Field d := fun x => -valueRep hpow w x - densityRep hpow w x *
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) +
      dotProduct (simpleFlux DpH x (gradientRep hpow w x) (densityRep hpow w x))
        (gradientRep hpow w x) + V x * densityRep hpow w x
    Integrable f (cubeMeasure d) ∧ 0 = (∫ x, f x ∂cubeMeasure d) + ε * J w w := by
  obtain ⟨hu, hH, hJ, hVm⟩ := integrable_energy_terms hmon hpow hV hw
  refine ⟨((hu.neg.sub hH).add hJ).add hVm, ?_⟩
  have hzeroK : (0 : X hpow) ∈ K hpow := by
    filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d)]
      with x hx
    change 0 ≤ (0 : Lp ℝ _ (torusMeasure d)) x
    rw [hx]
    exact le_refl 0
  have hn := hvi 0 hzeroK
  have hp := hvi (w + w) (add_mem_K hpow hw hw)
  rw [zero_sub, map_neg] at hn
  rw [add_sub_cancel_left] at hp
  have hz : (A hmon hpow hV + ε • J) w w = 0 := by linarith
  change A hmon hpow hV w w + ε * J w w = 0 at hz
  rw [A_apply hmon hpow hV hw] at hz
  refine hz.symm.trans ?_
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring

/-- A variational solution has nonpositive Hamilton–Jacobi residual almost everywhere. -/
theorem hjb_inequality_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, valueRep hpow w x +
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) - V x ≤ 0 :=
  hjb_inequality_of_vi_of_regularizer (J := valueRegularizer hpow) hmon hpow hV hw
    (valueRegularizer_apply_density hpow w) hvi

/-- The density times the Hamilton–Jacobi residual is integrable and vanishes. -/
theorem hjb_complementarity_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    let f : Field d := fun x => densityRep hpow w x * (valueRep hpow w x +
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) - V x)
    Integrable f (cubeMeasure d) ∧ (∀ᵐ x ∂cubeMeasure d, f x = 0) ∧
      (∫ x, f x ∂cubeMeasure d) = 0 :=
  hjb_complementarity_of_vi_of_regularizer (J := valueRegularizer hpow) hmon hpow hV hw
    (valueRegularizer_apply_density hpow w) hvi

/-- The Hamilton–Jacobi residual vanishes almost everywhere on positive density. -/
theorem hjb_eq_of_density_pos_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, 0 < densityRep hpow w x → valueRep hpow w x +
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) - V x = 0 :=
  hjb_eq_of_density_pos_of_vi_of_regularizer (J := valueRegularizer hpow) hmon hpow hV hw
    (valueRegularizer_apply_density hpow w) hvi

/-- Every Sobolev test satisfies the integrable regularized transport identity. -/
theorem transport_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w))
    (ν : AnalysisBase.Sobolev.Torus.W1p d
      (ENNReal.ofReal (gammaBar hpow.α hpow.β))) :
    let f : Field d := fun x =>
      (densityRep hpow w x - 1) * valueRep hpow (0, ν) x +
        dotProduct (simpleFlux DpH x (gradientRep hpow w x) (densityRep hpow w x))
          (gradientRep hpow (0, ν) x)
    Integrable f (cubeMeasure d) ∧
      (∫ x, f x ∂cubeMeasure d) + ε *
        AnalysisBase.Sobolev.Torus.regularizerIso
          (gammaBar_gt_one hpow.hα hpow.hβ) w.2 ν = 0 :=
  transport_of_vi_of_regularizer (J := valueRegularizer hpow) hmon hpow hV hw hvi ν

/-- The finite energy integral plus the value-function regularizer energy is zero. -/
theorem energy_identity_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    let f : Field d := fun x => -valueRep hpow w x - densityRep hpow w x *
      Hfin H x (gradientRep hpow w x) (densityRep hpow w x) +
      dotProduct (simpleFlux DpH x (gradientRep hpow w x) (densityRep hpow w x))
        (gradientRep hpow w x) + V x * densityRep hpow w x
    Integrable f (cubeMeasure d) ∧
      0 = (∫ x, f x ∂cubeMeasure d) + ε *
        AnalysisBase.Sobolev.Torus.regularizerIso
          (gammaBar_gt_one hpow.hα hpow.hβ) w.2 w.2 :=
  energy_identity_of_vi_of_regularizer (J := valueRegularizer hpow) hmon hpow hV hw hvi

end
end

end MFG.Weak.PowerGrowth
