/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.Congestion.Domain
import Papers.FerreiraGomesUcer2025.Congestion.Integrability
import Papers.FerreiraGomesUcer2025.SimplePower.Operator
import AnalysisBase.Spec.Monotone.Basic

/-!
# The congestion mean-field game operator

On the positive-density domain the Hamiltonian and flux have the dual exponents
needed for continuous Lp pairings. Pulling back those pairings constructs the
operator as a continuous linear functional with the prescribed cube integral.
The operator is zero outside the domain and monotone on the domain.
-/

open MeasureTheory Filter
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian AnalysisBase.Domains
open scoped BigOperators ENNReal

namespace Papers.FerreiraGomesUcer2025.Congestion

noncomputable section

private instance cubeMeasure_finite_operator (d : ℕ) : IsFiniteMeasure (cubeMeasure d) :=
  ⟨by rw [SimplePower.cubeMeasure_univ]; exact ENNReal.one_lt_top⟩

/-- The density coefficient belongs to the dual density space. -/
theorem memLp_densityCoefficient {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : X hcong} (hw : w ∈ Kc hcong) :
    MemLpPer (ENNReal.ofReal (betaBar' hcong.β))
      (fun x => -valueRep hcong w x -
        H x (gradientRep hcong w x) (densityRep hcong w x) + V x) := by
  obtain ⟨c, hc, hcm⟩ := hw.1
  exact ((SimplePower.memLp_valueRep_densityDual (spaceData hcong) w).neg.sub
    (memLp_hamiltonian hmon hcong (SimplePower.memLp_densityRep (spaceData hcong) w)
      (SimplePower.memLp_gradientRep (spaceData hcong) w) hc hcm hw.2)).add hV

/-- Each of the three terms defining the operator is integrable. -/
theorem integrable_operator_terms {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : X hcong} (hw : w ∈ Kc hcong) (z : X hcong) :
    Integrable (fun x => (-valueRep hcong w x -
      H x (gradientRep hcong w x) (densityRep hcong w x) + V x) *
        densityRep hcong z x) (cubeMeasure d) ∧
    Integrable (fun x => dotProduct
      (J x (gradientRep hcong w x) (densityRep hcong w x))
        (gradientRep hcong z x)) (cubeMeasure d) ∧
    Integrable (fun x => (densityRep hcong w x - 1) * valueRep hcong z x)
      (cubeMeasure d) := by
  let := (SimplePower.ofReal_betaBar_holderConjugate hcong.hβ).symm
  let := (SimplePower.ofReal_gammaBar_holderConjugate hcong.hα hcong.hβ).symm
  refine ⟨(memLp_densityCoefficient hmon hcong hV hw).integrable_mul
    (SimplePower.memLp_densityRep (spaceData hcong) z),
    integrable_flux_dotProduct hmon.toRegularityH hcong
      (SimplePower.memLp_densityRep (spaceData hcong) w)
      (SimplePower.memLp_gradientRep (spaceData hcong) w)
      ((densityRep_pos hcong hw).mono fun _ hx => hx.le)
      (SimplePower.memLp_gradientRep (spaceData hcong) z), ?_⟩
  exact ((SimplePower.memLp_densityRep_gradientDual (spaceData hcong) w).sub
    (memLp_const 1)).integrable_mul (SimplePower.memLp_valueRep (spaceData hcong) z)

/-- The full formula is integrable, so none of its integrals is a totalized junk value. -/
theorem integrable_operator_integrand {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : X hcong} (hw : w ∈ Kc hcong) (z : X hcong) :
    Integrable (fun x => (-valueRep hcong w x -
      H x (gradientRep hcong w x) (densityRep hcong w x) + V x) *
        densityRep hcong z x +
      dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
        (gradientRep hcong z x) +
      (densityRep hcong w x - 1) * valueRep hcong z x) (cubeMeasure d) := by
  obtain ⟨h₁, h₂, h₃⟩ := integrable_operator_terms hmon hcong hV hw z
  exact (h₁.add h₂).add h₃

/-- The integral formula defines a bounded linear functional in the test pair. -/
theorem exists_operator_functional {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : X hcong} (hw : w ∈ Kc hcong) :
    ∃ L : StrongDual ℝ (X hcong), ∀ z : X hcong,
      L z = ∫ x, (-valueRep hcong w x -
        H x (gradientRep hcong w x) (densityRep hcong w x) + V x) *
          densityRep hcong z x +
        dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
          (gradientRep hcong z x) +
        (densityRep hcong w x - 1) * valueRep hcong z x ∂cubeMeasure d := by
  let := (SimplePower.ofReal_betaBar_holderConjugate hcong.hβ).symm
  let := (SimplePower.ofReal_gammaBar_holderConjugate hcong.hα hcong.hβ).symm
  let : Fact (1 ≤ ENNReal.ofReal (betaBar' hcong.β)) :=
    ⟨ENNReal.one_le_ofReal.mpr (SimplePower.betaBar'_gt_one hcong.hβ).le⟩
  let : Fact (1 ≤ ENNReal.ofReal (Real.conjExponent (gammaBar hcong.α hcong.β))) :=
    ⟨ENNReal.HolderConjugate.one_le _ (ENNReal.ofReal (gammaBar hcong.α hcong.β))⟩
  let f : Field d := fun x => -valueRep hcong w x -
    H x (gradientRep hcong w x) (densityRep hcong w x) + V x
  let j : Fin d → Field d := fun i x =>
    J x (gradientRep hcong w x) (densityRep hcong w x) i
  let k : Field d := fun x => densityRep hcong w x - 1
  have hf := memLp_densityCoefficient hmon hcong hV hw
  have hj (i : Fin d) := memLp_flux_component hmon.toRegularityH hcong
    (SimplePower.memLp_densityRep (spaceData hcong) w)
    (SimplePower.memLp_gradientRep (spaceData hcong) w)
    ((densityRep_pos hcong hw).mono fun _ hx => hx.le) i
  have hk : MemLpPer (ENNReal.ofReal (Real.conjExponent (gammaBar hcong.α hcong.β))) k :=
    (SimplePower.memLp_densityRep_gradientDual (spaceData hcong) w).sub (memLp_const 1)
  let F : StrongDual ℝ (X hcong) :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (torusMeasure d)
      (ENNReal.ofReal (betaBar' hcong.β)) (ENNReal.ofReal (betaBar hcong.β))
      (((cubeToTorus_memLp_iff f _).mpr hf).toLp (cubeToTorus f))).comp
        (ContinuousLinearMap.fst ℝ _ _)
  let FJ (i : Fin d) : StrongDual ℝ (X hcong) :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (torusMeasure d)
      (ENNReal.ofReal (Real.conjExponent (gammaBar hcong.α hcong.β)))
      (ENNReal.ofReal (gammaBar hcong.α hcong.β))
      (((cubeToTorus_memLp_iff (j i) _).mpr (hj i)).toLp (cubeToTorus (j i)))).comp
        ((AnalysisBase.Sobolev.Torus.gradient i).comp (ContinuousLinearMap.snd ℝ _ _))
  let M : StrongDual ℝ (X hcong) :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (torusMeasure d)
      (ENNReal.ofReal (Real.conjExponent (gammaBar hcong.α hcong.β)))
      (ENNReal.ofReal (gammaBar hcong.α hcong.β))
      (((cubeToTorus_memLp_iff k _).mpr hk).toLp (cubeToTorus k))).comp
        (AnalysisBase.Sobolev.Torus.value.comp (ContinuousLinearMap.snd ℝ _ _))
  refine ⟨F + (∑ i : Fin d, FJ i) + M, ?_⟩
  intro z
  have hF : F z = ∫ x, f x * densityRep hcong z x ∂cubeMeasure d :=
    SimplePower.cube_pairing_eq_integral hf z.1
      (SimplePower.cubeToTorus_densityRep (spaceData hcong) z)
  have hJ (i : Fin d) : FJ i z =
      ∫ x, j i x * gradientRep hcong z x i ∂cubeMeasure d :=
    SimplePower.cube_pairing_eq_integral (hj i) (AnalysisBase.Sobolev.Torus.gradient i z.2)
      (SimplePower.cubeToTorus_gradientRep (spaceData hcong) z i)
  have hM : M z = ∫ x, k x * valueRep hcong z x ∂cubeMeasure d :=
    SimplePower.cube_pairing_eq_integral hk (AnalysisBase.Sobolev.Torus.value z.2)
      (SimplePower.cubeToTorus_valueRep (spaceData hcong) z)
  obtain ⟨h₁, h₂, h₃⟩ := integrable_operator_terms hmon hcong hV hw z
  simp only [add_apply, sum_apply, hF, hJ, hM]
  have hsum : (∑ i : Fin d, ∫ x, j i x * gradientRep hcong z x i ∂cubeMeasure d) =
      ∫ x, dotProduct (J x (gradientRep hcong w x)
        (densityRep hcong w x)) (gradientRep hcong z x) ∂cubeMeasure d :=
    (integral_finsetSum Finset.univ
      (f := fun i x => j i x * gradientRep hcong z x i)
      (fun i _ => (hj i).integrable_mul
        (SimplePower.memLp_gradientRep (spaceData hcong) z i))).symm
  rw [hsum]
  calc
    _ = (∫ x, f x * densityRep hcong z x +
        dotProduct (J x (gradientRep hcong w x)
          (densityRep hcong w x)) (gradientRep hcong z x) ∂cubeMeasure d) +
        ∫ x, k x * valueRep hcong z x ∂cubeMeasure d :=
      congrArg (fun r => r + ∫ x, k x * valueRep hcong z x ∂cubeMeasure d)
        (integral_add h₁ h₂).symm
    _ = _ := (integral_add (h₁.add h₂) h₃).symm

/-- The mean-field game operator on the congestion domain, extended by zero elsewhere. -/
def Ac {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    (w : X hcong) : StrongDual ℝ (X hcong) := by
  classical
  exact if hw : w ∈ Kc hcong then (exists_operator_functional hmon hcong hV hw).choose else 0

/-- On the admissible set the operator is the prescribed single cube integral. -/
theorem Ac_apply {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : X hcong} (hw : w ∈ Kc hcong) (z : X hcong) :
    Ac hmon hcong hV w z = ∫ x, (-valueRep hcong w x -
      H x (gradientRep hcong w x) (densityRep hcong w x) + V x) *
        densityRep hcong z x +
      dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
        (gradientRep hcong z x) +
      (densityRep hcong w x - 1) * valueRep hcong z x ∂cubeMeasure d := by
  simp only [Ac, dite_eq_left hw]
  exact (exists_operator_functional hmon hcong hV hw).choose_spec z

/-- Off the congestion domain the total operator is zero. -/
theorem Ac_of_not_mem {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : X hcong} (hw : w ∉ Kc hcong) : Ac hmon hcong hV w = 0 := by
  simp [Ac, hw]

/-- At density one and zero value function, the difference pairing cancels `u` and `V`.
The resulting coercivity integrand is integrable. -/
theorem Ac_sub_base {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {w : X hcong} (hw : w ∈ Kc hcong) :
    let w₀ : X hcong := (Lp.const (ENNReal.ofReal (betaBar hcong.β)) (torusMeasure d) 1, 0)
    let f : Field d := fun x =>
      (dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
          (gradientRep hcong w x) -
        densityRep hcong w x * H x (gradientRep hcong w x) (densityRep hcong w x)) +
        H x (gradientRep hcong w x) (densityRep hcong w x) +
        densityRep hcong w x * H x 0 1 - H x 0 1 -
        dotProduct (DpH x 0 1) (gradientRep hcong w x)
    Integrable f (cubeMeasure d) ∧
      (Ac hmon hcong hV w - Ac hmon hcong hV w₀) (w - w₀) =
        ∫ x, f x ∂cubeMeasure d := by
  let w₀ : X hcong := (Lp.const (ENNReal.ofReal (betaBar hcong.β)) (torusMeasure d) 1, 0)
  let f : Field d := fun x =>
    (dotProduct (J x (gradientRep hcong w x) (densityRep hcong w x))
        (gradientRep hcong w x) -
      densityRep hcong w x * H x (gradientRep hcong w x) (densityRep hcong w x)) +
      H x (gradientRep hcong w x) (densityRep hcong w x) +
      densityRep hcong w x * H x 0 1 - H x 0 1 -
      dotProduct (DpH x 0 1) (gradientRep hcong w x)
  let g : X hcong → Field d := fun v x =>
    (-valueRep hcong v x - H x (gradientRep hcong v x) (densityRep hcong v x) + V x) *
      densityRep hcong (w - w₀) x +
    dotProduct (J x (gradientRep hcong v x) (densityRep hcong v x))
      (gradientRep hcong (w - w₀) x) +
    (densityRep hcong v x - 1) * valueRep hcong (w - w₀) x
  have hw₀ : w₀ ∈ Kc hcong := basePoint_mem_Kc hcong
  have hg := (integrable_operator_integrand hmon hcong hV hw (w - w₀)).sub
    (integrable_operator_integrand hmon hcong hV hw₀ (w - w₀))
  have heq : (fun x => g w x - g w₀ x) =ᵐ[cubeMeasure d] f := by
    filter_upwards [SimplePower.densityRep_sub (spaceData hcong) w w₀,
      SimplePower.valueRep_sub (spaceData hcong) w w₀,
      SimplePower.gradientRep_sub (spaceData hcong) w w₀,
      SimplePower.densityRep_basePoint (spaceData hcong),
      SimplePower.valueRep_basePoint (spaceData hcong),
      SimplePower.gradientRep_basePoint (spaceData hcong)] with x hm hu hp hm₀ hu₀ hp₀
    change densityRep hcong (w - w₀) x =
      densityRep hcong w x - densityRep hcong w₀ x at hm
    change valueRep hcong (w - w₀) x =
      valueRep hcong w x - valueRep hcong w₀ x at hu
    change gradientRep hcong (w - w₀) x =
      gradientRep hcong w x - gradientRep hcong w₀ x at hp
    change densityRep hcong w₀ x = 1 at hm₀
    change valueRep hcong w₀ x = 0 at hu₀
    change gradientRep hcong w₀ x = 0 at hp₀
    dsimp only [g, f]
    rw [hm, hu, hp, hm₀, hu₀, hp₀]
    simp only [sub_zero, hcong.flux_extension.J_of_pos x 0 1 zero_lt_one,
      one_smul, sub_self, zero_mul, add_zero, neg_zero, zero_sub]
    ring
  refine ⟨hg.congr heq, ?_⟩
  change Ac hmon hcong hV w (w - w₀) - Ac hmon hcong hV w₀ (w - w₀) = _
  rw [Ac_apply hmon hcong hV hw, Ac_apply hmon hcong hV hw₀,
    ← integral_sub (integrable_operator_integrand hmon hcong hV hw (w - w₀))
      (integrable_operator_integrand hmon hcong hV hw₀ (w - w₀))]
  exact integral_congr_ae heq

/-- Positive-density Lasry–Lions monotonicity gives nonnegative difference integrands. -/
theorem operator_integrand_difference_nonneg {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J) :
    ∀ᵐ x ∂cubeMeasure d, ∀ (m₁ m₂ u₁ u₂ V : ℝ) (p₁ p₂ : Point d),
      0 < m₁ → 0 < m₂ →
      0 ≤ ((-u₁ - H x p₁ m₁ + V) * (m₁ - m₂) +
        dotProduct (J x p₁ m₁) (p₁ - p₂) + (m₁ - 1) * (u₁ - u₂)) -
        ((-u₂ - H x p₂ m₂ + V) * (m₁ - m₂) +
        dotProduct (J x p₂ m₂) (p₁ - p₂) + (m₂ - 1) * (u₁ - u₂)) := by
  filter_upwards [hmon.monotone] with x hx
  intro m₁ m₂ u₁ u₂ V p₁ p₂ hm₁ hm₂
  have h := hx p₁ m₁ p₂ m₂ hm₁ hm₂
  rw [← hcong.flux_extension.J_of_pos x p₁ m₁ hm₁,
    ← hcong.flux_extension.J_of_pos x p₂ m₂ hm₂, sub_dotProduct] at h
  nlinarith

/-- The congestion operator is monotone on its positive-density domain. -/
theorem isMonotoneOperator_Ac {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) :
    AnalysisBase.Monotone.IsMonotoneOperator (Kc hcong) (Ac hmon hcong hV) := by
  intro w₁ hw₁ w₂ hw₂
  change 0 ≤ Ac hmon hcong hV w₁ (w₁ - w₂) - Ac hmon hcong hV w₂ (w₁ - w₂)
  rw [Ac_apply hmon hcong hV hw₁, Ac_apply hmon hcong hV hw₂,
    ← integral_sub (integrable_operator_integrand hmon hcong hV hw₁ (w₁ - w₂))
      (integrable_operator_integrand hmon hcong hV hw₂ (w₁ - w₂))]
  apply integral_nonneg_of_ae
  filter_upwards [operator_integrand_difference_nonneg hmon hcong,
    densityRep_pos hcong hw₁, densityRep_pos hcong hw₂,
    SimplePower.densityRep_sub (spaceData hcong) w₁ w₂,
    SimplePower.valueRep_sub (spaceData hcong) w₁ w₂,
    SimplePower.gradientRep_sub (spaceData hcong) w₁ w₂] with x hx hm₁ hm₂ hdm hdu hdp
  simpa only [hdm, hdu, hdp, Pi.zero_apply] using hx
    (densityRep hcong w₁ x) (densityRep hcong w₂ x)
    (valueRep hcong w₁ x) (valueRep hcong w₂ x) (V x)
    (gradientRep hcong w₁ x) (gradientRep hcong w₂ x) hm₁ hm₂

end

end Papers.FerreiraGomesUcer2025.Congestion
