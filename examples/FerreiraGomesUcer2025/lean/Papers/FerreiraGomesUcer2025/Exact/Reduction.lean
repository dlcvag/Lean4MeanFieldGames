/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.CaratheodoryVersion
import Papers.FerreiraGomesUcer2025.Spec.Definitions
import Papers.FerreiraGomesUcer2025.Spec.Exact

/-!
# From the paper's form of the hypotheses to the Borel form

The theorems of `Papers.FerreiraGomesUcer2025.MainTheorems` are proved for a Borel measurable and
periodic Hamiltonian, with the sup norm on momenta. This file reduces the paper's form, in the
namespace `StationaryMFGExact`, to that one:

* `exists_borel_version`: a Lebesgue measurable Hamiltonian that is continuous in `(p,m)` agrees,
  for almost every `x` and at every `(p,m)`, with a Borel and periodic one;
* `hypothesisMonotone_of_version`: that version satisfies the Borel form of the hypotheses;
* `norm_le_euclNorm`, `euclNorm_le_mul_norm`: the comparison of the two norms;
* `sobolev_of_challenge`, `sobolev_to_challenge`: the two forms of the weak gradient agree;
* `extendedH_eq_of_version`: the values at zero density agree.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Papers.FerreiraGomesUcer2025.Exact

open StationaryMFGExact

variable {d : ℕ}

/-! ### The two norms -/

theorem norm_le_euclNorm (q : Point d) : ‖q‖ ≤ euclNorm q := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt
    (Finset.single_le_sum (f := fun i => q i ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem euclNorm_nonneg (q : Point d) : 0 ≤ euclNorm q := Real.sqrt_nonneg _

theorem euclNorm_le_mul_norm (q : Point d) : euclNorm q ≤ ((d : ℝ) + 1) * ‖q‖ := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : ∑ i, q i ^ 2 ≤ ∑ _i : Fin d, ‖q‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs (q i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm q i) 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  nlinarith [sq_nonneg ‖q‖, mul_nonneg hd (sq_nonneg ‖q‖), mul_nonneg (mul_nonneg hd hd)
    (sq_nonneg ‖q‖)]

theorem euclNorm_rpow_le (q : Point d) {a : ℝ} (ha : 0 ≤ a) :
    euclNorm q ^ a ≤ ((d : ℝ) + 1) ^ a * ‖q‖ ^ a := by
  rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
  exact Real.rpow_le_rpow (euclNorm_nonneg q) (euclNorm_le_mul_norm q) ha

theorem one_le_rpow_dim (d : ℕ) {a : ℝ} (ha : 0 ≤ a) : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ a :=
  Real.one_le_rpow (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) ha

/-! ### Representatives on the cube -/

/-- The representative in the cube of a point of `ℝ^d`. -/
noncomputable def cubeRep (x : Point d) : Point d := fun i => Int.fract (x i)

theorem cubeRep_eq {x : Point d} (hx : x ∈ UnitCube d) : cubeRep x = x := by
  funext i
  exact Int.fract_eq_self.2 (hx i (mem_univ i))

theorem cubeRep_add (x : Point d) (k : Fin d → ℤ) :
    cubeRep (x + fun i => (k i : ℝ)) = cubeRep x := by
  funext i
  simp [cubeRep]

theorem measurable_cubeRep : Measurable (cubeRep : Point d → Point d) :=
  measurable_pi_iff.2 fun i => measurable_fract.comp (measurable_pi_apply i)

theorem measurableSet_unitCube : MeasurableSet (UnitCube d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem ae_cubeRep : ∀ᵐ x ∂cubeMeasure d, cubeRep x = x := by
  filter_upwards [ae_restrict_mem measurableSet_unitCube] with x hx
  exact cubeRep_eq hx

instance : IsFiniteMeasure (cubeMeasure d) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, UnitCube, volume_pi_pi]
  simp

/-! ### The Borel version of the Hamiltonian -/

/-- **A Lebesgue measurable Hamiltonian has a Borel and periodic version.** If `H` satisfies (H1)
in the paper's sense, a function `H'` that is Borel measurable and periodic in `x` agrees with it,
for almost every `x`, at every momentum and every positive density. -/
theorem exists_borel_version {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} (h : RegularityH H DpH) :
    ∃ H' : Point d → Point d → ℝ → ℝ,
      (∀ p m, IsPeriodic fun x => H' x p m) ∧
      Measurable (fun xpm : Point d × Point d × {m : ℝ // 0 < m} =>
        H' xpm.1 xpm.2.1 xpm.2.2) ∧
      ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m → H' x p m = H x p m := by
  classical
  set K : Set (Point d × ℝ) := {pm | 0 < pm.2} with hK
  have hKo : IsOpen K := isOpen_lt continuous_const continuous_snd
  have hsec : ∀ s : Point d × {m : ℝ // 0 < m},
      AEMeasurable (fun x => H x s.1 s.2) (cubeMeasure d) := by
    intro s
    refine AnalysisBase.Lp.aemeasurable_section_of_aemeasurable_prod
      (f := fun x (pm : Point d × ℝ) => H x pm.1 pm.2) (K := K) h.aemeasurable_H h.continuous_H
      (s := (s.1, (s.2 : ℝ))) s.2.2 fun U hU => ?_
    rw [Measure.restrict_apply' hKo.measurableSet, inter_assoc, inter_self]
    exact (Measure.measure_pos_of_mem_nhds volume (inter_mem hU (hKo.mem_nhds s.2.2))).ne'
  obtain ⟨g, hg, hae⟩ := AnalysisBase.Lp.exists_measurable_ae_eq_of_caratheodory
    (μ := cubeMeasure d) (f := fun x (s : Point d × {m : ℝ // 0 < m}) => H x s.1 s.2) hsec (by
      filter_upwards [h.continuous_H] with x hx
      exact hx.comp_continuous
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) fun s => s.2.2)
  refine ⟨fun x p m => if hm : 0 < m then g (cubeRep x) (p, ⟨m, hm⟩) else 0, ?_, ?_, ?_⟩
  · intro p m k x
    simp only [cubeRep_add]
  · have he : (fun xpm : Point d × Point d × {m : ℝ // 0 < m} =>
        if hm : 0 < (xpm.2.2 : ℝ) then g (cubeRep xpm.1) (xpm.2.1, ⟨xpm.2.2, hm⟩) else 0) =
        fun xpm => Function.uncurry g (cubeRep xpm.1, xpm.2) := by
      funext xpm
      rw [dite_eq_left xpm.2.2.2]
      rfl
    rw [he]
    exact hg.comp ((measurable_cubeRep.comp measurable_fst).prodMk measurable_snd)
  · filter_upwards [hae, ae_cubeRep] with x hx hr p m hm
    simp only [dite_eq_left hm, hr]
    exact congrFun hx (p, ⟨m, hm⟩)

/-- The Borel version of a monotone Hamiltonian satisfies the hypotheses of the Borel form. -/
theorem hypothesisMonotone_of_version {H H' : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} (h : HypothesisMonotone H DpH)
    (hper : ∀ p m, IsPeriodic fun x => H' x p m)
    (hmeas : Measurable (fun xpm : Point d × Point d × {m : ℝ // 0 < m} =>
      H' xpm.1 xpm.2.1 xpm.2.2))
    (hae : ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m → H' x p m = H x p m) :
    StationaryMFGChallenge.Hamiltonian.HypothesisMonotone H' DpH where
  periodic_H p m _ := hper p m
  measurable_H := hmeas
  continuous_H_pm := by
    filter_upwards [h.continuous_H, hae] with x hx he
    exact hx.congr fun pm hpm => he pm.1 pm.2 hpm
  hasFDerivAt_H_p := by
    filter_upwards [h.gradient_H, hae] with x hx he p m hm
    have e : (fun q : Point d => H' x q m) = fun q => H x q m := funext fun q => he q m hm
    rw [e]
    exact hx p m hm
  continuous_DpH_pm := h.continuous_DpH
  monotone := by
    filter_upwards [h.monotone, hae] with x hx he p₁ m₁ p₂ m₂ h₁ h₂
    rw [he p₁ m₁ h₁, he p₂ m₂ h₂]
    exact hx p₁ m₁ p₂ m₂ h₁ h₂

/-- The values at zero density of `H` and its Borel version agree. -/
theorem extendedH_eq_of_version {H H' : Point d → Point d → ℝ → ℝ} {x : Point d}
    (he : ∀ p m, 0 < m → H' x p m = H x p m) (p : Point d) (m : ℝ) :
    StationaryMFGChallenge.Hamiltonian.Hext H' x p m = extendedH H x p m := by
  unfold StationaryMFGChallenge.Hamiltonian.Hext extendedH
  split_ifs with hm
  · rw [he p m hm]
  · congr 1
    funext L
    refine propext (tendsto_congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [he p s hs]

/-! ### Weak gradients -/

/-- The two forms of the classical gradient of a test function are equal. -/
theorem gradient_eq (φ : SmoothPeriodic d) :
    StationaryMFGChallenge.Periodic.SmoothPeriodic.gradient ⟨φ.toFun, φ.smooth, φ.periodic⟩ =
      φ.gradient := by
  funext x i
  change fderiv ℝ φ.toFun x (Pi.basisFun ℝ (Fin d) i) = fderiv ℝ φ.toFun x (Pi.single i 1)
  rw [Pi.basisFun_apply]

theorem sobolev_of_challenge {p : ℝ≥0∞} {u : Field d} {Du : Gradient d}
    (h : StationaryMFGChallenge.Periodic.HasSobolevGradient p u Du) :
    HasSobolevGradient p u Du where
  function_memLp := h.function_memLp
  gradient_memLp := h.gradient_memLp
  integration_by_parts φ i := by
    have := (h.weak_deriv i).2 ⟨φ.toFun, φ.smooth, φ.periodic⟩
    rw [gradient_eq φ] at this
    exact this

theorem sobolev_to_challenge {p : ℝ≥0∞} (hp : 1 ≤ p) {u : Field d} {Du : Gradient d}
    (h : HasSobolevGradient p u Du) :
    StationaryMFGChallenge.Periodic.HasSobolevGradient p u Du where
  function_memLp := h.function_memLp
  gradient_memLp := h.gradient_memLp
  weak_deriv i := by
    refine ⟨(h.gradient_memLp i).mono_exponent hp, fun φ => ?_⟩
    have := h.integration_by_parts ⟨φ.toFun, φ.smooth, φ.periodic⟩ i
    rw [← gradient_eq ⟨φ.toFun, φ.smooth, φ.periodic⟩] at this
    exact this

theorem sobolev_mono {p q : ℝ≥0∞} (hpq : p ≤ q) {u : Field d} {Du : Gradient d}
    (h : HasSobolevGradient q u Du) : HasSobolevGradient p u Du :=
  ⟨h.function_memLp.mono_exponent hpq, fun i => (h.gradient_memLp i).mono_exponent hpq,
    h.integration_by_parts⟩

end Papers.FerreiraGomesUcer2025.Exact
