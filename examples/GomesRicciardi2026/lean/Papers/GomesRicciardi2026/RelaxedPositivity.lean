/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVDefs
import AnalysisBase.BoundedVariation.BoxBVTestExt

/-!
# A signed measure that is nonnegative on nonnegative smooth tests is nonnegative

Record: `docs/proposals/GR-RELAX-1.md`. A paper-independent lemma used for the
equivalent forms of the Hamilton–Jacobi inequality (packet P5, step 2): the distributional
inequality `-v_t + H ≤ α` against nonnegative `C¹` tests with compact support in the open cylinder
says that the finite signed measure `v_t - (H - α) dz` is nonnegative on every nonnegative smooth
test, and one needs that it is a nonnegative measure (`gap:measure-order`).

* `measure_le_of_smooth_tests`: two finite measures with `∫ψ dM ≤ ∫ψ dP` for all nonnegative smooth
  `ψ` with compact support in an open `U` satisfy `M A ≤ P A` for every measurable `A ⊆ U`.
* `signed_nonneg_of_smooth_tests`: a finite signed measure with zero variation outside `U` and
  `0 ≤ ∫ᵛ ψ ∂•ν` for all nonnegative smooth `ψ` with compact support in `U` satisfies `0 ≤ ν A`
  for every measurable set `A`.

The proof is the one of `boxBV_measure_eq_of_smooth_tests` (library): the square of a smooth
approximation of `√χ` for a cutoff `χ` gives a nonnegative smooth test close to `χ`; inner and outer
regularity pass from compact sets inside open sets to measurable sets; mutual singularity of the
Jordan parts finishes. The file is paper-independent and would live in
`lean/AnalysisBase/BoundedVariation/`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace Papers.GomesRicciardi2026

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- A compact set inside an open set inside `U`: the integral inequality for nonnegative smooth
tests bounds the mass of `K` by that of `V`. -/
theorem measure_le_of_smooth_tests_compact {U : Set X} {P M : Measure X} [IsFiniteMeasure P]
    [IsFiniteMeasure M]
    (h : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∀ x, 0 ≤ ψ x) → ∫ x, ψ x ∂M ≤ ∫ x, ψ x ∂P)
    {K V : Set X} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) (hVU : V ⊆ U) :
    M K ≤ P V := by
  obtain ⟨χ, hχc, hχs, hχV, hχ1, hχI⟩ := AnalysisBase.BoundedVariation.boxBV_exists_cutoff hV hK hKV
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => (hχI x).1
  have hχ1' : ∀ x, χ x ≤ 1 := fun x => (hχI x).2
  have hχoff : ∀ x, x ∉ V → χ x = 0 := fun x hx => by
    by_contra hne
    exact hx (hχV (subset_tsupport _ hne))
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      M.real K ≤ P.real V + 3 * ε * (P.real univ + M.real univ) := by
    intro ε hε hε1
    have hGc : Continuous fun x => Real.sqrt (χ x) := Real.continuous_sqrt.comp hχc
    have hGs : HasCompactSupport fun x => Real.sqrt (χ x) :=
      hχs.comp_left (g := Real.sqrt) Real.sqrt_zero
    have hGV : tsupport (fun x => Real.sqrt (χ x)) ⊆ V := by
      refine (closure_mono ?_).trans hχV
      intro x hx
      by_contra hne
      exact hx (by simp [not_not.mp hne])
    obtain ⟨ψ0, hψ0, hψ0c, hψ0V, hψ0G⟩ :=
      AnalysisBase.BoundedVariation.boxBV_exists_smooth_approx hV hGc hGs hGV hε
    have hψ : ContDiff ℝ ∞ fun x => ψ0 x * ψ0 x := hψ0.mul hψ0
    have hψc : HasCompactSupport fun x => ψ0 x * ψ0 x := hψ0c.mul_left
    have hψU : tsupport (fun x => ψ0 x * ψ0 x) ⊆ U :=
      (tsupport_mul_subset_left (f := ψ0) (g := ψ0)).trans (hψ0V.trans hVU)
    have hψ2 := h _ hψ hψc hψU fun x => mul_self_nonneg _
    have herr : ∀ x, |ψ0 x * ψ0 x - χ x| ≤ 3 * ε := by
      intro x
      have hG : Real.sqrt (χ x) * Real.sqrt (χ x) = χ x := Real.mul_self_sqrt (hχ0 x)
      have hs0 : 0 ≤ Real.sqrt (χ x) := Real.sqrt_nonneg _
      have hs1 : Real.sqrt (χ x) ≤ 1 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (hχ1' x)
      have h1 := abs_le.mp (hψ0G x)
      rw [abs_le]
      constructor <;> nlinarith [h1.1, h1.2]
    have hint : ∀ ν : Measure X, [IsFiniteMeasure ν] → Integrable (fun x => ψ0 x * ψ0 x) ν ∧
        Integrable χ ν := fun ν _ =>
      ⟨(hψ0.continuous.mul hψ0.continuous).integrable_of_hasCompactSupport hψc,
        hχc.integrable_of_hasCompactSupport hχs⟩
    have bnd : ∀ ν : Measure X, [IsFiniteMeasure ν] →
        |(∫ x, ψ0 x * ψ0 x ∂ν) - ∫ x, χ x ∂ν| ≤ 3 * ε * ν.real univ := by
      intro ν _
      rw [← integral_sub (hint ν).1 (hint ν).2]
      have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun x => ψ0 x * ψ0 x - χ x)
        (C := 3 * ε) (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using herr x)
      simpa [Real.norm_eq_abs, mul_comm] using this
    have hMK : M.real K ≤ ∫ x, χ x ∂M := by
      have h1 : (∫ x, K.indicator (fun _ => (1 : ℝ)) x ∂M) ≤ ∫ x, χ x ∂M := by
        refine integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet)
          (hint M).2 fun x => ?_
        by_cases hx : x ∈ K
        · simp [hx, hχ1 x hx]
        · simp [hx, hχ0 x]
      simpa [integral_indicator hK.measurableSet, setIntegral_const, measureReal_def] using h1
    have hPV : ∫ x, χ x ∂P ≤ P.real V := by
      have h1 : (∫ x, χ x ∂P) ≤ ∫ x, V.indicator (fun _ => (1 : ℝ)) x ∂P := by
        refine integral_mono (hint P).2
          ((integrable_const (1 : ℝ)).indicator hV.measurableSet) fun x => ?_
        by_cases hx : x ∈ V
        · simp [hx, hχ1' x]
        · simp [hx, hχoff x hx]
      simpa [integral_indicator hV.measurableSet, setIntegral_const, measureReal_def] using h1
    have bP := (abs_le.mp (bnd P)).2
    have bM := (abs_le.mp (bnd M)).1
    nlinarith
  have hreal : M.real K ≤ P.real V := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set c : ℝ := P.real univ + M.real univ with hc
    have hc0 : 0 ≤ c := add_nonneg measureReal_nonneg measureReal_nonneg
    have := key (min 1 (δ / (3 * (c + 1)))) (lt_min one_pos (by positivity)) (min_le_left _ _)
    have h2 : 3 * min 1 (δ / (3 * (c + 1))) * c ≤ δ := by
      have hm : min 1 (δ / (3 * (c + 1))) ≤ δ / (3 * (c + 1)) := min_le_right _ _
      calc 3 * min 1 (δ / (3 * (c + 1))) * c ≤ 3 * (δ / (3 * (c + 1))) * c := by gcongr
        _ ≤ 3 * (δ / (3 * (c + 1))) * (c + 1) := by
            have : 0 ≤ 3 * (δ / (3 * (c + 1))) := by positivity
            nlinarith
        _ = δ := by field_simp
    linarith
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

/-- **Order from smooth tests.** If `∫ψ dM ≤ ∫ψ dP` for every nonnegative smooth `ψ` with compact
support in the open set `U`, then `M A ≤ P A` for every measurable `A ⊆ U`. -/
theorem measure_le_of_smooth_tests {U : Set X} (hU : IsOpen U) {P M : Measure X}
    [IsFiniteMeasure P] [IsFiniteMeasure M]
    (h : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∀ x, 0 ≤ ψ x) → ∫ x, ψ x ∂M ≤ ∫ x, ψ x ∂P)
    {A : Set X} (hA : MeasurableSet A) (hAU : A ⊆ U) : M A ≤ P A := by
  have hPreg : P.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure P
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (ε : ℝ≥0∞) / 2 ≠ 0 := by simpa using hε.ne'
  obtain ⟨K, hKA, hKc, hKlt⟩ := hA.exists_isCompact_lt_add (μ := M) (measure_ne_top _ _)
    (ε := (ε : ℝ≥0∞) / 2) hε'
  obtain ⟨V0, hAV0, hV0, hV0lt⟩ := Set.exists_isOpen_lt_add A (μ := P) (measure_ne_top _ _) hε'
  have hVU : V0 ∩ U ⊆ U := inter_subset_right
  have h1 := measure_le_of_smooth_tests_compact h hKc (hV0.inter hU)
    (fun x hx => ⟨hAV0 (hKA hx), hAU (hKA hx)⟩) hVU
  have h2 : P (V0 ∩ U) ≤ P V0 := measure_mono inter_subset_left
  calc M A ≤ M K + (ε : ℝ≥0∞) / 2 := hKlt.le
    _ ≤ P (V0 ∩ U) + (ε : ℝ≥0∞) / 2 := by gcongr
    _ ≤ P V0 + (ε : ℝ≥0∞) / 2 := by gcongr
    _ ≤ (P A + (ε : ℝ≥0∞) / 2) + (ε : ℝ≥0∞) / 2 := by gcongr
    _ = P A + ε := by rw [add_assoc, ENNReal.add_halves]

/-- **A finite signed measure carried by `U` that is nonnegative on nonnegative smooth tests is a
nonnegative measure.** -/
theorem signed_nonneg_of_smooth_tests {U : Set X} (hU : IsOpen U) {ν : SignedMeasure X}
    (hν : ν.variation Uᶜ = 0)
    (h : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∀ x, 0 ≤ ψ x) → 0 ≤ ∫ᵛ x, ψ x ∂•ν)
    (A : Set X) (hA : MeasurableSet A) : 0 ≤ ν A := by
  set j := ν.toJordanDecomposition with hj
  have hvar : ν.variation = j.posPart + j.negPart := by
    rw [← SignedMeasure.totalVariation_eq_variation]; rfl
  have hP : j.posPart Uᶜ = 0 := le_antisymm
    ((Measure.le_iff'.1 (Measure.le_add_right le_rfl) Uᶜ).trans (by rw [← hvar, hν])) bot_le
  have hM : j.negPart Uᶜ = 0 := le_antisymm
    ((Measure.le_iff'.1 (Measure.le_add_left le_rfl) Uᶜ).trans (by rw [← hvar, hν])) bot_le
  have hint : ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → ν.Integrable ψ :=
    fun ψ hψ hc => hψ.integrable_of_hasCompactSupport hc
  have hle : ∀ B, MeasurableSet B → B ⊆ U → j.negPart B ≤ j.posPart B := by
    intro B hB hBU
    refine measure_le_of_smooth_tests hU (fun ψ hψ hc hs hψ0 => ?_) hB hBU
    have h1 := AnalysisBase.BoundedVariation.integral_signed_eq_jordan ν
      (hint ψ hψ.continuous hc)
    have h2 := h ψ hψ hc hs hψ0
    linarith
  obtain ⟨S, hSm, hS0, hSc⟩ := j.mutuallySingular
  have hMzero : j.negPart = 0 := by
    refine Measure.ext fun B hB => ?_
    have e1 : j.negPart B = j.negPart (B ∩ S) := by
      have : j.negPart (B ∩ Sᶜ) = 0 := measure_mono_null inter_subset_right hSc
      calc j.negPart B = j.negPart (B ∩ S) + j.negPart (B ∩ Sᶜ) :=
            (measure_inter_add_sdiff B hSm).symm
        _ = _ := by rw [this, add_zero]
    have e2 : j.negPart (B ∩ S) = j.negPart (B ∩ S ∩ U) := by
      have : j.negPart (B ∩ S ∩ Uᶜ) = 0 := measure_mono_null inter_subset_right hM
      calc j.negPart (B ∩ S) = j.negPart (B ∩ S ∩ U) + j.negPart ((B ∩ S) \ U) :=
            (measure_inter_add_sdiff _ hU.measurableSet).symm
        _ = _ := by rw [show (B ∩ S) \ U = B ∩ S ∩ Uᶜ from rfl, this, add_zero]
    have e3 := hle (B ∩ S ∩ U) ((hB.inter hSm).inter hU.measurableSet) inter_subset_right
    have e4 : j.posPart (B ∩ S ∩ U) = 0 :=
      measure_mono_null (fun x hx => hx.1.2) hS0
    rw [e1, e2]
    simpa [e4] using e3
  rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real ν hA, ← hj, hMzero]
  simp

end

end Papers.GomesRicciardi2026
