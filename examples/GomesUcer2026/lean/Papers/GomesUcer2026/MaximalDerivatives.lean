/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalBounds
import AnalysisBase.BoundedVariation.CylinderBVInteriorTraces

/-!
# `prop:u-derivatives-bound:mfgsolution`

Gomes and Üçer, `main.tex` 2951-2975: for `u ∈ 𝒰(m)`,
`∫ d(u_t)⁺ ≤ C + ∫ u⁻(0)`, `∫ |Du|^α ≤ C + C ∫ u⁻(0)` and `sup_s ∫ u⁻(s⁻) ≤ C + ∫ u⁻(0)`.

* `setIntegral_mul_rnDeriv_le`: `∫_S φ τ^ac ≤ ∫_S φ dτ`, for a nonnegative bounded `φ`, when the
  singular part of `τ` is nonnegative (the restricted form of `integral_mul_rnDeriv_le`).
* `negPart_univ_le`: `∫ d(u_t)⁻ ≤ ∫ w` when `-u_t ≤ w` in the sense of measures.
* `posPart_univ_le`: the first bound; `∫ d(u_t)⁺` is the mass of the positive Jordan part of `τ`.
* `integral_norm_pow_le`: the second bound.
* `integral_negPart_leftTrace_le`: the third bound, for `s ∈ (0,T)`, with `u(s⁻)` the averaged
  `L¹` left trace of `exists_interior_traces`; `integral_negPart_terminal_le` is the case `s = T`.

The constant of each bound depends on `m`, `D`, and not on `u`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section SetIntegral

variable {X : Type*} [MeasurableSpace X]

/-- `∫_S φ τ^ac dμ ≤ ∫_S φ dτ` for `φ ≥ 0` bounded and measurable, when the singular part of `τ`
is nonnegative. -/
theorem setIntegral_mul_rnDeriv_le (μ : Measure X) [IsFiniteMeasure μ] (τ : SignedMeasure X)
    (hs : ∀ A : Set X, MeasurableSet A → 0 ≤ τ.singularPart μ A) {S : Set X}
    (hS : MeasurableSet S) {φ : X → ℝ} (hφm : Measurable φ) (hφ : ∀ x, 0 ≤ φ x) {C : ℝ}
    (hC : ∀ x, φ x ≤ C) :
    (∫ x in S, φ x * τ.rnDeriv μ x ∂μ) ≤ ∫ᵛ x in S, φ x ∂•τ := by
  have hrn : Integrable (τ.rnDeriv μ) μ := SignedMeasure.integrable_rnDeriv τ μ
  have hbd : ∀ x, ‖φ x‖ ≤ C := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ x)]; exact hC x
  have hdec : τ = τ.singularPart μ + μ.withDensityᵥ (τ.rnDeriv μ) :=
    (SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := τ) (μ := μ)).symm
  have hres : τ.restrict S = (τ.singularPart μ).restrict S +
      (μ.restrict S).withDensityᵥ (τ.rnDeriv μ) := by
    conv_lhs => rw [hdec]
    rw [VectorMeasure.restrict_add]
    congr 1
    ext B hB
    rw [VectorMeasure.restrict_apply _ hS hB, withDensityᵥ_apply hrn (hB.inter hS),
      withDensityᵥ_apply (hrn.restrict) hB, Measure.restrict_restrict hB, inter_comm]
  have hi1 : ((τ.singularPart μ).restrict S).Integrable φ :=
    integrable_of_bounded_signed _ hφm.aestronglyMeasurable (Eventually.of_forall hbd)
  have hi2 : ((μ.restrict S).withDensityᵥ (τ.rnDeriv μ)).Integrable φ :=
    integrable_withDensityᵥ_bounded hrn.restrict hφm.aestronglyMeasurable
      (Eventually.of_forall hbd)
  have hsing : 0 ≤ (τ.singularPart μ).restrict S := VectorMeasure.le_iff.mpr fun A hA => by
    simpa [VectorMeasure.restrict_apply _ hS hA] using hs (A ∩ S) (hA.inter hS)
  have h0 := integral_nonneg_of_nonneg_signed _ hsing hφ
  show _ ≤ ∫ᵛ x, φ x ∂•(τ.restrict S)
  rw [hres, VectorMeasure.integral_add_vectorMeasure hi1 hi2,
    integral_withDensityᵥ_bounded hrn.restrict hφm.aestronglyMeasurable
      (Eventually.of_forall hbd)]
  have : (∫ x in S, φ x * τ.rnDeriv μ x ∂μ) = ∫ x, φ x * τ.rnDeriv μ x ∂μ.restrict S := rfl
  linarith

end SetIntegral

section Derivatives

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}

/-- `-τ ≤ w dz` as signed measures, from `τ^s ≥ 0` and `-τ^ac ≤ w`, gives
`τ⁻(Q) ≤ ∫ w` (the negative Jordan part is dominated by `w dz`). -/
theorem negPart_univ_le {w : Q d → ℝ} (hw : Integrable w (cylinderMeasure d T))
    (hw0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ w z)
    (hs : ∀ A : Set (Q d), MeasurableSet A → 0 ≤ τ.singularPart (cylinderMeasure d T) A)
    (hn : ∀ᵐ z ∂cylinderMeasure d T, -(τ.rnDeriv (cylinderMeasure d T) z) ≤ w z) :
    (τ.toJordanDecomposition.negPart univ).toReal ≤ ∫ z, w z ∂cylinderMeasure d T := by
  have hdom : -τ ≤ (cylinderMeasure d T).withDensityᵥ w := by
    intro A hA
    have h1 := apply_eq_singularPart_add_integral (μ := cylinderMeasure d T) τ hA
    have h2 : (-τ) A = -(τ A) := rfl
    rw [withDensityᵥ_apply hw hA, h2, h1]
    have h3 := hs A hA
    have h4 : (∫ z in A, -(τ.rnDeriv (cylinderMeasure d T) z) ∂cylinderMeasure d T) ≤
        ∫ z in A, w z ∂cylinderMeasure d T :=
      integral_mono_ae (SignedMeasure.integrable_rnDeriv τ _).neg.integrableOn hw.integrableOn
        (ae_restrict_of_ae hn)
    rw [integral_neg] at h4
    linarith
  have h := posPart_le_of_le_withDensityᵥ hw hw0 hdom univ MeasurableSet.univ
  rw [SignedMeasure.toJordanDecomposition_neg, JordanDecomposition.neg_posPart] at h
  have h2 : (cylinderMeasure d T).withDensity (fun z => ENNReal.ofReal (w z)) univ =
      ENNReal.ofReal (∫ z, w z ∂cylinderMeasure d T) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hw hw0]
  rw [h2] at h
  exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg_of_ae hw0) h

end Derivatives

section Bounds

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ}

include D in
/-- The weight `w = C (m^{β-1} + V) ∈ L^{β'}` of `hjb-estimated-wo-Du:mfgsolution` is integrable
and nonnegative. -/
theorem weight_facts (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)) :
    Integrable (fun z => D.C * (‖m z‖ ^ (β - 1) + D.V z)) (cylinderMeasure d T) ∧
    ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ D.C * (‖m z‖ ^ (β - 1) + D.V z) := by
  have hβ := D.hβ
  have hbp1 : 1 < bp β := bp_gt_one hβ
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (bp β) := by
    rw [ENNReal.one_le_ofReal]; exact hbp1.le
  have hpow : MemLp (fun z => ‖m z‖ ^ (β - 1)) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) :=
    memLp_pow_of_memLp hβ hm
  refine ⟨(((hpow.add D.potential).const_mul D.C)).integrable hq1, ?_⟩
  filter_upwards [D.potential_one] with z h1
  have := D.hC
  have := Real.rpow_nonneg (norm_nonneg (m z)) (β - 1)
  positivity

end Bounds

section Main

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ}

/-- `∫ (τ^ac)⁺ ≤ τ⁺(Q)` when the singular part of `τ` is nonnegative. -/
theorem integral_posRnDeriv_le {τ : SignedMeasure (Q d)}
    (hs : ∀ A : Set (Q d), MeasurableSet A → 0 ≤ τ.singularPart (cylinderMeasure d T) A) :
    (∫ z, max (τ.rnDeriv (cylinderMeasure d T) z) 0 ∂cylinderMeasure d T) ≤
      (τ.toJordanDecomposition.posPart univ).toReal := by
  set μ := cylinderMeasure d T with hμ
  have hrn : Integrable (τ.rnDeriv μ) μ := SignedMeasure.integrable_rnDeriv τ μ
  have hmeas : Measurable (τ.rnDeriv μ) := SignedMeasure.measurable_rnDeriv τ μ
  set E : Set (Q d) := {z | 0 < τ.rnDeriv μ z} with hE
  have hEm : MeasurableSet E := measurableSet_lt measurable_const hmeas
  have h1 : (∫ z, max (τ.rnDeriv μ z) 0 ∂μ) = ∫ z in E, τ.rnDeriv μ z ∂μ := by
    rw [← integral_indicator hEm]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : 0 < τ.rnDeriv μ z
    · simp [hE, hz, hz.le]
    · simp [hE, hz, not_lt.mp hz]
  have h2 := apply_eq_singularPart_add_integral (μ := μ) τ hEm
  have h3 := hs E hEm
  have h4 := congrArg (fun s : SignedMeasure (Q d) => s E)
    (SignedMeasure.toSignedMeasure_toJordanDecomposition τ)
  simp only [JordanDecomposition.toSignedMeasure,
    Measure.toSignedMeasure_sub_apply hEm] at h4
  have h5 : 0 ≤ τ.toJordanDecomposition.negPart.real E := measureReal_nonneg
  have h6 : τ.toJordanDecomposition.posPart.real E ≤
      τ.toJordanDecomposition.posPart.real univ := measureReal_mono (subset_univ E)
  have h7 : (τ.toJordanDecomposition.posPart).real univ =
      (τ.toJordanDecomposition.posPart univ).toReal := rfl
  rw [h1]
  linarith

/-- The Green formula with the constant test `φ = 1`: `τ(Q) = ∫ b - ∫ a`. -/
theorem measure_univ_eq {u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
    {a bT : UnitAddTorus (Fin d) → ℝ} (hBV : HasAnisotropicBV T u gr τ)
    (htr : HasTimeTraces T u a bT) :
    τ univ = (∫ x, bT x ∂torusMeasure d) - ∫ x, a x ∂torusMeasure d := by
  obtain ⟨a', b', htr', -, hgreen⟩ := bv_time_trace_green u gr τ hBV
  obtain ⟨hae, hbe⟩ := hasTimeTraces_unique htr htr'
  set φ : C1PeriodicTest d := ⟨fun _ => 1, contDiff_const, fun _ _ _ => rfl⟩ with hφ
  obtain ⟨-, -, -, -, hg⟩ := hgreen φ
  have hc : ∀ z, φ.toCylinder z = 1 := fun z => rfl
  have ht : φ.timeDeriv = 0 := funext fun z => by simp [hφ, C1PeriodicTest.timeDeriv]
  rw [ht] at hg
  simp only [Pi.zero_apply, mul_zero, integral_zero, zero_add, hc, mul_one] at hg
  have hν : (torusMeasure d).real univ = 1 := by simp [Measure.real]
  have e1 : ∫ᵛ z, (1 : ℝ) ∂•τ = τ univ := by simp
  rw [e1] at hg
  rw [hg, integral_congr_ae hae, integral_congr_ae hbe]

include D in
/-- **`ut.plus-bound:mfgsolution`** (`main.tex` 2951-2963). -/
theorem posPart_univ_le (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)) :
    ∃ C : ℝ, ∀ (u : Q d → ℝ) (gr : Q d → E d) (τ : SignedMeasure (Q d))
      (a bT : UnitAddTorus (Fin d) → ℝ), IsMFGSolutionCyl D m u gr τ a bT →
      (τ.toJordanDecomposition.posPart univ).toReal ≤ C + ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
  obtain ⟨Ku, hKu0, hKu⟩ := exists_bound_uT D
  obtain ⟨hwi, hw0⟩ := weight_facts D hm
  refine ⟨Ku + ∫ z, D.C * (‖m z‖ ^ (β - 1) + D.V z) ∂cylinderMeasure d T, ?_⟩
  intro u gr τ a bT hsol
  have hn : ∀ᵐ z ∂cylinderMeasure d T,
      -(τ.rnDeriv (cylinderMeasure d T) z) ≤ D.C * (‖m z‖ ^ (β - 1) + D.V z) := by
    filter_upwards [neg_rnDeriv_le D hsol.density_nonneg hsol.hj_le, hsol.density_nonneg]
      with z hz hz0
    simpa only [Real.norm_eq_abs, abs_of_nonneg hz0] using hz
  have hneg := negPart_univ_le hwi hw0 hsol.hj_singular_nonneg hn
  have hU := measure_univ_eq hsol.value_bv hsol.traces
  have hJ : τ univ = (τ.toJordanDecomposition.posPart univ).toReal -
      (τ.toJordanDecomposition.negPart univ).toReal := by
    have h4 := congrArg (fun s : SignedMeasure (Q d) => s univ)
      (SignedMeasure.toSignedMeasure_toJordanDecomposition τ)
    simp only [JordanDecomposition.toSignedMeasure,
      Measure.toSignedMeasure_sub_apply MeasurableSet.univ] at h4
    rw [← h4]; rfl
  have hai : Integrable a (torusMeasure d) := hsol.traces.2.2.1
  have hbi : Integrable bT (torusMeasure d) := hsol.traces.2.2.2.1
  have hν1 : (torusMeasure d).real univ = 1 := by simp [Measure.real]
  have hbK : (∫ x, bT x ∂torusMeasure d) ≤ Ku := by
    have h1 : (∫ x, bT x ∂torusMeasure d) ≤ ∫ x, Ku ∂torusMeasure d := by
      refine integral_mono_ae hbi (integrable_const _) ?_
      filter_upwards [hsol.terminal_le] with x hx
      exact hx.trans ((le_abs_self _).trans (hKu x))
    simpa [hν1] using h1
  have ha : -(∫ x, a x ∂torusMeasure d) ≤ ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
    rw [← integral_neg]
    exact integral_mono hai.neg hai.neg_part (fun x => le_max_left _ _)
  linarith

/-- **`Du-Lalpha:mfgsolution`** (`main.tex` 2964-2966). -/
theorem integral_norm_pow_le (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)) :
    ∃ C : ℝ, ∀ (u : Q d → ℝ) (gr : Q d → E d) (τ : SignedMeasure (Q d))
      (a bT : UnitAddTorus (Fin d) → ℝ), IsMFGSolutionCyl D m u gr τ a bT →
      MemLp gr (ENNReal.ofReal α) (cylinderMeasure d T) →
      ∫ z, ‖gr z‖ ^ α ∂cylinderMeasure d T ≤
        C + D.C * ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
  obtain ⟨C₁, hC₁⟩ := posPart_univ_le D hm
  obtain ⟨hwi, hw0⟩ := weight_facts D hm
  refine ⟨D.C * C₁ + D.C * ∫ z, D.C * (‖m z‖ ^ (β - 1) + D.V z) ∂cylinderMeasure d T, ?_⟩
  intro u gr τ a bT hsol hgm
  have hα := D.hα
  have hCp := D.hC
  have hα0 : 0 < α := by linarith
  have hrn : Integrable (τ.rnDeriv (cylinderMeasure d T)) (cylinderMeasure d T) :=
    SignedMeasure.integrable_rnDeriv τ _
  have hgi : Integrable (fun z => ‖gr z‖ ^ α) (cylinderMeasure d T) := by
    have := hgm.integrable_norm_rpow'
    rwa [ENNReal.toReal_ofReal hα0.le] at this
  have hbound : Integrable (fun z => D.C * max (τ.rnDeriv (cylinderMeasure d T) z) 0 +
      D.C * (D.C * (‖m z‖ ^ (β - 1) + D.V z))) (cylinderMeasure d T) :=
    (hrn.pos_part.const_mul _).add (hwi.const_mul _)
  have hpt : ∀ᵐ z ∂cylinderMeasure d T, ‖gr z‖ ^ α ≤
      D.C * max (τ.rnDeriv (cylinderMeasure d T) z) 0 +
        D.C * (D.C * (‖m z‖ ^ (β - 1) + D.V z)) := by
    filter_upwards [hsol.hj_le, D.growth, hsol.density_nonneg] with z hle hgr hmz
    have h3 := (hgr (gr z) (Real.toNNReal (m z))).2.2
    rw [Real.coe_toNNReal _ hmz] at h3
    rw [Real.norm_of_nonneg hmz]
    have h4 : ‖gr z‖ ^ α / D.C ≤ τ.rnDeriv (cylinderMeasure d T) z +
        D.C * (m z ^ (β - 1) + D.V z) := by linarith
    rw [div_le_iff₀ hCp] at h4
    have h5 := le_max_left (τ.rnDeriv (cylinderMeasure d T) z) 0
    nlinarith
  have h1 := integral_mono_ae hgi hbound hpt
  rw [integral_add (hrn.pos_part.const_mul _) (hwi.const_mul _), integral_const_mul,
    integral_const_mul] at h1
  have h2 := integral_posRnDeriv_le (T := T) hsol.hj_singular_nonneg
  have h3 := hC₁ u gr τ a bT hsol
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) hCp.le
  nlinarith

omit [Fact (1 ≤ b)] [Fact (1 ≤ g)] in
/-- From `a - f ≤ W` a.e. to the bound `∫ f⁻ ≤ ∫ W⁺ + ∫ a⁻`. -/
theorem integral_negPart_le_of_sub_le {a f W : UnitAddTorus (Fin d) → ℝ}
    (ha : Integrable a (torusMeasure d)) (hf : Integrable f (torusMeasure d))
    (hW : Integrable W (torusMeasure d)) (h : ∀ᵐ x ∂torusMeasure d, a x - f x ≤ W x) :
    ∫ x, max (-(f x)) 0 ∂torusMeasure d ≤
      (∫ x, max (W x) 0 ∂torusMeasure d) + ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
  rw [← integral_add hW.pos_part ha.neg_part]
  refine integral_mono_ae hf.neg_part (hW.pos_part.add ha.neg_part) ?_
  filter_upwards [h] with x hx
  have h1 := le_max_left (W x) 0
  have h2 := le_max_right (W x) 0
  have h3 := le_max_left (-(a x)) 0
  have h4 := le_max_right (-(a x)) 0
  refine max_le ?_ (by linarith)
  linarith

include D in
/-- **`u-lower-uniform-in-time.in-terms-of-initial:mfgsolution`** (`main.tex` 2967-2975), for
`s ∈ (0,T)`: the averaged `L¹` left trace `u(s⁻,·)` (the trace on `{s} × 𝕋ᵈ` from the side
`(0,s) × 𝕋ᵈ`) has `∫ u⁻(s⁻) ≤ C + ∫ u⁻(0)`, with `C` independent of `u` and `s`. -/
theorem integral_negPart_leftTrace_le (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)) :
    ∃ C : ℝ, ∀ (u : Q d → ℝ) (gr : Q d → E d) (τ : SignedMeasure (Q d))
      (a bT : UnitAddTorus (Fin d) → ℝ), IsMFGSolutionCyl D m u gr τ a bT →
      ∀ s ∈ Ioo 0 T, ∃ uL : UnitAddTorus (Fin d) → ℝ, Integrable uL (torusMeasure d) ∧
        Tendsto (fun r : ℝ => r⁻¹ *
          ∫ t in Ioo (s - r) s, ∫ x, |u (t, x) - uL x| ∂torusMeasure d) (𝓝[>] 0) (𝓝 0) ∧
        ∫ x, max (-(uL x)) 0 ∂torusMeasure d ≤
          C + ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
  obtain ⟨hwi, hw0⟩ := weight_facts D hm
  set w : Q d → ℝ := fun z => D.C * (‖m z‖ ^ (β - 1) + D.V z) with hwdef
  set W : UnitAddTorus (Fin d) → ℝ := fun x => ∫ t in Ioo 0 T, w (t, x) with hW
  have hwi' : Integrable w ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := hwi
  have hWint : Integrable W (torusMeasure d) := hwi'.integral_prod_right
  refine ⟨∫ x, max (W x) 0 ∂torusMeasure d, ?_⟩
  intro u gr τ a bT hsol s hs
  have hai : Integrable a (torusMeasure d) := hsol.traces.2.2.1
  obtain ⟨hT, hu, -, hτ, htime, -⟩ := hsol.value_bv
  obtain ⟨uL, uR, huL, -, hlim, -, hL, -, -⟩ :=
    AnalysisBase.BoundedVariation.exists_interior_traces hT hu hτ htime hsol.traces hs
  refine ⟨uL, huL, hlim, ?_⟩
  have hn : ∀ᵐ z ∂cylinderMeasure d T,
      -(τ.rnDeriv (cylinderMeasure d T) z) ≤ w z := by
    filter_upwards [neg_rnDeriv_le D hsol.density_nonneg hsol.hj_le, hsol.density_nonneg]
      with z hz hz0
    simpa only [hwdef, Real.norm_eq_abs, abs_of_nonneg hz0] using hz
  have hrn : Integrable (τ.rnDeriv (cylinderMeasure d T)) (cylinderMeasure d T) :=
    SignedMeasure.integrable_rnDeriv τ _
  have key : ∀ θ : SmoothPeriodic d, (∀ x, 0 ≤ θ.toTorus x) →
      ∫ x, (a x - uL x) * θ.toTorus x ∂torusMeasure d ≤ ∫ x, W x * θ.toTorus x ∂torusMeasure d := by
    intro θ hθ
    obtain ⟨C, hC⟩ := exists_bound_toTorus θ
    have hθm : Measurable θ.toTorus := measurable_toTorus θ
    have hθb : ∀ z : Q d, ‖θ.toTorus z.2‖ ≤ C := fun z => hC z.2
    set S : Set (Q d) := Prod.fst ⁻¹' Ioo (0 : ℝ) s with hS
    have hSm : MeasurableSet S := measurable_fst measurableSet_Ioo
    have hmom := AnalysisBase.BoundedVariation.integral_eq_of_moment (τ := τ)
      (f := fun x => uL x - a x) (huL.sub hai) measurableSet_Ioo hL θ
    have hlow := setIntegral_mul_rnDeriv_le (cylinderMeasure d T) τ hsol.hj_singular_nonneg hSm
      (φ := fun z => θ.toTorus z.2) (hθm.comp measurable_snd) (fun z => hθ z.2) (C := C)
      (fun z => (le_abs_self _).trans (by simpa using hC z.2))
    have i1 : Integrable (fun z => θ.toTorus z.2 * τ.rnDeriv (cylinderMeasure d T) z)
        (cylinderMeasure d T) :=
      hrn.bdd_mul ((hθm.comp measurable_snd).aestronglyMeasurable) (Eventually.of_forall hθb)
        |>.congr (Eventually.of_forall fun z => by simp)
    have i2 : Integrable (fun z => θ.toTorus z.2 * w z) (cylinderMeasure d T) :=
      hwi.bdd_mul ((hθm.comp measurable_snd).aestronglyMeasurable) (Eventually.of_forall hθb)
        |>.congr (Eventually.of_forall fun z => by simp)
    have hmono : (∫ z in S, -(θ.toTorus z.2 * w z) ∂cylinderMeasure d T) ≤
        ∫ z in S, θ.toTorus z.2 * τ.rnDeriv (cylinderMeasure d T) z ∂cylinderMeasure d T := by
      refine integral_mono_ae i2.neg.integrableOn i1.integrableOn (ae_restrict_of_ae ?_)
      filter_upwards [hn] with z hz
      have := hθ z.2
      nlinarith
    rw [integral_neg] at hmono
    have hS2 : (∫ z in S, θ.toTorus z.2 * w z ∂cylinderMeasure d T) ≤
        ∫ z, θ.toTorus z.2 * w z ∂cylinderMeasure d T := by
      refine setIntegral_le_integral i2 ?_
      filter_upwards [hw0] with z hz
      exact mul_nonneg (hθ z.2) hz
    have hfub : ∫ z, θ.toTorus z.2 * w z ∂cylinderMeasure d T =
        ∫ x, W x * θ.toTorus x ∂torusMeasure d := by
      have : Integrable (fun z => θ.toTorus z.2 * w z) ((volume.restrict (Ioo 0 T)).prod
          (torusMeasure d)) := i2
      change ∫ z, θ.toTorus z.2 * w z ∂(volume.restrict (Ioo 0 T)).prod (torusMeasure d) = _
      rw [integral_prod_symm _ this]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hW, integral_const_mul]
      rw [mul_comm]
    have hneg : ∫ x, (a x - uL x) * θ.toTorus x ∂torusMeasure d =
        -(∫ x, (uL x - a x) * θ.toTorus x ∂torusMeasure d) := by
      rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [hneg, hmom]
    linarith
  have hfi : Integrable (fun x => a x - uL x) (torusMeasure d) := hai.sub huL
  have hmain := AnalysisBase.Lp.TestPositivity.ae_le_of_integral_mul_le hfi hWint key
  exact integral_negPart_le_of_sub_le hai huL hWint hmain

include D in
/-- The case `s = T` of the third bound: the terminal trace `u(T⁻) = bT`. -/
theorem integral_negPart_terminal_le (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)) :
    ∃ C : ℝ, ∀ (u : Q d → ℝ) (gr : Q d → E d) (τ : SignedMeasure (Q d))
      (a bT : UnitAddTorus (Fin d) → ℝ), IsMFGSolutionCyl D m u gr τ a bT →
      ∫ x, max (-(bT x)) 0 ∂torusMeasure d ≤ C + ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
  set W : UnitAddTorus (Fin d) → ℝ := fun x =>
    ∫ t in Ioo 0 T, D.C * (‖m (t, x)‖ ^ (β - 1) + D.V (t, x)) with hW
  refine ⟨∫ x, max (W x) 0 ∂torusMeasure d, ?_⟩
  intro u gr τ a bT hsol
  obtain ⟨hWint, hab⟩ := initial_sub_terminal_le D hsol hm
  exact integral_negPart_le_of_sub_le hsol.traces.2.2.1 hsol.traces.2.2.2.1 hWint hab


end Main

end

end Papers.GomesUcer2026
