/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceCombine
import AnalysisBase.BoundedVariation.DeformationTraceVerticalLinear
import AnalysisBase.BoundedVariation.DeformationTraceVerticalL1

/-!
# The vector trace of a field of bounded deformation in a Lipschitz chart

Temam and Strang, *Functions of bounded deformation* (1980), proof of Theorem 1.1, steps (2) and
(3). In a Lipschitz chart `c`, let `U` have symmetric gradient `ε` on `chartRegion c` and vanish off
a ball. For every transversal chart direction `α`, `⟨α, U⟩` has a trace `g_α` along `α`
(`HasBDDerivative.traceDataDir`), which is the weak limit of its vertical slice averages
(`TraceDataDir.tendsto_integral_mul_sliceAvg`), so `α ↦ ĝ_α` is linear
(`TraceDataDir.graphTrace_ae_eq_sum`). Choosing `n + 1` transversal directions that span
`ℝ × E n` (`dirBasis`), the traces `ĝ_m` along them determine one integrable vector `γ` with
`ĝ_α = ⟨α, γ⟩` for every transversal `α` (`HasBDDerivative.exists_isChartTrace`): this is
`IsChartTrace`, so the conditional Green formulas of `DeformationTraceCombine` become
unconditional (`HasBDDerivative.exists_green_chart`, `HasBDDerivative.exists_green_chart_boundary`).

* `dirBasis c`, `dirCoef c`, `dirDual c`: the directions `(1, 0)` and `(1, ρ eᵢ)`, the coordinates
  of a direction along them, and the dual vectors with
  `⟨α, dirDual m⟩ = dirCoef m α` (`dirDual_inner`).
* `HasBDDerivative.exists_isChartTrace`: existence of the vector trace.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

noncomputable section

section Directions

variable {n : ℕ}

theorem chartVec_inner_chartVec (c : LipschitzChart n) (α ξ : ℝ × E n) :
    ⟪chartVec c α, chartVec c ξ⟫ = α.1 * ξ.1 + ⟪α.2, ξ.2⟫ := by
  unfold chartVec
  rw [LinearIsometryEquiv.inner_map_map, WithLp.prod_inner_apply]
  simp [mul_comm]

/-- The chart direction as a linear map. -/
def chartVecL (c : LipschitzChart n) : (ℝ × E n) →ₗ[ℝ] E (n + 1) where
  toFun := chartVec c
  map_add' := chartVec_add c
  map_smul' := fun t α => chartVec_smul c t α

theorem chartVec_sum (c : LipschitzChart n) {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (v : ι → ℝ × E n) : chartVec c (∑ i ∈ s, t i • v i) = ∑ i ∈ s, t i • chartVec c (v i) := by
  have := map_sum (chartVecL c) (fun i => t i • v i) s
  simp only [map_smul] at this
  exact this

/-- The radius `ρ = 1 / (C + 1)` of the tangential component of the transversal directions. -/
def dirRadius (c : LipschitzChart n) : ℝ := 1 / ((c.lip : ℝ) + 1)

theorem dirRadius_pos (c : LipschitzChart n) : 0 < dirRadius c := by
  unfold dirRadius; positivity

theorem lip_mul_dirRadius_lt (c : LipschitzChart n) : (c.lip : ℝ) * dirRadius c < 1 := by
  unfold dirRadius
  rw [mul_one_div, div_lt_one (by positivity)]
  linarith

/-- `n + 1` transversal directions: `(1, 0)` and `(1, ρ eᵢ)`. -/
def dirBasis (c : LipschitzChart n) : Option (Fin n) → ℝ × E n
  | none => (1, 0)
  | some i => (1, dirRadius c • EuclideanSpace.single i (1 : ℝ))

/-- The coordinates of a direction along `dirBasis`. -/
def dirCoef (c : LipschitzChart n) : Option (Fin n) → ℝ × E n → ℝ
  | none, α => α.1 - (dirRadius c)⁻¹ * ∑ i, α.2 i
  | some i, α => (dirRadius c)⁻¹ * α.2 i

/-- The dual vectors: `⟨α, dirDual m⟩ = dirCoef m α`. -/
def dirDual (c : LipschitzChart n) : Option (Fin n) → ℝ × E n
  | none => (1, -(dirRadius c)⁻¹ • ∑ i, EuclideanSpace.single i (1 : ℝ))
  | some i => (0, (dirRadius c)⁻¹ • EuclideanSpace.single i (1 : ℝ))

theorem dirBasis_adm (c : LipschitzChart n) (m : Option (Fin n)) :
    0 < (dirBasis c m).1 ∧ c.lip * ‖dirSlope (dirBasis c m)‖₊ < 1 := by
  cases m with
  | none =>
    refine ⟨one_pos, ?_⟩
    simp [dirBasis, dirSlope]
  | some i =>
    refine ⟨one_pos, ?_⟩
    have hρ := dirRadius_pos c
    have h1 : (c.lip : ℝ) * ‖dirSlope (dirBasis c (some i))‖ < 1 := by
      have : ‖dirSlope (dirBasis c (some i))‖ = dirRadius c := by
        simp [dirBasis, dirSlope, norm_smul, abs_of_pos hρ]
      rw [this]
      exact lip_mul_dirRadius_lt c
    exact_mod_cast h1

theorem sum_dirCoef_smul_dirBasis (c : LipschitzChart n) (α : ℝ × E n) :
    ∑ m, dirCoef c m α • dirBasis c m = α := by
  have hρ := (dirRadius_pos c).ne'
  rw [Fintype.sum_option]
  refine Prod.ext ?_ ?_
  · simp [dirCoef, dirBasis, Prod.fst_sum, Finset.mul_sum]
  · ext j
    simp [dirCoef, dirBasis, Prod.snd_sum, Pi.single_apply, smul_smul]
    field_simp

theorem dirDual_inner (c : LipschitzChart n) (α : ℝ × E n) (m : Option (Fin n)) :
    α.1 * (dirDual c m).1 + ⟪α.2, (dirDual c m).2⟫ = dirCoef c m α := by
  cases m with
  | none =>
    simp [dirDual, dirCoef, inner_sum, inner_smul_right, Finset.mul_sum, sub_eq_add_neg,
      EuclideanSpace.inner_single_right]
  | some i =>
    simp [dirDual, dirCoef, inner_smul_right, EuclideanSpace.inner_single_right]

theorem eq_zero_of_inner_dirBasis (c : LipschitzChart n) {v : E (n + 1)}
    (h : ∀ m, ⟪chartVec c (dirBasis c m), v⟫ = 0) : v = 0 := by
  have h1 : ⟪v, v⟫ = 0 := by
    have := sum_dirCoef_smul_dirBasis c (chartVecSymm c v)
    have e : v = ∑ m, dirCoef c m (chartVecSymm c v) • chartVec c (dirBasis c m) := by
      conv_lhs => rw [← chartVec_chartVecSymm c v, ← this]
      exact chartVec_sum c _ _ _
    have e2 : ⟪v, v⟫ = ⟪∑ m, dirCoef c m (chartVecSymm c v) • chartVec c (dirBasis c m), v⟫ :=
      congrArg (fun x => ⟪x, v⟫) e
    rw [e2, sum_inner]
    simp [real_inner_smul_left, h]
  exact inner_self_eq_zero.1 h1

end Directions

section Field

variable {n : ℕ} {c : LipschitzChart n} {U : E (n + 1) → E (n + 1)}
  {ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))}

/-- `⟨α, U⟩` in chart coordinates, extended by zero below the graph. -/
def chartScalar (c : LipschitzChart n) (U : E (n + 1) → E (n + 1)) (α : ℝ × E n) :
    ℝ × E n → ℝ :=
  (aboveGraph c.graph).indicator fun p => ⟪chartVec c α, U (chartEquiv c p)⟫

/-- The measure `αᵀ ε α` in chart coordinates. -/
def chartMeasure (c : LipschitzChart n) (ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1)))
    (α : ℝ × E n) : SignedMeasure (ℝ × E n) :=
  (directionalMeasure ε (chartVec c α)).map (chartEquiv c).symm

theorem HasBDDerivative.traceDataDir' (hε : HasBDDerivative (chartRegion c) U ε)
    (hU0 : ∃ M, ∀ x : E (n + 1), M < ‖x‖ → U x = 0) {α : ℝ × E n} (hα : 0 < α.1)
    (htrans : c.lip * ‖dirSlope α‖₊ < 1) :
    TraceDataDir c.lip α c.graph (chartScalar c U α) (chartMeasure c ε α) :=
  hε.traceDataDir c (isOpen_chartRegion c) (chartEquiv_preimage_chartRegion c) hU0 hα htrans

theorem chartScalar_eq_sum (c : LipschitzChart n) (U : E (n + 1) → E (n + 1)) (α : ℝ × E n)
    (p : ℝ × E n) :
    chartScalar c U α p = ∑ m, dirCoef c m α * chartScalar c U (dirBasis c m) p := by
  unfold chartScalar
  by_cases hp : p ∈ aboveGraph c.graph
  · simp only [indicator_of_mem hp]
    have : chartVec c α = ∑ m, dirCoef c m α • chartVec c (dirBasis c m) := by
      conv_lhs => rw [← sum_dirCoef_smul_dirBasis c α]
      exact chartVec_sum c _ _ _
    rw [this, sum_inner]
    simp only [real_inner_smul_left]
  · simp [indicator_of_notMem hp]

/-- **The vector trace of a field of bounded deformation in a Lipschitz chart exists** (Temam and
Strang, proof of Theorem 1.1, steps (2) and (3)): there is one integrable vector `γ` whose pairing
with every transversal chart direction `α` is the trace of `⟨α, U⟩` along `α`. -/
theorem HasBDDerivative.exists_isChartTrace (hε : HasBDDerivative (chartRegion c) U ε)
    (hU0 : ∃ M, ∀ x : E (n + 1), M < ‖x‖ → U x = 0) :
    ∃ γ : E n → E (n + 1), Measurable γ ∧ Integrable γ ∧ IsChartTrace c hε hU0 γ := by
  have hadm := dirBasis_adm c
  have h' : ∀ m, TraceDataDir c.lip (dirBasis c m) c.graph (chartScalar c U (dirBasis c m))
      (chartMeasure c ε (dirBasis c m)) := fun m => hε.traceDataDir' hU0 (hadm m).1 (hadm m).2
  have hex : ∀ m, ∃ g, IsDirTrace (h' m) g := fun m => (h' m).exists_trace
  choose g' hg' using hex
  have hint : ∀ m, Integrable (graphTrace c.graph (dirBasis c m) (g' m)) := fun m =>
    (h' m).integrable_graphTrace' (hg' m)
  set G : Option (Fin n) → E n → ℝ := fun m => (hint m).aestronglyMeasurable.mk _ with hG
  have hGm : ∀ m, Measurable (G m) := fun m =>
    (hint m).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hGae : ∀ m, graphTrace c.graph (dirBasis c m) (g' m) =ᵐ[volume] G m := fun m =>
    (hint m).aestronglyMeasurable.ae_eq_mk
  have hGint : ∀ m, Integrable (G m) := fun m => (hint m).congr (hGae m)
  refine ⟨fun y => ∑ m, G m y • chartVec c (dirDual c m), ?_, ?_, ?_⟩
  · exact Finset.measurable_sum _ fun m _ => (hGm m).smul_const _
  · exact integrable_finsetSum _ fun m _ => (hGint m).smul_const _
  · intro α hα htrans g hg
    have hlin := (hε.traceDataDir' hU0 hα htrans).graphTrace_ae_eq_sum h' hg' hg
      (fun m => dirCoef c m α) (chartScalar_eq_sum c U α)
    filter_upwards [hlin, ae_all_iff.2 hGae] with y hy hGy
    rw [hy]
    simp only [inner_sum, real_inner_smul_right, chartVec_inner_chartVec]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← hGy m, ← dirDual_inner c α m, mul_comm]

/-- **The Green formula (1.6) in a Lipschitz chart, with no assumption on the trace.** -/
theorem HasBDDerivative.exists_green_chart (hε : HasBDDerivative (chartRegion c) U ε)
    (hU0 : ∃ M, ∀ x : E (n + 1), M < ‖x‖ → U x = 0) :
    ∃ γ : E n → E (n + 1), Integrable γ ∧
      ∀ {Φ : E (n + 1) → ℝ}, ContDiff ℝ ∞ Φ → HasCompactSupport Φ → ∀ i j : Fin (n + 1),
        (∫ x in chartRegion c, (U x i * coordDeriv Φ j x + U x j * coordDeriv Φ i x) / 2) +
            ∫ᵛ x, Φ x ∂• ε i j =
          - ∫ y, Φ (chartEquiv c (c.graph y, y)) *
            ((γ y i * chartNormal c y j + γ y j * chartNormal c y i) / 2) := by
  obtain ⟨γ, -, hγi, hγ⟩ := hε.exists_isChartTrace hU0
  exact ⟨γ, hγi, fun hΦ hΦc i j => hε.green_chart c hU0 hγi hγ hΦ hΦc i j⟩

/-- **The Green formula (1.6) on the boundary of `Ω`, in a Lipschitz chart, with no assumption on
the trace.** -/
theorem HasBDDerivative.exists_green_chart_boundary {Ω : Set (E (n + 1))} {x₀ : E (n + 1)}
    (hfit : c.Fits Ω x₀) (hε : HasBDDerivative (chartRegion c) U ε)
    (hU0 : ∃ M, ∀ x : E (n + 1), M < ‖x‖ → U x = 0) :
    ∃ Γ : E (n + 1) → E (n + 1), Measurable Γ ∧
      ∀ {Φ : E (n + 1) → ℝ}, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
        tsupport Φ ⊆ ball x₀ c.radius → ∀ i j : Fin (n + 1),
        (∫ x in chartRegion c, (U x i * coordDeriv Φ j x + U x j * coordDeriv Φ i x) / 2) +
            ∫ᵛ x, Φ x ∂• ε i j =
          ∫ x, Φ x * ((Γ x i * c.outwardNormal x j + Γ x j * c.outwardNormal x i) / 2)
            ∂Sobolev.boundaryMeasure Ω := by
  obtain ⟨γ, hγm, hγi, hγ⟩ := hε.exists_isChartTrace hU0
  refine ⟨fun x => γ ((chartEquiv c).symm x).2, hγm.comp (measurable_snd.comp
    (chartEquiv c).symm.measurable), fun hΦ hΦc hΦB i j => ?_⟩
  exact hε.green_chart_boundary c hfit hU0 hγi hγ
    (Γ := fun x => γ ((chartEquiv c).symm x).2)
    (hγm.comp (measurable_snd.comp (chartEquiv c).symm.measurable))
    (fun y => by simp) hΦ hΦc hΦB i j

/-- **The vector trace is the weak limit of the vertical slice averages.** -/
theorem IsChartTrace.tendsto_sliceAvg {hε : HasBDDerivative (chartRegion c) U ε}
    {hU0 : ∃ M, ∀ x : E (n + 1), M < ‖x‖ → U x = 0} {γ : E n → E (n + 1)}
    (hγ : IsChartTrace c hε hU0 γ) {α : ℝ × E n} (hα : 0 < α.1)
    (htrans : c.lip * ‖dirSlope α‖₊ < 1) {ψ : E n → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) :
    Tendsto (fun δ => ∫ y, ψ y * sliceAvg c.graph (chartScalar c U α) δ y) (𝓝[>] 0)
      (𝓝 (∫ y, ψ y * ⟪chartVec c α, γ y⟫)) := by
  obtain ⟨g, hg⟩ := (hε.traceDataDir' hU0 hα htrans).exists_trace
  have h1 := (hε.traceDataDir' hU0 hα htrans).tendsto_integral_mul_sliceAvg hg hψ hψc
  have h2 := hγ α hα htrans g hg
  convert h1 using 2
  exact integral_congr_ae (by filter_upwards [h2] with y hy; rw [← hy])

/-- **The vertical slice averages of every transversal component converge in `L¹` to the
corresponding component of the vector trace.** -/
theorem IsChartTrace.tendsto_integral_abs_sliceAvg_sub {hε : HasBDDerivative (chartRegion c) U ε}
    {hU0 : ∃ M, ∀ x : E (n + 1), M < ‖x‖ → U x = 0} {γ : E n → E (n + 1)}
    (hγ : IsChartTrace c hε hU0 γ) {α : ℝ × E n} (hα : 0 < α.1)
    (htrans : c.lip * ‖dirSlope α‖₊ < 1) :
    Tendsto (fun δ => ∫ y, |sliceAvg c.graph (chartScalar c U α) δ y - ⟪chartVec c α, γ y⟫|)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨g, hg⟩ := (hε.traceDataDir' hU0 hα htrans).exists_trace
  have h1 := (hε.traceDataDir' hU0 hα htrans).tendsto_integral_abs_sliceAvg_sub hg
  have h2 := hγ α hα htrans g hg
  refine h1.congr fun δ => ?_
  refine integral_congr_ae ?_
  filter_upwards [h2] with y hy
  rw [hy]

/-- **The vector trace is unique** almost everywhere. -/
theorem IsChartTrace.ae_eq {hε : HasBDDerivative (chartRegion c) U ε}
    {hU0 : ∃ M, ∀ x : E (n + 1), M < ‖x‖ → U x = 0} {γ₁ γ₂ : E n → E (n + 1)}
    (h₁ : IsChartTrace c hε hU0 γ₁) (h₂ : IsChartTrace c hε hU0 γ₂) :
    γ₁ =ᵐ[volume] γ₂ := by
  have hadm := dirBasis_adm c
  have hm : ∀ m, ∀ᵐ y : E n, ⟪chartVec c (dirBasis c m), γ₁ y⟫ =
      ⟪chartVec c (dirBasis c m), γ₂ y⟫ := fun m => by
    obtain ⟨g, hg⟩ := (hε.traceDataDir' hU0 (hadm m).1 (hadm m).2).exists_trace
    filter_upwards [h₁ _ (hadm m).1 (hadm m).2 g hg, h₂ _ (hadm m).1 (hadm m).2 g hg]
      with y hy1 hy2 using hy1.symm.trans hy2
  filter_upwards [ae_all_iff.2 hm] with y hy
  have := eq_zero_of_inner_dirBasis c (v := γ₁ y - γ₂ y) fun m => by
    rw [inner_sub_right, hy m, sub_self]
  exact sub_eq_zero.1 this

end Field

end

end AnalysisBase.BoundedVariation
