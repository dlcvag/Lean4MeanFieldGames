/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Sobolev.LipschitzExtensionAux
import AnalysisBase.BoundedVariation.DeformationTraceDirectional
import AnalysisBase.BoundedVariation.DeformationTraceDir

/-!
# Lemma 1.1 for fields of bounded deformation in a Lipschitz chart

The chart coordinates `(s, y) ∈ ℝ × E n` of a `LipschitzChart c` are the ambient point
`chartEquiv c (s, y) = c.motion.symm (toLp (s, y))`, a measure-preserving affine homeomorphism. In
the reduced case of Temam and Strang, *Functions of bounded deformation* (1980), Theorem 1.1, step
(1), `Ω` is the region above the graph in chart coordinates and `u` has compact support in
`Ω ∪ Σ`. Then, for every direction `α` of the chart with `α₀ > C ‖α'‖` (1.10), the function
`f = ⟨α, u⟩` and the measure `αᵀ ε(u) α` satisfy the hypotheses `TraceDataDir` of Lemma 1.1
(`HasBDDerivative.traceDataDir`), so that `DeformationTraceDir` gives the trace of `⟨α, u⟩`, its
Green formula (1.12), the bound (1.19) and the agreement with continuous fields (1.11).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {n : ℕ}

/-- The chart coordinates `(s, y)` as an ambient point, as a measurable equivalence. -/
def chartEquiv (c : LipschitzChart n) : (ℝ × E n) ≃ᵐ E (n + 1) :=
  (MeasurableEquiv.toLp 2 (ℝ × E n)).trans c.motion.symm.toHomeomorph.toMeasurableEquiv

theorem chartEquiv_apply (c : LipschitzChart n) (p : ℝ × E n) :
    chartEquiv c p = c.motion.symm (WithLp.toLp 2 p) := rfl

/-- The ambient direction of a chart direction `α`. -/
def chartVec (c : LipschitzChart n) (α : ℝ × E n) : E (n + 1) :=
  c.motion.symm.linearIsometryEquiv (WithLp.toLp 2 α)

theorem chartEquiv_eq (c : LipschitzChart n) (p : ℝ × E n) :
    chartEquiv c p = c.motion.symm.linearIsometryEquiv (WithLp.toLp 2 p) + c.motion.symm 0 :=
  congrFun (AnalysisBase.Sobolev.affineIsometryEquiv_eq c.motion.symm) _

theorem chartEquiv_line (c : LipschitzChart n) (p α : ℝ × E n) (t : ℝ) :
    chartEquiv c (p + t • α) = chartEquiv c p + t • chartVec c α := by
  rw [chartEquiv_eq, chartEquiv_eq, chartVec, WithLp.toLp_add, WithLp.toLp_smul, map_add,
    map_smul]
  abel

theorem measurePreserving_chartEquiv (c : LipschitzChart n) :
    MeasurePreserving (chartEquiv c) (volume : Measure (ℝ × E n)) volume :=
  (AnalysisBase.Sobolev.measurePreserving_affineIsometryEquiv c.motion.symm).comp
    (WithLp.volume_preserving_toLp ℝ (E n))

theorem contDiff_chartEquiv (c : LipschitzChart n) {k : WithTop ℕ∞} :
    ContDiff ℝ k (chartEquiv c) :=
  (AnalysisBase.Sobolev.contDiff_affineIsometryEquiv c.motion.symm).comp WithLp.contDiff_toLp

theorem contDiff_chartEquiv_symm (c : LipschitzChart n) {k : WithTop ℕ∞} :
    ContDiff ℝ k (chartEquiv c).symm := by
  have : (chartEquiv c).symm = fun x => WithLp.ofLp (c.motion x) := funext fun x => rfl
  rw [this]
  exact WithLp.contDiff_ofLp.comp (AnalysisBase.Sobolev.contDiff_affineIsometryEquiv c.motion)

/-- The chain rule along a chart direction. -/
theorem fderiv_chartEquiv_comp (c : LipschitzChart n) {φ : E (n + 1) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (p α : ℝ × E n) :
    fderiv ℝ (fun q => φ (chartEquiv c q)) p α = fderiv ℝ φ (chartEquiv c p) (chartVec c α) := by
  have hd1 : DifferentiableAt ℝ (fun q => φ (chartEquiv c q)) p :=
    ((hφ.comp (contDiff_chartEquiv c)).differentiable (by simp)) p
  have hd2 : DifferentiableAt ℝ φ (chartEquiv c p) := (hφ.differentiable (by simp)) _
  rw [← hd1.lineDeriv_eq_fderiv, ← hd2.lineDeriv_eq_fderiv]
  unfold lineDeriv
  simp_rw [chartEquiv_line]

/-- The chart coordinates as a homeomorphism. -/
def chartHomeo (c : LipschitzChart n) : (ℝ × E n) ≃ₜ E (n + 1) where
  toEquiv := (chartEquiv c).toEquiv
  continuous_toFun := (contDiff_chartEquiv c (k := 0)).continuous
  continuous_invFun := (contDiff_chartEquiv_symm c (k := 0)).continuous

theorem norm_le_norm_toLp (p : ℝ × E n) : ‖p‖ ≤ ‖WithLp.toLp 2 p‖ := by
  have hsq : ‖(WithLp.toLp 2 p : WithLp 2 (ℝ × E n))‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  rw [Prod.norm_def]
  refine max_le ?_ ?_ <;> refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_ <;> rw [hsq]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

/-- **The hypotheses of Lemma 1.1 for a field of bounded deformation in one chart.** In the
reduced case, where `Ω` is the region above the graph in the coordinates of the chart `c` and `u`
vanishes outside a ball, `f = ⟨α, u⟩` (extended by zero below the graph) and the measure `αᵀεα`
(transported to chart coordinates) satisfy `TraceDataDir` for every chart direction `α` that is
transversal, `C ‖α'‖ < α₀`. -/
theorem HasBDDerivative.traceDataDir (c : LipschitzChart n) {Ω : Set (E (n + 1))}
    {u : E (n + 1) → E (n + 1)}
    {ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))} (hε : HasBDDerivative Ω u ε)
    (hΩo : IsOpen Ω) (hΩ : chartEquiv c ⁻¹' Ω = aboveGraph c.graph)
    (hu0 : ∃ M, ∀ x : E (n + 1), M < ‖x‖ → u x = 0) {α : ℝ × E n} (hα : 0 < α.1)
    (htrans : c.lip * ‖dirSlope α‖₊ < 1) :
    TraceDataDir c.lip α c.graph
      ((aboveGraph c.graph).indicator fun p => ⟪chartVec c α, u (chartEquiv c p)⟫)
      ((directionalMeasure ε (chartVec c α)).map (chartEquiv c).symm) := by
  set e := chartEquiv c with he
  set w := chartVec c α with hw
  set R := aboveGraph c.graph with hR
  have hmp := measurePreserving_chartEquiv c
  have hmemR : ∀ p, e p ∈ Ω ↔ p ∈ R := fun p => by rw [← hΩ]; rfl
  have hgi : Integrable (Ω.indicator fun x => ⟪w, u x⟫) := by
    rw [integrable_indicator_iff hΩo.measurableSet]
    exact (innerSL ℝ w).integrable_comp hε.1
  have hfg : ∀ p, R.indicator (fun p => ⟪w, u (e p)⟫) p =
      (Ω.indicator fun x => ⟪w, u x⟫) (e p) := fun p => by
    by_cases hp : p ∈ R
    · rw [indicator_of_mem hp, indicator_of_mem ((hmemR p).2 hp)]
    · rw [indicator_of_notMem hp, indicator_of_notMem (fun h => hp ((hmemR p).1 h))]
  have hfeq : (R.indicator fun p => ⟪w, u (e p)⟫) =
      fun p => (Ω.indicator fun x => ⟪w, u x⟫) (e p) :=
    funext hfg
  refine ⟨hα, c.lipschitz, htrans, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfeq]
    exact (hmp.integrable_comp_emb e.measurableEmbedding).2 hgi
  · intro p hp
    exact indicator_of_notMem (fun h => absurd h (not_lt.2 hp)) _
  · obtain ⟨M, hM⟩ := hu0
    refine ⟨M + ‖c.motion.symm 0‖, fun p hp => ?_⟩
    have h1 : ‖e p‖ > M := by
      have h2 : e p = c.motion.symm.linearIsometryEquiv (WithLp.toLp 2 p) + c.motion.symm 0 :=
        chartEquiv_eq c p
      have h3 : ‖c.motion.symm.linearIsometryEquiv (WithLp.toLp 2 p)‖ ≥ ‖p‖ := by
        rw [LinearIsometryEquiv.norm_map]; exact norm_le_norm_toLp p
      have h4 : ‖e p‖ ≥ ‖c.motion.symm.linearIsometryEquiv (WithLp.toLp 2 p)‖ -
          ‖c.motion.symm 0‖ := by
        have := norm_sub_le (c.motion.symm.linearIsometryEquiv (WithLp.toLp 2 p) +
          c.motion.symm 0) (c.motion.symm 0)
        rw [add_sub_cancel_right] at this
        rw [h2]
        linarith
      linarith
    simp [hM _ h1]
  · intro A hA hdisj
    have hmeas : Measurable (chartEquiv c).symm := (chartEquiv c).symm.measurable
    rw [VectorMeasure.map_apply _ hmeas hA]
    refine directionalMeasure_carried hε.2.2.2.1 w _ (hmeas hA) ?_
    rw [Set.disjoint_left]
    intro x hx hxΩ
    have hxA : (chartEquiv c).symm x ∈ A := hx
    have hx' : e ((chartEquiv c).symm x) = x := (chartEquiv c).apply_symm_apply x
    exact (Set.disjoint_left.1 hdisj) hxA ((hmemR _).1 (by rw [hx']; exact hxΩ))
  · intro φ hφ hφc hφt
    set φ' : E (n + 1) → ℝ := fun x => φ ((chartEquiv c).symm x) with hφ'
    have hφ's : ContDiff ℝ ∞ φ' := hφ.comp (contDiff_chartEquiv_symm c)
    have hφ'c : HasCompactSupport φ' := hφc.comp_homeomorph (chartHomeo c).symm
    have hφ't : tsupport φ' ⊆ Ω := by
      have h1 : tsupport φ' ⊆ (chartEquiv c).symm ⁻¹' tsupport φ :=
        closure_minimal (fun x hx => subset_tsupport _ (by simpa [hφ'] using hx))
          ((isClosed_tsupport φ).preimage (contDiff_chartEquiv_symm c (k := 0)).continuous)
      intro x hx
      have hx1 := hφt (h1 hx)
      have := (hmemR ((chartEquiv c).symm x)).2 hx1
      rwa [(chartEquiv c).apply_symm_apply] at this
    have key := HasBDDerivative.directional hε w hφ's hφ'c hφ't
    have hfun : (fun q => φ' (chartEquiv c q)) = φ := funext fun q => by simp [hφ']
    have hder : ∀ p, fderiv ℝ φ p α = fderiv ℝ φ' (e p) w := fun p => by
      have := fderiv_chartEquiv_comp c hφ's p α
      rw [hfun] at this
      exact this
    have hint : ∫ p, (R.indicator fun p => ⟪w, u (e p)⟫) p * fderiv ℝ φ p α =
        ∫ x in Ω, ⟪w, u x⟫ * fderiv ℝ φ' x w := by
      rw [← integral_indicator hΩo.measurableSet]
      have hmp' : MeasurePreserving e volume volume := hmp
      have := hmp'.integral_comp' (fun x => Ω.indicator (fun x => ⟪w, u x⟫ *
        fderiv ℝ φ' x w) x)
      rw [← this]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      by_cases hp : p ∈ R
      · rw [indicator_of_mem hp, indicator_of_mem ((hmemR p).2 hp), hder p]
      · rw [indicator_of_notMem hp, indicator_of_notMem (fun h => hp ((hmemR p).1 h))]
        simp
    obtain ⟨B, hB⟩ := hφ.continuous.norm.bounded_above_of_compact_support hφc.norm
    have hφb : ∀ q, |φ q| ≤ B := fun q => by simpa using hB q
    rw [hint, key, jordanIntegral_map_equiv' (directionalMeasure ε w) (chartEquiv c).symm
      hφ.continuous.measurable hφb]
    rfl

end

end AnalysisBase.BoundedVariation
