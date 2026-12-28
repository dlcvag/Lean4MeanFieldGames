/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-!
# The tilt of a Lipschitz graph along a transversal direction

Let `a : E d → ℝ` be `C`-Lipschitz and let `β ∈ E d` satisfy `C ‖β‖ < 1`. Then the shear
`tilt β (s, y) = (s, y - s β)` is a volume-preserving linear homeomorphism of `ℝ × E d`, and the
region `{a y < s}` above the graph of `a` is mapped to the region above the graph of a Lipschitz
function `ã` (`exists_tiltGraph`): `ã y'` is the fixed point of the contraction
`s ↦ a (y' + s β)`. The direction `α = (α₀, α₀ β)` is mapped to the vertical `(α₀, 0)`, so a
direction transversal to the graph, `α₀ > C ‖α'‖`, becomes vertical (Temam and Strang, *Functions
of bounded deformation* (1980), (1.10)).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- The shear `(s, y) ↦ (s, y - s β)`. -/
def tilt (β : E d) (p : ℝ × E d) : ℝ × E d := (p.1, p.2 - p.1 • β)

/-- The inverse shear `(s, y') ↦ (s, y' + s β)`. -/
def untilt (β : E d) (p : ℝ × E d) : ℝ × E d := (p.1, p.2 + p.1 • β)

theorem untilt_tilt (β : E d) (p : ℝ × E d) : untilt β (tilt β p) = p := by
  simp [untilt, tilt]

theorem tilt_untilt (β : E d) (p : ℝ × E d) : tilt β (untilt β p) = p := by
  simp [untilt, tilt]

theorem continuous_tilt (β : E d) : Continuous (tilt β) :=
  continuous_fst.prodMk (continuous_snd.sub (continuous_fst.smul continuous_const))

theorem continuous_untilt (β : E d) : Continuous (untilt β) :=
  continuous_fst.prodMk (continuous_snd.add (continuous_fst.smul continuous_const))

/-- The shear as a homeomorphism. -/
def tiltHomeo (β : E d) : (ℝ × E d) ≃ₜ (ℝ × E d) where
  toFun := tilt β
  invFun := untilt β
  left_inv := untilt_tilt β
  right_inv := tilt_untilt β
  continuous_toFun := continuous_tilt β
  continuous_invFun := continuous_untilt β

/-- The shear as a measurable equivalence. -/
def tiltMEquiv (β : E d) : (ℝ × E d) ≃ᵐ (ℝ × E d) := (tiltHomeo β).toMeasurableEquiv

/-- The shear preserves Lebesgue measure. -/
theorem measurePreserving_tilt (β : E d) :
    MeasurePreserving (tilt β) (volume : Measure (ℝ × E d)) volume := by
  have h := MeasurePreserving.skew_product (μa := (volume : Measure ℝ)) (μb := volume)
    (μc := (volume : Measure (E d))) (μd := volume) (f := id) (MeasurePreserving.id _)
    (g := fun (s : ℝ) (y : E d) => y - s • β)
    (by exact (continuous_snd.sub (continuous_fst.smul continuous_const)).measurable)
    (Eventually.of_forall fun s => by
      have := (measurePreserving_sub_right (volume : Measure (E d)) (s • β)).map_eq
      simpa using this)
  exact h

/-- The inverse shear preserves Lebesgue measure. -/
theorem measurePreserving_untilt (β : E d) :
    MeasurePreserving (untilt β) (volume : Measure (ℝ × E d)) volume := by
  have h := MeasurePreserving.skew_product (μa := (volume : Measure ℝ)) (μb := volume)
    (μc := (volume : Measure (E d))) (μd := volume) (f := id) (MeasurePreserving.id _)
    (g := fun (s : ℝ) (y : E d) => y + s • β)
    (by exact (continuous_snd.add (continuous_fst.smul continuous_const)).measurable)
    (Eventually.of_forall fun s => by
      have := (measurePreserving_add_right (volume : Measure (E d)) (s • β)).map_eq
      simpa using this)
  exact h

theorem norm_untilt_le (β : E d) (p : ℝ × E d) : ‖untilt β p‖ ≤ (1 + ‖β‖) * ‖p‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  have h1 : ‖p.1‖ ≤ max ‖p.1‖ ‖p.2‖ := le_max_left _ _
  have h2 : ‖p.2‖ ≤ max ‖p.1‖ ‖p.2‖ := le_max_right _ _
  have hn : 0 ≤ max ‖p.1‖ ‖p.2‖ := (norm_nonneg _).trans h1
  refine max_le ?_ ?_
  · show ‖p.1‖ ≤ _
    nlinarith [mul_nonneg (norm_nonneg β) hn]
  · show ‖p.2 + p.1 • β‖ ≤ _
    calc ‖p.2 + p.1 • β‖ ≤ ‖p.2‖ + ‖p.1 • β‖ := norm_add_le _ _
      _ = ‖p.2‖ + ‖p.1‖ * ‖β‖ := by rw [norm_smul]
      _ ≤ (1 + ‖β‖) * max ‖p.1‖ ‖p.2‖ := by nlinarith [norm_nonneg β, norm_nonneg p.1]

theorem norm_tilt_le (β : E d) (p : ℝ × E d) : ‖tilt β p‖ ≤ (1 + ‖β‖) * ‖p‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  have h1 : ‖p.1‖ ≤ max ‖p.1‖ ‖p.2‖ := le_max_left _ _
  have h2 : ‖p.2‖ ≤ max ‖p.1‖ ‖p.2‖ := le_max_right _ _
  have hn : 0 ≤ max ‖p.1‖ ‖p.2‖ := (norm_nonneg _).trans h1
  refine max_le ?_ ?_
  · show ‖p.1‖ ≤ _
    nlinarith [mul_nonneg (norm_nonneg β) hn]
  · show ‖p.2 - p.1 • β‖ ≤ _
    calc ‖p.2 - p.1 • β‖ ≤ ‖p.2‖ + ‖p.1 • β‖ := norm_sub_le _ _
      _ = ‖p.2‖ + ‖p.1‖ * ‖β‖ := by rw [norm_smul]
      _ ≤ (1 + ‖β‖) * max ‖p.1‖ ‖p.2‖ := by nlinarith [norm_nonneg β, norm_nonneg p.1]

/-- **The tilted graph.** If `a` is `C`-Lipschitz and `C ‖β‖ < 1`, there is a Lipschitz `ã` with
`a (y' + s β) < s ↔ ã y' < s`; it is characterised by `ã y' = a (y' + ã y' β)`. -/
theorem exists_tiltGraph {a : E d → ℝ} {C : ℝ≥0} (hC : LipschitzWith C a) (β : E d)
    (hκ : C * ‖β‖₊ < 1) :
    ∃ ã : E d → ℝ, (∃ C' : ℝ≥0, LipschitzWith C' ã) ∧ (∀ y' s, a (y' + s • β) < s ↔ ã y' < s) ∧
      ∀ y', ã y' = a (y' + ã y' • β) := by
  set K : ℝ≥0 := C * ‖β‖₊ with hK
  have hF : ∀ y' : E d, ContractingWith K (fun s : ℝ => a (y' + s • β)) := fun y' => by
    refine ⟨hκ, LipschitzWith.of_dist_le_mul fun s t => ?_⟩
    calc dist (a (y' + s • β)) (a (y' + t • β)) ≤ C * dist (y' + s • β) (y' + t • β) :=
          hC.dist_le_mul _ _
      _ = K * dist s t := by
          rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, hK]
          push_cast
          ring
  set ã : E d → ℝ := fun y' => ContractingWith.fixedPoint _ (hF y') with hã
  have hfix : ∀ y', ã y' = a (y' + ã y' • β) := fun y' =>
    (ContractingWith.fixedPoint_isFixedPt (hF y')).symm
  have hK1 : (K : ℝ) < 1 := by exact_mod_cast hκ
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hlip : ∀ y' s t, |a (y' + s • β) - a (y' + t • β)| ≤ K * |s - t| := fun y' s t => by
    have := (hF y').2.dist_le_mul s t
    rwa [Real.dist_eq, Real.dist_eq] at this
  refine ⟨ã, ?_, fun y' s => ?_, hfix⟩
  · refine ⟨Real.toNNReal (C / (1 - K)), LipschitzWith.of_dist_le_mul fun y1 y2 => ?_⟩
    have h1 := hfix y1
    have h2 := hfix y2
    have h3 : |a (y1 + ã y1 • β) - a (y2 + ã y1 • β)| ≤ C * dist y1 y2 := by
      have := hC.dist_le_mul (y1 + ã y1 • β) (y2 + ã y1 • β)
      rwa [Real.dist_eq, dist_add_right] at this
    have h4 := hlip y2 (ã y1) (ã y2)
    have h5 : |ã y1 - ã y2| ≤ C * dist y1 y2 + K * |ã y1 - ã y2| := by
      calc |ã y1 - ã y2| = |a (y1 + ã y1 • β) - a (y2 + ã y2 • β)| := by rw [← h1, ← h2]
        _ = |(a (y1 + ã y1 • β) - a (y2 + ã y1 • β)) +
              (a (y2 + ã y1 • β) - a (y2 + ã y2 • β))| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add h3 h4)
    have h6 : (1 - K) * |ã y1 - ã y2| ≤ C * dist y1 y2 := by linarith
    rw [Real.dist_eq, Real.coe_toNNReal ((C : ℝ) / (1 - (K : ℝ))) (div_nonneg C.2 (by linarith))]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  · have hfs : a (y' + ã y' • β) = ã y' := (hfix y').symm
    have hl := hlip y' s (ã y')
    rw [hfs] at hl
    have hl' := abs_le.1 hl
    constructor
    · intro hs
      by_contra hn
      rcases (not_lt.1 hn).lt_or_eq with h | h
      · -- `s < ã`
        have : s < a (y' + s • β) := by nlinarith [abs_of_neg (sub_neg.2 h)]
        linarith
      · rw [h, ← hfix y'] at hs
        exact lt_irrefl _ hs
    · intro hs
      have : s - ã y' = |s - ã y'| := (abs_of_pos (sub_pos.2 hs)).symm
      nlinarith

end

end AnalysisBase.BoundedVariation
