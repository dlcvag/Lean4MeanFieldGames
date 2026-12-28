/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Hausdorff dimension of graphs

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 2.9 (p. 97).

For `f : ℝⁿ → ℝᵐ` and `A ⊆ ℝⁿ` the graph of `f` over `A` is `G(f; A) = {(x, f x) | x ∈ A}` in
`ℝⁿ × ℝᵐ = ℝⁿ⁺ᵐ`. Here `ℝⁿ⁺ᵐ` is `EuclideanSpace ℝ (Fin n ⊕ Fin m)`, and `(x, f x)` is the
vector with coordinates `x` on `Fin n` and `f x` on `Fin m`; the graph is written as the image of
`A` under `x ↦ (x, f x)` (no definition is introduced). `Hdim` is Mathlib's `dimH`; `ℒⁿ(A) > 0` is
`volume A ≠ 0` for the outer measure `volume` on `EuclideanSpace ℝ (Fin n)`, so `A` is arbitrary.

(i) `n ≤ dimH G(f; A)` when `ℒⁿ(A) > 0` (no assumption on `f`); (ii) `dimH G(f; A) = n` when
moreover `f` is Lipschitz.
-/

namespace AnalysisBase.Lp

open MeasureTheory Set
open scoped ENNReal NNReal

variable {n m : ℕ}

/-- A set of positive Lebesgue (outer) measure in `ℝⁿ` has Hausdorff dimension at least `n`. -/
private lemma le_dimH_of_volume_ne_zero {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : volume A ≠ 0) : (n : ℝ≥0∞) ≤ dimH A := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have himg : WithLp.ofLp '' A = (MeasurableEquiv.toLp 2 (Fin n → ℝ)) ⁻¹' A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨WithLp.toLp 2 y, h, by simp⟩
  have h1 : volume (WithLp.ofLp '' A) ≠ 0 := by
    have h := hmp.symm.measure_preimage_equiv A
    rw [MeasurableEquiv.symm_symm] at h
    rw [himg, h]
    exact hA
  have h2 : μH[(n : ℝ≥0)] (WithLp.ofLp '' A) ≠ 0 := by
    have h := hausdorffMeasure_pi_real (ι := Fin n)
    rw [Fintype.card_fin] at h
    rw [NNReal.coe_natCast, h]
    exact h1
  calc (n : ℝ≥0∞) = ((n : ℝ≥0) : ℝ≥0∞) := by simp
    _ ≤ dimH (WithLp.ofLp '' A) := le_dimH_of_hausdorffMeasure_ne_zero h2
    _ ≤ dimH A := (PiLp.lipschitzWith_ofLp 2 _).dimH_image_le A

/-- The squared distance in `ℝⁿ⁺ᵐ` of two points `(x, y)`, `(x', y')` is the sum of the squared
distances of the components. -/
private lemma dist_sq_toLp_sumElim (x x' : EuclideanSpace ℝ (Fin n))
    (y y' : EuclideanSpace ℝ (Fin m)) :
    dist (WithLp.toLp 2 (Sum.elim (WithLp.ofLp x) (WithLp.ofLp y)) :
        EuclideanSpace ℝ (Fin n ⊕ Fin m))
      (WithLp.toLp 2 (Sum.elim (WithLp.ofLp x') (WithLp.ofLp y'))) ^ 2 =
      dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Fintype.sum_sum_type]
  simp

/-- The first-factor projection `ℝⁿ⁺ᵐ → ℝⁿ` is `1`-Lipschitz. -/
private lemma lipschitzWith_proj :
    LipschitzWith 1 (fun p : EuclideanSpace ℝ (Fin n ⊕ Fin m) =>
      (WithLp.toLp 2 (fun i => WithLp.ofLp p (Sum.inl i)) : EuclideanSpace ℝ (Fin n))) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

/-- The map `x ↦ (x, f x)` is Lipschitz if `f` is. -/
private lemma lipschitzWith_graphMap {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m)} (hf : LipschitzWith K f) :
    LipschitzWith (1 + K) (fun x : EuclideanSpace ℝ (Fin n) =>
      (WithLp.toLp 2 (Sum.elim (WithLp.ofLp x) (WithLp.ofLp (f x))) :
        EuclideanSpace ℝ (Fin n ⊕ Fin m))) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 : dist (f x) (f y) ≤ K * dist x y := hf.dist_le_mul x y
  have h2 := dist_sq_toLp_sumElim x y (f x) (f y)
  rw [NNReal.coe_add, NNReal.coe_one]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [h2]
  nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := f x) (y := f y)]

/-- **Hausdorff dimension of graphs, (i)** (Evans–Gariepy, Theorem 2.9(i), p. 97). For any
`f : ℝⁿ → ℝᵐ` and `A ⊆ ℝⁿ` with `ℒⁿ(A) > 0`, the graph `G(f; A)` of `f` over `A` has Hausdorff
dimension at least `n`. -/
theorem le_dimH_graph (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : volume A ≠ 0) :
    (n : ℝ≥0∞) ≤ dimH ((fun x : EuclideanSpace ℝ (Fin n) =>
      (WithLp.toLp 2 (Sum.elim (WithLp.ofLp x) (WithLp.ofLp (f x))) :
        EuclideanSpace ℝ (Fin n ⊕ Fin m))) '' A) := by
  refine (le_dimH_of_volume_ne_zero hA).trans ?_
  have := (lipschitzWith_proj (n := n) (m := m)).dimH_image_le
    ((fun x : EuclideanSpace ℝ (Fin n) =>
      (WithLp.toLp 2 (Sum.elim (WithLp.ofLp x) (WithLp.ofLp (f x))) :
        EuclideanSpace ℝ (Fin n ⊕ Fin m))) '' A)
  rwa [← image_comp, show ((fun p : EuclideanSpace ℝ (Fin n ⊕ Fin m) =>
      (WithLp.toLp 2 (fun i => WithLp.ofLp p (Sum.inl i)) : EuclideanSpace ℝ (Fin n))) ∘
      fun x : EuclideanSpace ℝ (Fin n) =>
        (WithLp.toLp 2 (Sum.elim (WithLp.ofLp x) (WithLp.ofLp (f x))) :
          EuclideanSpace ℝ (Fin n ⊕ Fin m))) = id from by ext; simp, image_id] at this

/-- **Hausdorff dimension of graphs, (ii)** (Evans–Gariepy, Theorem 2.9(ii), p. 97). If moreover
`f : ℝⁿ → ℝᵐ` is Lipschitz, then `dim_H G(f; A) = n`. -/
theorem dimH_graph_eq_of_lipschitzWith {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : LipschitzWith K f)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : volume A ≠ 0) :
    dimH ((fun x : EuclideanSpace ℝ (Fin n) =>
      (WithLp.toLp 2 (Sum.elim (WithLp.ofLp x) (WithLp.ofLp (f x))) :
        EuclideanSpace ℝ (Fin n ⊕ Fin m))) '' A) = n := by
  refine le_antisymm ?_ (le_dimH_graph f hA)
  calc _ ≤ dimH A := (lipschitzWith_graphMap hf).dimH_image_le A
    _ ≤ dimH (univ : Set (EuclideanSpace ℝ (Fin n))) := dimH_mono (subset_univ _)
    _ = n := by rw [Real.dimH_univ_eq_finrank]; simp

end AnalysisBase.Lp
