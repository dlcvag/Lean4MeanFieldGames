/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: orthogonal hyperplane splitting adapted to a unit direction

For `d ≥ 1` and a unit vector `ν` of `ℝ^d`: a linear isometry sending the first basis vector to
`ν`; a measure-preserving equivalence `ℝ × ℝ^(d-1) ≃ᵐ ℝ^d`, `(w, y) ↦ w ν + y_⊥`, giving Fubini
along the direction `ν`, uniformly in `d` (including `d = 1`); and integrability of
`(1 + ‖y‖)^(-(d-1) - δ)` on `ℝ^(d-1)`.
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace AnalysisBase.Lp

/-- A linear isometry of `ℝ^d` sends the first basis vector to any given unit vector. -/
theorem exists_linearIsometryEquiv_map_single {d : ℕ} (hd : 1 ≤ d) {ν : EuclideanSpace ℝ (Fin d)}
    (hν : ‖ν‖ = 1) :
    ∃ R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      R (EuclideanSpace.single ⟨0, hd⟩ 1) = ν := by
  sorry

/-- **Orthogonal hyperplane splitting along every unit direction, uniformly in `d ≥ 1`.** There is
a family `emb ν : ℝ → ℝ^(d-1) → ℝ^d` such that, for each unit vector `ν`:
`(w, y) ↦ emb ν w y` is a measure-preserving measurable equivalence, `⟪ν, emb ν w y⟫ = w`,
`‖emb ν w y‖² = w² + ‖y‖²`, `emb ν w y = w ν + emb ν 0 y`; the transverse integral of the
reflected direction satisfies `∫ f (emb (-ν) w y) dy = ∫ f (emb ν (-w) y) dy`; and Fubini along
`ν` holds: `f ∘ emb ν` is integrable on `ℝ × ℝ^(d-1)` when `f` is integrable and
`∫ f = ∫_ℝ ∫_{ℝ^(d-1)} f (emb ν w y) dy dw`. -/
theorem exists_orthoEmbed_family {d : ℕ} (hd : 1 ≤ d) :
    ∃ emb : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin (d - 1)) →
        EuclideanSpace ℝ (Fin d),
      (∀ ν : EuclideanSpace ℝ (Fin d), ‖ν‖ = 1 →
        (∃ e : ℝ × EuclideanSpace ℝ (Fin (d - 1)) ≃ᵐ EuclideanSpace ℝ (Fin d),
          MeasurePreserving e volume volume ∧ ∀ w y, e (w, y) = emb ν w y) ∧
        (∀ w y, ⟪ν, emb ν w y⟫ = w) ∧
        (∀ w y, ‖emb ν w y‖ ^ 2 = w ^ 2 + ‖y‖ ^ 2) ∧
        (∀ w y, emb ν w y = w • ν + emb ν 0 y)) ∧
      (∀ ν : EuclideanSpace ℝ (Fin d), ‖ν‖ = 1 → ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (w : ℝ),
        ∫ y : EuclideanSpace ℝ (Fin (d - 1)), f (emb (-ν) w y) =
          ∫ y : EuclideanSpace ℝ (Fin (d - 1)), f (emb ν (-w) y)) ∧
      (∀ ν : EuclideanSpace ℝ (Fin d), ‖ν‖ = 1 → ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
        Integrable f volume →
          Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin (d - 1)) ↦ f (emb ν p.1 p.2)) volume ∧
          ∫ x, f x = ∫ w : ℝ, ∫ y : EuclideanSpace ℝ (Fin (d - 1)), f (emb ν w y)) := by
  sorry

/-- Integrability of `(1 + ‖y‖)^(-(d-1) - δ)` on `ℝ^(d-1)` for `δ > 0`, also for `d = 1`
(where `ℝ^0` is a point). -/
theorem integrable_one_add_norm_rpow_neg_sub_one {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin (d - 1)) ↦ (1 + ‖y‖) ^ (-((d - 1 : ℕ) : ℝ) - δ))
      volume := by
  sorry

end AnalysisBase.Lp
