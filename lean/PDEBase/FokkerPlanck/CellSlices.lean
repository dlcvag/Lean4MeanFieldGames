/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Slices of functions on the space-time cylinder

Regularity of the spatial and temporal slices of `f : EuclideanSpace ℝ (Fin d) × ℝ → F`
that is smooth on the closed cylinder `univ ×ˢ Icc 0 T`, and continuity of the derivative along
time. These are the facts the Fokker–Planck estimates use to apply one-variable and
periodic-cell calculus to slices.

This is the family for functions on the product space. Time-dependent code that works with the
curried form `u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` keeps its own statements.
-/

open Set
open scoped ContDiff

namespace PDEBase.FokkerPlanck.CellSlices

/-- A spatial slice of a function that is `Cᵏ` on the closed cylinder is `Cᵏ`. -/
theorem contDiff_slice_x {d : ℕ} {T : ℝ} {k : WithTop ℕ∞} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin d) × ℝ → F}
    (hf : ContDiffOn ℝ k f (univ ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ k (fun x => f (x, t)) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, ht⟩

/-- A temporal slice of a function that is `Cᵏ` on the closed cylinder is `Cᵏ` on `[0, T]`. -/
theorem contDiffOn_slice_t {d : ℕ} {T : ℝ} {k : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (univ ×ˢ Icc 0 T)) (x : EuclideanSpace ℝ (Fin d)) :
    ContDiffOn ℝ k (fun s => f (x, s)) (Icc 0 T) :=
  hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hs => ⟨trivial, hs⟩

/-- The time derivative of a slice of a `C¹` function on the closed cylinder is the
derivative of `f` in the direction `(0, 1)`. -/
theorem hasDerivWithinAt_slice_t_eq {d : ℕ} {T : ℝ}
    {f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (univ ×ˢ Icc 0 T))
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => f (x, s))
      (fderivWithin ℝ f (univ ×ˢ Icc 0 T) (x, t) (0, 1)) (Icc 0 T) t := by
  have hdiff : HasFDerivWithinAt f (fderivWithin ℝ f (univ ×ˢ Icc 0 T) (x, t))
      (univ ×ˢ Icc 0 T) (x, t) :=
    (hf.differentiableOn one_ne_zero (x, t) ⟨trivial, ht⟩).hasFDerivWithinAt
  have hpath : HasDerivWithinAt (fun s : ℝ => (x, s)) (0, 1) (Icc 0 T) t :=
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  exact hdiff.comp_hasDerivWithinAt t hpath fun _ hs => ⟨trivial, hs⟩

/-- The time derivative of the slices of a `C¹` function on the closed cylinder is
continuous on the cylinder. -/
theorem continuousOn_derivWithin_slice_t {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (univ ×ˢ Icc 0 T)) :
    ContinuousOn (fun z : EuclideanSpace ℝ (Fin d) × ℝ =>
      derivWithin (fun s => f (z.1, s)) (Icc 0 T) z.2) (univ ×ˢ Icc 0 T) := by
  have hQ : UniqueDiffOn ℝ (univ ×ˢ Icc 0 T) :=
    (uniqueDiffOn_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).prod (uniqueDiffOn_Icc hT)
  have hcont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin d) × ℝ =>
      fderivWithin ℝ f (univ ×ˢ Icc 0 T) z (0, 1)) (univ ×ˢ Icc 0 T) :=
    (hf.continuousOn_fderivWithin hQ le_rfl).clm_apply continuousOn_const
  refine hcont.congr fun z hz => ?_
  exact (hasDerivWithinAt_slice_t_eq hf z.1 hz.2).derivWithin (uniqueDiffOn_Icc hT z.2 hz.2)

end PDEBase.FokkerPlanck.CellSlices
