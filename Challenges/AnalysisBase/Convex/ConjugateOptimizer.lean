/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

/-!
# ConjugateOptimizer

Independent contracts from the GR variational plan, groups G3 and G4.
Sources: Gomes–Ricciardi, `final_version.tex`, lines 445–459, 588–599, 617–659, 1175–1184;
Ekeland–Temam, I §§4–5, pp. 17–21; Rockafellar, Theorems 26.5–26.6,
pp. 258–260. These are derived calculus and compact-maximization statements;
the accompanying notes distinguish the exact scope of each source.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

namespace AnalysisBase.Convex

/-- Uniform coercivity gives joint continuity of the finite-dimensional conjugate. -/
theorem continuous_conjugate {Z : Type*} [TopologicalSpace Z] {d : ℕ}
    (H : Z → EuclideanSpace ℝ (Fin d) → ℝ) (r C : ℝ)
    (hr : 1 < r) (hC : 0 < C) (hcont : Continuous (fun z : Z × EuclideanSpace ℝ (Fin d) =>
      H z.1 z.2))
    (hlower : ∀ z x, C⁻¹ * ‖x‖ ^ r - C ≤ H z x) :
    (∀ z p, conjugate (fun x => (H z x : EReal)) (innerSL ℝ p) ≠ ⊤) ∧
    Continuous (fun z : Z × EuclideanSpace ℝ (Fin d) =>
      (conjugate (fun x => (H z.1 x : EReal)) (innerSL ℝ z.2)).toReal) := by
  sorry

/-- A differentiable strictly convex coercive Hamiltonian has a differentiable strict conjugate. -/
theorem conjugate_optimizer {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (r C : ℝ) (hr : 1 < r) (hC : 0 < C)
    (hstrict : StrictConvexOn ℝ univ H) (hdiff : Differentiable ℝ H)
    (hlower : ∀ x, C⁻¹ * ‖x‖ ^ r - C ≤ H x) :
    StrictConvexOn ℝ univ (fun p =>
      (conjugate (fun x => (H x : EReal)) (innerSL ℝ p)).toReal) ∧
    ∀ p, ∃! x, conjugate (fun y => (H y : EReal)) (innerSL ℝ p) =
      ((inner ℝ p x - H x : ℝ) : EReal) ∧
      HasFDerivAt H (innerSL ℝ p) x ∧
      HasFDerivAt (fun q =>
        (conjugate (fun y => (H y : EReal)) (innerSL ℝ q)).toReal)
        (innerSL ℝ x) p := by
  sorry

/-- On the active half-line the conjugate is strictly convex; its derivative is the optimizer. -/
theorem halfLine_conjugate_optimizer (F f : ℝ → ℝ) (q C : ℝ)
    (hq : 1 < q) (hC : 0 < C) (hstrict : StrictConvexOn ℝ (Ici 0) F)
    (hderiv : ∀ m, 0 ≤ m → HasDerivWithinAt F (f m) (Ici 0) m)
    (hlower : ∀ m, 0 ≤ m → C⁻¹ * m ^ q - C ≤ F m) :
    StrictConvexOn ℝ (Ioi (f 0)) (fun s =>
      (conjugate (fun m => if 0 ≤ m then (F m : EReal) else ⊤)
        (s • ContinuousLinearMap.id ℝ ℝ)).toReal) ∧
    ∀ s, ∃! m, 0 ≤ m ∧
      conjugate (fun n => if 0 ≤ n then (F n : EReal) else ⊤)
        (s • ContinuousLinearMap.id ℝ ℝ) = ((s * m - F m : ℝ) : EReal) ∧
      HasDerivAt (fun t =>
        (conjugate (fun n => if 0 ≤ n then (F n : EReal) else ⊤)
          (t • ContinuousLinearMap.id ℝ ℝ)).toReal) m s ∧
      (m = 0 ↔ s ≤ f 0) ∧ (0 < m → f m = s) := by
  sorry

end AnalysisBase.Convex
