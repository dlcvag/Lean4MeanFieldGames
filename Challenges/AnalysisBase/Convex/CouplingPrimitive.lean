/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

/-!
# CouplingPrimitive

Independent contracts from the GR variational plan, groups G3 and G4.
Sources: Gomes–Ricciardi, `final_version.tex`, lines 445–459, 588–599, 617–659, 1175–1184;
Ekeland–Temam, I §§4–5, pp. 17–21; Rockafellar, Theorems 26.5–26.6,
pp. 258–260. These are derived calculus and compact-maximization statements;
the accompanying notes distinguish the exact scope of each source.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

namespace AnalysisBase.Convex

/-- Growth and strict convexity of the coupling primitive, with no value at zero assumed. -/
theorem coupling_primitive {Z : Type*} (f : Z → ℝ → ℝ) (q C : ℝ)
    (hq : 1 < q) (hC : 0 < C)
    (hcont : ∀ z, ContinuousOn (f z) (Ioi 0))
    (hmono : ∀ z, StrictMonoOn (f z) (Ioi 0))
    (hbound : ∀ z m, 0 < m → C⁻¹ * m ^ (q - 1) - C ≤ f z m ∧
      f z m ≤ C * (m ^ (q - 1) + 1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ z,
      StrictConvexOn ℝ (Ici 0) (fun m => ∫ s in (0 : ℝ)..m, f z s) ∧
      ∀ m, 0 ≤ m →
        IntervalIntegrable (f z) volume 0 m ∧
        K⁻¹ * m ^ q - K ≤ ∫ s in (0 : ℝ)..m, f z s ∧
        (∫ s in (0 : ℝ)..m, f z s) ≤ K * (m ^ q + 1) := by
  sorry

/-- A monotone coupling has a finite right limit at zero, giving the primitive's boundary slope. -/
theorem coupling_endpoint (f : ℝ → ℝ) (q C : ℝ) (hq : 1 < q) (hC : 0 < C)
    (hcont : ContinuousOn f (Ioi 0)) (hmono : MonotoneOn f (Ioi 0))
    (hbound : ∀ m, 0 < m → C⁻¹ * m ^ (q - 1) - C ≤ f m ∧
      f m ≤ C * (m ^ (q - 1) + 1)) :
    ∃ a : ℝ, Filter.Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds a) ∧
      ∀ m, 0 ≤ m →
        HasDerivWithinAt (fun n => ∫ s in (0 : ℝ)..n, f s)
          (if m = 0 then a else f m) (Ici 0) m := by
  sorry

/-- The integral primitive is jointly continuous despite a possible jump in f at m=0. -/
theorem continuous_coupling_primitive {Z : Type*} [TopologicalSpace Z]
    (f : Z → ℝ → ℝ) (q C : ℝ) (hq : 1 < q) (hC : 0 < C)
    (hcont : ContinuousOn (fun z : Z × ℝ => f z.1 z.2) (univ ×ˢ Ioi 0))
    (hbound : ∀ z m, 0 < m → C⁻¹ * m ^ (q - 1) - C ≤ f z m ∧
      f z m ≤ C * (m ^ (q - 1) + 1)) :
    ContinuousOn (fun z : Z × ℝ => ∫ s in (0 : ℝ)..z.2, f z.1 s)
      (univ ×ˢ Ici 0) := by
  sorry

/-- The half-line conjugate is finite and jointly continuous under uniform coercivity. -/
theorem continuous_halfLine_conjugate {Z : Type*} [TopologicalSpace Z]
    (F : Z → ℝ → ℝ) (q C : ℝ) (hq : 1 < q) (hC : 0 < C)
    (hcont : ContinuousOn (fun z : Z × ℝ => F z.1 z.2) (univ ×ˢ Ici 0))
    (hlower : ∀ z m, 0 ≤ m → C⁻¹ * m ^ q - C ≤ F z m) :
    (∀ z (s : ℝ), conjugate (fun m => if 0 ≤ m then (F z m : EReal) else ⊤)
      (s • ContinuousLinearMap.id ℝ ℝ) ≠ ⊤) ∧
    Continuous (fun z : Z × ℝ =>
      (conjugate (fun m => if 0 ≤ m then (F z.1 m : EReal) else ⊤)
        (z.2 • ContinuousLinearMap.id ℝ ℝ)).toReal) := by
  sorry

end AnalysisBase.Convex
