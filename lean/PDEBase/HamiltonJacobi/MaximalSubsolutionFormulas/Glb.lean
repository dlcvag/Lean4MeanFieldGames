/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.MetricSubsolutions

/-!
# The maximal subsolution as a greatest lower bound

The last step of the proofs of the representation formulas of Section 2.7 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`, lines 1704–1985): if the
infimum `w` of a set `S` of values is itself a global Lipschitz subsolution with `w(0) = 0`, and
every global Lipschitz subsolution is bounded by every element of `S` at `x`, then
`m_μ(x)` is the greatest lower bound of `S`.
-/

set_option autoImplicit false

open Set

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- If `w` is a global Lipschitz subsolution with `w(0) = 0` and `w(x) = inf S`, and every global
Lipschitz subsolution `v` satisfies `v(x) - v(0) ≤ t` for every `t ∈ S`, then `m_μ(x)` is the
greatest lower bound of the nonempty set `S`. -/
theorem isGLB_maximalSubsolution_of {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : w ∈ globalLipschitzSubsolutions H μ) (hw0 : w 0 = 0)
    {x : EuclideanSpace ℝ (Fin n)} {S : Set ℝ} (hS : S.Nonempty) (hwS : w x = sInf S)
    (hstep : ∀ v ∈ globalLipschitzSubsolutions H μ, ∀ t ∈ S, v x - v 0 ≤ t) :
    IsGLB S (maximalSubsolution H μ x) := by
  refine ⟨fun t ht => ?_, fun b hb => ?_⟩
  · refine csSup_le ⟨w x - w 0, Set.mem_image_of_mem _ hw⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hstep v hv t ht
  · obtain ⟨t₀, ht₀⟩ := hS
    have hb' : b ≤ w x := by rw [hwS]; exact le_csInf ⟨t₀, ht₀⟩ hb
    have hbdd : BddAbove ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v x - v 0) ''
        globalLipschitzSubsolutions H μ) :=
      ⟨t₀, by rintro _ ⟨v, hv, rfl⟩; exact hstep v hv t₀ ht₀⟩
    have : w x - w 0 ≤ maximalSubsolution H μ x := le_csSup hbdd ⟨w, hw, rfl⟩
    rw [hw0] at this
    linarith

end PDEBase.HamiltonJacobi

end
