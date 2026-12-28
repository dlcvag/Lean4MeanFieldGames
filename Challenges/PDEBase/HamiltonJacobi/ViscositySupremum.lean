/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: suprema of viscosity subsolutions

Targets from `PDEBase.HamiltonJacobi.ViscositySupremum`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Supremum of viscosity subsolutions** (time-dependent counterpart of Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, Lemma 1.29, label `inf of subsolution is subsolution`,
`chapter1-HJ.tex`, lines 1458–1467; proof lines 1476–1499):

Let `I ⊆ ℝ` be open, let `H(t, x, p)` be continuous on `I × ℝ^d × (ℝ^d →L[ℝ] ℝ)`, and let
`{f i}_{i ∈ ι}` (`ι` nonempty) be a family of continuous viscosity subsolutions of
`∂_t u + H(t, x, D_x u) = 0` on `I × ℝ^d`. If `u(z) = ⨆ i, f i z` is pointwise bounded above and
continuous on `I × ℝ^d`, then `u` is a viscosity subsolution on `I × ℝ^d`.

Follows Tran's proof step by step: perturb a `C¹` test function `φ` by
`(t - t₀)² + ‖x - x₀‖²`, choose `i_k` with `u(z₀) - f(i_k)(z₀) < 1 / (k + 1)`, maximize
`f(i_k) - ψ` over a compact ball `closedBall z₀ r`, obtain `dist z_k z₀ → 0`, apply the
subsolution test for `f(i_k)` at `z_k`, and let `k → ∞`. -/
theorem isViscositySubsolution_iSup {d : ℕ} {ι : Type*} [Nonempty ι]
    {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_cont : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =>
        H q.1 q.2.1 q.2.2)
      (I ×ˢ Set.univ ×ˢ Set.univ))
    {f : ι → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (I ×ˢ Set.univ))
    (hf_sub : ∀ i, IsViscositySubsolution I H (f i))
    (hbdd : ∀ z ∈ I ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      BddAbove (Set.range fun i => f i z))
    (_hu_cont : ContinuousOn (fun z => ⨆ i, f i z) (I ×ˢ Set.univ)) :
    IsViscositySubsolution I H (fun z => ⨆ i, f i z) := by
  sorry

/-- **Supremum of a set of viscosity subsolutions** (set-family form of
`isViscositySubsolution_iSup`, for Tran Lemma 1.29 and Theorem 1.34). -/
theorem isViscositySubsolution_sSup {d : ℕ}
    {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_cont : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =>
        H q.1 q.2.1 q.2.2)
      (I ×ˢ Set.univ ×ˢ Set.univ))
    {F : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ)} (hF_ne : F.Nonempty)
    (hF_cont : ∀ v ∈ F, ContinuousOn v (I ×ˢ Set.univ))
    (hF_sub : ∀ v ∈ F, IsViscositySubsolution I H v)
    (hbdd : ∀ z ∈ I ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      BddAbove {r : ℝ | ∃ v ∈ F, v z = r})
    (hu_cont : ContinuousOn (fun z => sSup {r : ℝ | ∃ v ∈ F, v z = r}) (I ×ˢ Set.univ)) :
    IsViscositySubsolution I H (fun z => sSup {r : ℝ | ∃ v ∈ F, v z = r}) := by
  sorry

end PDEBase.HamiltonJacobi

end
