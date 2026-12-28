/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Challenge: suprema of static viscosity subsolutions

Targets from `PDEBase.HamiltonJacobi.StaticSupremum`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Remark before Lemma 1.29, general form** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter1-HJ.tex`, line 1456):
The pointwise maximum of two static viscosity subsolutions of `F(x, u, Du) = 0` on `Ω` is a static
viscosity subsolution on `Ω`. -/
theorem isStaticViscositySubsolution_max {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : IsStaticViscositySubsolution Ω F u₁)
    (hu₂ : IsStaticViscositySubsolution Ω F u₂) :
    IsStaticViscositySubsolution Ω F (fun x => max (u₁ x) (u₂ x)) := by
  sorry

/-- **Lemma 1.29, general static equation** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `inf of subsolution is subsolution`, `chapter1-HJ.tex`, lines 1458–1467; proof
at lines 1476–1499):
Let `Ω ⊆ ℝⁿ` be open and `F` be continuous on `Ω × ℝ × ℝⁿ`. If `{f i}_{i ∈ ι}` (`ι` nonempty) is a
family of continuous static viscosity subsolutions of `F(x, u, Du) = 0` on `Ω` whose pointwise
supremum `u x = ⨆ i, f i x` is pointwise bounded above and continuous on `Ω`, then `u` is a static
viscosity subsolution on `Ω`. -/
theorem isStaticViscositySubsolution_iSup {n : ℕ} {ι : Type*} [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) => F q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ Set.univ))
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) Ω)
    (hf_sub : ∀ i, IsStaticViscositySubsolution Ω F (f i))
    (hbdd : ∀ x ∈ Ω, BddAbove (Set.range fun i => f i x))
    (hu_cont : ContinuousOn (fun x => ⨆ i, f i x) Ω) :
    IsStaticViscositySubsolution Ω F (fun x => ⨆ i, f i x) := by
  sorry

/-- **Set-family form of Lemma 1.29** (Tran, `chapter1-HJ.tex`, lines 1458–1467):
For a nonempty set `ℱ` of continuous static viscosity subsolutions of `F(x, u, Du) = 0` on an open
set `Ω ⊆ ℝⁿ`, if `u x = sSup {v x | v ∈ ℱ}` is pointwise bounded above and continuous on `Ω`, then
`u` is a static viscosity subsolution on `Ω`. -/
theorem isStaticViscositySubsolution_sSup {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) => F q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ Set.univ))
    {ℱ : Set (EuclideanSpace ℝ (Fin n) → ℝ)} (hℱ_ne : ℱ.Nonempty)
    (hℱ_cont : ∀ v ∈ ℱ, ContinuousOn v Ω)
    (hℱ_sub : ∀ v ∈ ℱ, IsStaticViscositySubsolution Ω F v)
    (hbdd : ∀ x ∈ Ω, BddAbove ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v x) '' ℱ))
    (hu_cont : ContinuousOn
      (fun x => sSup ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v x) '' ℱ)) Ω) :
    IsStaticViscositySubsolution Ω F
      (fun x => sSup ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v x) '' ℱ)) := by
  sorry

/-- **Remark before Lemma 1.29** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter1-HJ.tex`, line 1456):
The pointwise maximum of two static viscosity subsolutions of `u + H(x, Du) = 0` on `ℝⁿ` is a
static viscosity subsolution. -/
theorem isStaticViscositySubsolution_add_max {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) u₁)
    (hu₂ : IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) u₂) :
    IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p)
      (fun x => max (u₁ x) (u₂ x)) := by
  sorry

/-- **Lemma 1.29** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`inf of subsolution is subsolution`, `chapter1-HJ.tex`, lines 1458–1467; proof lines 1476–1499):
For continuous `H : ℝⁿ × ℝⁿ → ℝ`, if `{f i}_{i ∈ ι}` (`ι` nonempty) is a family of continuous
static viscosity subsolutions of `u + H(x, Du) = 0` on `ℝⁿ` whose pointwise supremum
`u x = ⨆ i, f i x` is finite (pointwise bounded above) and continuous, then `u` is a static
viscosity subsolution of `u + H(x, Du) = 0` on `ℝⁿ`. -/
theorem isStaticViscositySubsolution_add_iSup {n : ℕ} {ι : Type*} [Nonempty ι]
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ∀ i, Continuous (f i))
    (hf_sub : ∀ i, IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) (f i))
    (hbdd : ∀ x, BddAbove (Set.range fun i => f i x))
    (hu_cont : Continuous (fun x => ⨆ i, f i x)) :
    IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) (fun x => ⨆ i, f i x) := by
  sorry

end PDEBase.HamiltonJacobi

end
