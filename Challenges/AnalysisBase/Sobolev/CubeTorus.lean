/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.CubeTorus
import AnalysisBase.Spec.Sobolev.Torus

/-!
# Challenge: torus Sobolev functions and their periodic cube representatives

Targets for `AnalysisBase.Sobolev.TorusCube` that use `cubeToTorus`: the torus weak derivative of a
function is the cube weak derivative tested against smooth periodic functions, cube data with
cube weak derivatives define an element of the torus Sobolev space `W1p d p`, and every such
element has measurable integer-periodic cube representatives of its value and gradient.
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev.Torus

noncomputable section

/-- For an integrable function, the cube test equation is exactly the torus weak derivative.
The cube predicate requires only the derivative to be in L¹; integrability of the function
is the separate hypothesis `hf`. No periodicity of either representative is needed. -/
theorem hasWeakDeriv_cubeToTorus_iff {d : ℕ} {i : Fin d}
    {f g : (Fin d → ℝ) → ℝ}
    (hf : Integrable f
      (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1))) :
    HasWeakDeriv i (cubeToTorus f) (cubeToTorus g) ↔
      MemLp g 1 (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) ∧
      ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) φ →
        (∀ (k : Fin d → ℤ) x, φ (x + fun j => (k j : ℝ)) = φ x) →
        (∫ x, g x * φ x
          ∂volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) =
          -(∫ x, f x * fderiv ℝ φ x (Pi.basisFun ℝ (Fin d) i)
            ∂volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) := by
  sorry

/-- Cube Lp data and its coordinate weak derivatives define a torus Sobolev element,
with the prescribed value and gradient representatives. This includes `p = ∞`. -/
theorem exists_w1p_of_cube {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : (Fin d → ℝ) → ℝ) (Du : (Fin d → ℝ) → (Fin d → ℝ))
    (hu : MemLp u p
      (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)))
    (hDu : ∀ i, MemLp (fun x => Du x i) p
      (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)))
    (hweak : ∀ i,
      MemLp (fun x => Du x i) 1
        (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) ∧
      ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) φ →
        (∀ (k : Fin d → ℤ) x, φ (x + fun j => (k j : ℝ)) = φ x) →
        (∫ x, Du x i * φ x
          ∂volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) =
          -(∫ x, u x * fderiv ℝ φ x (Pi.basisFun ℝ (Fin d) i)
            ∂volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1))) :
    ∃ U : W1p d p,
      value U =ᵐ[torusMeasure d] cubeToTorus u ∧
        ∀ i, gradient i U =ᵐ[torusMeasure d] cubeToTorus (fun x => Du x i) := by
  sorry

/-- Every torus Sobolev element admits globally measurable, integer-periodic cube
representatives for its value and all weak derivatives, with the literal cube test equation. -/
theorem exists_periodic_cube_representatives {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (U : W1p d p) :
    ∃ (u : (Fin d → ℝ) → ℝ) (Du : (Fin d → ℝ) → (Fin d → ℝ)),
      Measurable u ∧ Measurable Du ∧
      (∀ (k : Fin d → ℤ) x, u (x + fun j => (k j : ℝ)) = u x) ∧
      (∀ (k : Fin d → ℤ) x, Du (x + fun j => (k j : ℝ)) = Du x) ∧
      MemLp u p (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) ∧
      (∀ i, MemLp (fun x => Du x i) p
        (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1))) ∧
      (∀ i,
        MemLp (fun x => Du x i) 1
          (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) ∧
        ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) φ →
          (∀ (k : Fin d → ℤ) x, φ (x + fun j => (k j : ℝ)) = φ x) →
          (∫ x, Du x i * φ x
            ∂volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) =
            -(∫ x, u x * fderiv ℝ φ x (Pi.basisFun ℝ (Fin d) i)
              ∂volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1))) ∧
      value U =ᵐ[torusMeasure d] cubeToTorus u ∧
      ∀ i, gradient i U =ᵐ[torusMeasure d] cubeToTorus (fun x => Du x i) := by
  sorry

end

end AnalysisBase.Sobolev.Torus
