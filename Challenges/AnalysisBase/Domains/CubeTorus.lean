/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.CubeTorus
import AnalysisBase.Spec.Domains.Torus

/-!
# Challenge: Smooth periodic functions and the transfer from the cube to the torus

Targets from `AnalysisBase.Domains.CubeTorus`: smooth periodic functions on the cube, and the
transfer of functions on `[0, 1)^d` to the torus, which preserves almost-everywhere statements,
measurability, integrals, integrability and `L^p` membership.
-/

open MeasureTheory Set

open scoped ENNReal ContDiff

namespace AnalysisBase.Domains

noncomputable section

/-- Every extended Lp norm is preserved, including the exponents zero and infinity. -/
theorem cubeToTorus_eLpNorm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : (Fin d → ℝ) → E) (p : ℝ≥0∞) :
    eLpNorm (cubeToTorus f) p (torusMeasure d) =
      eLpNorm f p (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) := by
  sorry

/-- Almost-everywhere strong measurability transfers in both directions. -/
theorem cubeToTorus_aestronglyMeasurable_iff {d : ℕ} {E : Type*} [TopologicalSpace E]
    (f : (Fin d → ℝ) → E) :
    AEStronglyMeasurable (cubeToTorus f) (torusMeasure d) ↔
      AEStronglyMeasurable f
        (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) := by
  sorry

/-- Membership in Lp is equivalent on the half-open cube and the torus, for every exponent. -/
theorem cubeToTorus_memLp_iff {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : (Fin d → ℝ) → E) (p : ℝ≥0∞) :
    MemLp (cubeToTorus f) p (torusMeasure d) ↔
      MemLp f p (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) := by
  sorry

/-- Integrability transfers in both directions without any periodicity assumption. -/
theorem cubeToTorus_integrable_iff {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : (Fin d → ℝ) → E) :
    Integrable (cubeToTorus f) (torusMeasure d) ↔
      Integrable f
        (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)) := by
  sorry

/-- Bochner integrals agree, including Mathlib's totalized nonintegrable cases. -/
theorem cubeToTorus_integral {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin d → ℝ) → E) :
    (∫ x, cubeToTorus f x ∂torusMeasure d) =
      ∫ x, f x ∂volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1) := by
  sorry

/-- Arbitrary almost-everywhere predicates on function values transfer in both directions. -/
theorem cubeToTorus_ae_iff {d : ℕ} {E : Type*} (f : (Fin d → ℝ) → E) (P : E → Prop) :
    (∀ᵐ x ∂torusMeasure d, P (cubeToTorus f x)) ↔
      ∀ᵐ x ∂volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1), P (f x) := by
  sorry

/-- The transfer identifies exactly the same almost-everywhere equivalence classes. -/
theorem cubeToTorus_ae_eq_iff {d : ℕ} {E : Type*} (f g : (Fin d → ℝ) → E) :
    cubeToTorus f =ᵐ[torusMeasure d] cubeToTorus g ↔
      f =ᵐ[volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)] g := by
  sorry

/-- The transfer commutes with arbitrary pointwise composition. -/
theorem cubeToTorus_comp {d : ℕ} {E G : Type*} (F : E → G) (f : (Fin d → ℝ) → E) :
    cubeToTorus (F ∘ f) = F ∘ cubeToTorus f := by
  sorry

/-- The transfer commutes with pointwise multiplication. -/
theorem cubeToTorus_mul {d : ℕ} {E : Type*} [Mul E] (f g : (Fin d → ℝ) → E) :
    cubeToTorus (fun x => f x * g x) = fun x => cubeToTorus f x * cubeToTorus g x := by
  sorry

/-- Pulling a torus function to coordinate space and transferring it back is the identity. -/
theorem cubeToTorus_quotient {d : ℕ} {E : Type*} (f : UnitAddTorus (Fin d) → E) :
    cubeToTorus (fun x => f (torusQuotient d (WithLp.toLp 2 x))) = f := by
  sorry

/-- A periodic coordinate function is recovered pointwise after transfer and quotient pullback. -/
theorem cubeToTorus_lift {d : ℕ} {E : Type*} (f : (Fin d → ℝ) → E)
    (hf : ∀ (k : Fin d → ℤ) x, f (x + fun i => (k i : ℝ)) = f x)
    (x : Fin d → ℝ) :
    cubeToTorus f (torusQuotient d (WithLp.toLp 2 x)) = f x := by
  sorry

/-- A smooth periodic cube test has the same values and coordinate derivatives in Euclidean
coordinates. -/
theorem exists_smoothPeriodic_of_cube {d : ℕ} (φ : (Fin d → ℝ) → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) φ)
    (hper : ∀ (k : Fin d → ℤ) x, φ (x + fun i => (k i : ℝ)) = φ x) :
    ∃ ψ : SmoothPeriodic d,
      (∀ x, ψ (WithLp.toLp 2 x) = φ x) ∧
      (∀ i x, partialDeriv i ψ (WithLp.toLp 2 x) =
        fderiv ℝ φ x (Pi.basisFun ℝ (Fin d) i)) := by
  sorry

/-- A smooth periodic Euclidean test is smooth in the cube's supremum-norm coordinates. -/
theorem SmoothPeriodic.cube_smooth {d : ℕ} (φ : SmoothPeriodic d) :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun x : Fin d → ℝ => φ (WithLp.toLp 2 x)) := by
  sorry

/-- A smooth periodic Euclidean test has the cube's literal integer-periodicity property. -/
theorem SmoothPeriodic.cube_periodic {d : ℕ} (φ : SmoothPeriodic d) :
    ∀ (k : Fin d → ℤ) x,
      φ (WithLp.toLp 2 (x + fun i => (k i : ℝ))) = φ (WithLp.toLp 2 x) := by
  sorry

/-- Coordinate derivatives of smooth tests agree under the two finite-dimensional norms. -/
theorem SmoothPeriodic.cube_partialDeriv {d : ℕ} (φ : SmoothPeriodic d)
    (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv i φ (WithLp.toLp 2 x) =
      fderiv ℝ (fun y : Fin d → ℝ => φ (WithLp.toLp 2 y)) x
        (Pi.basisFun ℝ (Fin d) i) := by
  sorry

end

end AnalysisBase.Domains
