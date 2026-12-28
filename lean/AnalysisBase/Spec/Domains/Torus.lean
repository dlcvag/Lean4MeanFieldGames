/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The hybrid torus model

Normalized Haar measure on the unit torus, with classical calculus and smooth periodic
Euclidean tests. The half-open cell `(0,1]^d` fixes representatives without a boundary
condition. Measure-preserving bridge results and construction tools remain in `Domains/`.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace AnalysisBase.Domains

noncomputable section

/-- Normalized product Haar measure; kept explicit to avoid local volume conventions. -/
noncomputable abbrev torusMeasure (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi (fun _ => AddCircle.haarAddCircle)
/-- Integer-lattice periodicity on Euclidean space. -/
def IsPeriodic {d : ℕ} {E : Type*} (f : EuclideanSpace ℝ (Fin d) → E) : Prop :=
  ∀ (k : Fin d → ℤ) x, f (x + WithLp.toLp 2 (fun i => (k i : ℝ))) = f x

/-- Classical coordinate derivative; applications require differentiability. -/
def partialDeriv {d : ℕ} (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The half-open coordinate cell matching Mathlib’s torus equivalence exactly. -/
abbrev Cell (d : ℕ) := {x : Fin d → ℝ // ∀ i, x i ∈ Ioc (0 : ℝ) (0 + 1)}

/-- Mathlib’s measurable torus–cell equivalence, specialized to the unit cell. -/
abbrev cellEquiv (d : ℕ) : UnitAddTorus (Fin d) ≃ᵐ Cell d :=
  UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)

/-- The Ioc unit cell in Euclidean rather than sup-norm coordinates. -/
def euclideanCell (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Ioc (0 : ℝ) 1}

/-- The global quotient map; Euclidean volume has infinite mass in positive dimension. -/
def torusQuotient (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : UnitAddTorus (Fin d) :=
  fun i => (x i : UnitAddCircle)

/-- The measurable representative in the Euclidean half-open cell. -/
def torusSection (d : ℕ) (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((cellEquiv d) x).val

/-- A globally smooth, integer-periodic Euclidean test function. -/
structure SmoothPeriodic (d : ℕ) where
  toFun : EuclideanSpace ℝ (Fin d) → ℝ
  smooth : ContDiff ℝ ∞ toFun
  periodic : IsPeriodic toFun

instance (d : ℕ) : CoeFun (SmoothPeriodic d) (fun _ => EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⟨SmoothPeriodic.toFun⟩

/-- Evaluate a smooth test using the measurable cell section. -/
def SmoothPeriodic.toTorus {d : ℕ} (φ : SmoothPeriodic d) : UnitAddTorus (Fin d) → ℝ :=
  fun x => φ (torusSection d x)

/-- Evaluate the classical Euclidean partial derivative on the torus. -/
def SmoothPeriodic.derivToTorus {d : ℕ} (φ : SmoothPeriodic d) (i : Fin d) :
    UnitAddTorus (Fin d) → ℝ := fun x => partialDeriv i φ (torusSection d x)

/-- Weak derivative of torus representatives, tested on their Euclidean lifts.
Both representatives are L¹, so the displayed integrals are genuine Bochner integrals. -/
def HasWeakDeriv {d : ℕ} (i : Fin d) (f g : UnitAddTorus (Fin d) → ℝ) : Prop :=
  Integrable f (torusMeasure d) ∧ Integrable g (torusMeasure d) ∧
    ∀ φ : SmoothPeriodic d,
      (∫ x in euclideanCell d, g (torusQuotient d x) * φ x) =
        -(∫ x in euclideanCell d, f (torusQuotient d x) * partialDeriv i φ x)

end

end AnalysisBase.Domains
