/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import AnalysisBase.Spec.Sobolev.Cylinder
import MFG.Spec.Uniqueness.Basic
import MFG.Spec.FiniteState.Basic

/-!
# Challenge: First-order cylinder Lasry–Lions pairing and spacetime coupling monotonicity

Targets from `MFG.Uniqueness.TimeDependent`, with statements copied verbatim. Every definition
used is in `Spec/`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff BigOperators ENNReal
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace MFG.Uniqueness

/-- **First-order Lasry–Lions spacetime pairing on the cylinder** (first-order `cylinderMeasure d T`
formulation of Gomes, Pimentel, and Voskanyan 2016, eq. (1.23), printed p. 13, repaired from
`docs/LASRY_LIONS_PLAN.md` §3.2 with explicit `Integrable` and `MemLp ⊤` hypotheses so every
Bochner integral is genuine): for `u₁, u₂ : C1PeriodicTest d` with matching terminal value at
`t = T` and `L¹` weak continuity-equation solutions `m₁, m₂` with matching initial density `m₀`,
cross-testing against `φ = u₁ - u₂` yields the spacetime Lasry–Lions identity. -/
theorem cylinder_firstOrder_lasryLions_pairing {d : ℕ} {T : ℝ}
    (H₀ : ℝ × UnitAddTorus (Fin d) → (Fin d → ℝ) → ℝ)
    (DpH₀ : ℝ × UnitAddTorus (Fin d) → (Fin d → ℝ) → (Fin d → ℝ))
    (F : ℝ × UnitAddTorus (Fin d) → ℝ → ℝ)
    (u₁ u₂ : C1PeriodicTest d)
    (m₁ m₂ : ℝ × UnitAddTorus (Fin d) → ℝ) (m₀ : UnitAddTorus (Fin d) → ℝ)
    (hm₁_int : Integrable m₁ (cylinderMeasure d T))
    (hm₂_int : Integrable m₂ (cylinderMeasure d T))
    (hm₀_int : Integrable m₀ (torusMeasure d))
    (hm₁T_int : Integrable (fun x => m₁ (T, x)) (torusMeasure d))
    (hm₂T_int : Integrable (fun x => m₂ (T, x)) (torusMeasure d))
    (hDpH₀_top : ∀ (u : C1PeriodicTest d) (i : Fin d),
      MemLp (fun z => DpH₀ z (fun j => u.spaceDeriv j z) i) ⊤ (cylinderMeasure d T))
    (hT_eq : ∀ x : UnitAddTorus (Fin d), u₁.toCylinder (T, x) = u₂.toCylinder (T, x))
    (hHJB₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      -u₁.timeDeriv (t, x) + H₀ (t, x) (fun i => u₁.spaceDeriv i (t, x)) =
        F (t, x) (m₁ (t, x)))
    (hHJB₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      -u₂.timeDeriv (t, x) + H₀ (t, x) (fun i => u₂.spaceDeriv i (t, x)) =
        F (t, x) (m₂ (t, x)))
    (hFP₁ : ∀ φ : C1PeriodicTest d,
      (∫ x, m₁ (T, x) * φ.toCylinder (T, x) ∂torusMeasure d) -
        (∫ x, m₀ x * φ.toCylinder (0, x) ∂torusMeasure d) =
      ∫ z, m₁ z * (φ.timeDeriv z -
        ∑ i : Fin d, DpH₀ z (fun j => u₁.spaceDeriv j z) i * φ.spaceDeriv i z)
        ∂cylinderMeasure d T)
    (hFP₂ : ∀ φ : C1PeriodicTest d,
      (∫ x, m₂ (T, x) * φ.toCylinder (T, x) ∂torusMeasure d) -
        (∫ x, m₀ x * φ.toCylinder (0, x) ∂torusMeasure d) =
      ∫ z, m₂ z * (φ.timeDeriv z -
        ∑ i : Fin d, DpH₀ z (fun j => u₂.spaceDeriv j z) i * φ.spaceDeriv i z)
        ∂cylinderMeasure d T) :
    ∫ z,
      ((F z (m₁ z) - F z (m₂ z)) * (m₁ z - m₂ z) +
        ((-H₀ z (fun i => u₁.spaceDeriv i z) + H₀ z (fun i => u₂.spaceDeriv i z)) *
            (m₁ z - m₂ z) +
          ∑ i : Fin d,
            (m₁ z * DpH₀ z (fun j => u₁.spaceDeriv j z) i -
                m₂ z * DpH₀ z (fun j => u₂.spaceDeriv j z) i) *
              (u₁.spaceDeriv i z - u₂.spaceDeriv i z))) ∂cylinderMeasure d T = 0 := by
  sorry

/-- **Pointwise strict monotonicity of a local coupling implies the spacetime Lasry–Lions
positivity condition** (connecting local strict monotonicity `StrictMono (F t x)` to eq. (1.22),
printed p. 13 of Gomes, Pimentel, and Voskanyan 2016): for `T > 0`, continuous `F`, and continuous
spatially periodic densities `m₁, m₂`, if `m₁ t₀ x₀ ≠ m₂ t₀ x₀` for some `t₀ ∈ [0, T]` and `x₀`,
then the spacetime coupling integral on `(0, T) × (0, 1]^d` is strictly positive. -/
theorem spacetime_coupling_pos_of_strictMono {d : ℕ} {T : ℝ} (hT : 0 < T)
    (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (m₁ m₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hm₁_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (m₁ t))
    (hm₂_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (m₂ t))
    (hm₁_cont : Continuous (Function.uncurry m₁))
    (hm₂_cont : Continuous (Function.uncurry m₂))
    (hF_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) × ℝ => F q.1 q.2.1 q.2.2))
    (hF_mono : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), StrictMono (F t x))
    (hdiff : ∃ t ∈ Icc (0 : ℝ) T, ∃ x : EuclideanSpace ℝ (Fin d), m₁ t x ≠ m₂ t x) :
    0 < ∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d,
      (F t x (m₁ t x) - F t x (m₂ t x)) * (m₁ t x - m₂ t x) := by
  sorry

/-- **Uniqueness of classical solutions to the time-dependent periodic MFG system** (Gomes,
Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems*, 2016, Theorem 1.3,
printed p. 13, generalized to convex `H₀(t, x, ·)` and `ν ≥ 0`): if `(u₁, m₁)` and `(u₂, m₂)` are
classical `C²` spatially periodic solutions of `-∂_t u - ν Δu + H₀(t, x, Du) = F(t, x, m)` and
`∂_t m - ν Δm - div(m DpH₀(t, x, Du)) = 0` on `[0, T] × ℝ^d` with nonnegative densities, matching
initial density `m₁ 0 = m₂ 0`, matching terminal value `u₁ T = u₂ T`, convex `H₀(t, x, ·)` with
supporting gradient `DpH₀`, and Lasry–Lions monotone coupling `F`, then `u₁ = u₂` and `m₁ = m₂`
throughout `[0, T] × ℝ^d`. -/
theorem periodic_mfg_unique_classical {d : ℕ} {T ν : ℝ} (hT : 0 < T) (hν : 0 ≤ ν)
    (H₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (DpH₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u₁ u₂ m₁ m₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu₁_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (u₁ t))
    (hu₂_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (u₂ t))
    (hm₁_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (m₁ t))
    (hm₂_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (m₂ t))
    (hu₁_reg : ContDiff ℝ 2 (Function.uncurry u₁))
    (hu₂_reg : ContDiff ℝ 2 (Function.uncurry u₂))
    (hm₁_reg : ContDiff ℝ 2 (Function.uncurry m₁))
    (hm₂_reg : ContDiff ℝ 2 (Function.uncurry m₂))
    (hm₁_nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ m₁ t x)
    (hm₂_nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ m₂ t x)
    (hm₀_eq : ∀ x : EuclideanSpace ℝ (Fin d), m₁ 0 x = m₂ 0 x)
    (huT_eq : ∀ x : EuclideanSpace ℝ (Fin d), u₁ T x = u₂ T x)
    (hH₀_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      H₀ q.1 q.2.1 q.2.2))
    (hDpH₀_c1 : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      DpH₀ q.1 q.2.1 q.2.2))
    (hDpH₀_per : ∀ t ∈ Ioo (0 : ℝ) T, ∀ p : EuclideanSpace ℝ (Fin d),
      IsPeriodic (fun x => DpH₀ t x p))
    (hF_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) × ℝ => F q.1 q.2.1 q.2.2))
    (hH₀_conv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x p q : EuclideanSpace ℝ (Fin d),
      0 ≤ H₀ t x q - H₀ t x p - ∑ i : Fin d, DpH₀ t x p i * (q i - p i))
    (hF_strict : (∃ t ∈ Icc (0 : ℝ) T, ∃ x : EuclideanSpace ℝ (Fin d), m₁ t x ≠ m₂ t x) →
      0 < ∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d,
        (F t x (m₁ t x) - F t x (m₂ t x)) * (m₁ t x - m₂ t x))
    (hHJB₁ : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => u₁ s x) t - ν * spatialLaplacian (u₁ t) x +
        H₀ t x (spatialGrad (u₁ t) x) = F t x (m₁ t x))
    (hHJB₂ : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => u₂ s x) t - ν * spatialLaplacian (u₂ t) x +
        H₀ t x (spatialGrad (u₂ t) x) = F t x (m₂ t x))
    (hFP₁ : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      deriv (fun s => m₁ s x) t - ν * spatialLaplacian (m₁ t) x -
        (∑ i : Fin d, partialDeriv i (fun y => m₁ t y * DpH₀ t y (spatialGrad (u₁ t) y) i) x) = 0)
    (hFP₂ : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      deriv (fun s => m₂ s x) t - ν * spatialLaplacian (m₂ t) x -
        (∑ i : Fin d, partialDeriv i (fun y => m₂ t y * DpH₀ t y (spatialGrad (u₂ t) y) i) x) =
          0) :
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), u₁ t x = u₂ t x) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), m₁ t x = m₂ t x) := by
  sorry

/-- **Second-order spacetime Lasry–Lions pairing on the periodic cylinder** (Gomes, Pimentel, and
Voskanyan 2016, eq. (1.23), printed p. 13; Ferreira–Gomes–Tada 2021, Proposition 7.3): for any
`ν : ℝ`, cross-testing two classical HJB / weak Fokker–Planck solutions `(u₁, m₁)` and `(u₂, m₂)`
with matching terminal value `u₁ T = u₂ T` and matching initial density `m₁ 0 = m₂ 0` against
`φ = u₁ - u₂` cancels the diffusion and boundary terms and yields the spacetime Lasry–Lions
identity. -/
theorem periodic_secondOrder_lasryLions_pairing {d : ℕ} {T : ℝ} (ν : ℝ)
    (H₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (DpH₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u₁ u₂ m₁ m₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu₁_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (u₁ t))
    (hu₂_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (u₂ t))
    (hu₁_reg : ContDiff ℝ 2 (Function.uncurry u₁))
    (hu₂_reg : ContDiff ℝ 2 (Function.uncurry u₂))
    (hm₁_cont : Continuous (Function.uncurry m₁))
    (hm₂_cont : Continuous (Function.uncurry m₂))
    (hH₀_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      H₀ q.1 q.2.1 q.2.2))
    (hDpH₀_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      DpH₀ q.1 q.2.1 q.2.2))
    (hF_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) × ℝ => F q.1 q.2.1 q.2.2))
    (hm₀_eq : ∀ x : EuclideanSpace ℝ (Fin d), m₁ 0 x = m₂ 0 x)
    (huT_eq : ∀ x : EuclideanSpace ℝ (Fin d), u₁ T x = u₂ T x)
    (hHJB₁ : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => u₁ s x) t - ν * spatialLaplacian (u₁ t) x +
        H₀ t x (spatialGrad (u₁ t) x) = F t x (m₁ t x))
    (hHJB₂ : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => u₂ s x) t - ν * spatialLaplacian (u₂ t) x +
        H₀ t x (spatialGrad (u₂ t) x) = F t x (m₂ t x))
    (hFP₁ : ∀ φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (φ t)) → ContDiff ℝ 2 (Function.uncurry φ) →
      (∫ x in euclideanCell d, m₁ T x * φ T x) - (∫ x in euclideanCell d, m₁ 0 x * φ 0 x) =
        ∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d,
          m₁ t x * (deriv (fun s => φ s x) t + ν * spatialLaplacian (φ t) x -
            ∑ i : Fin d, DpH₀ t x (spatialGrad (u₁ t) x) i * partialDeriv i (φ t) x))
    (hFP₂ : ∀ φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (φ t)) → ContDiff ℝ 2 (Function.uncurry φ) →
      (∫ x in euclideanCell d, m₂ T x * φ T x) - (∫ x in euclideanCell d, m₂ 0 x * φ 0 x) =
        ∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d,
          m₂ t x * (deriv (fun s => φ s x) t + ν * spatialLaplacian (φ t) x -
            ∑ i : Fin d, DpH₀ t x (spatialGrad (u₂ t) x) i * partialDeriv i (φ t) x)) :
    ∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d,
      ((F t x (m₁ t x) - F t x (m₂ t x)) * (m₁ t x - m₂ t x) +
        ((-H₀ t x (spatialGrad (u₁ t) x) + H₀ t x (spatialGrad (u₂ t) x)) *
            (m₁ t x - m₂ t x) +
          ∑ i : Fin d,
            (m₁ t x * DpH₀ t x (spatialGrad (u₁ t) x) i -
                m₂ t x * DpH₀ t x (spatialGrad (u₂ t) x) i) *
              (partialDeriv i (u₁ t) x - partialDeriv i (u₂ t) x))) = 0 := by
  sorry

/-- **Classical periodic Fokker–Planck implies weak spacetime Fokker–Planck** (Gomes–Üçer 2026,
Lemma 2.2; Gomes, Pimentel, and Voskanyan 2016, Theorem 1.3, printed p. 13): if `m` and `u` are
`C²` and spatially periodic on `[0, T] × ℝ^d`, `DpH₀` is `C¹` and spatially periodic, and
`∂_t m - ν Δm - div(m DpH₀(t, x, Du)) = 0` holds on `(0, T) × ℝ^d`, then `m` satisfies the weak
spacetime Fokker–Planck identity against every spatially periodic `C²` test `φ`. -/
theorem periodic_weakFP_of_classical {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (ν : ℝ)
    (DpH₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (u t))
    (hm_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (m t))
    (hu_reg : ContDiff ℝ 2 (Function.uncurry u))
    (hm_reg : ContDiff ℝ 2 (Function.uncurry m))
    (hDpH₀_c1 : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      DpH₀ q.1 q.2.1 q.2.2))
    (hDpH₀_per : ∀ t ∈ Ioo (0 : ℝ) T, ∀ p : EuclideanSpace ℝ (Fin d),
      IsPeriodic (fun x => DpH₀ t x p))
    (hFP_classical : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      deriv (fun s => m s x) t - ν * spatialLaplacian (m t) x -
        (∑ i : Fin d, partialDeriv i (fun y => m t y * DpH₀ t y (spatialGrad (u t) y) i) x) = 0)
    (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (φ t))
    (hφ_reg : ContDiff ℝ 2 (Function.uncurry φ)) :
    (∫ x in euclideanCell d, m T x * φ T x) - (∫ x in euclideanCell d, m 0 x * φ 0 x) =
      ∫ t in Ioo (0 : ℝ) T, ∫ x in euclideanCell d,
        m t x * (deriv (fun s => φ s x) t + ν * spatialLaplacian (φ t) x -
          ∑ i : Fin d, DpH₀ t x (spatialGrad (u t) x) i * partialDeriv i (φ t) x) := by
  sorry

end MFG.Uniqueness
