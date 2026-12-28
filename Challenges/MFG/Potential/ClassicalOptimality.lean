/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Spec.Potential.Basic
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Spec.Domains.Torus
import AnalysisBase.Spec.Sobolev.Cylinder
import AnalysisBase.Interface.Domains

/-!
# Challenge: Classical optimality for potential mean-field games

Targets from `MFG.Potential.ClassicalOptimality`: weak duality, optimality of classical solutions,
the Euler–Lagrange system of a smooth primal minimizer, and saddle-point optimality for the
stationary problem on the torus.
-/

set_option autoImplicit false

set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

open scoped RealInnerProductSpace ENNReal ContDiff Topology

open AnalysisBase.Convex AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace MFG.Potential

/-- Weak duality on `(0, T) × 𝕋^d` between any `C¹` periodic primal test `v` satisfying
`v(T, ·) ≤ uT` a.e. and any nonnegative finite-action density-flux pair `(m, w)` with initial
density `m0` and terminal density `mT ≥ 0`: `-J_dual(m, w, mT) ≤ J_primal(v)`.

Sources: Gomes & Ricciardi (`gomesTimeDependentFirstOrder2024`), §3.1, Proposition 3.2, pp. 9–10,
and §6, proof of Theorem 2.6, pp. 26–27; Gomes, Pimentel & Voskanyan (`GPV`), §1.2.4, pp. 10–11;
Ekeland & Témam (`Ekeland`), Ch. III, §4, Theorem 4.1, pp. 59–61.
Representation note: stated with explicit a.e. finiteness (`hconj_fin`, `hpersp_fin`) and Bochner
integrability hypotheses (`hm_int`, `hw_int`, `hF_int`, `hpersp_int`, `hconj_int`, `hm0_int`,
`hmT_int`, `huTmT_int`) so every integral is genuine and no totalized `0` value enters. -/
theorem cylinder_primal_dual_weak_duality_c1
    {d : ℕ} {T : ℝ}
    {f F : (ℝ × UnitAddTorus (Fin d)) → ℝ → ℝ}
    {H : (ℝ × UnitAddTorus (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {m0 mT uT : UnitAddTorus (Fin d) → ℝ}
    {m : ℝ × UnitAddTorus (Fin d) → ℝ}
    {w : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (v : C1PeriodicTest d)
    (hf_mono : ∀ z, StrictMonoOn (f z) (Ici 0))
    (hF_deriv : ∀ z m, 0 ≤ m → HasDerivWithinAt (F z) (f z m) (Ici 0) m)
    (hm_nonneg : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z)
    (hmT_nonneg : ∀ᵐ x ∂torusMeasure d, 0 ≤ mT x)
    (hvT : ∀ᵐ x ∂torusMeasure d, v.toCylinder (T, x) ≤ uT x)
    (hconj_fin : ∀ᵐ z ∂cylinderMeasure d T,
      conjugate (halfLineExtend (F z))
        ((-v.timeDeriv z + H z (c1SpaceGrad v z)) • ContinuousLinearMap.id ℝ ℝ) < ⊤)
    (hpersp_fin : ∀ᵐ z ∂cylinderMeasure d T,
      perspective (hamiltonianLagrangian (H z)) (m z) (w z) < ⊤)
    (hcont : (∫ z, (m z * v.timeDeriv z + ⟪w z, c1SpaceGrad v z⟫)
        ∂cylinderMeasure d T) =
      (∫ x, mT x * v.toCylinder (T, x) ∂torusMeasure d) -
        (∫ x, m0 x * v.toCylinder (0, x) ∂torusMeasure d))
    (hm_int : Integrable m (cylinderMeasure d T))
    (hw_int : Integrable w (cylinderMeasure d T))
    (hF_int : Integrable (fun z => F z (m z)) (cylinderMeasure d T))
    (hpersp_int : Integrable
      (fun z => (perspective (hamiltonianLagrangian (H z)) (m z) (w z)).toReal)
      (cylinderMeasure d T))
    (hconj_int : Integrable
      (fun z => (conjugate (halfLineExtend (F z))
        ((-v.timeDeriv z + H z (c1SpaceGrad v z)) • ContinuousLinearMap.id ℝ ℝ)).toReal)
      (cylinderMeasure d T))
    (hm0_int : Integrable m0 (torusMeasure d))
    (hmT_int : Integrable mT (torusMeasure d))
    (huTmT_int : Integrable (fun x => uT x * mT x) (torusMeasure d)) :
    -((∫ z, ((perspective (hamiltonianLagrangian (H z)) (m z) (w z)).toReal + F z (m z))
          ∂cylinderMeasure d T) +
        ∫ x, uT x * mT x ∂torusMeasure d) ≤
      (∫ z, (conjugate (halfLineExtend (F z))
          ((-v.timeDeriv z + H z (c1SpaceGrad v z)) • ContinuousLinearMap.id ℝ ℝ)).toReal
          ∂cylinderMeasure d T) -
        ∫ x, m0 x * v.toCylinder (0, x) ∂torusMeasure d := by
  sorry

/-- Converse verification theorem on `(0, T) × 𝕋^d`: if `(u, m, mT)` satisfies the potential-MFG
Hamilton–Jacobi and terminal complementarity relations and the weak continuity equation with flux
`w = -m • dH(·, ∇_x u)`, then `(u, (m, w, mT))` has zero duality gap and simultaneously minimizes
the primal functional over `C¹` subterminal competitors and the dual functional over finite-action
transport competitors.

Sources: Gomes & Ricciardi (`gomesTimeDependentFirstOrder2024`), §3.1, Propositions 3.1 & 3.2,
pp. 9–10, and §6, proof of Theorem 2.6, pp. 26–28; Gomes, Pimentel & Voskanyan (`GPV`), §1.2.4,
pp. 10–11.
Representation note: terminal inequality `u(T, ·) ≤ uT` with complementarity `(0 < mT → u(T) = uT)`
matches both classical terminal equality `u(T) = uT` and the relaxed subterminal boundary behavior
of first-order potential MFGs. -/
theorem cylinder_classical_solution_minimizes_primal_and_dual
    {d : ℕ} {T : ℝ}
    {f F : (ℝ × UnitAddTorus (Fin d)) → ℝ → ℝ}
    {H : (ℝ × UnitAddTorus (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {dH : (ℝ × UnitAddTorus (Fin d)) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m0 mT uT : UnitAddTorus (Fin d) → ℝ}
    {m : ℝ × UnitAddTorus (Fin d) → ℝ}
    (u : C1PeriodicTest d)
    (hf_mono : ∀ z, StrictMonoOn (f z) (Ici 0))
    (hF_deriv : ∀ z s, 0 ≤ s → HasDerivWithinAt (F z) (f z s) (Ici 0) s)
    (hH_conv : ∀ z, ConvexOn ℝ univ (H z))
    (hH_diff : ∀ z p, HasFDerivAt (H z) (innerSL ℝ (dH z p)) p)
    (hm_nonneg : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z)
    (hmT_nonneg : ∀ᵐ x ∂torusMeasure d, 0 ≤ mT x)
    (huT_comp : ∀ᵐ x ∂torusMeasure d,
      u.toCylinder (T, x) ≤ uT x ∧ (0 < mT x → u.toCylinder (T, x) = uT x))
    (hHJ_comp : ∀ᵐ z ∂cylinderMeasure d T,
      -u.timeDeriv z + H z (c1SpaceGrad u z) ≤ f z (m z) ∧
        (0 < m z → -u.timeDeriv z + H z (c1SpaceGrad u z) = f z (m z)))
    (hconj_u_fin : ∀ᵐ z ∂cylinderMeasure d T,
      conjugate (halfLineExtend (F z))
        ((-u.timeDeriv z + H z (c1SpaceGrad u z)) • ContinuousLinearMap.id ℝ ℝ) < ⊤)
    (hcont : ∀ v : C1PeriodicTest d,
      (∫ z, (m z * v.timeDeriv z +
          ⟪-m z • dH z (c1SpaceGrad u z), c1SpaceGrad v z⟫) ∂cylinderMeasure d T) =
        (∫ x, mT x * v.toCylinder (T, x) ∂torusMeasure d) -
          (∫ x, m0 x * v.toCylinder (0, x) ∂torusMeasure d))
    (hm_int : Integrable m (cylinderMeasure d T))
    (hw_int : Integrable (fun z => -m z • dH z (c1SpaceGrad u z)) (cylinderMeasure d T))
    (hF_int : Integrable (fun z => F z (m z)) (cylinderMeasure d T))
    (hpersp_int : Integrable
      (fun z => (perspective (hamiltonianLagrangian (H z)) (m z)
        (-m z • dH z (c1SpaceGrad u z))).toReal)
      (cylinderMeasure d T))
    (hconj_u_int : Integrable
      (fun z => (conjugate (halfLineExtend (F z))
        ((-u.timeDeriv z + H z (c1SpaceGrad u z)) • ContinuousLinearMap.id ℝ ℝ)).toReal)
      (cylinderMeasure d T))
    (hm0_int : Integrable m0 (torusMeasure d))
    (hmT_int : Integrable mT (torusMeasure d))
    (huTmT_int : Integrable (fun x => uT x * mT x) (torusMeasure d)) :
    (((∫ z, (conjugate (halfLineExtend (F z))
          ((-u.timeDeriv z + H z (c1SpaceGrad u z)) • ContinuousLinearMap.id ℝ ℝ)).toReal
          ∂cylinderMeasure d T) -
        ∫ x, m0 x * u.toCylinder (0, x) ∂torusMeasure d) +
      ((∫ z, ((perspective (hamiltonianLagrangian (H z)) (m z)
          (-m z • dH z (c1SpaceGrad u z))).toReal + F z (m z))
          ∂cylinderMeasure d T) +
        ∫ x, uT x * mT x ∂torusMeasure d) = 0) ∧
    (∀ v : C1PeriodicTest d,
      (∀ᵐ x ∂torusMeasure d, v.toCylinder (T, x) ≤ uT x) →
      (∀ᵐ z ∂cylinderMeasure d T,
        conjugate (halfLineExtend (F z))
          ((-v.timeDeriv z + H z (c1SpaceGrad v z)) • ContinuousLinearMap.id ℝ ℝ) < ⊤) →
      Integrable (fun z => (conjugate (halfLineExtend (F z))
        ((-v.timeDeriv z + H z (c1SpaceGrad v z)) • ContinuousLinearMap.id ℝ ℝ)).toReal)
        (cylinderMeasure d T) →
      (∫ z, (conjugate (halfLineExtend (F z))
          ((-u.timeDeriv z + H z (c1SpaceGrad u z)) • ContinuousLinearMap.id ℝ ℝ)).toReal
          ∂cylinderMeasure d T) -
        (∫ x, m0 x * u.toCylinder (0, x) ∂torusMeasure d) ≤
      (∫ z, (conjugate (halfLineExtend (F z))
          ((-v.timeDeriv z + H z (c1SpaceGrad v z)) • ContinuousLinearMap.id ℝ ℝ)).toReal
          ∂cylinderMeasure d T) -
        (∫ x, m0 x * v.toCylinder (0, x) ∂torusMeasure d)) ∧
    (∀ (m' : ℝ × UnitAddTorus (Fin d) → ℝ)
        (w' : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
        (mT' : UnitAddTorus (Fin d) → ℝ),
      (∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m' z) →
      (∀ᵐ x ∂torusMeasure d, 0 ≤ mT' x) →
      (∀ᵐ z ∂cylinderMeasure d T,
        perspective (hamiltonianLagrangian (H z)) (m' z) (w' z) < ⊤) →
      ((∫ z, (m' z * u.timeDeriv z + ⟪w' z, c1SpaceGrad u z⟫) ∂cylinderMeasure d T) =
        (∫ x, mT' x * u.toCylinder (T, x) ∂torusMeasure d) -
          (∫ x, m0 x * u.toCylinder (0, x) ∂torusMeasure d)) →
      Integrable m' (cylinderMeasure d T) →
      Integrable w' (cylinderMeasure d T) →
      Integrable (fun z => F z (m' z)) (cylinderMeasure d T) →
      Integrable (fun z =>
        (perspective (hamiltonianLagrangian (H z)) (m' z) (w' z)).toReal)
        (cylinderMeasure d T) →
      Integrable mT' (torusMeasure d) →
      Integrable (fun x => uT x * mT' x) (torusMeasure d) →
      (∫ z, ((perspective (hamiltonianLagrangian (H z)) (m z)
          (-m z • dH z (c1SpaceGrad u z))).toReal + F z (m z))
          ∂cylinderMeasure d T) +
        (∫ x, uT x * mT x ∂torusMeasure d) ≤
      (∫ z, ((perspective (hamiltonianLagrangian (H z)) (m' z) (w' z)).toReal + F z (m' z))
          ∂cylinderMeasure d T) +
        (∫ x, uT x * mT' x ∂torusMeasure d)) := by
  sorry

/-- First variation of the smooth primal potential-MFG functional on `(0, T) × 𝕋^d` (with vacuum
complementarity retained): if `u : C1PeriodicTest d` minimizes the primal functional along every
perturbation `u + ε φ` with `φ.VanishesAt T`, then there exists an integrable density `m ≥ 0`
satisfying a.e. Hamilton–Jacobi vacuum complementarity `-∂_t u + H(z, ∇_x u) ≤ f(z, m)` (with
equality where `m > 0`) and the weak continuity equation with drift `-dH(z, ∇_x u)`.

Sources: Gomes & Ricciardi (`gomesTimeDependentFirstOrder2024`), §3.1, Proposition 3.1, p. 9
(repaired in the vacuum region `{m = 0}` using §2.2, eq. (2.11) and Remark 2.3, pp. 6–7, where
`(F_z^*)'(α) = 0` yields `α ≤ f(z, 0)` rather than equality `α = f(z, 0)`); Gomes, Pimentel &
Voskanyan (`GPV`), §1.2.4, pp. 10–11.
Representation note: perturbations `u + ε φ` are written directly in terms of `u.timeDeriv +
ε * φ.timeDeriv` and `c1SpaceGrad u + ε • c1SpaceGrad φ` to avoid requiring an algebraic module
structure on `C1PeriodicTest d`, and tests satisfy `φ.VanishesAt T` so no terminal `mT` trace is
needed (`u(T, ·) + ε φ(T, ·) = u(T, ·)` identically). -/
theorem cylinder_smooth_primal_minimizer_euler_lagrange
    {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f F : (ℝ × UnitAddTorus (Fin d)) → ℝ → ℝ}
    {H : (ℝ × UnitAddTorus (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {dH : (ℝ × UnitAddTorus (Fin d)) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m0 : UnitAddTorus (Fin d) → ℝ}
    (u : C1PeriodicTest d)
    (hf_mono : ∀ z, StrictMonoOn (f z) (Ici 0))
    (hf_cont : ∀ z, ContinuousOn (f z) (Ici 0))
    (hF_zero : ∀ z, F z 0 = 0)
    (hF_deriv : ∀ z s, 0 ≤ s → HasDerivWithinAt (F z) (f z s) (Ici 0) s)
    (hF_meas : ∀ s, 0 ≤ s → Measurable (fun z => F z s))
    (hf_lb : ∃ C0 : ℝ, ∀ᵐ z ∂cylinderMeasure d T, -C0 ≤ f z 0)
    (hf_coercive : ∀ R : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂cylinderMeasure d T, R ≤ f z M)
    (hH_conv : ∀ z, ConvexOn ℝ univ (H z))
    (hH_diff : ∀ z p, HasFDerivAt (H z) (innerSL ℝ (dH z p)) p)
    (hH_meas : ∀ p, Measurable (fun z => H z p))
    (hH_bdd : ∀ R : ℝ, ∃ C : ℝ, ∀ᵐ z ∂cylinderMeasure d T,
      ∀ p : EuclideanSpace ℝ (Fin d), ‖p‖ ≤ R → |H z p| ≤ C ∧ ‖dH z p‖ ≤ C)
    (hm0_int : Integrable m0 (torusMeasure d))
    (hu_min : ∀ (φ : C1PeriodicTest d), φ.VanishesAt T → ∀ ε : ℝ,
      (∫ z, (conjugate (halfLineExtend (F z))
          ((-u.timeDeriv z + H z (c1SpaceGrad u z)) • ContinuousLinearMap.id ℝ ℝ)).toReal
          ∂cylinderMeasure d T) -
        (∫ x, m0 x * u.toCylinder (0, x) ∂torusMeasure d) ≤
      (∫ z, (conjugate (halfLineExtend (F z))
          ((-(u.timeDeriv z + ε * φ.timeDeriv z) +
            H z (c1SpaceGrad u z + ε • c1SpaceGrad φ z)) •
              ContinuousLinearMap.id ℝ ℝ)).toReal
          ∂cylinderMeasure d T) -
        (∫ x, m0 x * (u.toCylinder (0, x) + ε * φ.toCylinder (0, x)) ∂torusMeasure d)) :
    ∃ m : ℝ × UnitAddTorus (Fin d) → ℝ,
      Integrable m (cylinderMeasure d T) ∧
      (∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) ∧
      (∀ᵐ z ∂cylinderMeasure d T,
        -u.timeDeriv z + H z (c1SpaceGrad u z) ≤ f z (m z) ∧
          (0 < m z → -u.timeDeriv z + H z (c1SpaceGrad u z) = f z (m z))) ∧
      ∀ φ : C1PeriodicTest d, φ.VanishesAt T →
        (∫ z, (m z * φ.timeDeriv z +
            ⟪-m z • dH z (c1SpaceGrad u z), c1SpaceGrad φ z⟫) ∂cylinderMeasure d T) +
          (∫ x, m0 x * φ.toCylinder (0, x) ∂torusMeasure d) = 0 := by
  sorry

/-- Stationary/ergodic potential-MFG variational characterization on `𝕋^d` (covering both
first-order `ν = 0` and second-order viscous `ν > 0`): weak duality holds between `(v, μ)` and
unit-mass stationary Fokker–Planck pairs `(m, w)`, and any complementarity solution `(u, lam, m)`
with flux `w = -m • dH(·, ∇ u)` achieves zero duality gap and minimizes both functionals.

Sources: Gomes, Pimentel & Voskanyan (`GPV`), §1.2.4, pp. 9–10, and §4.3.2, pp. 63–66.
Representation note: no sign restriction on `ν : ℝ` is needed because the viscous pairings
`ν * m * Δ v` in the Hamilton–Jacobi source and weak Fokker–Planck identity cancel identically
upon integration. -/
theorem torus_stationary_potential_mfg_saddle_point
    {d : ℕ} (ν : ℝ)
    {f F : UnitAddTorus (Fin d) → ℝ → ℝ}
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {dH : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m : UnitAddTorus (Fin d) → ℝ}
    (u : SmoothPeriodic d) (lam : ℝ)
    (hf_mono : ∀ x, StrictMonoOn (f x) (Ici 0))
    (hF_deriv : ∀ x s, 0 ≤ s → HasDerivWithinAt (F x) (f x s) (Ici 0) s)
    (hH_conv : ∀ x, ConvexOn ℝ univ (H x))
    (hH_diff : ∀ x p, HasFDerivAt (H x) (innerSL ℝ (dH x p)) p)
    (hm_nonneg : ∀ᵐ x ∂torusMeasure d, 0 ≤ m x)
    (hm_mass : (∫ x, m x ∂torusMeasure d) = 1)
    (hHJ_comp : ∀ᵐ x ∂torusMeasure d,
      -ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam ≤ f x (m x) ∧
        (0 < m x →
          -ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam = f x (m x)))
    (hconj_u_fin : ∀ᵐ x ∂torusMeasure d,
      conjugate (halfLineExtend (F x))
        ((-ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam) •
          ContinuousLinearMap.id ℝ ℝ) < ⊤)
    (hfp : ∀ v : SmoothPeriodic d,
      (∫ x, (ν * m x * smoothTorusLaplacian v x +
          ⟪-m x • dH x (smoothTorusGrad u x), smoothTorusGrad v x⟫) ∂torusMeasure d) = 0)
    (hm_int : Integrable m (torusMeasure d))
    (hw_int : Integrable (fun x => -m x • dH x (smoothTorusGrad u x)) (torusMeasure d))
    (hF_int : Integrable (fun x => F x (m x)) (torusMeasure d))
    (hpersp_int : Integrable
      (fun x => (perspective (hamiltonianLagrangian (H x)) (m x)
        (-m x • dH x (smoothTorusGrad u x))).toReal)
      (torusMeasure d))
    (hconj_u_int : Integrable
      (fun x => (conjugate (halfLineExtend (F x))
        ((-ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam) •
          ContinuousLinearMap.id ℝ ℝ)).toReal)
      (torusMeasure d)) :
    (((∫ x, (conjugate (halfLineExtend (F x))
          ((-ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam) •
            ContinuousLinearMap.id ℝ ℝ)).toReal ∂torusMeasure d) - lam) +
      (∫ x, ((perspective (hamiltonianLagrangian (H x)) (m x)
          (-m x • dH x (smoothTorusGrad u x))).toReal + F x (m x)) ∂torusMeasure d) = 0) ∧
    (∀ (v : SmoothPeriodic d) (μ : ℝ),
      (∀ᵐ x ∂torusMeasure d,
        conjugate (halfLineExtend (F x))
          ((-ν * smoothTorusLaplacian v x + H x (smoothTorusGrad v x) + μ) •
            ContinuousLinearMap.id ℝ ℝ) < ⊤) →
      Integrable (fun x => (conjugate (halfLineExtend (F x))
        ((-ν * smoothTorusLaplacian v x + H x (smoothTorusGrad v x) + μ) •
          ContinuousLinearMap.id ℝ ℝ)).toReal) (torusMeasure d) →
      (∫ x, (conjugate (halfLineExtend (F x))
          ((-ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam) •
            ContinuousLinearMap.id ℝ ℝ)).toReal ∂torusMeasure d) - lam ≤
      (∫ x, (conjugate (halfLineExtend (F x))
          ((-ν * smoothTorusLaplacian v x + H x (smoothTorusGrad v x) + μ) •
            ContinuousLinearMap.id ℝ ℝ)).toReal ∂torusMeasure d) - μ) ∧
    (∀ (m' : UnitAddTorus (Fin d) → ℝ)
        (w' : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∀ᵐ x ∂torusMeasure d, 0 ≤ m' x) →
      (∫ x, m' x ∂torusMeasure d) = 1 →
      (∀ᵐ x ∂torusMeasure d,
        perspective (hamiltonianLagrangian (H x)) (m' x) (w' x) < ⊤) →
      ((∫ x, (ν * m' x * smoothTorusLaplacian u x +
          ⟪w' x, smoothTorusGrad u x⟫) ∂torusMeasure d) = 0) →
      Integrable m' (torusMeasure d) →
      Integrable w' (torusMeasure d) →
      Integrable (fun x => F x (m' x)) (torusMeasure d) →
      Integrable (fun x =>
        (perspective (hamiltonianLagrangian (H x)) (m' x) (w' x)).toReal)
        (torusMeasure d) →
      (∫ x, ((perspective (hamiltonianLagrangian (H x)) (m x)
          (-m x • dH x (smoothTorusGrad u x))).toReal + F x (m x)) ∂torusMeasure d) ≤
      (∫ x, ((perspective (hamiltonianLagrangian (H x)) (m' x) (w' x)).toReal + F x (m' x))
          ∂torusMeasure d)) := by
  sorry

end MFG.Potential
