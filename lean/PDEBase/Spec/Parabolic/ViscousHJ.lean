/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: the viscous Hamilton–Jacobi equation on `ℝⁿ`

Definitions only. This file is part of the trusted specification layer. It holds what the
statements of Theorem 1.25, Theorem 1.13 (with nothing assumed on the viscous solutions),
Corollary 1.28 and Theorem 1.42 of H. V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Chapter 1 (`chapter1-HJ.tex`), need. The definitions moved here unchanged, under
their names and namespace, from the library modules `PDEBase.Parabolic.ViscousHJLocalForcing`,
`ViscousHJLocalSpace`, `HeatBoundedDuhamel`, `ViscousHJRegularityHJ`, `ViscousHJCauchyGlobal`,
`ViscousHJLocalLambda`, `ViscousHJBernsteinInequality` and `ViscousHJBernstein`.

## Main definitions

* `Eucl`, `hamF`, `IsBoundedHamiltonian`: `ℝⁿ`, the Hamiltonian on `ℝⁿ × ℝⁿ`, and the hypothesis
  `H ∈ C^k` with derivatives up to order `k` bounded on `ℝⁿ × B(0, R)`.
* `rieszSymm`: the inverse of the Riesz isomorphism, from covectors to vectors.
* `hjPhi`, `IsCoercivePhi`: `Φ = ½ H² + D_xH · p` and the coercivity `Φ → ∞` of the book.
* `InitialDatum`: a `C²` initial datum bounded with its first two derivatives.
* `dx1`, `dx2`, `IsHeatRegular`, `IsClosedHJSolution`, `IsGlobalHJSolution`,
  `IsViscousHJSolutionL`: classical solutions of `u_t + λ u + H(x, Du) = ε Δu`.
-/

open Set
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.Parabolic

/-- Euclidean space `ℝⁿ`. -/
abbrev Eucl (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The Hamiltonian as a function on `ℝⁿ × ℝⁿ`. -/
def hamF {n : ℕ} (H : Eucl n → Eucl n → ℝ) : Eucl n × Eucl n → ℝ := fun z => H z.1 z.2

/-- The hypothesis on the Hamiltonian, in one place: `H` is `C^k` on `ℝⁿ × ℝⁿ`, and `H` with all its
derivatives up to order `k` is bounded on `ℝⁿ × B(0, R)` for every `R`.  The book assumes `k = 2`;
the library takes `k = 3` for the regularity step that follows (a hypothesis stronger than the
book's; section 14 of `docs/TRAN2021_PLAN.md`). -/
structure IsBoundedHamiltonian {n : ℕ} (k : ℕ) (H : Eucl n → Eucl n → ℝ) : Prop where
  contDiff : ContDiff ℝ k (hamF H)
  bounded : ∀ R : ℝ, ∃ C : ℝ, ∀ x p : Eucl n, ‖p‖ ≤ R → ∀ j : ℕ, j ≤ k →
    ‖iteratedFDeriv ℝ j (hamF H) (x, p)‖ ≤ C

/-- The inverse of the Riesz isomorphism as a real-linear continuous map. -/
def rieszSymm (n : ℕ) : (Eucl n →L[ℝ] ℝ) →L[ℝ] Eucl n :=
  LinearMap.mkContinuous
    { toFun := fun ℓ => (InnerProductSpace.toDual ℝ (Eucl n)).symm ℓ
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
    1 (fun ℓ => by simp)

/-- The function `Φ(x, p) = ½ H(x, p)² + D_xH(x, p) · p` of the book's coercivity condition
(`chapter1-HJ.tex`, line 1290). -/
def hjPhi {n : ℕ} (H : Eucl n → Eucl n → ℝ) (x p : Eucl n) : ℝ :=
  1 / 2 * H x p ^ 2 + fderiv ℝ (hamF H) (x, p) (p, 0)

/-- The coercivity of the book (`chapter1-HJ.tex` line 1290):
`lim_{|p| → ∞} inf_x (½ H(x, p)² + D_xH(x, p) · p) = +∞`. -/
def IsCoercivePhi {n : ℕ} (H : Eucl n → Eucl n → ℝ) : Prop :=
  ∀ N : ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ x p : Eucl n, R ≤ ‖p‖ → N ≤ hjPhi H x p

/-- The initial datum: `C²`, with `u₀`, `Du₀`, `D²u₀` bounded by `A0`, `A1`, `A2`. -/
structure InitialDatum {n : ℕ} (u₀ : Eucl n → ℝ) (A0 A1 A2 : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 u₀
  bound0 : ∀ y, ‖u₀ y‖ ≤ A0
  bound1 : ∀ y, ‖fderiv ℝ u₀ y‖ ≤ A1
  bound2 : ∀ y, ‖fderiv ℝ (fderiv ℝ u₀) y‖ ≤ A2

/-- The first spatial derivative of the slice `w(·, t)`. -/
def dx1 {n : ℕ} (w : Eucl n × ℝ → ℝ) (x : Eucl n) (t : ℝ) : Eucl n →L[ℝ] ℝ :=
  fderiv ℝ (fun y => w (y, t)) x

/-- The second spatial derivative of the slice `w(·, t)`. -/
def dx2 {n : ℕ} (w : Eucl n × ℝ → ℝ) (x : Eucl n) (t : ℝ) :
    Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ) :=
  fderiv ℝ (fderiv ℝ (fun y => w (y, t))) x

/-- Classical regularity on `ℝⁿ × [0, T]` (space first): `C²` in `x` and `C¹` in `t` for `t > 0`,
the derivatives `D_x u`, `D²_x u`, `u_t` continuous on `ℝⁿ × (0, T]`, and `u` continuous up to
`t = 0`. This is the class in which the library's `heat_cauchy_uniqueness` holds. -/
structure IsHeatRegular {n : ℕ} (T : ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop where
  x_smooth : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x, t))
  t_smooth : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T)
  dx_cont : ∀ i : Fin n, ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) (Set.univ ×ˢ Ioc 0 T)
  dxx_cont : ∀ i j : Fin n, ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) (Set.univ ×ˢ Ioc 0 T)
  dt_cont : ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ => derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2)
    (Set.univ ×ˢ Ioc 0 T)
  cont : ContinuousOn u (Set.univ ×ˢ Icc 0 T)

/-- A classical solution of `u_t + λ u + H(x, Du) = ε Δu` on `ℝⁿ × [0, T']`, with `u`, `Du`, `D²u`
continuous and bounded up to `t = 0` (so that Duhamel's representation applies). -/
structure IsClosedHJSolution {n : ℕ} (ε lam : ℝ) (H : Eucl n → Eucl n → ℝ) (T' : ℝ)
    (u : Eucl n × ℝ → ℝ) (A0 A1 A2 : ℝ) : Prop where
  heat : IsHeatRegular T' u
  smooth : ∀ t ∈ Icc (0 : ℝ) T', ContDiff ℝ 2 (fun x => u (x, t))
  eq : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioo (0 : ℝ) T',
    deriv (fun s => u (p.1, s)) p.2 -
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
      lam * u p + H p.1 (gradient (fun y => u (y, p.2)) p.1) = 0
  dx1_cont : ContinuousOn (fun p : Eucl n × ℝ => dx1 u p.1 p.2) (univ ×ˢ Icc 0 T')
  dx2_cont : ContinuousOn (fun p : Eucl n × ℝ => dx2 u p.1 p.2) (univ ×ˢ Icc 0 T')
  bound0 : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T', ‖u (x, t)‖ ≤ A0
  bound1 : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T', ‖dx1 u x t‖ ≤ A1
  bound2 : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T', ‖dx2 u x t‖ ≤ A2

/-- A *global classical solution* of `u_t + λ u + H(x, Du) = ε Δu` on `ℝⁿ × [0, ∞)` with datum
`u₀`: `u(·, 0) = u₀`, and for every `T > 0` the restriction to `ℝⁿ × [0, T]` is a closed solution
(`u`, `Du`, `D²u` continuous and bounded there, `u_t` continuous for `t > 0`, the equation for
`t > 0`), with some qualitative bounds `A0, A1, A2` depending on `T`. -/
structure IsGlobalHJSolution {n : ℕ} (ε lam : ℝ) (H : Eucl n → Eucl n → ℝ) (u₀ : Eucl n → ℝ)
    (u : Eucl n × ℝ → ℝ) : Prop where
  init : ∀ x : Eucl n, u (x, 0) = u₀ x
  closed : ∀ T : ℝ, 0 < T → ∃ A0 A1 A2 : ℝ, IsClosedHJSolution ε lam H T u A0 A1 A2

/-- A classical solution of `u_t + λ u + H(x, Du) = ε Δu` on `ℝⁿ × [0, T]`, bounded with bounded
gradient: `C²` in `x` and `C¹` in `t` on `ℝⁿ × (0, T]`, continuous up to `t = 0`. -/
structure IsViscousHJSolutionL {n : ℕ} (ε lam : ℝ) (H : Eucl n → Eucl n → ℝ) (T : ℝ)
    (u : Eucl n × ℝ → ℝ) : Prop where
  x_smooth : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x, t))
  t_smooth : ∀ x : Eucl n, ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T)
  cont : ContinuousOn u (univ ×ˢ Icc 0 T)
  bdd : ∃ C : ℝ, ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, |u p| ≤ C
  grad_bdd : ∃ G : ℝ, ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T,
    ‖gradient (fun y => u (y, p.2)) p.1‖ ≤ G
  eq : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T,
    derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
      lam * u p + H p.1 (gradient (fun y => u (y, p.2)) p.1) = 0

end PDEBase.Parabolic

end
