/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity
import PDEBase.Spec.Parabolic.ViscousHJ

/-!
# Challenge: Corollary 1.28 and Theorem 1.42, the static viscous equation

Targets from `PDEBase.HamiltonJacobi.StaticViscousFinal`, for Chapter 1 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*. Each statement is the proved one, with
`sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric
open scoped RealInnerProductSpace
open PDEBase.Parabolic

noncomputable section

namespace PDEBase.HamiltonJacobi

variable {n : ℕ} {H : Eucl n → Eucl n → ℝ}

/-- **Corollary 1.28 of Tran's book, with the whole family.**  Let `0 < n`, `H` with
`IsBoundedHamiltonian 3` and `IsCoercivePhi`.  There are `R ≥ 0` and a function `u` on `ℝⁿ` with
`|u| ≤ sup_y |H(y, 0)|`, `|u(x) − u(y)| ≤ R ‖x − y‖`, `u` a static viscosity solution of
`u + H(x, Du) = 0` on `ℝⁿ`, such that

* `u` is the only bounded continuous viscosity solution;
* for every `ε > 0` with `ε n ≤ 1` there is a bounded `C²` solution `w` of
  `w + H(x, Dw) = ε Δw` with `|w| ≤ sup |H(·, 0)|` and `‖Dw‖ ≤ R` (the same `R` for all `ε`), and
  it is the only `C²` solution that is bounded with bounded gradient;
* for any choice of such solutions `v ε`, `v ε → u` uniformly on `ℝⁿ` as `ε → 0`
  (the whole family, not a subsequence).

Source: `chapter1-HJ.tex`, Corollary 1.28, lines 1442 to 1445 (existence of a Lipschitz viscosity
solution; the exercise at lines 1417 to 1437 gives the bounds), and the sentences at lines 2085
to 2098 (uniqueness and convergence of the whole family).

Differences from the book: `H ∈ C³` with bounded derivatives, where the book has `C²` and `BUC`
(`IsBoundedHamiltonian 3`); the coercivity is `IsCoercivePhi` as in the book; `ε n ≤ 1` where
the book says `ε ∈ (0, 1)`; the solutions `uᵋ` are constructed here (`C²`, not "smooth") with
uniqueness among bounded `C²` functions with bounded gradient; the book's uniqueness class for `u`
is the Lipschitz ones, here the larger class of bounded continuous solutions (Remark 1.21 item 3);
no `ε` in `(1/n, 1)` is covered by the constructed family. -/
theorem tran_corollary_1_28 (hn : 0 < n) (hH : IsBoundedHamiltonian 3 H) (hΦ : IsCoercivePhi H) :
    ∃ (R : ℝ) (u : Eucl n → ℝ), 0 ≤ R ∧ (∀ x, |u x| ≤ ⨆ y, |H y 0|) ∧
      (∀ x y, |u x - u y| ≤ R * ‖x - y‖) ∧
      IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u ∧
      (∀ w : Eucl n → ℝ, Continuous w → (∃ C, ∀ x, |w x| ≤ C) →
        IsStaticViscositySolution Set.univ (fun x r p => r + H x p) w → w = u) ∧
      (∀ ε : ℝ, 0 < ε → ε * n ≤ 1 → ∃ w : Eucl n → ℝ, ContDiff ℝ 2 w ∧
        (∀ x, |w x| ≤ ⨆ y, |H y 0|) ∧ (∀ x, ‖gradient w x‖ ≤ R) ∧
        (∀ x : Eucl n, w x + H x (gradient w x) -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = 0) ∧
        ∀ v : Eucl n → ℝ, ContDiff ℝ 2 v → (∃ C, ∀ x, |v x| ≤ C) →
          (∃ G, ∀ x, ‖gradient v x‖ ≤ G) →
          (∀ x : Eucl n, v x + H x (gradient v x) -
            ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) = 0) → ∀ x, v x = w x) ∧
      ∀ v : ℝ → Eucl n → ℝ,
        (∀ ε : ℝ, 0 < ε → ε * n ≤ 1 → ContDiff ℝ 2 (v ε) ∧ (∃ C, ∀ x, |v ε x| ≤ C) ∧
          (∃ G, ∀ x, ‖gradient (v ε) x‖ ≤ G) ∧
          ∀ x : Eucl n, v ε x + H x (gradient (v ε) x) -
            ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (v ε)) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) = 0) →
        ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ε * n ≤ 1 →
          ∀ x, |v ε x - u x| < δ := by
  sorry

/-- **Theorem 1.42 of Tran's book, the rate `√ε`.**  Let `0 < n`, `H` with `IsBoundedHamiltonian 3`
and `IsCoercivePhi`.  There is `R ≥ 0` (independent of `ε`) such that

* there is a bounded continuous viscosity solution `u` of `u + H(x, Du) = 0` (Corollary 1.28);
* for each `ε > 0` with `ε n ≤ 1` there is a bounded `C²` solution `w` of `w + H(x, Dw) = ε Δw` with
  `‖Dw‖ ≤ R`;
* there is `L ≥ 0` with `H` `L`-Lipschitz in `x` and in `p` on `ℝⁿ × B(0, R + 1)`;
* for every such `L`, every `ε > 0` with `ε n ≤ 1`, every bounded `C²` solution `w` with bounded
  gradient of the viscous equation and every bounded continuous viscosity solution `u` of the
  static equation,
  `|w(x) − u(x)| ≤ (n + L (R + 1)) √ε` for all `x`.

Source: `chapter1-HJ.tex`, Theorem 1.42, lines 2113 to 2122 (proved at lines 2123 to 2230).

Differences from the book: `H ∈ C³` with bounded derivatives (`IsBoundedHamiltonian 3`) where the
book has `C²`, the coercivity `Lec7-coercivity of H` (`IsCoercivePhi`) and `H ∈ Lip(ℝⁿ × B(0, R))`
for each `R`; here the Lipschitz hypothesis is on the ball `B(0, R + 1)` only and is also a
consequence of `IsBoundedHamiltonian 3`; `0 < ε`, `ε n ≤ 1` where the book says `ε ∈ (0, 1)` (for
`ε n > 1` no solution is constructed, see `tran_theorem_1_42_conditional` for the estimate for any
bounded classical solution, any `ε > 0`); the solution `uᵋ` is unique among bounded `C²` solutions
with bounded gradient (so every such `w` is the book's `uᵋ`, of gradient at most `R`); `u` may be
any bounded continuous viscosity solution (it is unique, Corollary 1.28), and the constant is
explicit. -/
theorem tran_theorem_1_42 (hn : 0 < n) (hH : IsBoundedHamiltonian 3 H) (hΦ : IsCoercivePhi H) :
    ∃ R : ℝ, 0 ≤ R ∧
      (∃ u : Eucl n → ℝ, Continuous u ∧ (∃ C, ∀ x, |u x| ≤ C) ∧
        IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u) ∧
      (∀ ε : ℝ, 0 < ε → ε * n ≤ 1 → ∃ w : Eucl n → ℝ, ContDiff ℝ 2 w ∧ (∃ C, ∀ x, |w x| ≤ C) ∧
        (∀ x, ‖gradient w x‖ ≤ R) ∧
        ∀ x : Eucl n, w x + H x (gradient w x) -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = 0) ∧
      (∃ L : ℝ, 0 ≤ L ∧ (∀ x y p : Eucl n, ‖p‖ ≤ R + 1 → |H x p - H y p| ≤ L * ‖x - y‖) ∧
        ∀ x p q : Eucl n, ‖p‖ ≤ R + 1 → ‖q‖ ≤ R + 1 → |H x p - H x q| ≤ L * ‖p - q‖) ∧
      ∀ L : ℝ, 0 ≤ L → (∀ x y p : Eucl n, ‖p‖ ≤ R + 1 → |H x p - H y p| ≤ L * ‖x - y‖) →
        (∀ x p q : Eucl n, ‖p‖ ≤ R + 1 → ‖q‖ ≤ R + 1 → |H x p - H x q| ≤ L * ‖p - q‖) →
        ∀ ε : ℝ, 0 < ε → ε * n ≤ 1 → ∀ w u : Eucl n → ℝ, ContDiff ℝ 2 w →
          (∃ C, ∀ x, |w x| ≤ C) → (∃ G, ∀ x, ‖gradient w x‖ ≤ G) →
          (∀ x : Eucl n, w x + H x (gradient w x) -
            ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) = 0) →
          Continuous u → (∃ C, ∀ x, |u x| ≤ C) →
          IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u →
          ∀ x, |w x - u x| ≤ (n + L * (R + 1)) * Real.sqrt ε := by
  sorry

/-- `tran_corollary_1_28` with `IsBoundedHamiltonian 3`, `IsCoercivePhi` and `hjPhi` unfolded:
`H` is `C³` on `ℝⁿ × ℝⁿ`, its derivatives up to order 3 are bounded on `ℝⁿ × B(0, R)` for each
`R`, and `Φ(x, p) = ½ H(x, p)² + D_xH(x, p) · p → ∞` as `|p| → ∞`, uniformly in `x`
(`D_xH(x, p) · p` is `D H (x, p) (p, 0)`). -/
theorem tran_corollary_1_28_plain {n : ℕ} {H : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → ℝ} (hn : 0 < n)
    (hcont : ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2))
    (hbd : ∀ R : ℝ, ∃ C : ℝ, ∀ x p : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ R → ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        H z.1 z.2) (x, p)‖ ≤ C)
    (hcoer : ∀ N : ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ x p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ →
      N ≤ 1 / 2 * H x p ^ 2 + fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) => H z.1 z.2) (x, p) (p, 0)) :
    ∃ (R : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ), 0 ≤ R ∧ (∀ x, |u x| ≤ ⨆ y, |H y 0|) ∧
      (∀ x y, |u x - u y| ≤ R * ‖x - y‖) ∧
      IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u ∧
      (∀ w : EuclideanSpace ℝ (Fin n) → ℝ, Continuous w → (∃ C, ∀ x, |w x| ≤ C) →
        IsStaticViscositySolution Set.univ (fun x r p => r + H x p) w → w = u) ∧
      (∀ ε : ℝ, 0 < ε → ε * n ≤ 1 → ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 w ∧
        (∀ x, |w x| ≤ ⨆ y, |H y 0|) ∧ (∀ x, ‖gradient w x‖ ≤ R) ∧
        (∀ x : EuclideanSpace ℝ (Fin n), w x + H x (gradient w x) -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = 0) ∧
        ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 v → (∃ C, ∀ x, |v x| ≤ C) →
          (∃ G, ∀ x, ‖gradient v x‖ ≤ G) →
          (∀ x : EuclideanSpace ℝ (Fin n), v x + H x (gradient v x) -
            ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) = 0) → ∀ x, v x = w x) ∧
      ∀ v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ ε : ℝ, 0 < ε → ε * n ≤ 1 → ContDiff ℝ 2 (v ε) ∧ (∃ C, ∀ x, |v ε x| ≤ C) ∧
          (∃ G, ∀ x, ‖gradient (v ε) x‖ ≤ G) ∧
          ∀ x : EuclideanSpace ℝ (Fin n), v ε x + H x (gradient (v ε) x) -
            ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (v ε)) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) = 0) →
        ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ε * n ≤ 1 →
          ∀ x, |v ε x - u x| < δ := by
  sorry

/-- `tran_theorem_1_42` with `IsBoundedHamiltonian 3`, `IsCoercivePhi` and `hjPhi` unfolded (as in
`tran_corollary_1_28_plain`). -/
theorem tran_theorem_1_42_plain {n : ℕ} {H : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → ℝ} (hn : 0 < n)
    (hcont : ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2))
    (hbd : ∀ R : ℝ, ∃ C : ℝ, ∀ x p : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ R → ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        H z.1 z.2) (x, p)‖ ≤ C)
    (hcoer : ∀ N : ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ x p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ →
      N ≤ 1 / 2 * H x p ^ 2 + fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) => H z.1 z.2) (x, p) (p, 0)) :
    ∃ R : ℝ, 0 ≤ R ∧
      (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, Continuous u ∧ (∃ C, ∀ x, |u x| ≤ C) ∧
        IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u) ∧
      (∀ ε : ℝ, 0 < ε → ε * n ≤ 1 → ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 w ∧
        (∃ C, ∀ x, |w x| ≤ C) ∧ (∀ x, ‖gradient w x‖ ≤ R) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), w x + H x (gradient w x) -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = 0) ∧
      (∃ L : ℝ, 0 ≤ L ∧
        (∀ x y p : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ R + 1 → |H x p - H y p| ≤ L * ‖x - y‖) ∧
        ∀ x p q : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ R + 1 → ‖q‖ ≤ R + 1 →
          |H x p - H x q| ≤ L * ‖p - q‖) ∧
      ∀ L : ℝ, 0 ≤ L →
        (∀ x y p : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ R + 1 → |H x p - H y p| ≤ L * ‖x - y‖) →
        (∀ x p q : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ R + 1 → ‖q‖ ≤ R + 1 →
          |H x p - H x q| ≤ L * ‖p - q‖) →
        ∀ ε : ℝ, 0 < ε → ε * n ≤ 1 → ∀ w u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 w →
          (∃ C, ∀ x, |w x| ≤ C) → (∃ G, ∀ x, ‖gradient w x‖ ≤ G) →
          (∀ x : EuclideanSpace ℝ (Fin n), w x + H x (gradient w x) -
            ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) = 0) →
          Continuous u → (∃ C, ∀ x, |u x| ≤ C) →
          IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u →
          ∀ x, |w x - u x| ≤ (n + L * (R + 1)) * Real.sqrt ε := by
  sorry

end PDEBase.HamiltonJacobi

end
