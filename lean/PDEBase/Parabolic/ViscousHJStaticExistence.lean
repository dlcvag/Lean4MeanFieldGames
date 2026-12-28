/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJStaticLimit
import PDEBase.Elliptic.WholeSpaceComparison

/-!
# Existence and uniqueness of the bounded classical solution of the static viscous equation

Fifth file of the packet `S5-EXIST` (plan in `ViscousHJStaticGlobal.lean`, step 4).  The
equation is `u + H(x, Du) = ε Δu` on `ℝⁿ`.

Source: H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Chapter 1, the static
viscous equation and Corollary 1.28 (`chapter1-HJ.tex` lines 1414 to 1445), where "the unique
bounded, smooth solution" is quoted from the literature.

## Differences from the book

* `H ∈ C³` with bounded derivatives on `ℝⁿ × B(0, R)` (`IsBoundedHamiltonian 3`);
* `0 < ε` and `ε n ≤ 1` (the book: `ε ∈ (0, 1)`; its gradient bound uses `ε < 1/n`, see
  `paper_registry/misprints/Tran2021.md`);
* the solution is constructed (as the limit as `t → ∞` of the discounted evolution);
* the solution is `C²` with bounded `D²u`; the book says smooth, and `C³` is not proved here;
* the gradient bound `‖Du‖ ≤ R` is a consequence of the discounted Bernstein bound and needs
  `Φ = ½H² + D_xH·p ≥ 4 h₀²` for `|p| ≥ R`, `h₀ ≥ |H(x, 0)|` (implied by the book's coercivity
  `IsCoercivePhi`); `R` does not depend on `ε`.

## Main declarations

* `viscous_hj_static_existence`: existence, with the bounds and the equation, and uniqueness.
* `viscous_hj_static_existence_coercive`: the same under `IsCoercivePhi H`, with
  `h₀ = sup |H(x, 0)|`.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

variable {n : ℕ} {ε : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- **Existence and uniqueness of the bounded classical solution of `u + H(x, Du) = ε Δu`.**
Let `0 < n`, `0 < ε`, `ε n ≤ 1`, `H` with `IsBoundedHamiltonian 3`, `|H(x, 0)| ≤ h₀`, and
`R ≥ 0` with `½ H² + D_xH · p ≥ 4 h₀²` for `|p| ≥ R`.  There is `u ∈ C²(ℝⁿ)` with `|u| ≤ h₀`,
`‖Du‖ ≤ R`, `D²u` bounded, and `u + H(x, Du) - ε Δu = 0` on `ℝⁿ`; every `C²` function that is
bounded with bounded gradient and solves the equation coincides with `u`.  The constants `h₀`
and `R` do not depend on `ε`.  See the module docstring for the differences from the book. -/
theorem viscous_hj_static_existence (hn : 0 < n) (hε : 0 < ε) (hεn : ε * n ≤ 1)
    (hH : IsBoundedHamiltonian 3 H) {h0 : ℝ} (hh0 : ∀ x : Eucl n, |H x 0| ≤ h0) {R : ℝ}
    (hR : 0 ≤ R) (hcoer : ∀ x p : Eucl n, R ≤ ‖p‖ → (2 * h0) ^ 2 ≤ hjPhi H x p) :
    ∃ u : Eucl n → ℝ, ContDiff ℝ 2 u ∧ (∀ x, |u x| ≤ h0) ∧ (∀ x, ‖gradient u x‖ ≤ R) ∧
      (∃ K : ℝ, ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K) ∧
      (∀ x : Eucl n, u x + H x (gradient u x) -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) = 0) ∧
      ∀ v : Eucl n → ℝ, ContDiff ℝ 2 v → (∃ C : ℝ, ∀ x, |v x| ≤ C) →
        (∃ G : ℝ, ∀ x, ‖gradient v x‖ ≤ G) →
        (∀ x : Eucl n, v x + H x (gradient v x) -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = 0) → ∀ x, v x = u x := by
  have h0nn : 0 ≤ h0 := (abs_nonneg _).trans (hh0 0)
  obtain ⟨U, hglob, -, hC3, hUb, hUt0, hUg⟩ :=
    viscous_hj_discounted_existence hn hε one_pos hεn hH hh0 hR hcoer
  have hUb' : ∀ x : Eucl n, ∀ t : ℝ, 0 ≤ t → |U (x, t)| ≤ h0 / 1 := hUb
  have hUt := discounted_time_decay hε one_pos hH hglob hh0
  obtain ⟨t1, K2, K3, ht1, hK2, hK3, hD2, hD3⟩ :=
    discounted_uniform_bounds hn hε one_pos hH hglob hUb' hR hUg
  have hconv := discounted_converges hε one_pos hH hglob hUb' h0nn
  obtain ⟨u, hu2, hub, hug, hu2b, -, hueq⟩ :=
    static_limit one_pos hH hglob hC3 hUb' h0nn hUg hUt hε ht1 hD2 hD3 hconv
  refine ⟨u, hu2, fun x => by simpa using hub x, hug, ⟨K2, hu2b⟩, fun x => ?_, ?_⟩
  · have := hueq x
    simpa using this
  · intro v hv hvb hvg hveq x
    have hLip := fun R => hH.lipschitz_ball R
    refine PDEBase.Elliptic.static_viscous_unique hε hLip hv hu2 hvb ⟨h0, fun x => by
      simpa using hub x⟩ hvg ⟨R, hug⟩ hveq (fun y => by simpa using hueq y) x

/-- **The same under the book's coercivity.**  With `IsCoercivePhi H` (`Φ → ∞`, uniformly in `x`),
`h₀ = sup_x |H(x, 0)|` (finite since `H` is bounded on `ℝⁿ × B(0, 0)`) there is `R ≥ 0`
and the conclusion of `viscous_hj_static_existence` holds with `|u| ≤ sup |H(x, 0)|`. -/
theorem viscous_hj_static_existence_coercive (hn : 0 < n) (hH : IsBoundedHamiltonian 3 H)
    (hΦ : IsCoercivePhi H) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ε * n ≤ 1 →
      ∃ u : Eucl n → ℝ, ContDiff ℝ 2 u ∧ (∀ x, |u x| ≤ ⨆ y, |H y 0|) ∧
        (∀ x, ‖gradient u x‖ ≤ R) ∧
        (∃ K : ℝ, ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K) ∧
        (∀ x : Eucl n, u x + H x (gradient u x) -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = 0) ∧
        ∀ v : Eucl n → ℝ, ContDiff ℝ 2 v → (∃ C : ℝ, ∀ x, |v x| ≤ C) →
          (∃ G : ℝ, ∀ x, ‖gradient v x‖ ≤ G) →
          (∀ x : Eucl n, v x + H x (gradient v x) -
            ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) = 0) → ∀ x, v x = u x := by
  obtain ⟨C0, C1, C2, hC0, -, -, hb⟩ := hH.exists_hamBounds (k := 3) (by norm_num) (le_refl (0 : ℝ))
  have hbdd : BddAbove (range fun y : Eucl n => |H y 0|) :=
    ⟨C0, by rintro _ ⟨y, rfl⟩; exact (hb y 0 (by simp)).1⟩
  set h0 : ℝ := ⨆ y, |H y 0| with hh0def
  have hh0 : ∀ x : Eucl n, |H x 0| ≤ h0 := fun x => le_ciSup hbdd x
  obtain ⟨R, hR, hcoer⟩ := hΦ ((2 * h0) ^ 2)
  exact ⟨R, hR, fun ε hε hεn =>
    viscous_hj_static_existence hn hε hεn hH hh0 hR hcoer⟩

end PDEBase.Parabolic

end
