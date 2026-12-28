/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: The Hopf–Cole transformation

Pointwise differential identities and PDE equivalences on `EuclideanSpace ℝ (Fin d)` for the
logarithmic Hopf–Cole transformation `-Real.log`: the spatial Laplacian identity, the general
quadratic Hamilton–Jacobi to linear parabolic equivalence, and the time-reversed equivalence
between the forward Fokker–Planck equation and the backward Hamilton–Jacobi equation.
-/

open Filter Topology Laplacian
open scoped RealInnerProductSpace BigOperators

namespace PDEBase.HamiltonJacobi

/-- **Spatial Hopf–Cole chain-rule identity** (Gomes–Pimentel–Voskanyan 2016, Theorem 5.14 proof,
Section 5.5, printed p. 58). If `w` is `C^2` at `x` with `0 < w x`, then `u(y) := -Real.log (w y)`
has gradient `-(w x)⁻¹ • gradient w x` at `x` and satisfies
`Δ u x = -Δ w x / w x + ‖gradient u x‖ ^ 2`. -/
theorem laplacian_neg_log {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hpos : 0 < w x) (hw : ContDiffAt ℝ 2 w x) :
    HasGradientAt (fun y => -Real.log (w y)) (-(w x)⁻¹ • gradient w x) x ∧
      Δ (fun y => -Real.log (w y)) x =
        -Δ w x / w x + ‖gradient (fun y => -Real.log (w y)) x‖ ^ 2 := by
  sorry

/-- **Pointwise Hopf–Cole equivalence** (Gomes–Pimentel–Voskanyan 2016, Theorem 5.14, Section 5.5,
printed p. 58). For `w` positive at `(x, t)`, spatially `C^2` at `x`, and with time derivative
`wt` at `t`, the transformed function `u = -Real.log ∘ w` has time derivative `-wt / w (x, t)` at
`t` and satisfies `ut + ‖∇_x u‖ ^ 2 + ⟪b, ∇_x u⟫ + c = Δ_x u` at `(x, t)` if and only if `w`
satisfies the linear equation `wt + ⟪b, ∇_x w⟫ - c * w (x, t) = Δ_x w` at `(x, t)`. -/
theorem hopf_cole_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {t wt : ℝ} {b : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hpos : 0 < w (x, t)) (hw_x : ContDiffAt ℝ 2 (fun y => w (y, t)) x)
    (hw_t : HasDerivAt (fun s => w (x, s)) wt t) :
    HasDerivAt (fun s => -Real.log (w (x, s))) (-wt / w (x, t)) t ∧
      ((-wt / w (x, t)) + ‖gradient (fun y => -Real.log (w (y, t))) x‖ ^ 2 +
          ⟪b, gradient (fun y => -Real.log (w (y, t))) x⟫ + c =
          Δ (fun y => -Real.log (w (y, t))) x ↔
        wt + ⟪b, gradient (fun y => w (y, t)) x⟫ - c * w (x, t) =
          Δ (fun y => w (y, t)) x) := by
  sorry

/-- **Time-reversed Hopf–Cole equivalence between Fokker–Planck and Hamilton–Jacobi**
(Gomes–Pimentel–Voskanyan 2016, Theorem 5.14, Section 5.5, printed p. 58). For `m > 0` at
`(x, T - t)` and `w(y, τ) := -Real.log (m (y, T - τ))`, `τ ↦ w(x, τ)` has derivative
`ms / m (x, T - t)` at `t`, and `w` satisfies the backward quadratic Hamilton–Jacobi equation
`-w_t + ‖∇_x w‖ ^ 2 + ⟪b, ∇_x w⟫ - div_x b = Δ_x w` at `(x, t)` if and only if `m` satisfies the
forward Fokker–Planck equation `m_s + div_x (m • b) = Δ_x m` at `(x, T - t)`. -/
theorem hopf_cole_fokker_planck_iff {d : ℕ} {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {T t ms : ℝ}
    {db : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hpos : 0 < m (x, T - t)) (hm_x : ContDiffAt ℝ 2 (fun y => m (y, T - t)) x)
    (hm_t : HasDerivAt (fun s => m (x, s)) ms (T - t))
    (hb_x : HasFDerivAt (fun y => b (y, T - t)) db x) :
    HasDerivAt (fun τ => -Real.log (m (x, T - τ))) (ms / m (x, T - t)) t ∧
      (-(ms / m (x, T - t)) +
          ‖gradient (fun y => -Real.log (m (y, T - t))) x‖ ^ 2 +
          ⟪b (x, T - t), gradient (fun y => -Real.log (m (y, T - t))) x⟫ -
          (∑ i : Fin d, ⟪db (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫) =
          Δ (fun y => -Real.log (m (y, T - t))) x ↔
        ms +
          (∑ i : Fin d,
            ⟪fderiv ℝ (fun y => m (y, T - t) • b (y, T - t)) x (EuclideanSpace.single i 1),
              EuclideanSpace.single i 1⟫) =
          Δ (fun y => m (y, T - t)) x) := by
  sorry

end PDEBase.HamiltonJacobi
