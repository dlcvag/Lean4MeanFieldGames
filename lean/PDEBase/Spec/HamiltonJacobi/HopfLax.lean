/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: the Hopf–Lax function and superlinear growth

Definitions only. This file is part of the trusted specification layer. It follows Evans 2010,
Section 3.3.2, (19) and (21), pp. 122–123.

## Main definitions

* `PDEBase.HamiltonJacobi.hopfLaxInf`: the infimum `inf_y { τ L((x - y)/τ) + φ(y) }`.
* `PDEBase.HamiltonJacobi.hopfLax`: the Hopf–Lax function, equal to `hopfLaxInf L g x t` for
  `t > 0` and to `g x` otherwise.
* `PDEBase.HamiltonJacobi.Superlinear`: `L(q)/|q| → +∞` as `|q| → ∞`.
-/

open Set Filter Topology Metric

noncomputable section

namespace PDEBase.HamiltonJacobi

variable {n : ℕ}

/-- The Hopf–Lax infimum `inf_y { τ L((x - y)/τ) + φ(y) }`, meaningful for `τ > 0`. -/
def hopfLaxInf (L φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (τ : ℝ) : ℝ :=
  ⨅ y, τ * L (τ⁻¹ • (x - y)) + φ y

/-- The Hopf–Lax function `u(x, t) = inf_y { t L((x - y)/t) + g(y) }` for `t > 0`
(Evans (21)), extended by the initial datum `u(x, 0) = g(x)` (and `g` for `t < 0`, unused). -/
def hopfLax (L g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  if 0 < t then hopfLaxInf L g x t else g x

/-- Superlinear growth: `L(q)/|q| → +∞` as `|q| → ∞` (Evans (19)). -/
def Superlinear (L : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Tendsto (fun q => L q / ‖q‖) (comap norm atTop) atTop

end PDEBase.HamiltonJacobi

end
