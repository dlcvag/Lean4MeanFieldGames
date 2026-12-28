/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.HedlundPolytopeCore

/-!
# Trigonometric building blocks of the Hedlund polytope construction

Step 1 of the proof of Theorem 8.7 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter-furtherconvex.tex`, lines 517–639) needs smooth `ℤⁿ`-periodic functions
that vanish on the closed orbit `y_i + ℝ q_i + ℤⁿ` and have a prescribed gradient there. Instead of
the book's cut-offs of the distance to the orbit, which would need sums over the lattice, we use
finite trigonometric sums: for integer vectors `m` orthogonal to `q_i`,

* `s_i(y) = Σ_k (1 - cos (2π m_k · (y - y_i)))` is smooth, periodic, `≥ 0`, and vanishes on the
  orbit (`HedlundPolytope.Data.sFn`);
* `ψ_{i,p}(y) = -(1/2π) Σ_k c_k(p) sin (2π m_k · (y - y_i))` has gradient
  `-Σ_k c_k(p) cos (2π m_k · (y - y_i)) m_k`, which equals `-p_i^⊥` on the orbit when
  `Σ_k c_k(p) m_k = p_i^⊥`, and differs from it by at most a constant times `s_i` nearby.

`HedlundPolytope.Data` collects the finite combinatorial data, which `HedlundPolytopeArith.lean`
produces from a rational polytope.

## Main declarations

* `PDEBase.HamiltonJacobi.HedlundPolytope.Data`
* `PDEBase.HamiltonJacobi.HedlundPolytope.Data.sFn`, `Data.psiFn`
* `PDEBase.HamiltonJacobi.HedlundPolytope.Data.gradient_psiFn`
-/

set_option autoImplicit false

open Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi.HedlundPolytope

open AnalysisBase.Domains

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The combinatorial data of the construction. For each orbit `i`: a direction `q i`, a base
point `y₀ i`, and finitely many integer frequencies `freq i k` orthogonal to `q i` (`orth`) with
linear coefficients `coef i k` such that `Σ_k coef i k p • freq i k` is the part of `p`
orthogonal to `q i` (`rep`). Any two orbits share a frequency `m` for which `m · (y₀ j - y₀ i)` is
not an integer (`sep`), which makes the neighbourhoods of the orbits disjoint. -/
structure Data (n : ℕ) (ι K : Type*) [Fintype ι] [Fintype K] where
  /-- the directions of the orbits -/
  q : ι → E n
  /-- the base points of the orbits -/
  y₀ : ι → E n
  /-- the integer frequencies attached to each orbit -/
  freq : ι → K → (Fin n → ℤ)
  /-- the coefficients of `p_i^⊥` in the frequencies -/
  coef : ι → K → E n →ₗ[ℝ] ℝ
  q_ne : ∀ i, q i ≠ 0
  orth : ∀ i k, ⟪latticePoint (freq i k), q i⟫ = 0
  rep : ∀ i (p : E n), ∑ k, coef i k p • latticePoint (freq i k) =
    p - (⟪p, q i⟫ / ‖q i‖ ^ 2) • q i
  sep : ∀ i j, i ≠ j → ∃ k₁ k₂, freq i k₁ = freq j k₂ ∧
    Real.cos (2 * Real.pi * ⟪latticePoint (freq i k₁), y₀ j - y₀ i⟫) ≠ 1

namespace Data

variable {n : ℕ} {ι K : Type*} [Fintype ι] [Fintype K] (D : Data n ι K)

/-- The phase `2π m_k · (y - y_i)`. -/
def phase (i : ι) (k : K) (y : E n) : ℝ :=
  2 * Real.pi * ⟪latticePoint (D.freq i k), y - D.y₀ i⟫

/-- The nonnegative function `s_i(y) = Σ_k (1 - cos (phase i k y))`. -/
def sFn (i : ι) (y : E n) : ℝ := ∑ k, (1 - Real.cos (D.phase i k y))

/-- The function `ψ_{i,p}(y) = -(1/2π) Σ_k c_k(p) sin (phase i k y)`. -/
def psiFn (i : ι) (p : E n) (y : E n) : ℝ :=
  -(∑ k, D.coef i k p * Real.sin (D.phase i k y)) / (2 * Real.pi)

lemma contDiff_phase (i : ι) (k : K) : ContDiff ℝ ∞ (D.phase i k) := by
  unfold phase
  exact contDiff_const.mul ((contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)))

lemma contDiff_sFn (i : ι) : ContDiff ℝ ∞ (D.sFn i) := by
  unfold sFn
  exact ContDiff.sum fun k _ => contDiff_const.sub (Real.contDiff_cos.comp (D.contDiff_phase i k))

lemma contDiff_psiFn (i : ι) (p : E n) : ContDiff ℝ ∞ (D.psiFn i p) := by
  unfold psiFn
  refine ContDiff.div_const (ContDiff.neg ?_) _
  exact ContDiff.sum fun k _ =>
    contDiff_const.mul (Real.contDiff_sin.comp (D.contDiff_phase i k))

lemma inner_latticePoint (m k : Fin n → ℤ) :
    ⟪latticePoint m, latticePoint k⟫ = ((∑ j, m j * k j : ℤ) : ℝ) := by
  simp [latticePoint, PiLp.inner_apply, mul_comm]

lemma phase_add_latticePoint (i : ι) (k : K) (y : E n) (κ : Fin n → ℤ) :
    ∃ z : ℤ, D.phase i k (y + latticePoint κ) = D.phase i k y + z * (2 * Real.pi) := by
  refine ⟨∑ j, D.freq i k j * κ j, ?_⟩
  unfold phase
  rw [add_sub_right_comm, inner_add_right, inner_latticePoint]
  push_cast
  ring

lemma cos_phase_periodic (i : ι) (k : K) (y : E n) (κ : Fin n → ℤ) :
    Real.cos (D.phase i k (y + latticePoint κ)) = Real.cos (D.phase i k y) := by
  obtain ⟨z, hz⟩ := D.phase_add_latticePoint i k y κ
  rw [hz]
  exact Real.cos_add_int_mul_two_pi _ _

lemma sin_phase_periodic (i : ι) (k : K) (y : E n) (κ : Fin n → ℤ) :
    Real.sin (D.phase i k (y + latticePoint κ)) = Real.sin (D.phase i k y) := by
  obtain ⟨z, hz⟩ := D.phase_add_latticePoint i k y κ
  rw [hz]
  exact Real.sin_add_int_mul_two_pi _ _

lemma sFn_periodic (i : ι) : IsPeriodic (D.sFn i) := fun κ y => by
  simp only [sFn, D.cos_phase_periodic]

lemma psiFn_periodic (i : ι) (p : E n) : IsPeriodic (D.psiFn i p) := fun κ y => by
  simp only [psiFn, D.sin_phase_periodic]

lemma one_sub_cos_phase_le_sFn (i : ι) (k : K) (y : E n) :
    1 - Real.cos (D.phase i k y) ≤ D.sFn i y :=
  Finset.single_le_sum (f := fun k => 1 - Real.cos (D.phase i k y))
    (fun _ _ => sub_nonneg.2 (Real.cos_le_one _)) (Finset.mem_univ k)

lemma sFn_nonneg (i : ι) (y : E n) : 0 ≤ D.sFn i y :=
  Finset.sum_nonneg fun _ _ => sub_nonneg.2 (Real.cos_le_one _)

lemma phase_line (i : ι) (k : K) (t : ℝ) : D.phase i k (D.y₀ i + t • D.q i) = 0 := by
  unfold phase
  rw [add_sub_cancel_left, inner_smul_right, D.orth]
  simp

lemma sFn_line (i : ι) (t : ℝ) : D.sFn i (D.y₀ i + t • D.q i) = 0 := by
  simp [sFn, D.phase_line]

/-- The derivative of the phase. -/
lemma hasFDerivAt_phase (i : ι) (k : K) (y : E n) :
    HasFDerivAt (D.phase i k)
      ((2 * Real.pi) • innerSL ℝ (latticePoint (D.freq i k))) y := by
  unfold phase
  have h : HasFDerivAt (fun y : E n => ⟪latticePoint (D.freq i k), y - D.y₀ i⟫)
      (innerSL ℝ (latticePoint (D.freq i k))) y := by
    have := (innerSL ℝ (latticePoint (D.freq i k))).hasFDerivAt (x := y - D.y₀ i)
    exact this.comp y ((hasFDerivAt_id y).sub_const _)
  exact h.const_mul _

lemma toDual_symm_innerSL (m : E n) :
    (InnerProductSpace.toDual ℝ (E n)).symm (innerSL ℝ m) = m := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  rfl

/-- The derivative of `ψ_{i,p}`. -/
lemma hasFDerivAt_psiFn (i : ι) (p y : E n) :
    HasFDerivAt (D.psiFn i p)
      (-∑ k, (D.coef i k p * Real.cos (D.phase i k y)) •
        innerSL ℝ (latticePoint (D.freq i k))) y := by
  have hk : ∀ k : K, HasFDerivAt (fun y => D.coef i k p * Real.sin (D.phase i k y))
      ((D.coef i k p * Real.cos (D.phase i k y) * (2 * Real.pi)) •
        innerSL ℝ (latticePoint (D.freq i k))) y := by
    intro k
    have h := (Real.hasDerivAt_sin (D.phase i k y)).comp_hasFDerivAt y (D.hasFDerivAt_phase i k y)
    have h2 : HasFDerivAt (fun y => D.coef i k p * Real.sin (D.phase i k y))
        (D.coef i k p • (Real.cos (D.phase i k y) • ((2 * Real.pi) •
          innerSL ℝ (latticePoint (D.freq i k))))) y := h.const_mul _
    convert h2 using 1
    simp only [smul_smul]
    congr 1
    ring
  have hsum : HasFDerivAt (fun y => ∑ k, D.coef i k p * Real.sin (D.phase i k y))
      (∑ k, ((D.coef i k p * Real.cos (D.phase i k y) * (2 * Real.pi)) •
        innerSL ℝ (latticePoint (D.freq i k)))) y := by
    convert HasFDerivAt.sum (u := Finset.univ) (fun k _ => hk k) using 1
    funext y
    simp [Finset.sum_apply]
  have hs := hsum.const_mul (-(1 / (2 * Real.pi)))
  have hfun : D.psiFn i p =
      fun y => -(1 / (2 * Real.pi)) * ∑ k, D.coef i k p * Real.sin (D.phase i k y) := by
    funext y
    unfold psiFn
    ring
  rw [hfun]
  convert hs using 1
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp
  rw [neg_smul]

/-- The gradient of `ψ_{i,p}`: `-Σ_k c_k(p) cos (phase i k y) m_k`. -/
lemma gradient_psiFn (i : ι) (p y : E n) :
    gradient (D.psiFn i p) y =
      -∑ k, (D.coef i k p * Real.cos (D.phase i k y)) • latticePoint (D.freq i k) := by
  simp only [gradient, (D.hasFDerivAt_psiFn i p y).fderiv, map_neg, map_sum, map_smul,
    toDual_symm_innerSL]

end Data

end PDEBase.HamiltonJacobi.HedlundPolytope

end
