/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.ControlHamiltonian
import PDEBase.Control.DiscountedValue
import PDEBase.Control.DiscountedViscosity
import PDEBase.HamiltonJacobi.StaticComparison
import PDEBase.HamiltonJacobi.DiscountedCellTools

/-!
# The Discounted Value Function Is the Unique BUC Viscosity Solution

This file formalizes Theorem 2.3 (`thm:value function`, `chapter2-HJ.tex`, lines 144–154) of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*: under the standing
assumptions of Section 2.1, the value function `u = discountedValue b λ f` of the
infinite-horizon discounted control problem is the unique viscosity solution of
`λ u + H(x, Du) = 0` in `ℝⁿ`, with `H = controlHamiltonian b f`.

The book gives no separate proof; it assembles the theorem from Theorem 2.9 (`u ∈ BUC(ℝⁿ)`),
Theorem 2.11 (`u` is a viscosity solution), Theorem 2.4(b) (the structure condition
`con:H-Lip` for `H`) and Corollary 1.20 (uniqueness of `BUC` solutions of
`u + H(x, Du) = 0`). This file does the same, after dividing the equation by `λ > 0`, which
turns `λ u + H(x, Du) = 0` into `u + H(x, Du)/λ = 0` with the same sub- and supersolutions.

The book does not name the uniqueness class. It is read as `BUC(ℝⁿ)` (bounded and uniformly
continuous), the class of Corollary 1.20 and of the remark at `chapter2-HJ.tex`, lines 358–361.
The class cannot be dropped: with `n = 1`, `V = [-1, 1]`, `b(x, v) = v` and `f = 0`, one has
`H(x, p) = |p|` and `u = 0`, while `w(x) = -e^{λx}` is a classical, hence viscosity, solution
of `λ w + |w'| = 0`.

## Main results

* `PDEBase.Control.le_discountedValue_of_isStaticViscositySubsolution`,
  `PDEBase.Control.discountedValue_le_of_isStaticViscositySupersolution`: comparison of `BUC`
  sub- and supersolutions with the value function (Theorem 1.18 applied as in Theorem 2.3; no
  printed statement).
* `PDEBase.Control.discountedValue_isStaticViscositySolution_unique`: Theorem 2.3.
-/

open Set

noncomputable section

namespace PDEBase.Control

open PDEBase.HamiltonJacobi

/-! ### Dividing the discounted equation by `λ` -/

private lemma discountedUnique_sub_iff {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStaticViscositySubsolution Set.univ (fun x r p => lam * r + H x p) w ↔
      IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p / lam) w := by
  unfold IsStaticViscositySubsolution
  exact forall₂_congr fun x _ => forall₂_congr fun p _ =>
    mul_add_le_zero_iff hlam _ _

private lemma discountedUnique_super_iff {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStaticViscositySupersolution Set.univ (fun x r p => lam * r + H x p) w ↔
      IsStaticViscositySupersolution Set.univ (fun x r p => r + H x p / lam) w := by
  unfold IsStaticViscositySupersolution
  exact forall₂_congr fun x _ => forall₂_congr fun p _ =>
    zero_le_mul_add_iff hlam _ _

/-! ### The structure condition for `H / λ` -/

private lemma discountedUnique_hHx {n : ℕ} {V : Type*} [Nonempty V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {lam C : ℝ} (hlam : 0 < lam)
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖)
    (x y p : EuclideanSpace ℝ (Fin n)) :
    |controlHamiltonian b f x p / lam - controlHamiltonian b f y p / lam| ≤
      C / lam * (1 + ‖p‖) * ‖x - y‖ := by
  have h := abs_controlHamiltonian_sub_space_le hb_bound hb_lip hf_bound hf_lip x y p
  rw [← sub_div, abs_div, abs_of_pos hlam, div_le_iff₀ hlam]
  calc |controlHamiltonian b f x p - controlHamiltonian b f y p|
      ≤ (C * ‖p‖ + C) * ‖x - y‖ := h
    _ = C / lam * (1 + ‖p‖) * ‖x - y‖ * lam := by field_simp; ring

private lemma discountedUnique_hHp {n : ℕ} {V : Type*} [Nonempty V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {lam C : ℝ} (hlam : 0 < lam)
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (x p q : EuclideanSpace ℝ (Fin n)) :
    |controlHamiltonian b f x p / lam - controlHamiltonian b f x q / lam| ≤
      C / lam * ‖p - q‖ := by
  have h := abs_controlHamiltonian_sub_momentum_le hb_bound hf_bound x p q
  rw [← sub_div, abs_div, abs_of_pos hlam, div_le_iff₀ hlam]
  calc |controlHamiltonian b f x p - controlHamiltonian b f x q|
      ≤ C * ‖p - q‖ := h
    _ = C / lam * ‖p - q‖ * lam := by field_simp

/-! ### The value function is bounded -/

private lemma discountedUnique_isBounded {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {lam C : ℝ}
    (hlam : 0 < lam)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C) :
    Bornology.IsBounded (Set.range (discountedValue b lam f)) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  refine ⟨C / lam, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_0_eq_abs]
  exact abs_discountedValue_le_of_compact hlam hb_cont hb_bound hb_lip hf_cont hf_bound x

/-! ### Comparison with the value function -/

/-- **Comparison of a `BUC` subsolution with the discounted value function** (project lemma: Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.18, `chapter1-HJ.tex`,
lines 827–831, applied as in Theorem 2.3, `chapter2-HJ.tex`, lines 144–154; the book prints no
such statement). Under the standing assumptions of Section 2.1, a bounded, uniformly continuous
viscosity subsolution of `λ w + H(x, Dw) = 0` in `ℝⁿ`, with `H = controlHamiltonian b f`, lies
below the value function `discountedValue b lam f`. -/
theorem le_discountedValue_of_isStaticViscositySubsolution {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {lam C : ℝ}
    (hlam : 0 < lam)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_bdd : Bornology.IsBounded (Set.range w)) (hw_uc : UniformContinuous w)
    (hw : PDEBase.HamiltonJacobi.IsStaticViscositySubsolution Set.univ
      (fun x r p => lam * r + controlHamiltonian b f x p) w) :
    ∀ x, w x ≤ discountedValue b lam f x := by
  obtain ⟨a₀⟩ := ‹Nonempty V›
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb_bound 0 a₀)
  have hu := discountedValue_isStaticViscositySolution hlam hb_cont hb_bound hb_lip hf_cont
    hf_bound hf_lip
  exact staticViscosity_comparison (div_nonneg hC hlam.le)
    (discountedUnique_hHx hlam hb_bound hb_lip hf_bound hf_lip)
    (discountedUnique_hHp hlam hb_bound hf_bound) hw_bdd hw_uc
    (discountedUnique_isBounded hlam hb_cont hb_bound hb_lip hf_cont hf_bound)
    (uniformContinuous_discountedValue hlam hb_cont hb_bound hb_lip hf_cont hf_bound hf_lip)
    ((discountedUnique_sub_iff hlam w).mp hw)
    ((discountedUnique_super_iff hlam _).mp hu.2)

/-- **Comparison of a `BUC` supersolution with the discounted value function** (project lemma:
Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.18, `chapter1-HJ.tex`,
lines 827–831, applied as in Theorem 2.3, `chapter2-HJ.tex`, lines 144–154; the book prints no
such statement). Under the standing assumptions of Section 2.1, a bounded, uniformly continuous
viscosity supersolution of `λ w + H(x, Dw) = 0` in `ℝⁿ`, with `H = controlHamiltonian b f`, lies
above the value function `discountedValue b lam f`. -/
theorem discountedValue_le_of_isStaticViscositySupersolution {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {lam C : ℝ}
    (hlam : 0 < lam)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_bdd : Bornology.IsBounded (Set.range w)) (hw_uc : UniformContinuous w)
    (hw : PDEBase.HamiltonJacobi.IsStaticViscositySupersolution Set.univ
      (fun x r p => lam * r + controlHamiltonian b f x p) w) :
    ∀ x, discountedValue b lam f x ≤ w x := by
  obtain ⟨a₀⟩ := ‹Nonempty V›
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb_bound 0 a₀)
  have hu := discountedValue_isStaticViscositySolution hlam hb_cont hb_bound hb_lip hf_cont
    hf_bound hf_lip
  exact staticViscosity_comparison (div_nonneg hC hlam.le)
    (discountedUnique_hHx hlam hb_bound hb_lip hf_bound hf_lip)
    (discountedUnique_hHp hlam hb_bound hf_bound)
    (discountedUnique_isBounded hlam hb_cont hb_bound hb_lip hf_cont hf_bound)
    (uniformContinuous_discountedValue hlam hb_cont hb_bound hb_lip hf_cont hf_bound hf_lip)
    hw_bdd hw_uc
    ((discountedUnique_sub_iff hlam _).mp hu.1)
    ((discountedUnique_super_iff hlam w).mp hw)

/-! ### Theorem 2.3 -/

/-- **Theorem 2.3** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm:value function`, `chapter2-HJ.tex`, lines 144–154). Under the standing assumptions of
Section 2.1 (lines 51–64 and 117–124: `V` a nonempty compact metric space with its Borel
σ-algebra, `λ > 0`, and `b`, `f` jointly continuous, bounded by `C` and `C`-Lipschitz in `x`),
the value function `u = discountedValue b lam f` is bounded, uniformly continuous and a
viscosity solution of `λ u + H(x, Du) = 0` in `ℝⁿ`, with `H = controlHamiltonian b f`, and it is
the only bounded, uniformly continuous viscosity solution of that equation.

The book does not state the uniqueness class; it is read as `BUC(ℝⁿ)`, the class of
Corollary 1.20 and of the remark at lines 358–361, written here as
`Bornology.IsBounded (Set.range w) ∧ UniformContinuous w`. It cannot be dropped: with `n = 1`,
`V = [-1, 1]`, `b(x, v) = v` and `f = 0`, one has `H(x, p) = |p|` and `u = 0`, while
`w(x) = -e^{λx}` is a classical, hence viscosity, solution of `λ w + |w'| = 0`.

As in the book, the theorem is assembled from Theorem 2.9 (`abs_discountedValue_le_of_compact`,
`uniformContinuous_discountedValue`), Theorem 2.11 (`discountedValue_isStaticViscositySolution`),
Theorem 2.4(b) (`abs_controlHamiltonian_sub_space_le`, `abs_controlHamiltonian_sub_momentum_le`)
and Corollary 1.20 (`staticViscosity_unique`), the last applied to `u + H(x, Du)/λ = 0`, which
has the same viscosity solutions as `λ u + H(x, Du) = 0`. The book's constant `C` is positive;
`0 ≤ C`, which follows from `hb_bound`, suffices. -/
theorem discountedValue_isStaticViscositySolution_unique {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {lam C : ℝ}
    (hlam : 0 < lam)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖) :
    (Bornology.IsBounded (Set.range (discountedValue b lam f)) ∧
      UniformContinuous (discountedValue b lam f) ∧
      PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ
        (fun x r p => lam * r + controlHamiltonian b f x p) (discountedValue b lam f)) ∧
    ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
      Bornology.IsBounded (Set.range w) → UniformContinuous w →
      PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ
        (fun x r p => lam * r + controlHamiltonian b f x p) w →
      w = discountedValue b lam f := by
  obtain ⟨a₀⟩ := ‹Nonempty V›
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb_bound 0 a₀)
  -- Theorem 2.9: `u ∈ BUC(ℝⁿ)`.
  have hu_bdd := discountedUnique_isBounded hlam hb_cont hb_bound hb_lip hf_cont hf_bound
  have hu_uc :=
    uniformContinuous_discountedValue hlam hb_cont hb_bound hb_lip hf_cont hf_bound hf_lip
  -- Theorem 2.11: `u` is a viscosity solution.
  have hu := discountedValue_isStaticViscositySolution hlam hb_cont hb_bound hb_lip hf_cont
    hf_bound hf_lip
  refine ⟨⟨hu_bdd, hu_uc, hu⟩, fun w hw_bdd hw_uc hw => ?_⟩
  -- Corollary 1.20 for `u + H(x, Du)/λ = 0`, with Theorem 2.4(b) for `H/λ`.
  exact staticViscosity_unique (div_nonneg hC hlam.le)
    (discountedUnique_hHx hlam hb_bound hb_lip hf_bound hf_lip)
    (discountedUnique_hHp hlam hb_bound hf_bound) hw_bdd hw_uc hu_bdd hu_uc
    ⟨(discountedUnique_sub_iff hlam w).mp hw.1, (discountedUnique_super_iff hlam w).mp hw.2⟩
    ⟨(discountedUnique_sub_iff hlam _).mp hu.1, (discountedUnique_super_iff hlam _).mp hu.2⟩

end PDEBase.Control
