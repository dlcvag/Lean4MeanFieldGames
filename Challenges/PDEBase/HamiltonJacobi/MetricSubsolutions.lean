/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.MetricSubsolutions

/-!
# Challenge: maximal subsolutions with a vertex and the metric function

Targets from `PDEBase.HamiltonJacobi.MetricSubsolutions`, for Theorem 2.39, Remark 2.40,
Corollary 2.41 and Theorem 2.45 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter2-HJ.tex`, lines 1461–1681). Each statement is the proved one, with `sorry`
for its proof.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Uniform Lipschitz constant for subsolutions at level `μ`** (Tran, Theorem 2.39 proof,
`chapter2-HJ.tex`, lines 1504–1512): if `Cμ : ℝ≥0` bounds `‖p‖` on `H(x, p) ≤ μ`, then every
continuous static viscosity subsolution of `H(x, Du) - μ ≤ 0` on `ℝⁿ` is `Cμ`-Lipschitz. -/
theorem lipschitzWith_of_isStaticViscositySubsolution_sub {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} {Cμ : NNReal}
    (hCμ : ∀ x p, H x p ≤ μ → ‖p‖ ≤ (Cμ : ℝ))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : Continuous u)
    (hu_sub : IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - μ) u) :
    LipschitzWith Cμ u := by
  sorry

/-- **`m_μ(y, y) = 0`** (Tran, Theorem 2.39 & Theorem 2.45(i), `chapter2-HJ.tex`,
lines 1515, 1649). -/
theorem metricSubsolution_self {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hμ : μ ∈ admissibleSubsolutionLevels H) (y : EuclideanSpace ℝ (Fin n)) :
    metricSubsolution H μ y y = 0 := by
  sorry

/-- **`x ↦ m_μ(x, y)` is `C_μ`-Lipschitz** (Tran, Theorem 2.39 proof, `chapter2-HJ.tex`,
lines 1514–1518). -/
theorem metricSubsolution_lipschitzWith {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} {Cμ : NNReal}
    (hCμ : ∀ x p, H x p ≤ μ → ‖p‖ ≤ (Cμ : ℝ))
    (hμ : μ ∈ admissibleSubsolutionLevels H) (y : EuclideanSpace ℝ (Fin n)) :
    LipschitzWith Cμ (fun x => metricSubsolution H μ x y) := by
  sorry

/-- **`m_μ(x, y) ≤ C_μ dist x y`** (Tran, Theorem 2.39 proof, `chapter2-HJ.tex`,
lines 1515–1518). -/
theorem metricSubsolution_le_mul_dist {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} {Cμ : NNReal}
    (hCμ : ∀ x p, H x p ≤ μ → ‖p‖ ≤ (Cμ : ℝ))
    (hμ : μ ∈ admissibleSubsolutionLevels H) (x y : EuclideanSpace ℝ (Fin n)) :
    metricSubsolution H μ x y ≤ (Cμ : ℝ) * dist x y := by
  sorry

/-- **Remark 2.40** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 1524–1533): for `n > 0` and `H` satisfying `IsCoerciveStaticHamiltonian H`
and convex in `p`, every Lipschitz static viscosity subsolution of `H(x, Du) - μ ≤ 0` on
`ℝⁿ \ {y}` is a global static viscosity subsolution on `ℝⁿ`. -/
theorem isStaticViscositySubsolution_of_punctured {n : ℕ} (hn : 0 < n) {K : NNReal}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    {y : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LipschitzWith K u)
    (hu_sub : IsStaticViscositySubsolution (Set.univ \ {y}) (fun x _ p => H x p - μ) u) :
    IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - μ) u := by
  sorry

/-- **Finiteness of `m_μ(x, y)`** (Tran, Definition 2.44, `chapter2-HJ.tex`, lines 1621–1627):
under `IsCoerciveStaticHamiltonian H`, `{v(x) - v(y) | v ∈ globalLipschitzSubsolutions H μ}` is
bounded above for every `x, y ∈ ℝⁿ`. -/
theorem metricSubsolution_bddAbove {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH : IsCoerciveStaticHamiltonian H) (x y : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v x - v y) ''
      globalLipschitzSubsolutions H μ) := by
  sorry

/-- **Corollary 2.41** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`cor: m-mu`, `chapter2-HJ.tex`, lines 1536–1543): for `n > 0` and `H` coercive and convex in `p`,
`m_μ(x, y)` equals the supremum of `u(x)` over Lipschitz static viscosity subsolutions of
`H(·, Du) = μ` on `ℝⁿ \ {y}` vanishing at `y` (Definition 2.38). -/
theorem metricSubsolution_eq_sSup_punctured {n : ℕ} (hn : 0 < n)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (x y : EuclideanSpace ℝ (Fin n)) :
    metricSubsolution H μ x y =
      sSup ((fun u : EuclideanSpace ℝ (Fin n) → ℝ => u x) ''
        {u | (∃ K : NNReal, LipschitzWith K u) ∧ u y = 0 ∧
          IsStaticViscositySubsolution (Set.univ \ {y}) (fun z _ p => H z p - μ) u}) := by
  sorry

/-- **`x ↦ m_μ(x, y)` is a global static viscosity subsolution of `H(x, Du) = μ` on `ℝⁿ`**
(Tran, Corollary 2.41, `chapter2-HJ.tex`, line 1542; via Lemma 1.29 `StaticSupremum`). -/
theorem metricSubsolution_isStaticViscositySubsolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    (hμ : μ ∈ admissibleSubsolutionLevels H) (y : EuclideanSpace ℝ (Fin n)) :
    IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - μ)
      (fun x => metricSubsolution H μ x y) := by
  sorry

/-- **Theorem 2.45(ii) (Triangle inequality for `m_μ`)** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, label `thm: properties of metric problem`, `eq: triangle ineq`,
`chapter2-HJ.tex`, lines 1648–1681):
`m_μ(x, z) ≤ m_μ(x, y) + m_μ(y, z)` for all `x, y, z ∈ ℝⁿ`. -/
theorem metricSubsolution_triangle {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    (hμ : μ ∈ admissibleSubsolutionLevels H)
    (x y z : EuclideanSpace ℝ (Fin n)) :
    metricSubsolution H μ x z ≤ metricSubsolution H μ x y + metricSubsolution H μ y z := by
  sorry

/-- **`x ↦ m_μ(x, y)` is Lipschitz** (Tran, Theorem 2.39, `chapter2-HJ.tex`, lines 1498–1518):
for a coercive `H` and an admissible level `μ`, the bound `C_μ` of the book's proof exists, so
`x ↦ m_μ(x, y)` is Lipschitz with no constant given in advance. -/
theorem metricSubsolution_exists_lipschitzWith {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    (hμ : μ ∈ admissibleSubsolutionLevels H) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ K : NNReal, LipschitzWith K (fun x => metricSubsolution H μ x y) := by
  sorry

/-- **Supersolution property of `m_μ(·, y)` away from the vertex** (Tran, Theorem 2.39 and
Theorem 2.45(i), `chapter2-HJ.tex`, lines 1498–1522 and 1638–1656): for a coercive `H` and an
admissible level `μ`, `x ↦ m_μ(x, y)` is a static viscosity supersolution of `H(x, Du) = μ` in
`ℝⁿ \ {y}`. The proof is the book's Perron method: if a `C¹` function `φ` touched `m_μ(·, y)`
strictly from below at `x₀ ≠ y` with `H(x₀, Dφ(x₀)) < μ`, then `max(m_μ(·, y), φ + ε)` on a small
ball around `x₀` avoiding `y`, and `m_μ(·, y)` outside it, would be a global Lipschitz subsolution
vanishing at `y` and exceeding `m_μ(x₀, y)` at `x₀`. -/
theorem metricSubsolution_isStaticViscositySupersolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    (hμ : μ ∈ admissibleSubsolutionLevels H) (y : EuclideanSpace ℝ (Fin n)) :
    IsStaticViscositySupersolution (Set.univ \ {y}) (fun x _ p => H x p - μ)
      (fun x => metricSubsolution H μ x y) := by
  sorry

/-- **Theorem 2.45(i)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: properties of metric problem`, `chapter2-HJ.tex`, lines 1638–1656, with the proof of
Theorem 2.39 at lines 1504–1522): for a coercive `H` and an admissible level `μ`, and every
`y ∈ ℝⁿ`, `x ↦ m_μ(x, y)` is Lipschitz, vanishes at `y`, and is a static viscosity solution of
`H(x, Du) = μ` in `ℝⁿ \ {y}`. Its maximality among Lipschitz subsolutions vanishing at `y` is
`metricSubsolution_eq_sSup_punctured`. -/
theorem metricSubsolution_isStaticViscositySolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    (hμ : μ ∈ admissibleSubsolutionLevels H) (y : EuclideanSpace ℝ (Fin n)) :
    (∃ K : NNReal, LipschitzWith K (fun x => metricSubsolution H μ x y)) ∧
      metricSubsolution H μ y y = 0 ∧
      IsStaticViscositySolution (Set.univ \ {y}) (fun x _ p => H x p - μ)
        (fun x => metricSubsolution H μ x y) := by
  sorry

/-- **Theorem 2.39** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: maximal subsolution m-mu`, `chapter2-HJ.tex`, lines 1498–1522): for a coercive `H` and an
admissible level `μ`, the maximal subsolution `m_μ` is Lipschitz, `m_μ(0) = 0`, and `m_μ` is a
static viscosity solution of `H(x, Du) = μ` in `ℝⁿ \ {0}`. -/
theorem maximalSubsolution_isStaticViscositySolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    (hμ : μ ∈ admissibleSubsolutionLevels H) :
    (∃ K : NNReal, LipschitzWith K (maximalSubsolution H μ)) ∧
      maximalSubsolution H μ 0 = 0 ∧
      IsStaticViscositySolution (Set.univ \ {0}) (fun x _ p => H x p - μ)
        (maximalSubsolution H μ) := by
  sorry

end PDEBase.HamiltonJacobi

end
