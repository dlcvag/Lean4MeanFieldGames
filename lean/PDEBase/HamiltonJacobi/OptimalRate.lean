/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem
import PDEBase.Spec.HamiltonJacobi.Characteristics
import PDEBase.HamiltonJacobi.OptimalRateScalar
import PDEBase.HamiltonJacobi.OptimalRateBridge
import PDEBase.HamiltonJacobi.OptimalRateDeriv
import PDEBase.HamiltonJacobi.OptimalRateCase2
import PDEBase.HamiltonJacobi.OptimalRateBounded
import PDEBase.HamiltonJacobi.OptimalRateAssemble
import PDEBase.HamiltonJacobi.OptimalRateOneDim
import PDEBase.HamiltonJacobi.OptimalRateLower
import PDEBase.HamiltonJacobi.OptimalRateValue
import PDEBase.HamiltonJacobi.HomogenizationRate.Lipschitz

/-!
# The optimal rate `O(ε)` in convex periodic homogenization

Solution module of `Challenges.PDEBase.HamiltonJacobi.OptimalRate`. So far it proves Lemma 6.23 of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-convextorus.tex`, lines 1228–1306): in dimension one, `H̄` is differentiable and every
backward characteristic has average velocity within `1 / |t|` of `H̄'(p)`. Corollary 6.21 and
Theorem 6.22 are also here, assembled from the helper modules `OptimalRate*`.
-/

set_option autoImplicit false

open Set Filter Topology AnalysisBase.Domains
open scoped NNReal RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

/-- The gradient of `x ↦ f (x 0)` on `ℝ¹` is `e (f' (x 0))`. -/
private lemma gradient_comp_coord {f : ℝ → ℝ} {d : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hf : HasDerivAt f d (x 0)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) => f (z 0)) (e d) x := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) => z 0)
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  have h2 := hf.hasFDerivAt.comp x h1
  have h3 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))) (e d) =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d).comp
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
    ext w
    simp [e, e1, EuclideanSpace.inner_single_left, mul_comm]
  rw [hasGradientAt_iff_hasFDerivAt, h3]
  exact h2

/-- **Lemma 6.23** (Tran, `lem: optimal upper bound 1d`, `chapter-convextorus.tex`, statement
lines 1228–1237, proof lines 1239–1306). In dimension one, let `H` be periodic, coercive and
Tonelli, and `p ∈ ℝ`. Then `H̄` is differentiable at `p`, and for every continuous periodic
solution `v` of the cell problem at `p` and every backward characteristic `ξ` of `v`,
`|(ξ(t) - ξ(0))/t - H̄'(p)| ≤ 1/|t|` for all `t < 0`.

The book's statement uses `H̄'(p)` without assuming that it exists; the text before it says that
`H̄ ∈ C¹(ℝ)` in dimension one (line 1225, Exercise `exercise H bar C^1`, lines 1377–1381). The
differentiability at `p` is part of the conclusion here, so that `H̄'(p)`, Mathlib's gradient, is
not a junk value. -/
theorem backwardCharacteristic_rate_one_dim {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    (p : EuclideanSpace ℝ (Fin 1)) :
    DifferentiableAt ℝ (effectiveHamiltonian hH) p ∧
      ∀ (v : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1))
        (ξ : ℝ → EuclideanSpace ℝ (Fin 1)),
        Continuous v → IsPeriodic v → IsCellSolution H p (effectiveHamiltonian hH p) v →
        IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ →
        ∀ t : ℝ, t < 0 →
          ‖t⁻¹ • (ξ t - ξ 0) - gradient (effectiveHamiltonian hH) p‖ ≤ 1 / (-t) := by
  have hd := oneDimData_of_tonelli hH hT
  set f : ℝ → ℝ := fun q => effectiveHamiltonian hH (e q) with hf
  have hfx : ∀ z : EuclideanSpace ℝ (Fin 1), effectiveHamiltonian hH z = f (z 0) := fun z => by
    simp only [hf]; rw [← eq_e z]
  have hfun : effectiveHamiltonian hH = fun z : EuclideanSpace ℝ (Fin 1) => f (z 0) :=
    funext hfx
  have hdiff : DifferentiableAt ℝ f (p 0) := hd.differentiableAt (p 0)
  have hgrad : HasGradientAt (effectiveHamiltonian hH) (e (deriv f (p 0))) p := by
    rw [hfun]; exact gradient_comp_coord hdiff.hasDerivAt
  refine ⟨hgrad.differentiableAt, ?_⟩
  intro v x ξ hv hvp hcell hξ t ht
  have hp : f (p 0) = effectiveHamiltonian hH p := (hfx p).symm
  rcases (effectiveHamiltonian_ge_c0 hH hT p).eq_or_lt with h0 | hlt
  · have hz : deriv f (p 0) = 0 := hd.deriv_eq_zero_of_eq (by rw [hp]; exact h0.symm)
    have hg0 : gradient (effectiveHamiltonian hH) p = 0 := by
      rw [hgrad.gradient, hz]
      have : e 0 = 0 := by simp [e]
      exact this
    exact rate_of_gradient_zero hH hT hv hvp hcell hξ hgrad.differentiableAt hg0 t ht
  · rcases case2_of_backwardCharacteristic hH hT hv hvp hcell hξ hlt with
      ⟨g, -, hg, hp0, hrate⟩ | ⟨g, -, hg, hp0, hrate⟩
    · have hQ : p 0 = Qplus (scalarize H) (f (p 0)) := by rw [hp]; exact hp0
      have := hd.deriv_eq_of_plus (p := p 0) (by rw [hp]; exact hlt) hQ
      have hgg : deriv f (p 0) = g := by
        rw [this, hp, ← inv_inj, inv_inv]; exact hg.symm
      rw [hgrad.gradient, hgg]; exact hrate t ht
    · have hQ : p 0 = Qminus (scalarize H) (f (p 0)) := by rw [hp]; exact hp0
      have := hd.deriv_eq_of_minus (p := p 0) (by rw [hp]; exact hlt) hQ
      have hgg : deriv f (p 0) = g := by
        rw [this, hp, ← inv_inj, inv_inv]; exact hg.symm
      rw [hgrad.gradient, hgg]; exact hrate t ht

/-- **Corollary 6.21** (Tran, `cor:optimal-rate`, `chapter-convextorus.tex`, lines 1169–1179).
Let `H` be periodic, coercive and Tonelli, and let `u₀` be bounded and `K`-Lipschitz. Let `uE ε`
and `u` be the solutions of the oscillating and of the effective Cauchy problem with initial value
`u₀`, bounded and Lipschitz on every strip. Assume that `H̄` is `C¹` and that there is `C` such
that for every `p` with `|p| ≤ K` some continuous periodic solution `v` of the cell problem at `p`
has a backward characteristic `ξ` with `|(ξ(s) - ξ(0))/s - DH̄(p)| ≤ C / |s|` for all `s < 0`. Then
there is `C'` with `uE ε (t, x) ≤ u (t, x) + C' ε` for all `ε > 0`, `t ≥ 0` and `x`.

The book does not repeat the standing assumptions of the section; they are written out. The
book's `‖Du₀‖_∞` is the Lipschitz constant `K` of `u₀`: with `K` any Lipschitz constant the
statement is equivalent, since the hypothesis on `p` is then asked on a larger ball. -/
theorem upper_rate_of_backwardCharacteristic_rate {n : ℕ} {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    (hHbar : ContDiff ℝ 1 (effectiveHamiltonian hH))
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀b : Bornology.IsBounded (Set.range u₀))
    {K : ℝ≥0} (hu₀L : LipschitzWith K u₀)
    (hchar : ∃ C : ℝ, ∀ p : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ K →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
        (ξ : ℝ → EuclideanSpace ℝ (Fin n)),
        Continuous v ∧ IsPeriodic v ∧ IsCellSolution H p (effectiveHamiltonian hH p) v ∧
        IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ ∧
        ∀ s : ℝ, s < 0 → ‖s⁻¹ • (ξ s - ξ 0) - gradient (effectiveHamiltonian hH) p‖ ≤ C / (-s))
    {uE : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : ∀ ε : ℝ, 0 < ε → IsViscositySolution (Ioi (0 : ℝ))
      (fun _ x ℓ => H (ε⁻¹ • x)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) (uE ε))
    (hinit : ∀ ε : ℝ, 0 < ε → ∀ x, uE ε (0, x) = u₀ x)
    (hstrip : ∀ ε : ℝ, 0 < ε → IsBoundedLipschitzOnStrips (uE ε))
    (hu : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => effectiveHamiltonian hH
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) u)
    (hu_init : ∀ x, u (0, x) = u₀ x) (hu_strip : IsBoundedLipschitzOnStrips u) :
    ∃ C' : ℝ, ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 ≤ t → ∀ x, uE ε (t, x) ≤ u (t, x) + C' * ε := by
  obtain ⟨C, hC⟩ := hchar
  obtain ⟨M, hM0, hM⟩ := cell_solution_oscillation_bound hH K
  obtain ⟨Λ, Cl, hΛ0, -, hlip, -⟩ := exists_uniform_lipschitz_of_strips hH hu₀L
    (by
      obtain ⟨B, hB⟩ := hu₀b.exists_norm_le
      exact ⟨B, fun x => by simpa using hB _ ⟨x, rfl⟩⟩) hsol hinit hstrip hu hu_init hu_strip
  refine ⟨upperConst n K (max C 0) M Λ, ?_⟩
  refine upper_bound_quantitative hH hT hHbar hu₀b hu₀L (max C 0) M Λ (le_max_right _ _) hM0
    hΛ0 hsol hinit hstrip hu hu_init hu_strip ?_ ?_ ?_
  · intro ε hε t ht x y
    simpa using hlip ε hε t ht t ht x y
  · intro p hp v h1 h2 h3 y z
    exact hM p hp v h1 h2 h3 y z
  · intro p hp
    obtain ⟨v, x, ξ, h1, h2, h3, h4, h5⟩ := hC p hp
    exact ⟨v, x, ξ, h1, h2, h3, h4, fun s hs =>
      (h5 s hs).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by linarith))⟩

/-- **Theorem 6.22** (Tran, `thm:rate 1d`, `chapter-convextorus.tex`, statement lines 1194–1203,
proof lines 1206–1222). In dimension one, let `H` be periodic, coercive and Tonelli, and let
`K ≥ 0`. Then there is `C` such that for every bounded `K`-Lipschitz `u₀`, with `uE ε` and `u` the
solutions of the oscillating and of the effective Cauchy problem with initial value `u₀`, bounded
and Lipschitz on every strip, `|uE ε (t, x) - u (t, x)| ≤ C ε` for all `ε > 0`, `t ≥ 0` and `x`.

The book's `C` depends only on `H` and `‖Du₀‖_∞`; so `C` is chosen after `H` and the Lipschitz
bound `K` and before `u₀`, and is uniform over all bounded `K`-Lipschitz data. -/
theorem homogenization_rate_one_dim {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    (K : ℝ≥0) :
    ∃ C : ℝ, ∀ (u₀ : EuclideanSpace ℝ (Fin 1) → ℝ), Bornology.IsBounded (Set.range u₀) →
      LipschitzWith K u₀ →
      ∀ (uE : ℝ → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) (u : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ),
      (∀ ε : ℝ, 0 < ε → IsViscositySolution (Ioi (0 : ℝ))
        (fun _ x ℓ => H (ε⁻¹ • x)
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm ℓ)) (uE ε)) →
      (∀ ε : ℝ, 0 < ε → ∀ x, uE ε (0, x) = u₀ x) →
      (∀ ε : ℝ, 0 < ε → IsBoundedLipschitzOnStrips (uE ε)) →
      IsViscositySolution (Ioi (0 : ℝ))
        (fun _ _ ℓ => effectiveHamiltonian hH
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm ℓ)) u →
      (∀ x, u (0, x) = u₀ x) → IsBoundedLipschitzOnStrips u →
      ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 ≤ t → ∀ x, |uE ε (t, x) - u (t, x)| ≤ C * ε := by
  obtain ⟨C₁, hC₁, hup⟩ := upper_bound_one_dim hH hT (backwardCharacteristic_rate_one_dim hH hT) K
  obtain ⟨C₂, hC₂, hlow⟩ := lower_bound_quantitative hH hT K
  refine ⟨max C₁ C₂, ?_⟩
  intro u₀ hb hL uE u hsol hinit hstrip hu hu_init hu_strip ε hε t ht x
  have hupp := hup u₀ hb hL uE u hsol hinit hstrip hu hu_init hu_strip ε hε t ht x
  have hlo := hlow u₀ hb hL u hu hu_init hu_strip ε hε t ht x
  have heq := solution_eq_cauchyValue hH hT hε hb hL (hsol ε hε) (hinit ε hε)
    (hstrip ε hε) t ht x
  rw [← heq] at hlo
  have h1 : C₁ * ε ≤ max C₁ C₂ * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le
  have h2 : C₂ * ε ≤ max C₁ C₂ * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le
  rw [abs_le]
  constructor <;> linarith

end PDEBase.HamiltonJacobi
