/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.CellProblem
import PDEBase.HamiltonJacobi.DiscountedCellTools

/-!
# Basic tools for the rates of convergence in periodic homogenization

Two small tools for the proofs of Theorems 4.37 and 4.40 of Hung V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications* (`chapter-periodic.tex`, lines 2375–2700):

* `PDEBase.HamiltonJacobi.exists_lipschitz_of_periodic_contDiff`: a `C¹` Hamiltonian that is
  `ℤⁿ`-periodic in `y` is Lipschitz in `(y, p)` on `ℝⁿ × B̄(0, R)`. This is what turns the errors
  of the doubling argument into powers of `ε`.
* `PDEBase.HamiltonJacobi.isSubgradient_of_isLocalMin_add`: if `v + φ` has a local minimum at `x`
  and `φ` is differentiable there, then `-∇φ(x)` is a Fréchet subgradient of `v` at `x`.
-/

set_option autoImplicit false

open Set Filter Topology Metric

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A `C¹` Hamiltonian that is `ℤⁿ`-periodic in the first variable is Lipschitz in `(y, p)` on
`ℝⁿ × B̄(0, R)`, with a constant that depends only on `R`. -/
theorem exists_lipschitz_of_periodic_contDiff {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hper : ∀ (k : Fin n → ℤ) (y p : Eu n),
      H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p)
    (hC1 : ContDiff ℝ 1 (Function.uncurry H)) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y y' A B : Eu n, ‖A‖ ≤ R → ‖B‖ ≤ R →
      |H y A - H y' B| ≤ L * (‖y - y'‖ + ‖A - B‖) := by
  obtain ⟨Rc, hRc⟩ := exists_cell_norm_bound n
  set Rc₁ : ℝ := max Rc 0 with hRc₁
  set R₁ : ℝ := max R 0 with hR₁
  set f : Eu n × Eu n → ℝ := Function.uncurry H with hf
  set S : Set (Eu n × Eu n) := closedBall (0 : Eu n) (Rc₁ + 1) ×ˢ closedBall (0 : Eu n) R₁
    with hS
  have hScomp : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hSconv : Convex ℝ S := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hdiff : ∀ z, DifferentiableAt ℝ f z := fun z => (hC1.differentiable one_ne_zero) z
  have hfd : Continuous (fderiv ℝ f) := hC1.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hScomp.exists_bound_of_continuousOn hfd.continuousOn
  set S₀ : Set (Eu n × Eu n) := closedBall (0 : Eu n) Rc₁ ×ˢ closedBall (0 : Eu n) R₁ with hS₀
  have hS₀comp : IsCompact S₀ := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨B₀, hB₀⟩ := hS₀comp.exists_bound_of_continuousOn hC1.continuous.continuousOn
  have hbd : ∀ z Z : Eu n, ‖Z‖ ≤ R₁ → |H z Z| ≤ max B₀ 0 := by
    intro z Z hZ
    obtain ⟨k, hk⟩ := hRc z
    set s : Eu n := WithLp.toLp 2 (fun i => (k i : ℝ)) with hs
    have e : H z Z = H (z - s) Z := by
      have := hper k (z - s) Z
      rwa [sub_add_cancel] at this
    have hm : (z - s, Z) ∈ S₀ := by
      simp only [hS₀, mem_prod, mem_closedBall, dist_zero_right]
      exact ⟨hk.trans (le_max_left _ _), hZ⟩
    have := hB₀ _ hm
    rw [e]
    exact (le_trans (by simpa [hf] using this) (le_max_left _ _))
  refine ⟨max (max C 0) (2 * max B₀ 0), le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro y y' A B hA hB
  have hA' : ‖A‖ ≤ R₁ := hA.trans (le_max_left _ _)
  have hB' : ‖B‖ ≤ R₁ := hB.trans (le_max_left _ _)
  have hLge1 : max C 0 ≤ max (max C 0) (2 * max B₀ 0) := le_max_left _ _
  have hLge2 : 2 * max B₀ 0 ≤ max (max C 0) (2 * max B₀ 0) := le_max_right _ _
  by_cases hd : ‖y - y'‖ ≤ 1
  · obtain ⟨k, hk⟩ := hRc y
    set s : Eu n := WithLp.toLp 2 (fun i => (k i : ℝ)) with hs
    have hk' : ‖y - s‖ ≤ Rc₁ := hk.trans (le_max_left _ _)
    have e1 : H y A = H (y - s) A := by
      have := hper k (y - s) A
      rwa [sub_add_cancel] at this
    have e2 : H y' B = H (y' - s) B := by
      have := hper k (y' - s) B
      rwa [sub_add_cancel] at this
    have hy'k : ‖y' - s‖ ≤ Rc₁ + 1 := by
      have : y' - s = (y - s) - (y - y') := by abel
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith)
    have hm1 : (y - s, A) ∈ S := by
      simp only [hS, mem_prod, mem_closedBall, dist_zero_right]
      exact ⟨by linarith, hA'⟩
    have hm2 : (y' - s, B) ∈ S := by
      simp only [hS, mem_prod, mem_closedBall, dist_zero_right]
      exact ⟨hy'k, hB'⟩
    have key := hSconv.norm_image_sub_le_of_norm_fderiv_le (C := max C 0) (fun z _ => hdiff z)
      (fun z hz => (hC z hz).trans (le_max_left C 0)) hm1 hm2
    have hn : ‖((y' - s, B) - (y - s, A) : Eu n × Eu n)‖ ≤ ‖y - y'‖ + ‖A - B‖ := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · simp only [Prod.fst_sub]
        have : y' - s - (y - s) = -(y - y') := by abel
        rw [this, norm_neg]; linarith [norm_nonneg (A - B)]
      · simp only [Prod.snd_sub]
        rw [norm_sub_rev]; linarith [norm_nonneg (y - y')]
    calc |H y A - H y' B| = ‖f (y' - s, B) - f (y - s, A)‖ := by
          rw [e1, e2, Real.norm_eq_abs, abs_sub_comm]; rfl
      _ ≤ max C 0 * ‖((y' - s, B) - (y - s, A) : Eu n × Eu n)‖ := key
      _ ≤ max C 0 * (‖y - y'‖ + ‖A - B‖) := mul_le_mul_of_nonneg_left hn (le_max_right _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hLge1 (by positivity)
  · push Not at hd
    have h1 := hbd y A hA'
    have h2 := hbd y' B hB'
    calc |H y A - H y' B| ≤ |H y A| + |H y' B| := abs_sub _ _
      _ ≤ 2 * max B₀ 0 := by linarith
      _ ≤ 2 * max B₀ 0 * ‖y - y'‖ := by
          have : 0 ≤ 2 * max B₀ 0 := by positivity
          nlinarith
      _ ≤ max (max C 0) (2 * max B₀ 0) * (‖y - y'‖ + ‖A - B‖) := by
          have := norm_nonneg (A - B)
          have h3 : 0 ≤ 2 * max B₀ 0 := by positivity
          nlinarith [norm_nonneg (y - y')]

/-- If `v + φ` has a local minimum at `x` and `φ` has the derivative `⟪q, ·⟫` there, then `-q` is a
Fréchet subgradient of `v` at `x`. -/
theorem isSubgradient_of_isLocalMin_add {n : ℕ} {v φ : Eu n → ℝ} {x q : Eu n}
    (hφ : HasFDerivAt φ (innerSL ℝ q) x) (hmin : IsLocalMin (fun ξ => v ξ + φ ξ) x) :
    AnalysisBase.Convex.IsSubgradient v x (-q) := by
  intro ε hε
  have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hφ).def hε
  have hmin' : ∀ᶠ h in 𝓝 (0 : Eu n), v x + φ x ≤ v (x + h) + φ (x + h) := by
    have hc : Tendsto (fun h : Eu n => x + h) (𝓝 0) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add (tendsto_id (x := 𝓝 (0 : Eu n)))
    exact hc.eventually hmin
  filter_upwards [hlo, hmin'] with h h1 h2
  rw [Real.norm_eq_abs, abs_le] at h1
  have h3 : innerSL ℝ q h = inner ℝ q h := innerSL_apply_apply ℝ q h
  rw [inner_neg_left]
  rw [h3] at h1
  linarith [h1.1, h1.2]

end PDEBase.HamiltonJacobi

end
