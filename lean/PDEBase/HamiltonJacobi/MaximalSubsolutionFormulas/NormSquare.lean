/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.ActionFormula
import PDEBase.HamiltonJacobi.MaximalSubsolutionExamples

/-!
# Corollary 2.48: the maximal solution of `|Du| = V(x)`

Tran, *Hamilton–Jacobi Equations: Theory and Applications*, `chapter2-HJ.tex`, lines 1812–1839.
The book rewrites `|Du| = V(x)` as `|Du|² = V(x)²`, whose Hamiltonian `H(x, p) = |p|² - V(x)²` is
superlinear, with Lagrangian `L(x, v) = |v|²/4 + V(x)²`, and applies Theorems 2.39 and 2.47 with
`μ = 0`. The book prints `V(γ)` in the integrand of the corollary; its proof gives `V(γ)²`
(finding `TRAN-COR-2-48-SQUARE`).

## Main declarations

* `PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_isGLB_pathActionSet_aux`: Corollary 2.48.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- For `V ≥ 0`, `|Dv| - V ≤ 0` and `|Dv|² - V² ≤ 0` define the same global Lipschitz
subsolutions at level `0`. -/
theorem globalLipschitzSubsolutions_norm_sq_eq {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_nonneg : ∀ x, 0 ≤ V x) :
    globalLipschitzSubsolutions (fun (y p : EuclideanSpace ℝ (Fin n)) => ‖p‖ - V y) 0 =
      globalLipschitzSubsolutions (fun (y p : EuclideanSpace ℝ (Fin n)) => ‖p‖ ^ 2 - V y ^ 2) 0
          := by
  ext u
  simp only [globalLipschitzSubsolutions, IsStaticViscositySubsolution, mem_ofPred_eq]
  refine and_congr Iff.rfl (forall_congr' fun x => forall_congr' fun _ =>
    forall_congr' fun p => forall_congr' fun _ => ?_)
  simp only [sub_zero]
  rw [sub_nonpos, sub_nonpos]
  exact (sq_le_sq₀ (norm_nonneg p) (hV_nonneg x)).symm

/-- The Legendre transform of `H(x, p) = ‖p‖² - V(x)²` is `L(x, v) = ‖v‖² / 4 + V(x)²`. -/
theorem lagrangianOfHamiltonian_norm_sq {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ} :
    lagrangianOfHamiltonian (fun (y p : EuclideanSpace ℝ (Fin n)) => ‖p‖ ^ 2 - V y ^ 2) =
      fun y v => ‖v‖ ^ 2 / 4 + V y ^ 2 := by
  funext y v
  have hconv : ConvexOn ℝ Set.univ (fun p : E n => ‖p‖ ^ 2 - V y ^ 2) := by
    have h1 := (convexOn_univ_norm (E := E n)).pow (fun _ _ => norm_nonneg _) 2
    refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab => ?_⟩
    have h3 := h1.2 (Set.mem_univ p₁) (Set.mem_univ p₂) ha hb hab
    simp only [Pi.pow_apply, smul_eq_mul] at h3 ⊢
    have hc : V y ^ 2 = a * V y ^ 2 + b * V y ^ 2 := by rw [← add_mul, hab, one_mul]
    linarith
  have hsup : Superlinear (fun p : E n => ‖p‖ ^ 2 - V y ^ 2) := by
    rw [Superlinear, Filter.tendsto_atTop]
    intro b
    rw [Filter.eventually_comap]
    filter_upwards [Filter.eventually_ge_atTop (max 1 (|b| + V y ^ 2 + 1))] with r hr q hq
    subst hq
    have hq1 : 1 ≤ ‖q‖ := (le_max_left _ _).trans hr
    have hq2 : |b| + V y ^ 2 + 1 ≤ ‖q‖ := (le_max_right _ _).trans hr
    have hpos : 0 < ‖q‖ := by linarith
    rw [le_div_iff₀ hpos]
    have hb : b ≤ |b| := le_abs_self b
    nlinarith [sq_nonneg (V y), abs_nonneg b]
  rw [lagrangianOfHamiltonian_eq_iSup hconv hsup v]
  have hle : ∀ p : E n, inner ℝ p v - (‖p‖ ^ 2 - V y ^ 2) ≤ ‖v‖ ^ 2 / 4 + V y ^ 2 := by
    intro p
    have h := sq_nonneg ‖p - (1 / 2 : ℝ) • v‖
    have h2 : ‖p - (1 / 2 : ℝ) • v‖ ^ 2 =
        ‖p‖ ^ 2 - inner ℝ p v + ‖v‖ ^ 2 / 4 := by
      rw [@norm_sub_sq_real, norm_smul, inner_smul_right]
      simp only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    linarith
  refine le_antisymm (ciSup_le hle) ?_
  have hbdd : BddAbove (Set.range fun p : E n => inner ℝ p v - (‖p‖ ^ 2 - V y ^ 2)) :=
    ⟨‖v‖ ^ 2 / 4 + V y ^ 2, by rintro _ ⟨p, rfl⟩; exact hle p⟩
  refine le_trans ?_ (le_ciSup hbdd ((1 / 2 : ℝ) • v))
  rw [inner_smul_left, norm_smul, real_inner_self_eq_norm_sq]
  simp only [conj_trivial, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  nlinarith

/-- The hypotheses of Theorem 2.47 hold for `H(x, p) = ‖p‖² - V(x)²` with `V` bounded and
uniformly continuous. -/
theorem normSq_hyps {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hC : ∀ x, |V x| ≤ C) (hV_uc : UniformContinuous V) :
    (∀ R > 0, ∃ M, ∀ (x q : EuclideanSpace ℝ (Fin n)), ‖q‖ < R → |‖q‖ ^ 2 - V x ^ 2| ≤ M) ∧
    (∀ R > 0, UniformContinuousOn
      (Function.uncurry fun (y p : EuclideanSpace ℝ (Fin n)) => ‖p‖ ^ 2 - V y ^ 2)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin n) => ‖p‖ ^ 2 - V x ^ 2)) ∧
    (∀ K : ℝ, ∃ R : ℝ, ∀ (x q : EuclideanSpace ℝ (Fin n)), R ≤ ‖q‖ →
      K * ‖q‖ ≤ ‖q‖ ^ 2 - V x ^ 2) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hV2 : ∀ x, V x ^ 2 ≤ C ^ 2 := fun x => by
    have := hC x
    nlinarith [abs_nonneg (V x), sq_abs (V x)]
  refine ⟨fun R hR => ⟨R ^ 2 + C ^ 2, fun x q hq => ?_⟩, fun R hR => ?_, fun x => ?_,
    fun K => ⟨|K| + C + 1, fun x q hq => ?_⟩⟩
  · have h1 : ‖q‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg q]
    have h2 := hV2 x
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ‖q‖, sq_nonneg (V x)]
  · rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.uniformContinuous_iff.mp hV_uc (ε / (2 * (2 * C + 1)))
      (by positivity)
    refine ⟨min δ₁ (ε / (2 * (2 * R + 1))), lt_min hδ₁ (by positivity), ?_⟩
    rintro ⟨y, p⟩ ⟨-, hp⟩ ⟨y', p'⟩ ⟨-, hp'⟩ hd
    rw [Prod.dist_eq] at hd
    simp only [Function.uncurry, Real.dist_eq]
    have hd1 : dist y y' < δ₁ :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hd (min_le_left _ _))
    have hd2 : dist p p' < ε / (2 * (2 * R + 1)) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hd (min_le_right _ _))
    have h1 := hδ₁' hd1
    rw [Real.dist_eq] at h1
    have hpR : ‖p‖ < R := by simpa [dist_zero_right] using hp
    have hpR' : ‖p'‖ < R := by simpa [dist_zero_right] using hp'
    have h2 : |‖p‖ - ‖p'‖| ≤ dist p p' := by
      rw [dist_eq_norm]; exact abs_norm_sub_norm_le p p'
    have e1 : |‖p‖ ^ 2 - ‖p'‖ ^ 2| ≤ 2 * R * dist p p' := by
      have : ‖p‖ ^ 2 - ‖p'‖ ^ 2 = (‖p‖ + ‖p'‖) * (‖p‖ - ‖p'‖) := by ring
      rw [this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖p‖ + ‖p'‖)]
      exact mul_le_mul (by linarith) h2 (abs_nonneg _) (by linarith [norm_nonneg p])
    have e2 : |V y ^ 2 - V y' ^ 2| ≤ 2 * C * |V y - V y'| := by
      have : V y ^ 2 - V y' ^ 2 = (V y + V y') * (V y - V y') := by ring
      rw [this, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |V y + V y'| ≤ |V y| + |V y'| := abs_add_le _ _
        _ ≤ 2 * C := by linarith [hC y, hC y']
    have key : |(‖p‖ ^ 2 - V y ^ 2) - (‖p'‖ ^ 2 - V y' ^ 2)| ≤
        |‖p‖ ^ 2 - ‖p'‖ ^ 2| + |V y ^ 2 - V y' ^ 2| := by
      have h3 : (‖p‖ ^ 2 - V y ^ 2) - (‖p'‖ ^ 2 - V y' ^ 2) =
          (‖p‖ ^ 2 - ‖p'‖ ^ 2) - (V y ^ 2 - V y' ^ 2) := by ring
      rw [h3]
      exact abs_sub _ _
    have a1 : 2 * R * dist p p' ≤ 2 * R * (ε / (2 * (2 * R + 1))) :=
      mul_le_mul_of_nonneg_left hd2.le (by positivity)
    have a2 : 2 * C * |V y - V y'| ≤ 2 * C * (ε / (2 * (2 * C + 1))) :=
      mul_le_mul_of_nonneg_left h1.le (by positivity)
    have b1 : 2 * R * (ε / (2 * (2 * R + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have b2 : 2 * C * (ε / (2 * (2 * C + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  · refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab => ?_⟩
    have h1 := (convexOn_univ_norm (E := E n)).pow (fun _ _ => norm_nonneg _) 2
    have h3 := h1.2 (Set.mem_univ p₁) (Set.mem_univ p₂) ha hb hab
    simp only [Pi.pow_apply, smul_eq_mul] at h3 ⊢
    have hc : V x ^ 2 = a * V x ^ 2 + b * V x ^ 2 := by rw [← add_mul, hab, one_mul]
    linarith
  · have h2 := hV2 x
    have hq1 : |K| + C + 1 ≤ ‖q‖ := hq
    have hpos : 0 ≤ ‖q‖ := norm_nonneg q
    have hK : K ≤ |K| := le_abs_self K
    have h3 : C + 1 ≤ ‖q‖ - K := by linarith
    have h4 : ‖q‖ * (C + 1) ≤ ‖q‖ * (‖q‖ - K) := mul_le_mul_of_nonneg_left h3 hpos
    have h5 : (C + 1) * (C + 1) ≤ ‖q‖ * (C + 1) :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg K]) (by linarith)
    nlinarith

/-- **Corollary 2.48, the proof** (Tran, `chapter2-HJ.tex`, lines 1812–1839, with `V²` in the
integrand: finding `TRAN-COR-2-48-SQUARE`). -/
theorem maximalSubsolution_norm_sub_isGLB_pathActionSet_aux {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV_bdd : ∃ C, ∀ x, |V x| ≤ C)
    (hV_uc : UniformContinuous V) (hV_nonneg : ∀ x, 0 ≤ V x) (x : EuclideanSpace ℝ (Fin n)) :
    IsGLB (pathActionSet (fun y v => ‖v‖ ^ 2 / 4 + V y ^ 2) 0 {0} x)
      (maximalSubsolution (fun y p => ‖p‖ - V y) 0 x) := by
  obtain ⟨C, hC⟩ := hV_bdd
  obtain ⟨hbdd, huc, hconv, hsup⟩ := normSq_hyps hC hV_uc
  have hcoer := isCoerciveStaticHamiltonian_of_superlinear
    (H := fun (y p : EuclideanSpace ℝ (Fin n)) => ‖p‖ ^ 2 - V y ^ 2) hbdd huc hsup
  have hG := globalLipschitzSubsolutions_norm_sq_eq hV_nonneg
  have hmax : maximalSubsolution (fun (y p : EuclideanSpace ℝ (Fin n)) => ‖p‖ - V y) 0 x =
      maximalSubsolution (fun (y p : EuclideanSpace ℝ (Fin n)) => ‖p‖ ^ 2 - V y ^ 2) 0 x := by
    simp only [maximalSubsolution, metricSubsolution, hG]
  have hμ : criticalSubsolutionLevel
      (fun (y p : EuclideanSpace ℝ (Fin n)) => ‖p‖ ^ 2 - V y ^ 2) ≤ 0 := by
    have h0 := zero_mem_admissibleSubsolutionLevels_norm_sub hV_nonneg
    have h0' : (0 : ℝ) ∈ admissibleSubsolutionLevels
        (fun (y p : EuclideanSpace ℝ (Fin n)) => ‖p‖ ^ 2 - V y ^ 2) := by
      simp only [admissibleSubsolutionLevels, mem_ofPred_eq] at h0 ⊢
      rwa [← hG]
    exact csInf_le (admissibleSubsolutionLevels_bddBelow hcoer) h0'
  rw [hmax, ← lagrangianOfHamiltonian_norm_sq (V := V)]
  exact maximalSubsolution_isGLB_pathActionSet_aux hbdd huc hconv hsup hμ x

end PDEBase.HamiltonJacobi

end
