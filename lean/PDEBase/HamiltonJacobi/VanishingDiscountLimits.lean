/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.DiscountedCellEstimates
import PDEBase.HamiltonJacobi.EffectiveHamiltonian
import PDEBase.HamiltonJacobi.ConvexSubsolutions
import PDEBase.Spec.HamiltonJacobi.AubrySet

/-!
# Subsequential limits of the discounted solutions

For `H` periodic and coercive, the functions `v^λ + H̄(0)/λ` are uniformly bounded, and `v^λ` is
uniformly Lipschitz for `λ ≤ 1`. By Arzelà–Ascoli a sequence `λⱼ → 0⁺` has a subsequence along
which they converge uniformly, and the limit is a Lipschitz periodic subsolution of the cell
problem `H(y, Du) = H̄(0)` (Tran, `chapter-convextorus.tex`, lines 471–514, the beginning of the
proof of Theorem 6.9, "Obviously `𝒰 ≠ ∅`", and the stability of subsolutions).

## Main declarations

* `PDEBase.HamiltonJacobi.exists_subseq_limit_discounted`
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal
open AnalysisBase.Domains
open AnalysisBase.Convex (isSupergradient_sub_const)

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The normalized discounted solution `v^λ + H̄(0)/λ`. -/
def discountedNormalized {n : ℕ} {H : E n → E n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H)
    (lam : ℝ) (y : E n) : ℝ :=
  discountedCellSolution hH lam 0 y + effectiveHamiltonian hH 0 / lam

/-- `|v^λ + H̄(0)/λ| ≤ C` uniformly in `λ > 0`. -/
lemma exists_abs_discountedNormalized_le {n : ℕ} {H : E n → E n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam → ∀ y, |discountedNormalized hH lam y| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hH.exists_discounted_rate 0
  refine ⟨C, hC0, fun lam hlam y => ?_⟩
  have h := hC lam hlam _ (continuous_discountedCellSolution hH hlam 0)
    (isBounded_range_discountedCellSolution hH hlam 0)
    (isStaticViscositySolution_discountedCellSolution hH hlam 0) y
  have e : discountedNormalized hH lam y =
      (lam * discountedCellSolution hH lam 0 y + effectiveHamiltonian hH 0) / lam := by
    unfold discountedNormalized; field_simp
  rw [e, abs_div, abs_of_pos hlam, div_le_iff₀ hlam]
  linarith

/-- The discounted solutions are uniformly Lipschitz for `0 < λ ≤ 1`. -/
lemma exists_lipschitz_discounted_uniform {n : ℕ} {H : E n → E n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) :
    ∃ K : ℝ≥0, ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      LipschitzWith K (discountedCellSolution hH lam 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_discountedNormalized_le hH
  obtain ⟨R, hR⟩ := hH.coercive (effectiveHamiltonian hH 0 + C + 1)
  refine ⟨R.toNNReal, fun lam hlam hlam1 => ?_⟩
  refine AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le
    (continuous_discountedCellSolution hH hlam 0) fun y q hq => ?_
  have h1 : lam * discountedCellSolution hH lam 0 y + H y (0 + q) ≤ 0 :=
    (isStaticViscositySolution_discountedCellSolution hH hlam 0).1.le_zero trivial hq
  have h2 := abs_le.mp (hC lam hlam y)
  have e : lam * discountedCellSolution hH lam 0 y =
      lam * discountedNormalized hH lam y - effectiveHamiltonian hH 0 := by
    unfold discountedNormalized; field_simp; ring
  have h3 : -C ≤ lam * discountedNormalized hH lam y := by
    nlinarith [mul_le_mul_of_nonneg_left h2.1 hlam.le]
  simp only [zero_add] at h1
  have h4 : H y q < effectiveHamiltonian hH 0 + C + 1 := by linarith
  by_contra hnot
  have h5 : R ≤ ‖q‖ := by
    have := Real.le_coe_toNNReal R
    linarith [not_le.mp hnot]
  have := hR y q h5
  linarith

/-- The normalized discounted solution is periodic. -/
lemma isPeriodic_discountedNormalized {n : ℕ} {H : E n → E n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {lam : ℝ} (hlam : 0 < lam) :
    IsPeriodic (discountedNormalized hH lam) := fun k x => by
  unfold discountedNormalized
  rw [isPeriodic_discountedCellSolution hH hlam 0 k x]

/-- The normalized discounted solution is continuous. -/
lemma continuous_discountedNormalized {n : ℕ} {H : E n → E n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (discountedNormalized hH lam) :=
  (continuous_discountedCellSolution hH hlam 0).add continuous_const

/-- The normalized discounted solution is a subsolution of `H(y, Du) - H̄(0) ≤ λ C`. -/
lemma isStaticViscositySubsolution_discountedNormalized {n : ℕ} {H : E n → E n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {lam : ℝ} (hlam : 0 < lam) {C : ℝ}
    (hC : ∀ y, |discountedNormalized hH lam y| ≤ C) :
    IsStaticViscositySubsolution Set.univ
      (fun y _ q => H y q - effectiveHamiltonian hH 0 - lam * C) (discountedNormalized hH lam) := by
  rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
  intro y _ q hq
  have hq' : AnalysisBase.Convex.IsSupergradient (discountedCellSolution hH lam 0) y q := by
    have := (isSupergradient_sub_const (discountedNormalized hH lam)
      (effectiveHamiltonian hH 0 / lam) y q).mpr hq
    simpa [discountedNormalized] using this
  have h1 : lam * discountedCellSolution hH lam 0 y + H y (0 + q) ≤ 0 :=
    (isStaticViscositySolution_discountedCellSolution hH hlam 0).1.le_zero trivial hq'
  have e : lam * discountedCellSolution hH lam 0 y =
      lam * discountedNormalized hH lam y - effectiveHamiltonian hH 0 := by
    unfold discountedNormalized; field_simp; ring
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (hC y)).1 hlam.le
  simp only [zero_add] at h1
  show H y q - effectiveHamiltonian hH 0 - lam * C ≤ 0
  nlinarith

/-- Uniform convergence of `w j + a j` when `w j → v` uniformly and `a j → c`. -/
lemma tendstoUniformly_add_const_of_tendsto {n : ℕ} {w : ℕ → E n → ℝ} {v : E n → ℝ}
    {a : ℕ → ℝ} {c : ℝ} (hw : TendstoUniformly w v atTop) (ha : Tendsto a atTop (𝓝 c)) :
    TendstoUniformly (fun j y => w j y + a j) (fun y => v y + c) atTop := by
  rw [Metric.tendstoUniformly_iff] at hw ⊢
  intro ε hε
  have h1 := hw (ε / 2) (half_pos hε)
  have h2 := Metric.tendsto_nhds.mp ha (ε / 2) (half_pos hε)
  filter_upwards [h1, h2] with j hj1 hj2 y
  have := hj1 y
  rw [Real.dist_eq] at this hj2 ⊢
  rw [abs_lt] at this hj2 ⊢
  constructor <;> linarith [this.1, this.2, hj2.1, hj2.2]

/-- **Subsequential limits** (Tran, `chapter-convextorus.tex`, lines 471–514): a sequence
`λⱼ ∈ (0, 1]` tending to `0` has a subsequence along which `v^λ + H̄(0)/λ` converges uniformly
to a Lipschitz periodic subsolution of the cell problem `H(y, Du) = H̄(0)`. -/
theorem exists_subseq_limit_discounted {n : ℕ} {H : E n → E n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (ns : ℕ → ℝ) (hpos : ∀ j, 0 < ns j)
    (hle : ∀ j, ns j ≤ 1) (hlim : Tendsto ns atTop (𝓝 0)) :
    ∃ (ms : ℕ → ℕ) (u : E n → ℝ), StrictMono ms ∧
      TendstoUniformly (fun j => discountedNormalized hH (ns (ms j))) u atTop ∧
      u ∈ periodicLipschitzSubsolutions H (effectiveHamiltonian hH 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_discountedNormalized_le hH
  obtain ⟨K, hK⟩ := exists_lipschitz_discounted_uniform hH
  set w : ℕ → E n → ℝ := fun j y => discountedNormalized hH (ns j) y -
    discountedNormalized hH (ns j) 0 with hw
  obtain ⟨φ, v, c₀, hφ, hunif, hac, hvL, hvP, hv0⟩ := exists_uniform_limit K C w
    (fun j => discountedNormalized hH (ns j) 0)
    (fun j => by
      have := (hK (ns j) (hpos j) (hle j))
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      have h := this.dist_le_mul x y
      simpa [hw, discountedNormalized, Real.dist_eq] using h)
    (fun j k x => by
      simp only [hw]
      rw [isPeriodic_discountedNormalized hH (hpos j) k x])
    (fun j => by simp [hw])
    (fun j => hC _ (hpos j) 0)
  set u : E n → ℝ := fun y => v y + c₀ with hu
  have hF : ∀ j y, discountedNormalized hH (ns j) y =
      w j y + discountedNormalized hH (ns j) 0 := fun j y => by simp [hw]
  have hunif' : TendstoUniformly (fun j => discountedNormalized hH (ns (φ j))) u atTop := by
    have := tendstoUniformly_add_const_of_tendsto hunif hac
    convert this using 2 with j
    ext y
    exact hF (φ j) y
  refine ⟨φ, u, hφ, hunif', ?_⟩
  have hperu : IsPeriodic u := fun k x => by simp only [hu, hvP k x]
  have hlipu : LipschitzWith K u := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have := hvL.dist_le_mul x y
    simpa [hu, Real.dist_eq] using this
  refine ⟨⟨K, hlipu⟩, hperu, ?_⟩
  -- stability of subsolutions
  have hlim' : Tendsto (fun j => ns (φ j)) atTop (𝓝 0) := hlim.comp hφ.tendsto_atTop
  have hFc : ContinuousOn (fun z : E n × ℝ × E n =>
      (fun (y : E n) (_ : ℝ) (q : E n) => H y q - effectiveHamiltonian hH 0) z.1 z.2.1 z.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.univ) := by
    have h1 : Continuous (fun z : E n × ℝ × E n => (z.1, z.2.2)) := by fun_prop
    exact ((hH.continuous.comp h1).sub continuous_const).continuousOn
  exact isStaticViscositySubsolution_of_tendstoLocallyUniformly isOpen_univ hFc
    (u := fun j => discountedNormalized hH (ns (φ j))) (err := fun j => ns (φ j) * C)
    (fun j => continuous_discountedNormalized hH (hpos _)) hunif'.tendstoLocallyUniformly
    (by simpa using hlim'.mul_const C)
    (fun j => isStaticViscositySubsolution_discountedNormalized hH (hpos _) (hC _ (hpos _)))

end PDEBase.HamiltonJacobi

end
