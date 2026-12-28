/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.LagrangianOfHamiltonian

/-!
# Mechanical Hamiltonian, Its Legendre Transform, and Power Hamiltonians

This module formalizes three examples from Chapter 2 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`):

* **Example 2.1** (`chapter2-HJ.tex`, lines 31–41):
  `mechanicalHamiltonian_eq_iSup` — the mechanical Hamiltonian `½‖p‖² + V(x)` is the supremum
  over `q ∈ ℝⁿ` of `⟪p, q⟫ − ½‖q‖² + V(x)`.
* **Example 2.15** (`chapter2-HJ.tex`, lines 502–514):
  `lagrangianOfHamiltonian_mechanical` and `lagrangianOfHamiltonian_mechanical_biconjugate` —
  the Legendre transform of `½‖p‖² + V(x)` is `½‖v‖² − V(x)`, and applying the Legendre
  transform a second time recovers `½‖p‖² + V(x)`.
* **Example 2.12** (`chapter2-HJ.tex`, lines 475–485; standing assumption (2.11), lines 466–472):
  `powerHamiltonian_convexOn_iff`, `powerHamiltonian_uniform_superlinear`,
  `powerHamiltonian_tendsto_iInf_div_norm`, `powerHamiltonian_one_coercive`, and
  `powerHamiltonian_one_not_superlinear` — convexity, superlinearity, and coercivity properties
  of `H(x, p) = ‖p‖^m + V(x)` for bounded `V`.
-/

open Filter Set AnalysisBase.Convex
open scoped RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

/-! ### Helper: completing the square in Euclidean space -/

private lemma inner_sub_half_norm_sq {n : ℕ} (p q : EuclideanSpace ℝ (Fin n)) :
    inner ℝ p q - (1 / 2 : ℝ) * ‖q‖ ^ 2 =
      (1 / 2 : ℝ) * ‖p‖ ^ 2 - (1 / 2 : ℝ) * ‖q - p‖ ^ 2 := by
  have hsq : ‖q - p‖ ^ 2 = ‖q‖ ^ 2 - 2 * inner ℝ p q + ‖p‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  linarith

private lemma inner_sub_half_norm_sq_le {n : ℕ} (p q : EuclideanSpace ℝ (Fin n)) :
    inner ℝ p q - (1 / 2 : ℝ) * ‖q‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
  rw [inner_sub_half_norm_sq]
  have h : 0 ≤ (1 / 2 : ℝ) * ‖q - p‖ ^ 2 := by positivity
  linarith

/-! ### Example 2.1: Supremum representation of the mechanical Hamiltonian -/

/-- **Example 2.1** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 31–41):

The classical mechanics Hamiltonian `H(x, p) = ½‖p‖² + V(x)` satisfies
`½‖p‖² + V(x) = ⨆ q, (⟪p, q⟫ − ½‖q‖² + V(x))`, with the supremum attained at `q = p`. -/
theorem mechanicalHamiltonian_eq_iSup {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x p : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * ‖p‖ ^ 2 + V x =
      ⨆ q : EuclideanSpace ℝ (Fin n), (inner ℝ p q - (1 / 2 : ℝ) * ‖q‖ ^ 2 + V x) := by
  have hle : ∀ q : EuclideanSpace ℝ (Fin n),
      inner ℝ p q - (1 / 2 : ℝ) * ‖q‖ ^ 2 + V x ≤ (1 / 2 : ℝ) * ‖p‖ ^ 2 + V x := fun q => by
    linarith [inner_sub_half_norm_sq_le p q]
  have hbdd : BddAbove (Set.range fun q : EuclideanSpace ℝ (Fin n) =>
      inner ℝ p q - (1 / 2 : ℝ) * ‖q‖ ^ 2 + V x) :=
    ⟨(1 / 2 : ℝ) * ‖p‖ ^ 2 + V x, by rintro _ ⟨q, rfl⟩; exact hle q⟩
  apply le_antisymm
  · have hat : (1 / 2 : ℝ) * ‖p‖ ^ 2 + V x =
        inner ℝ p p - (1 / 2 : ℝ) * ‖p‖ ^ 2 + V x := by
      rw [real_inner_self_eq_norm_sq]; ring
    rw [hat]
    exact le_ciSup hbdd p
  · exact ciSup_le hle

/-! ### Example 2.15: Legendre transform and biconjugate of the mechanical Hamiltonian -/

/-- **Example 2.15(a)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 502–512):

The parameter-dependent Legendre transform of the mechanical Hamiltonian
`H(x, p) = ½‖p‖² + V(x)` is `L(x, v) = ½‖v‖² − V(x)`. -/
theorem lagrangianOfHamiltonian_mechanical {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    lagrangianOfHamiltonian (fun y p => (1 / 2 : ℝ) * ‖p‖ ^ 2 + V y) x v =
      (1 / 2 : ℝ) * ‖v‖ ^ 2 - V x := by
  have heq : conjugate (fun p : EuclideanSpace ℝ (Fin n) =>
        (((1 / 2 : ℝ) * ‖p‖ ^ 2 + V x : ℝ) : EReal)) (innerSL ℝ v) =
      (((1 / 2 : ℝ) * ‖v‖ ^ 2 - V x : ℝ) : EReal) := by
    unfold conjugate
    apply le_antisymm
    · refine iSup_le fun p => ?_
      have hle : inner ℝ v p - ((1 / 2 : ℝ) * ‖p‖ ^ 2 + V x) ≤
          (1 / 2 : ℝ) * ‖v‖ ^ 2 - V x := by
        linarith [inner_sub_half_norm_sq_le v p]
      simpa only [innerSL_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff] using hle
    · have hat : inner ℝ v v - ((1 / 2 : ℝ) * ‖v‖ ^ 2 + V x) =
          (1 / 2 : ℝ) * ‖v‖ ^ 2 - V x := by
        rw [real_inner_self_eq_norm_sq]; ring
      have hsup := le_iSup
        (fun p : EuclideanSpace ℝ (Fin n) =>
          ((innerSL ℝ v p : ℝ) : EReal) - (((1 / 2 : ℝ) * ‖p‖ ^ 2 + V x : ℝ) : EReal)) v
      simpa only [innerSL_apply_apply, ← EReal.coe_sub, hat] using hsup
  unfold lagrangianOfHamiltonian
  rw [heq, EReal.toReal_coe]

/-- **Example 2.15(b)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, line 513):

Applying `lagrangianOfHamiltonian` twice to the mechanical Hamiltonian
`H(x, p) = ½‖p‖² + V(x)` recovers `H(x, p)`. -/
theorem lagrangianOfHamiltonian_mechanical_biconjugate {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x p : EuclideanSpace ℝ (Fin n)) :
    lagrangianOfHamiltonian
      (lagrangianOfHamiltonian (fun y q => (1 / 2 : ℝ) * ‖q‖ ^ 2 + V y)) x p =
      (1 / 2 : ℝ) * ‖p‖ ^ 2 + V x := by
  have hL : lagrangianOfHamiltonian (fun y q => (1 / 2 : ℝ) * ‖q‖ ^ 2 + V y) =
      fun y v => (1 / 2 : ℝ) * ‖v‖ ^ 2 + (-V y) := by
    funext y v
    rw [lagrangianOfHamiltonian_mechanical V y v, sub_eq_add_neg]
  rw [hL, lagrangianOfHamiltonian_mechanical (fun y => -V y) x p, sub_neg_eq_add]

/-! ### Example 2.12: Power Hamiltonians `H(x, p) = ‖p‖^m + V(x)` -/

/-- **Example 2.12(a)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 475–477):

In dimension `n ≥ 1`, for `m > 0` and any `V : ℝⁿ → ℝ`, `p ↦ ‖p‖^m + V(x)` is convex on `ℝⁿ`
if and only if `m ≥ 1`. -/
theorem powerHamiltonian_convexOn_iff {n : ℕ} (hn : 1 ≤ n)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    {m : ℝ} (hm : 0 < m) :
    ConvexOn ℝ Set.univ (fun p : EuclideanSpace ℝ (Fin n) => ‖p‖ ^ m + V x) ↔ 1 ≤ m := by
  constructor
  · intro hconv
    by_contra hm_lt
    push Not at hm_lt
    let i₀ : Fin n := ⟨0, by omega⟩
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
    have he_norm : ‖e‖ = 1 := by
      simp [e]
    have hmid := hconv.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin n)))
      (Set.mem_univ ((2 : ℝ) • e)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hcomb :
        (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin n)) + (1 / 2 : ℝ) • ((2 : ℝ) • e) = e := by
      simp [smul_smul]
    rw [hcomb] at hmid
    dsimp only at hmid
    rw [he_norm, Real.one_rpow, norm_zero, Real.zero_rpow hm.ne',
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), he_norm, mul_one] at hmid
    have h2m : (2 : ℝ) ^ m < 2 := by
      calc (2 : ℝ) ^ m < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hm_lt
        _ = 2 := Real.rpow_one 2
    simp only [smul_eq_mul] at hmid
    linarith
  · intro hm1
    have hpow_conv : ConvexOn ℝ Set.univ (fun p : EuclideanSpace ℝ (Fin n) => ‖p‖ ^ m) := by
      refine ⟨convex_univ, fun p _ q _ a b ha hb hab => ?_⟩
      have htri : ‖a • p + b • q‖ ≤ a * ‖p‖ + b * ‖q‖ := by
        calc ‖a • p + b • q‖ ≤ ‖a • p‖ + ‖b • q‖ := norm_add_le _ _
          _ = a * ‖p‖ + b * ‖q‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ha, abs_of_nonneg hb]
      have hmono : ‖a • p + b • q‖ ^ m ≤ (a * ‖p‖ + b * ‖q‖) ^ m :=
        Real.rpow_le_rpow (norm_nonneg _) htri (by linarith)
      have hrpow := (convexOn_rpow hm1).2 (norm_nonneg p) (norm_nonneg q) ha hb hab
      simp only [smul_eq_mul] at hrpow ⊢
      exact le_trans hmono hrpow
    exact hpow_conv.add_const (V x)

/-- **Example 2.12(b), `K`–`R` form** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 475–479):

For `m > 1` and bounded `V : ℝⁿ → ℝ`, `H(x, p) = ‖p‖^m + V(x)` is uniformly superlinear in `p`. -/
theorem powerHamiltonian_uniform_superlinear {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ∃ C, ∀ x, |V x| ≤ C)
    {m : ℝ} (hm : 1 < m) :
    ∀ K : ℝ, ∃ R : ℝ, ∀ x p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → K * ‖p‖ ≤ ‖p‖ ^ m + V x := by
  rcases hV with ⟨C, hC⟩
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (V 0)) (hC 0)
  have hm1_pos : 0 < m - 1 := by linarith
  intro K
  let A : ℝ := max K 0 + C + 1
  have hA_pos : 0 < A := by dsimp only [A]; linarith [le_max_right K 0]
  refine ⟨max 1 (A ^ (1 / (m - 1))), fun x p hp => ?_⟩
  have hp1 : 1 ≤ ‖p‖ := (le_max_left _ _).trans hp
  have hpA : A ^ (1 / (m - 1)) ≤ ‖p‖ := (le_max_right _ _).trans hp
  have hp_pos : 0 < ‖p‖ := lt_of_lt_of_le zero_lt_one hp1
  have hrpow : A ≤ ‖p‖ ^ (m - 1) := by
    have h1 := Real.rpow_le_rpow (by positivity) hpA hm1_pos.le
    rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hm1_pos.ne', Real.rpow_one] at h1
    exact h1
  have hmul : A * ‖p‖ ≤ ‖p‖ ^ m := by
    calc A * ‖p‖ ≤ ‖p‖ ^ (m - 1) * ‖p‖ := mul_le_mul_of_nonneg_right hrpow hp_pos.le
      _ = ‖p‖ ^ (m - 1) * ‖p‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖p‖ ^ ((m - 1) + 1) := (Real.rpow_add hp_pos (m - 1) 1).symm
      _ = ‖p‖ ^ m := by ring_nf
  have hVx : -C ≤ V x := (abs_le.mp (hC x)).1
  have hKC : K + C ≤ A := by dsimp only [A]; linarith [le_max_left K 0]
  nlinarith

/-- **Example 2.12(b), `iInf` limit form** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 470 and 475–479):

For `m > 1` and bounded `V : ℝⁿ → ℝ`,
`lim_{|p| → ∞} (⨅ x, (‖p‖^m + V(x)) / ‖p‖) = +∞`. -/
theorem powerHamiltonian_tendsto_iInf_div_norm {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ∃ C, ∀ x, |V x| ≤ C)
    {m : ℝ} (hm : 1 < m) :
    Filter.Tendsto
      (fun p : EuclideanSpace ℝ (Fin n) =>
        ⨅ x : EuclideanSpace ℝ (Fin n), (‖p‖ ^ m + V x) / ‖p‖)
      (Filter.comap norm Filter.atTop) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro K
  obtain ⟨R, hR⟩ := powerHamiltonian_uniform_superlinear hV hm K
  rw [Filter.eventually_comap]
  filter_upwards [Filter.eventually_ge_atTop (max R 1)] with r hr p hp
  subst hp
  have hpR : R ≤ ‖p‖ := (le_max_left R 1).trans hr
  have hp_pos : 0 < ‖p‖ := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hr)
  refine le_ciInf fun x => ?_
  rw [le_div_iff₀ hp_pos]
  exact hR x p hpR

/-- **Example 2.12(c), coercivity for `m = 1`** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 475–480):

For `m = 1` and bounded `V : ℝⁿ → ℝ`, `H(x, p) = ‖p‖^1 + V(x)` is uniformly coercive:
`lim_{|p| → ∞} (⨅ x, (‖p‖^1 + V(x))) = +∞`. -/
theorem powerHamiltonian_one_coercive {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ∃ C, ∀ x, |V x| ≤ C) :
    Filter.Tendsto
      (fun p : EuclideanSpace ℝ (Fin n) =>
        ⨅ x : EuclideanSpace ℝ (Fin n), (‖p‖ ^ (1 : ℝ) + V x))
      (Filter.comap norm Filter.atTop) Filter.atTop := by
  rcases hV with ⟨C, hC⟩
  rw [Filter.tendsto_atTop]
  intro K
  rw [Filter.eventually_comap]
  filter_upwards [Filter.eventually_ge_atTop (K + C)] with r hr p hp
  subst hp
  refine le_ciInf fun x => ?_
  have hVx : -C ≤ V x := (abs_le.mp (hC x)).1
  rw [Real.rpow_one]
  linarith

/-- **Example 2.12(c), failure of superlinearity for `m = 1`** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, `chapter2-HJ.tex`, lines 475–480):

In dimension `n ≥ 1`, for `m = 1` and bounded `V : ℝⁿ → ℝ`, `H(x, p) = ‖p‖^1 + V(x)` is not
superlinear in `p`. -/
theorem powerHamiltonian_one_not_superlinear {n : ℕ} (hn : 1 ≤ n)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ∃ C, ∀ x, |V x| ≤ C) :
    ¬ Filter.Tendsto
      (fun p : EuclideanSpace ℝ (Fin n) =>
        ⨅ x : EuclideanSpace ℝ (Fin n), (‖p‖ ^ (1 : ℝ) + V x) / ‖p‖)
      (Filter.comap norm Filter.atTop) Filter.atTop := by
  rcases hV with ⟨C, hC⟩
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (V 0)) (hC 0)
  intro htend
  have hev := (Filter.tendsto_atTop.mp htend) (C + 2)
  rw [Filter.eventually_comap] at hev
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hev
  let r : ℝ := max R 1
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hr_ge : R ≤ r := le_max_left R 1
  let i₀ : Fin n := ⟨0, by omega⟩
  let p : EuclideanSpace ℝ (Fin n) := r • EuclideanSpace.single i₀ (1 : ℝ)
  have hp_norm : ‖p‖ = r := by
    simp [p, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
  have hlow : C + 2 ≤ ⨅ x : EuclideanSpace ℝ (Fin n), (‖p‖ ^ (1 : ℝ) + V x) / ‖p‖ :=
    hR r hr_ge p hp_norm
  have hbdd : BddBelow (Set.range fun x : EuclideanSpace ℝ (Fin n) =>
      (‖p‖ ^ (1 : ℝ) + V x) / ‖p‖) := by
    refine ⟨(r - C) / r, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [hp_norm, Real.rpow_one]
    have hVx : -C ≤ V x := (abs_le.mp (hC x)).1
    exact div_le_div_of_nonneg_right (by linarith) hr_pos.le
  have hle0 : (⨅ x : EuclideanSpace ℝ (Fin n), (‖p‖ ^ (1 : ℝ) + V x) / ‖p‖) ≤
      (‖p‖ ^ (1 : ℝ) + V 0) / ‖p‖ := ciInf_le hbdd 0
  have hV0 : V 0 ≤ C := (abs_le.mp (hC 0)).2
  have hup : (‖p‖ ^ (1 : ℝ) + V 0) / ‖p‖ ≤ 1 + C := by
    rw [hp_norm, Real.rpow_one, div_le_iff₀ hr_pos]
    have hr1 : 1 ≤ r := le_max_right R 1
    nlinarith
  linarith

end PDEBase.HamiltonJacobi
