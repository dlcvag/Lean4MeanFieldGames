/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.HopfLax
import PDEBase.HamiltonJacobi.HopfLaxSolution
import PDEBase.HamiltonJacobi.LagrangianOfHamiltonian
import PDEBase.HamiltonJacobi.MechanicalHamiltonian
import PDEBase.HamiltonJacobi.ViscosityBasics

/-!
# The Hopf–Lax Formula as an Envelope of Affine Solutions

This file formalizes five results from Chapter 2 (`chapter2-HJ.tex`) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*:

1. **Example 2.27, first item** (`chapter2-HJ.tex`, lines 939–946): for `H(p) = ½‖p‖²`, the
   Hopf–Lax formula is the attained infimum `min_y (‖x - y‖² / (2 t) + u₀(y))`.
2. **Affine solutions** (`chapter2-HJ.tex`, lines 1382–1404): `φ^{y,p}(t, x) = u₀(y) + ⟪x - y, p⟫
   - t H(p)` is a classical (hence viscosity) solution of `∂_t u + H(D_x u) = 0`.
3. **Envelope in `p`** (`chapter2-HJ.tex`, lines 1405–1423): for convex superlinear `H`,
   `φ^y(t, x) = ⨆ p, φ^{y,p}(t, x)` is finite, attained, and equals `t L((x - y)/t) + u₀(y)` for
   `t > 0`; at `t = 0`, `φ^y(0, y) = u₀(y)`, and for `x ≠ y` the set `{φ^{y,p}(0, x)}` is
   unbounded above.
4. **Envelope in `y`** (`chapter2-HJ.tex`, lines 1430–1436): for `t > 0` and bounded continuous
   `u₀`, `hopfLax L u₀ x t` is the attained infimum over `y` of `φ^y(t, x)`.
5. **Corollary 2.37, formula only** (`chapter2-HJ.tex`, lines 1442–1456): for compact nonempty
   `K`, `min_{y ∈ K} (t L((x - y)/t) + u₀(y))` is attained for `t > 0` and equals the global
   `WithTop ℝ` infimum with `u₀` replaced by `u₀^K` (`u₀` on `K`, `⊤` off `K`).

## Main declarations

* `hopfLaxAffine`, `hopfLaxFundamental`
* `hopfLax_quadratic_isLeast`, `hopfLax_quadratic_eq_iInf`
* `hopfLaxAffine_isClassicalSolution`, `hopfLaxAffine_isViscositySolution`
* `hopfLaxFundamental_isGreatest_of_pos`, `hopfLaxFundamental_eq_of_pos`,
  `hopfLaxFundamental_zero_self`, `hopfLaxFundamental_zero_not_bddAbove`
* `hopfLax_isLeast_fundamental`, `hopfLax_eq_iInf_fundamental`
* `hopfLax_compact_isLeast`, `hopfLax_compact_eq_iInf_withTop`
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Helper: attainment of the Hopf–Lax infimum for bounded continuous data -/

private lemma hopfLax_isLeast_of_isBounded_continuous {n : ℕ}
    {L u₀ : E n → ℝ} (hL_conv : ConvexOn ℝ Set.univ L) (hL_sup : Superlinear L)
    (hu₀_bdd : Bornology.IsBounded (Set.range u₀)) (hu₀_cont : Continuous u₀)
    (x : E n) {t : ℝ} (ht : 0 < t) :
    IsLeast (Set.range fun y : E n => t * L (t⁻¹ • (x - y)) + u₀ y) (hopfLax L u₀ x t) := by
  let f : E n → ℝ := fun y => t * L (t⁻¹ • (x - y)) + u₀ y
  have hL_cont : Continuous L := continuousOn_univ.mp (hL_conv.continuousOn isOpen_univ)
  have hf_cont : Continuous f :=
    (continuous_const.mul (hL_cont.comp ((continuous_const.sub continuous_id).const_smul t⁻¹))).add
      hu₀_cont
  obtain ⟨B, hB⟩ := hu₀_bdd.subset_closedBall (0 : ℝ)
  have hu₀_abs : ∀ y, |u₀ y| ≤ max B 0 := fun y => by
    have hy := hB ⟨y, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hy
    exact hy.trans (le_max_left B 0)
  obtain ⟨M, hM⟩ := Superlinear.exists_bound hL_conv hL_sup 1
  have hcoerc : ∀ y, ‖x - y‖ - t * M - max B 0 ≤ f y := fun y => by
    have h1 := hM (t⁻¹ • (x - y))
    rw [one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 ht.le
    have h3 : t * (t⁻¹ * ‖x - y‖ - M) = ‖x - y‖ - t * M := by field_simp [ht.ne']
    have h4 : -(max B 0) ≤ u₀ y := (abs_le.mp (hu₀_abs y)).1
    dsimp only [f]
    linarith
  let R : ℝ := max 1 (f x + t * M + max B 0 + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨y₀, _, hy₀_min⟩ := (isCompact_closedBall x R).exists_isMinOn
    ⟨x, mem_closedBall_self hR_pos.le⟩ hf_cont.continuousOn
  have hy₀_global : ∀ y, f y₀ ≤ f y := by
    intro y
    by_cases hy : y ∈ closedBall x R
    · exact hy₀_min hy
    · have hx_le : f y₀ ≤ f x := hy₀_min (mem_closedBall_self hR_pos.le)
      have hR_lt : R < ‖x - y‖ := by
        rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hy
        exact hy
      have h1 : f x + t * M + max B 0 + 1 ≤ R := le_max_right _ _
      have h2 := hcoerc y
      linarith
  have hbdd : BddBelow (Set.range f) := ⟨f y₀, by rintro _ ⟨y, rfl⟩; exact hy₀_global y⟩
  have heq : hopfLax L u₀ x t = f y₀ := by
    rw [hopfLax_of_pos ht, hopfLaxInf]
    exact le_antisymm (ciInf_le hbdd y₀) (le_ciInf hy₀_global)
  rw [heq]
  exact ⟨⟨y₀, rfl⟩, by rintro _ ⟨y, rfl⟩; exact hy₀_global y⟩

/-! ### Item 1: Example 2.27, first item (`chapter2-HJ.tex`, lines 939–946) -/

/-- **Example 2.27, first item (attainment)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 939–946):
For `H(p) = ½‖p‖²` (with Legendre transform `L(v) = ½‖v‖²`), bounded continuous `u₀`, and `t > 0`,
`hopfLax L u₀ x t` is the least element of `{‖x - y‖² / (2 t) + u₀(y) | y ∈ ℝⁿ}`. -/
theorem hopfLax_quadratic_isLeast {n : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_bdd : Bornology.IsBounded (Set.range u₀)) (hu₀_cont : Continuous u₀)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    IsLeast (Set.range fun y : EuclideanSpace ℝ (Fin n) => ‖x - y‖ ^ 2 / (2 * t) + u₀ y)
      (hopfLax (lagrangianOfHamiltonian (fun _ p => (1 / 2 : ℝ) * ‖p‖ ^ 2) 0) u₀ x t) := by
  have hL_eq : lagrangianOfHamiltonian (fun _ p => (1 / 2 : ℝ) * ‖p‖ ^ 2) 0 =
      fun v : E n => (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    ext v
    simpa using lagrangianOfHamiltonian_mechanical (fun _ : E n => (0 : ℝ)) 0 v
  have hL_conv : ConvexOn ℝ Set.univ (fun v : E n => (1 / 2 : ℝ) * ‖v‖ ^ 2) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
    have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
      calc ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
        _ = a * ‖u‖ + b * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
    have hsq : ‖a • u + b • v‖ ^ 2 ≤ (a * ‖u‖ + b * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : (a * ‖u‖ + b * ‖v‖) ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
      have hnonneg : 0 ≤ a * b * (‖u‖ - ‖v‖) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq] at hnonneg ⊢
      nlinarith
    simp only [smul_eq_mul]
    linarith
  have hL_sup : Superlinear (fun v : E n => (1 / 2 : ℝ) * ‖v‖ ^ 2) := by
    rw [Superlinear, Filter.tendsto_atTop]
    intro K
    rw [eventually_comap]
    filter_upwards [eventually_ge_atTop (max (2 * K) 1)] with r hr q hq
    subst hq
    have hq_pos : 0 < ‖q‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hr)
    have hq_ge : 2 * K ≤ ‖q‖ := (le_max_left _ _).trans hr
    rw [le_div_iff₀ hq_pos]
    nlinarith
  have hleast := hopfLax_isLeast_of_isBounded_continuous hL_conv hL_sup hu₀_bdd hu₀_cont x ht
  rw [hL_eq]
  have hrange : (Set.range fun y : E n => t * ((1 / 2 : ℝ) * ‖t⁻¹ • (x - y)‖ ^ 2) + u₀ y) =
      Set.range fun y : E n => ‖x - y‖ ^ 2 / (2 * t) + u₀ y := by
    congr 1
    ext y
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    field_simp [ht.ne']
  rwa [hrange] at hleast

/-- **Example 2.27, first item (formula)** (Tran, `chapter2-HJ.tex`, lines 939–946):
For `H(p) = ½‖p‖²`, bounded continuous `u₀`, and `t > 0`,
`hopfLax L u₀ x t = ⨅ y, (‖x - y‖² / (2 t) + u₀(y))`. -/
theorem hopfLax_quadratic_eq_iInf {n : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_bdd : Bornology.IsBounded (Set.range u₀)) (hu₀_cont : Continuous u₀)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    hopfLax (lagrangianOfHamiltonian (fun _ p => (1 / 2 : ℝ) * ‖p‖ ^ 2) 0) u₀ x t =
      ⨅ y : EuclideanSpace ℝ (Fin n), (‖x - y‖ ^ 2 / (2 * t) + u₀ y) :=
  (hopfLax_quadratic_isLeast hu₀_bdd hu₀_cont x ht).csInf_eq.symm

/-! ### Item 2: Affine solutions `φ^{y,p}` (`chapter2-HJ.tex`, lines 1382–1404) -/

/-- **Affine separable solution `φ^{y,p}(t, x)`** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 1399–1404):
`φ^{y,p}(t, x) = u₀(y) + ⟪x - y, p⟫ - t H(p)` (with time-first argument `(t, x)` matching
`ViscosityBasics.lean`). -/
def hopfLaxAffine {n : ℕ} (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (y p : EuclideanSpace ℝ (Fin n))
    (z : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  u₀ y + inner ℝ (z.2 - y) p - z.1 * H p

/-- **Affine solutions are classical solutions** (Tran, `chapter2-HJ.tex`, line 1404):
`φ^{y,p}` is differentiable everywhere on `ℝ × ℝⁿ` and satisfies
`∂_t φ^{y,p}(t, x) + H(D_x φ^{y,p}(t, x)) = 0`. -/
theorem hopfLaxAffine_isClassicalSolution {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (y p : EuclideanSpace ℝ (Fin n)) :
    (∀ t x, DifferentiableAt ℝ (hopfLaxAffine H u₀ y p) (t, x)) ∧
      (∀ t x, deriv (fun s => hopfLaxAffine H u₀ y p (s, x)) t +
        H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          (fderiv ℝ (fun x' => hopfLaxAffine H u₀ y p (t, x')) x)) = 0) := by
  constructor
  · intro t x
    have h1 : DifferentiableAt ℝ (fun z : ℝ × E n => u₀ y) (t, x) := differentiableAt_const _
    have h2 : DifferentiableAt ℝ (fun z : ℝ × E n => inner ℝ (z.2 - y) p) (t, x) := by
      have hlin : HasFDerivAt (fun z : ℝ × E n => innerSL ℝ p (z.2 - y))
          ((innerSL ℝ p).comp (ContinuousLinearMap.snd ℝ ℝ (E n))) (t, x) := by
        have hsub : HasFDerivAt (fun z : ℝ × E n => z.2 - y)
            (ContinuousLinearMap.snd ℝ ℝ (E n)) (t, x) :=
          (hasFDerivAt_snd (𝕜 := ℝ)).sub_const y
        exact (innerSL ℝ p).hasFDerivAt.comp (t, x) hsub
      have heq : (fun z : ℝ × E n => inner ℝ (z.2 - y) p) =
          fun z : ℝ × E n => innerSL ℝ p (z.2 - y) := by
        ext z; exact real_inner_comm p (z.2 - y)
      rw [heq]
      exact hlin.differentiableAt
    have h3 : DifferentiableAt ℝ (fun z : ℝ × E n => z.1 * H p) (t, x) :=
      (differentiableAt_fst (𝕜 := ℝ)).mul_const (H p)
    exact (h1.add h2).sub h3
  · intro t x
    have hdt : HasDerivAt (fun s : ℝ => hopfLaxAffine H u₀ y p (s, x)) (-H p) t := by
      have h1 : HasDerivAt (fun _ : ℝ => u₀ y + inner ℝ (x - y) p) 0 t := hasDerivAt_const t _
      have h2 : HasDerivAt (fun s : ℝ => s * H p) (1 * H p) t := (hasDerivAt_id t).mul_const (H p)
      have hsub := h1.sub h2
      rw [zero_sub, one_mul] at hsub
      exact hsub
    have hdx : HasFDerivAt (fun x' : E n => hopfLaxAffine H u₀ y p (t, x')) (innerSL ℝ p) x := by
      have hlin : HasFDerivAt (fun x' : E n => innerSL ℝ p (x' - y)) (innerSL ℝ p) x := by
        have hsub : HasFDerivAt (fun x' : E n => x' - y)
            (ContinuousLinearMap.id ℝ (E n)) x := (hasFDerivAt_id x).sub_const y
        have hcomp := (innerSL ℝ p).hasFDerivAt.comp x hsub
        rw [ContinuousLinearMap.comp_id] at hcomp
        exact hcomp
      have heq : (fun x' : E n => hopfLaxAffine H u₀ y p (t, x')) =
          fun x' : E n => (u₀ y + innerSL ℝ p (x' - y)) - t * H p := by
        ext x'; simp [hopfLaxAffine, real_inner_comm]
      rw [heq]
      exact (hlin.const_add (u₀ y)).sub_const (t * H p)
    rw [hdt.deriv, hdx.fderiv]
    have hdual : (InnerProductSpace.toDual ℝ (E n)).symm (innerSL ℝ p) = p := by
      change (InnerProductSpace.toDual ℝ (E n)).symm (InnerProductSpace.toDual ℝ (E n) p) = p
      exact LinearIsometryEquiv.symm_apply_apply _ p
    rw [hdual]
    ring

/-- **Affine solutions are viscosity solutions** (Tran, `chapter2-HJ.tex`, line 1404):
`φ^{y,p}` is a viscosity solution of `∂_t u + H(D_x u) = 0` on `(0, ∞) × ℝⁿ`. -/
theorem hopfLaxAffine_isViscositySolution {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (y p : EuclideanSpace ℝ (Fin n)) :
    IsViscositySolution (Set.Ioi 0)
      (fun _ _ q => H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q))
      (hopfLaxAffine H u₀ y p) :=
  isViscositySolution_of_classical isOpen_Ioi
    (fun t _ x => (hopfLaxAffine_isClassicalSolution H u₀ y p).1 t x)
    (fun t _ x => (hopfLaxAffine_isClassicalSolution H u₀ y p).2 t x)

/-! ### Item 3: Envelope in `p` (`chapter2-HJ.tex`, lines 1405–1423) -/

/-- **Fundamental envelope `φ^y(t, x) = sup_p φ^{y,p}(t, x)`** (Tran, `chapter2-HJ.tex`,
lines 1405–1423). -/
def hopfLaxFundamental {n : ℕ} (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (z : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨆ p : EuclideanSpace ℝ (Fin n), hopfLaxAffine H u₀ y p z

/-- **Envelope in `p` for `t > 0` (attainment and value)** (Tran, `chapter2-HJ.tex`,
lines 1405–1413): for convex superlinear `H` and `t > 0`, `t L((x - y)/t) + u₀(y)` is the
greatest element of `{φ^{y,p}(t, x) | p ∈ ℝⁿ}`. -/
theorem hopfLaxFundamental_isGreatest_of_pos {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_conv : ConvexOn ℝ Set.univ H) (hH_sup : Superlinear H)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 < t) :
    IsGreatest (Set.range fun p => hopfLaxAffine H u₀ y p (t, x))
      (t * lagrangianOfHamiltonian (fun _ => H) 0 (t⁻¹ • (x - y)) + u₀ y) := by
  let v : E n := t⁻¹ • (x - y)
  have hrewrite : ∀ p : E n, hopfLaxAffine H u₀ y p (t, x) = t * (inner ℝ p v - H p) + u₀ y := by
    intro p
    dsimp only [hopfLaxAffine, v]
    rw [inner_smul_right, real_inner_comm p (x - y)]
    field_simp [ht.ne']
    ring
  obtain ⟨p₀, hp₀_max⟩ := exists_conjugate_maximizer hH_conv hH_sup v
  have hp₀_max' : ∀ p, inner ℝ p v - H p ≤ inner ℝ p₀ v - H p₀ := fun p => by
    simpa [real_inner_comm] using hp₀_max p
  have hL_val : lagrangianOfHamiltonian (fun _ => H) 0 v = inner ℝ p₀ v - H p₀ := by
    rw [lagrangianOfHamiltonian_eq_iSup (x := (0 : E n)) hH_conv hH_sup v]
    have hbdd : BddAbove (Set.range fun p : E n => inner ℝ p v - H p) :=
      ⟨inner ℝ p₀ v - H p₀, by rintro _ ⟨p, rfl⟩; exact hp₀_max' p⟩
    exact le_antisymm (ciSup_le hp₀_max') (le_ciSup hbdd p₀)
  refine ⟨⟨p₀, by dsimp only; rw [hrewrite p₀, hL_val]⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  dsimp only
  rw [hrewrite p, hL_val]
  have hm := mul_le_mul_of_nonneg_left (hp₀_max' p) ht.le
  linarith

/-- **Envelope in `p` for `t > 0` (`iSup` form)** (Tran, `chapter2-HJ.tex`, lines 1405–1413). -/
theorem hopfLaxFundamental_eq_of_pos {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_conv : ConvexOn ℝ Set.univ H) (hH_sup : Superlinear H)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 < t) :
    hopfLaxFundamental H u₀ y (t, x) =
      t * lagrangianOfHamiltonian (fun _ => H) 0 (t⁻¹ • (x - y)) + u₀ y :=
  (hopfLaxFundamental_isGreatest_of_pos hH_conv hH_sup u₀ x y ht).csSup_eq

/-- **Envelope in `p` at `t = 0`, `x = y`** (Tran, `chapter2-HJ.tex`, lines 1414–1422):
`φ^y(0, y) = u₀(y)`. -/
theorem hopfLaxFundamental_zero_self {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    hopfLaxFundamental H u₀ y (0, y) = u₀ y := by
  dsimp only [hopfLaxFundamental, hopfLaxAffine]
  simp

/-- **Envelope in `p` at `t = 0`, `x ≠ y`** (Tran, `chapter2-HJ.tex`, lines 1414–1422):
for `x ≠ y`, `{φ^{y,p}(0, x) | p ∈ ℝⁿ}` is unbounded above (corresponding to `φ^y(0, x) = +∞`). -/
theorem hopfLaxFundamental_zero_not_bddAbove {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    ¬ BddAbove (Set.range fun p => hopfLaxAffine H u₀ y p (0, x)) := by
  rintro ⟨M, hM⟩
  have hnorm_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  let c : ℝ := (max M (u₀ y) - u₀ y + 1) / ‖x - y‖ ^ 2
  let p : E n := c • (x - y)
  have hle : hopfLaxAffine H u₀ y p (0, x) ≤ M := hM ⟨p, rfl⟩
  dsimp only [hopfLaxAffine, p] at hle
  rw [zero_mul, sub_zero, inner_smul_right, real_inner_self_eq_norm_sq] at hle
  have hcalc : c * ‖x - y‖ ^ 2 = max M (u₀ y) - u₀ y + 1 := by
    dsimp only [c]
    exact div_mul_cancel₀ _ hnorm_pos.ne'
  rw [hcalc] at hle
  linarith [le_max_left M (u₀ y)]

/-! ### Item 4: Envelope in `y` (`chapter2-HJ.tex`, lines 1430–1436) -/

/-- **Envelope in `y` (attainment)** (Tran, `chapter2-HJ.tex`, lines 1430–1436):
for convex superlinear `H`, bounded continuous `u₀`, and `t > 0`, `hopfLax L u₀ x t` is the
least element of `{φ^y(t, x) | y ∈ ℝⁿ}`. -/
theorem hopfLax_isLeast_fundamental {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_conv : ConvexOn ℝ Set.univ H) (hH_sup : Superlinear H)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_bdd : Bornology.IsBounded (Set.range u₀)) (hu₀_cont : Continuous u₀)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    IsLeast (Set.range fun y => hopfLaxFundamental H u₀ y (t, x))
      (hopfLax (lagrangianOfHamiltonian (fun _ => H) 0) u₀ x t) := by
  have hL_conv : ConvexOn ℝ Set.univ (lagrangianOfHamiltonian (fun _ => H) 0) :=
    convexOn_lagrangianOfHamiltonian (x := (0 : E n)) hH_conv hH_sup
  have hL_sup : Superlinear (lagrangianOfHamiltonian (fun _ => H) 0) :=
    superlinear_lagrangianOfHamiltonian (x := (0 : E n)) hH_conv hH_sup
  have hleast := hopfLax_isLeast_of_isBounded_continuous hL_conv hL_sup hu₀_bdd hu₀_cont x ht
  have heq : (fun y : E n => t * lagrangianOfHamiltonian (fun _ => H) 0 (t⁻¹ • (x - y)) + u₀ y) =
      fun y : E n => hopfLaxFundamental H u₀ y (t, x) := by
    ext y
    exact (hopfLaxFundamental_eq_of_pos hH_conv hH_sup u₀ x y ht).symm
  rwa [heq] at hleast

/-- **Envelope in `y` (`iInf` form)** (Tran, `chapter2-HJ.tex`, lines 1430–1436). -/
theorem hopfLax_eq_iInf_fundamental {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_conv : ConvexOn ℝ Set.univ H) (hH_sup : Superlinear H)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_bdd : Bornology.IsBounded (Set.range u₀)) (hu₀_cont : Continuous u₀)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    hopfLax (lagrangianOfHamiltonian (fun _ => H) 0) u₀ x t =
      ⨅ y : EuclideanSpace ℝ (Fin n), hopfLaxFundamental H u₀ y (t, x) :=
  (hopfLax_isLeast_fundamental hH_conv hH_sup hu₀_bdd hu₀_cont x ht).csInf_eq.symm

/-! ### Item 5: Corollary 2.37, formula only (`chapter2-HJ.tex`, lines 1442–1456) -/

/-- **Corollary 2.37 (compact minimum attainment)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 1442–1456):
for a compact nonempty `K ⊆ ℝⁿ`, continuous `u₀` on `K`, convex `L`, and `t > 0`, the minimum
`min_{y ∈ K} (t L((x - y)/t) + u₀(y))` is attained. -/
theorem hopfLax_compact_isLeast {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL_conv : ConvexOn ℝ Set.univ L)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ContinuousOn u₀ K)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (_ht : 0 < t) :
    IsLeast ((fun y => t * L (t⁻¹ • (x - y)) + u₀ y) '' K)
      (sInf ((fun y => t * L (t⁻¹ • (x - y)) + u₀ y) '' K)) := by
  let f : E n → ℝ := fun y => t * L (t⁻¹ • (x - y)) + u₀ y
  have hL_cont : Continuous L := continuousOn_univ.mp (hL_conv.continuousOn isOpen_univ)
  have hf_cont : ContinuousOn f K :=
    (continuous_const.mul (hL_cont.comp ((continuous_const.sub continuous_id).const_smul t⁻¹)))
      |>.continuousOn.add hu₀_cont
  obtain ⟨y₀, hy₀_K, hy₀_min⟩ := hK_comp.exists_isMinOn hK_ne hf_cont
  have hleast : IsLeast (f '' K) (f y₀) :=
    ⟨⟨y₀, hy₀_K, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hy₀_min hy⟩
  rw [hleast.csInf_eq]
  exact hleast

/-- **Corollary 2.37 (equality with singular-datum `WithTop ℝ` infimum)** (Tran, `chapter2-HJ.tex`,
lines 1442–1456):
for compact nonempty `K`, continuous `u₀` on `K`, convex `L`, and `t > 0`, the minimum over `K`
equals the global `WithTop ℝ` infimum with `u₀` replaced by `u₀^K` (`u₀` on `K`, `⊤` off `K`). -/
theorem hopfLax_compact_eq_iInf_withTop {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL_conv : ConvexOn ℝ Set.univ L)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ContinuousOn u₀ K)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    ((sInf ((fun y => t * L (t⁻¹ • (x - y)) + u₀ y) '' K) : ℝ) : WithTop ℝ) =
      ⨅ y : EuclideanSpace ℝ (Fin n),
        ((t * L (t⁻¹ • (x - y)) : ℝ) : WithTop ℝ) +
          (open Classical in if y ∈ K then (u₀ y : WithTop ℝ) else ⊤) := by
  classical
  have hleast := hopfLax_compact_isLeast hL_conv hK_comp hK_ne hu₀_cont x ht
  obtain ⟨⟨y₀, hy₀_K, hy₀_eq⟩, hmin⟩ := hleast
  let g : E n → WithTop ℝ := fun y =>
    ((t * L (t⁻¹ • (x - y)) : ℝ) : WithTop ℝ) + (if y ∈ K then (u₀ y : WithTop ℝ) else ⊤)
  have hle_all : ∀ y : E n,
      ((sInf ((fun y => t * L (t⁻¹ • (x - y)) + u₀ y) '' K) : ℝ) : WithTop ℝ) ≤ g y := by
    intro y
    dsimp only [g]
    by_cases hy : y ∈ K
    · simp only [hy, ↓reduceIte, ← WithTop.coe_add, WithTop.coe_le_coe]
      exact hmin ⟨y, hy, rfl⟩
    · simp only [hy, ↓reduceIte, add_top, le_top]
  have hbdd : BddBelow (Set.range g) :=
    ⟨((sInf ((fun y => t * L (t⁻¹ • (x - y)) + u₀ y) '' K) : ℝ) : WithTop ℝ),
      by rintro _ ⟨y, rfl⟩; exact hle_all y⟩
  change ((sInf ((fun y => t * L (t⁻¹ • (x - y)) + u₀ y) '' K) : ℝ) : WithTop ℝ) = ⨅ y, g y
  apply le_antisymm
  · exact le_ciInf hle_all
  · refine (ciInf_le hbdd y₀).trans ?_
    dsimp only [g]
    simp only [hy₀_K, ↓reduceIte, ← WithTop.coe_add, hy₀_eq, le_rfl]

end PDEBase.HamiltonJacobi
