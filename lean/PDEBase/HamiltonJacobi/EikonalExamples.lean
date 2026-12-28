/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.StaticViscosity

/-!
# Eikonal Equation Examples and Reflection of Viscosity Solutions

This file formalizes three items from Chapter 1 (`chapter1-HJ.tex`) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*:

1. **Exercise 7** (`chapter1-HJ.tex`, lines 587–599): reflection `u ↦ -u` turns a static viscosity
   subsolution (resp. supersolution, solution) of `F(x, u, Du) = 0` into a supersolution (resp.
   subsolution, solution) of `-F(x, -u, -Du) = 0`, stated without the unused boundedness or
   continuity assumptions.
2. **Exercise 6** (`Exercise 1.5`, `chapter1-HJ.tex`, lines 578–585): Fréchet super- and
   subdifferentials of `u(x) = ‖x‖` at `x = 0` and `x ≠ 0`; `‖x‖` is a subsolution and not a
   supersolution (hence not a solution) of `‖Du‖ - 1 = 0` on `B(0, 1)`, whereas `-‖x‖` is a
   solution for `n > 0`.
3. **Example 1.4 and Exercise 1(a)** (`Exercise 1.1`, `chapter1-HJ.tex`, lines 205–225, 348–359):
   no continuous function on `[-1, 1]` differentiable on `(-1, 1)` solves `|u'| = 1` with
   `u(-1) = u(1) = 0`; on `(-1, 1)`, `1 - |x|` is a viscosity solution of `|u'| - 1 = 0`, while
   `|x| - 1` is a subsolution and not a supersolution.

## Main declarations

* `isStaticViscositySubsolution_neg_iff`, `isStaticViscositySupersolution_neg_iff`,
  `isStaticViscositySolution_neg_iff`
* `frechetSubdiff_norm_zero`, `frechetSuperdiff_norm_zero`,
  `frechetDifferentials_norm_of_ne_zero`
* `norm_isStaticViscositySubsolution_eikonal`,
  `norm_not_isStaticViscositySupersolution_eikonal`,
  `norm_not_isStaticViscositySolution_eikonal`,
  `neg_norm_isStaticViscositySolution_eikonal`
* `not_exists_classical_eikonal_1d`,
  `one_sub_abs_isStaticViscositySolution_eikonal_1d`,
  `abs_sub_one_isStaticViscositySubsolution_eikonal_1d`,
  `abs_sub_one_not_isStaticViscositySupersolution_eikonal_1d`
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Item 3: Exercise 7 (reflection `u ↦ -u`, `chapter1-HJ.tex`, lines 587–599) -/

/-- **Exercise 7 (subsolution / supersolution reflection)** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, `chapter1-HJ.tex`, lines 587–599):
`-u` is a static viscosity subsolution of `-F(x, -r, -p) = 0` on `Ω` if and only if `u` is a
static viscosity supersolution of `F(x, r, p) = 0` on `Ω`. Neither boundedness of `Ω` nor
continuity of `F` or `u` is needed. -/
theorem isStaticViscositySubsolution_neg_iff {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStaticViscositySubsolution Ω (fun x r p => -F x (-r) (-p)) (-u) ↔
      IsStaticViscositySupersolution Ω F u := by
  constructor
  · intro hsub x hx p hp
    have h := hsub x hx (-p) (mem_frechetSuperdiffWithin_neg_iff.2 (by rw [neg_neg]; exact hp))
    simp only [Pi.neg_apply, neg_neg] at h
    linarith
  · intro hsup x hx p hp
    have h := hsup x hx (-p) (mem_frechetSuperdiffWithin_neg_iff.1 hp)
    simp only [Pi.neg_apply, neg_neg]
    linarith

/-- **Exercise 7 (supersolution / subsolution reflection)** (Tran, `chapter1-HJ.tex`,
lines 587–599): `-u` is a static viscosity supersolution of `-F(x, -r, -p) = 0` on `Ω` if and
only if `u` is a static viscosity subsolution of `F(x, r, p) = 0` on `Ω`. -/
theorem isStaticViscositySupersolution_neg_iff {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStaticViscositySupersolution Ω (fun x r p => -F x (-r) (-p)) (-u) ↔
      IsStaticViscositySubsolution Ω F u := by
  constructor
  · intro hsup x hx p hp
    have h := hsup x hx (-p) (mem_frechetSubdiffWithin_neg_iff.2 (by rw [neg_neg]; exact hp))
    simp only [Pi.neg_apply, neg_neg] at h
    linarith
  · intro hsub x hx p hp
    have h := hsub x hx (-p) (mem_frechetSubdiffWithin_neg_iff.1 hp)
    simp only [Pi.neg_apply, neg_neg]
    linarith

/-- **Exercise 7 (solution reflection)** (Tran, `chapter1-HJ.tex`, lines 587–599):
`-u` is a static viscosity solution of `-F(x, -r, -p) = 0` on `Ω` if and only if `u` is a
static viscosity solution of `F(x, r, p) = 0` on `Ω`. -/
theorem isStaticViscositySolution_neg_iff {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStaticViscositySolution Ω (fun x r p => -F x (-r) (-p)) (-u) ↔
      IsStaticViscositySolution Ω F u := by
  simp only [IsStaticViscositySolution, isStaticViscositySubsolution_neg_iff,
    isStaticViscositySupersolution_neg_iff, and_comm]

/-! ### Item 2: Exercise 6 (`Exercise 1.5`, `chapter1-HJ.tex`, lines 578–585) -/

/-- **Exercise 6 (subdifferential of `‖x‖` at `0`)** (Tran, `Exercise 1.5`, `chapter1-HJ.tex`,
lines 578–580): `D⁻(‖·‖)(0) = closedBall 0 1`. -/
theorem frechetSubdiff_norm_zero {n : ℕ} :
    AnalysisBase.Convex.frechetSubdiff (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖) 0 =
      Metric.closedBall 0 1 := by
  ext p
  rw [AnalysisBase.Convex.mem_frechetSubdiff, mem_closedBall_zero_iff]
  constructor
  · intro hp
    by_contra hgt
    push Not at hgt
    have hp_pos : 0 < ‖p‖ := lt_trans one_pos hgt
    let ε : ℝ := (‖p‖ - 1) / 2
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hp ε hε_pos)
    let t : ℝ := δ / (2 * ‖p‖)
    have ht_pos : 0 < t := by positivity
    have hmem : dist (t • p) (0 : E n) < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      dsimp only [t]
      have hsimp : δ / (2 * ‖p‖) * ‖p‖ = δ / 2 := by field_simp [hp_pos.ne']
      linarith
    have hineq := hδ hmem
    simp only [zero_add, norm_zero, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
      inner_smul_right, real_inner_self_eq_norm_sq] at hineq
    have hmul : t * ‖p‖ * (1 - ‖p‖ + ε) ≥ 0 := by
      have heq : t * ‖p‖ * (1 - ‖p‖ + ε) =
          t * ‖p‖ - t * ‖p‖ ^ 2 + ε * (t * ‖p‖) := by ring
      linarith
    have hneg : 1 - ‖p‖ + ε < 0 := by dsimp [ε]; linarith
    have hprod_neg : t * ‖p‖ * (1 - ‖p‖ + ε) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos ht_pos hp_pos) hneg
    linarith
  · intro hp ε hε
    refine Eventually.of_forall fun h => ?_
    simp only [zero_add, norm_zero]
    have hcs : inner ℝ p h ≤ ‖p‖ * ‖h‖ := real_inner_le_norm p h
    have h1 : ‖p‖ * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg h)
    have h2 : 0 ≤ ε * ‖h‖ := mul_nonneg hε.le (norm_nonneg h)
    linarith

/-- **Exercise 6 (superdifferential of `‖x‖` at `0`)** (Tran, `Exercise 1.5`, `chapter1-HJ.tex`,
lines 578–580): for `n > 0`, `D⁺(‖·‖)(0) = ∅`. -/
theorem frechetSuperdiff_norm_zero {n : ℕ} (hn : 0 < n) :
    AnalysisBase.Convex.frechetSuperdiff (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖) 0 = ∅ := by
  ext p
  simp only [mem_empty_iff_false, iff_false, AnalysisBase.Convex.mem_frechetSuperdiff]
  intro hp
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hp (1 / 2) (by norm_num))
  let e : E n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have hmem_pos : dist (t • e) (0 : E n) < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he_norm, mul_one]
    dsimp [t]; linarith
  have hmem_neg : dist ((-t) • e) (0 : E n) < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos, he_norm, mul_one]
    dsimp [t]; linarith
  have h1 := hδ hmem_pos
  have h2 := hδ hmem_neg
  simp only [zero_add, norm_zero, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
    abs_neg, he_norm, mul_one, inner_smul_right] at h1 h2
  linarith

/-- **Exercise 6 (super- and subdifferential of `‖x‖` away from `0`)** (Tran, `Exercise 1.5`,
`chapter1-HJ.tex`, lines 578–580): for `x ≠ 0`, `D⁺(‖·‖)(x) = D⁻(‖·‖)(x) = {‖x‖⁻¹ • x}`. -/
theorem frechetDifferentials_norm_of_ne_zero {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    AnalysisBase.Convex.frechetSuperdiff (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖) x =
        {‖x‖⁻¹ • x} ∧
      AnalysisBase.Convex.frechetSubdiff (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖) x =
        {‖x‖⁻¹ • x} := by
  have hfd : HasFDerivAt (fun y : E n => ‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x := by
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hsq := (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq
    have hsqrt := Real.hasDerivAt_sqrt (sq_pos_of_pos hx_pos).ne'
    have hcomp := hsqrt.comp_hasFDerivAt x hsq
    have heq : (Real.sqrt ∘ fun y : E n => ‖id y‖ ^ 2) = fun y : E n => ‖y‖ := by
      ext y; exact Real.sqrt_sq (norm_nonneg y)
    rw [heq] at hcomp
    refine hcomp.congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
      innerSL_apply_apply, Real.sqrt_sq hx_pos.le, id_eq, inner_smul_left, RCLike.conj_to_real,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    field_simp [hx_pos.ne']
  have hd : DifferentiableAt ℝ (fun y : E n => ‖y‖) x := hfd.differentiableAt
  have hgrad : gradient (fun y : E n => ‖y‖) x = ‖x‖⁻¹ • x :=
    (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hsing := AnalysisBase.Convex.frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient hd
  rw [hgrad] at hsing
  exact hsing

/-- **Exercise 6 (`‖x‖` is a subsolution of `‖Du‖ - 1 = 0` on `ℝⁿ`)** (Tran, `Exercise 1.5`,
`chapter1-HJ.tex`, lines 578–584). -/
theorem norm_isStaticViscositySubsolution_eikonal {n : ℕ} :
    IsStaticViscositySubsolution Set.univ
      (fun (_ : EuclideanSpace ℝ (Fin n)) (_ : ℝ) p => ‖p‖ - 1)
      (fun x => ‖x‖) := by
  rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
  intro x _ p hp
  by_cases hx : x = 0
  · subst hx
    by_cases hn : 0 < n
    · rw [frechetSuperdiff_norm_zero hn] at hp
      exact False.elim hp
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst hn0
      have hp0 : p = 0 := Subsingleton.elim p 0
      rw [hp0, norm_zero]
      norm_num
  · rw [(frechetDifferentials_norm_of_ne_zero hx).1, mem_singleton_iff] at hp
    subst hp
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
    norm_num

/-- **Exercise 6 (`‖x‖` is not a supersolution of `‖Du‖ - 1 = 0` in `B(0, 1)`)** (Tran,
`Exercise 1.5`, `chapter1-HJ.tex`, lines 578–584). -/
theorem norm_not_isStaticViscositySupersolution_eikonal {n : ℕ} :
    ¬ IsStaticViscositySupersolution (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun _ _ p => ‖p‖ - 1) (fun x => ‖x‖) := by
  intro hsup
  have h0_mem : (0 : E n) ∈ AnalysisBase.Convex.frechetSubdiff (fun x : E n => ‖x‖) 0 := by
    rw [frechetSubdiff_norm_zero]
    exact mem_closedBall_self zero_le_one
  have hineq := hsup.nonneg (mem_ball_self one_pos) h0_mem
  rw [norm_zero] at hineq
  linarith

/-- **Exercise 6 (`‖x‖` is not a viscosity solution of `‖Du‖ - 1 = 0` in `B(0, 1)`)** (Tran,
`Exercise 1.5`, `chapter1-HJ.tex`, lines 578–584). -/
theorem norm_not_isStaticViscositySolution_eikonal {n : ℕ} :
    ¬ IsStaticViscositySolution (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun _ _ p => ‖p‖ - 1) (fun x => ‖x‖) := fun hsol =>
  norm_not_isStaticViscositySupersolution_eikonal hsol.2

/-- **Exercise 6 (`-‖x‖` is a viscosity solution of `‖Du‖ - 1 = 0` in `B(0, 1)` for `n > 0`)**
(Tran, `Exercise 1.5`, `chapter1-HJ.tex`, lines 578–584; using Exercise 7 reflection). -/
theorem neg_norm_isStaticViscositySolution_eikonal {n : ℕ} (hn : 0 < n) :
    IsStaticViscositySolution (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun _ _ p => ‖p‖ - 1) (fun x => -‖x‖) := by
  -- Use reflection (Exercise 7): -‖x‖ solves ‖p‖ - 1 = 0 iff ‖x‖ solves 1 - ‖p‖ = 0
  have hF_eq : (fun (_ : E n) (_ : ℝ) (p : E n) => ‖p‖ - 1) =
      fun x r p => -((fun (_ : E n) (_ : ℝ) (q : E n) => 1 - ‖q‖) x (-r) (-p)) := by
    ext _ _ p
    simp
  change IsStaticViscositySolution (Metric.ball (0 : E n) 1)
    (fun _ _ p => ‖p‖ - 1) (-(fun x : E n => ‖x‖))
  rw [hF_eq]
  refine (isStaticViscositySolution_neg_iff
    (F := fun (_ : E n) (_ : ℝ) (q : E n) => 1 - ‖q‖) (u := fun x => ‖x‖)).mpr ?_
  rw [isStaticViscositySolution_iff_of_isOpen Metric.isOpen_ball]
  constructor
  · -- ‖x‖ is a subsolution of 1 - ‖p‖ ≤ 0
    intro x _ p hp
    by_cases hx : x = 0
    · subst hx
      rw [frechetSuperdiff_norm_zero hn] at hp
      exact False.elim hp
    · rw [(frechetDifferentials_norm_of_ne_zero hx).1, mem_singleton_iff] at hp
      subst hp
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
      norm_num
  · -- ‖x‖ is a supersolution of 0 ≤ 1 - ‖p‖
    intro x _ p hp
    by_cases hx : x = 0
    · subst hx
      rw [frechetSubdiff_norm_zero, mem_closedBall_zero_iff] at hp
      linarith
    · rw [(frechetDifferentials_norm_of_ne_zero hx).2, mem_singleton_iff] at hp
      subst hp
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
      norm_num

/-! ### Item 1: Example 1.4 and Exercise 1(a) (`chapter1-HJ.tex`, lines 205–225, 348–359) -/

/-- **Example 1.4 & Exercise 1(a) (no differentiable solution of `|u'| = 1` on `(-1, 1)` with
`u(-1) = u(1) = 0`)** (Tran, `Exercise 1.1`, `chapter1-HJ.tex`, lines 205–218, 348–357):
proved directly from Rolle's theorem (mean value theorem), without requiring continuity of `u'`. -/
theorem not_exists_classical_eikonal_1d
    (u : ℝ → ℝ) (hu_cont : ContinuousOn u (Set.Icc (-1) 1))
    (_hu_diff : ∀ x ∈ Set.Ioo (-1) 1, DifferentiableAt ℝ u x)
    (hu_neg1 : u (-1) = 0) (hu_1 : u 1 = 0)
    (hu_eq : ∀ x ∈ Set.Ioo (-1) 1, |deriv u x| = 1) : False := by
  obtain ⟨c, hc_mem, hc_zero⟩ :=
    exists_deriv_eq_zero (by norm_num : (-1 : ℝ) < 1) hu_cont (by rw [hu_neg1, hu_1])
  have h1 := hu_eq c hc_mem
  rw [hc_zero, abs_zero] at h1
  norm_num at h1

private lemma euclid1_norm_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma euclid1_ball_eq_Ioo :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (-1) 1} := by
  ext x
  rw [mem_ball_zero_iff, euclid1_norm_eq_abs, mem_ofPred_eq, mem_Ioo, abs_lt]

private lemma frechetSuperdiffWithin_add_const {n : ℕ} (Ω : Set (E n)) (u : E n → ℝ) (c : ℝ)
    (x : E n) :
    frechetSuperdiffWithin Ω (fun y => u y + c) x = frechetSuperdiffWithin Ω u x := by
  ext p
  simp only [frechetSuperdiffWithin, Set.mem_ofPred_eq]
  constructor <;> intro hp ε hε <;> filter_upwards [hp ε hε] with h hh <;> linarith

private lemma frechetSubdiffWithin_add_const {n : ℕ} (Ω : Set (E n)) (u : E n → ℝ) (c : ℝ)
    (x : E n) :
    frechetSubdiffWithin Ω (fun y => u y + c) x = frechetSubdiffWithin Ω u x := by
  ext p
  simp only [frechetSubdiffWithin, Set.mem_ofPred_eq]
  constructor <;> intro hp ε hε <;> filter_upwards [hp ε hε] with h hh <;> linarith

/-- **`1 - |x|` is a viscosity solution of `|u'| - 1 = 0` in `(-1, 1)`** (Tran, the equation of
Example 1.4, `chapter1-HJ.tex`, lines 205–225; the claim is in Remark 2.35, `chapter2-HJ.tex`,
lines 1280–1288, which also asserts uniqueness, not proved here). -/
theorem one_sub_abs_isStaticViscositySolution_eikonal_1d :
    IsStaticViscositySolution {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (-1) 1}
      (fun _ _ p => ‖p‖ - 1) (fun x => 1 - |x 0|) := by
  have hsol := neg_norm_isStaticViscositySolution_eikonal (n := 1) one_pos
  rw [euclid1_ball_eq_Ioo] at hsol
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) => 1 - |x 0|) =
      fun x => (-‖x‖) + 1 := by
    ext x; rw [euclid1_norm_eq_abs]; ring
  rw [heq]
  constructor
  · intro x hx p hp
    rw [frechetSuperdiffWithin_add_const] at hp
    exact hsol.1 x hx p hp
  · intro x hx p hp
    rw [frechetSubdiffWithin_add_const] at hp
    exact hsol.2 x hx p hp

/-- **Example 1.4 (`|x| - 1` is a viscosity subsolution of `|u'| - 1 = 0` in `(-1, 1)`)**
(Tran, `chapter1-HJ.tex`, lines 205–225). -/
theorem abs_sub_one_isStaticViscositySubsolution_eikonal_1d :
    IsStaticViscositySubsolution {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (-1) 1}
      (fun _ _ p => ‖p‖ - 1) (fun x => |x 0| - 1) := by
  have hsub := norm_isStaticViscositySubsolution_eikonal (n := 1)
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) => |x 0| - 1) =
      fun x => ‖x‖ + (-1) := by
    ext x; rw [euclid1_norm_eq_abs]; ring
  rw [heq]
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (-1) 1} := by
    rw [← euclid1_ball_eq_Ioo]
    exact Metric.isOpen_ball
  intro x hx p hp
  rw [frechetSuperdiffWithin_add_const,
    frechetSuperdiffWithin_eq_of_mem_nhds (hopen.mem_nhds hx)] at hp
  exact hsub.le_zero trivial hp

/-- **Example 1.4 (`|x| - 1` is not a viscosity supersolution of `|u'| - 1 = 0` in `(-1, 1)`)**
(Tran, `chapter1-HJ.tex`, lines 205–225). -/
theorem abs_sub_one_not_isStaticViscositySupersolution_eikonal_1d :
    ¬ IsStaticViscositySupersolution {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (-1) 1}
      (fun _ _ p => ‖p‖ - 1) (fun x => |x 0| - 1) := by
  intro hsup
  apply norm_not_isStaticViscositySupersolution_eikonal (n := 1)
  rw [euclid1_ball_eq_Ioo]
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) => |x 0| - 1) =
      fun x => ‖x‖ + (-1) := by
    ext x; rw [euclid1_norm_eq_abs]; ring
  rw [heq] at hsup
  intro x hx p hp
  rw [← frechetSubdiffWithin_add_const _ _ (-1)] at hp
  exact hsup x hx p hp

end PDEBase.HamiltonJacobi
