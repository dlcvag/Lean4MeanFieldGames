/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.Path
import PDEBase.Spec.Control.DiscountedLagrangianValue
import PDEBase.HamiltonJacobi.LagrangianOfHamiltonian
import PDEBase.HamiltonJacobi.HamiltonianBounds

/-!
# Discounted Lagrangian Value Function and Dynamic Programming Principle

This file uses the infinite-horizon discounted Lagrangian action (defined in
`PDEBase.Spec.Control.DiscountedLagrangianValue`) and value function appearing
in Theorem 2.18 (`chapter2-HJ.tex`, lines 647–665) and Remark 2.19 (lines 670–685) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, and proves the discounted Dynamic Programming
Principle (the Lagrangian analogue of Theorem 2.6, label `DPP`, `chapter2-HJ.tex`, lines 222–301)
as well as uniform boundedness and global Lipschitz continuity when `L = lagrangianOfHamiltonian H`.

Following finding `TRAN-DEF-2-22-AC`, paths are parameterized by their velocities via
`PDEBase.Control.path x 0 ω s = x + ∫ σ in 0..s, ω σ` with locally integrable velocity
`ω ∈ L¹([0, T])` for every `T ≥ 0` (so `γ` is locally absolutely continuous with `γ(0) = x` and
`γ' = ω` almost everywhere).

Admissibility (`DiscountedLagrangianAdmissible`) also requires `IntegrableOn` of
`s ↦ Real.exp (-(lam * s)) * L (path x 0 ω s) (-ω s)` on `(0, ∞)`. Because Lean's Bochner
integral evaluates non-integrable functions to `0`, omitting this requirement would give
infinite-cost paths value `0`. When `L` is bounded below and `0 < lam`, the zero velocity is
admissible with finite cost; when the discounted integrand is also measurable, as it is for
continuous `L`, restricting the infimum to integrable paths yields the same value as the book's
extended `(-∞, +∞]` infimum.

## Main definitions

* `PDEBase.Control.DiscountedLagrangianAdmissible`: locally `L¹` velocities with integrable
  discounted Lagrangian cost on `(0, ∞)`.
* `PDEBase.Control.discountedLagrangianAction`: `∫ s in Set.Ioi 0, e^{-λ s} L(γ(s), -ω(s)) ds`.
* `PDEBase.Control.discountedLagrangianValue`: `inf_ω discountedLagrangianAction L lam x ω`.

## Main results

* `PDEBase.Control.discountedLagrangianAdmissible_zero`,
  `PDEBase.Control.discountedLagrangianAction_ge`,
  `PDEBase.Control.discountedLagrangianValue_bddBelow`,
  `PDEBase.Control.discountedLagrangianValue_le_action`,
  `PDEBase.Control.discountedLagrangianValue_bounds`: non-vacuity and basic bounds.
* `PDEBase.Control.discountedLagrangianAction_split`,
  `PDEBase.Control.discountedLagrangianValue_le_segment`,
  `PDEBase.Control.discountedLagrangianValue_dpp`: Dynamic Programming Principle (Lagrangian form
  of Tran Theorem 2.6, `DPP`).
* `PDEBase.Control.exists_abs_le_discountedLagrangianValue`,
  `PDEBase.Control.exists_lipschitzWith_discountedLagrangianValue`: uniform bound and global
  Lipschitz continuity (analogue of Tran Theorem 2.9 for `L = lagrangianOfHamiltonian H`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open PDEBase.HamiltonJacobi AnalysisBase.Convex
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.Control

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Definitions (Item 1) -/

/- The definitions `DiscountedLagrangianAdmissible`, `discountedLagrangianAction` and
`discountedLagrangianValue` are in `PDEBase.Spec.Control.DiscountedLagrangianValue`. -/

/-! ### Private exponential, translation, and gluing helpers -/

private lemma integrableOn_exp_neg_mul_Ioi {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun s : ℝ => Real.exp (-(lam * s))) (Set.Ioi 0) volume ∧
      (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(lam * s))) = 1 / lam := by
  have heq : (fun s : ℝ => Real.exp (-(lam * s))) = fun s => Real.exp (-lam * s) :=
    funext fun s => by rw [neg_mul]
  rw [heq]
  refine ⟨integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0, ?_⟩
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0]
  simp [div_eq_mul_inv]

private lemma integral_exp_neg_mul_zero_to {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (-(lam * s))) = (1 - Real.exp (-(lam * t))) / lam := by
  have hderiv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun r : ℝ => -Real.exp (-(lam * r)) / lam) (Real.exp (-(lam * s))) s := by
    intro s _
    have h1 : HasDerivAt (fun r : ℝ => -lam * r) (-lam) s := by
      simpa using (hasDerivAt_id s).const_mul (-lam)
    have h2 : HasDerivAt (fun r : ℝ => Real.exp (-(lam * r)))
        (Real.exp (-(lam * s)) * (-lam)) s := by
      have h2' := (Real.hasDerivAt_exp (-lam * s)).comp s h1
      simpa only [Function.comp_def, neg_mul] using h2'
    convert h2.neg.div_const lam using 1
    field_simp [hlam.ne']
  have hint : IntervalIntegrable (fun r : ℝ => Real.exp (-(lam * r))) volume 0 t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  ring

private lemma integrableOn_Ioi_shift_right {f : ℝ → ℝ} {t : ℝ}
    (hf : IntegrableOn f (Set.Ioi t) volume) :
    IntegrableOn (fun s => f (s + t)) (Set.Ioi 0) volume := by
  have h1 : Integrable ((Set.Ioi t).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hf
  have h2 := h1.comp_add_right t
  refine (integrable_indicator_iff measurableSet_Ioi).mp
    (h2.congr (Filter.Eventually.of_forall fun s => ?_))
  by_cases hs : 0 < s
  · have hst : t < s + t := by linarith
    simp [Set.indicator_of_mem, hs, hst]
  · have hst : ¬ t < s + t := by linarith
    simp [Set.indicator_of_notMem, hs, hst]

private lemma integrableOn_Ioi_shift_sub {f : ℝ → ℝ} {t : ℝ}
    (hf : IntegrableOn f (Set.Ioi 0) volume) :
    IntegrableOn (fun s => f (s - t)) (Set.Ioi t) volume := by
  have h1 : Integrable ((Set.Ioi 0).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hf
  have h2 := h1.comp_sub_right t
  refine (integrable_indicator_iff measurableSet_Ioi).mp
    (h2.congr (Filter.Eventually.of_forall fun s => ?_))
  by_cases hs : t < s
  · have hs0 : 0 < s - t := by linarith
    simp [Set.indicator_of_mem, hs, hs0]
  · have hs0 : ¬ 0 < s - t := by linarith
    simp [Set.indicator_of_notMem, hs, hs0]

private lemma setIntegral_Ioi_shift_right {f : ℝ → ℝ} (t : ℝ) :
    (∫ s in Set.Ioi t, f s) = ∫ s in Set.Ioi (0 : ℝ), f (s + t) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_add_right_eq_self ((Set.Ioi t).indicator f) t]
  congr 1; ext s
  by_cases hs : 0 < s
  · have hst : t < s + t := by linarith
    simp [Set.indicator_of_mem, hs, hst]
  · have hst : ¬ t < s + t := by linarith
    simp [Set.indicator_of_notMem, hs, hst]

private lemma path_shift {n : ℕ} (x : E n) {ω : ℝ → E n}
    (hω_int : ∀ T, 0 ≤ T → IntervalIntegrable ω volume 0 T)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    path (path x 0 ω t) 0 (fun r => ω (r + t)) s = path x 0 ω (s + t) := by
  have h1 : IntervalIntegrable ω volume 0 t := hω_int t ht
  have h2 : IntervalIntegrable ω volume t (s + t) :=
    h1.symm.trans (hω_int (s + t) (by linarith))
  have hshift : (∫ r in (0 : ℝ)..s, ω (r + t)) = ∫ r in t..(s + t), ω r := by
    simp
  unfold path
  rw [hshift, add_assoc, intervalIntegral.integral_add_adjacent_intervals h1 h2]

private lemma intervalIntegrable_ite_of_Icc {n : ℕ} {ω₁ ω₂ : ℝ → E n} {t T : ℝ}
    (ht : 0 ≤ t) (hT : 0 ≤ T)
    (h1 : IntervalIntegrable ω₁ volume 0 t)
    (h2 : IntervalIntegrable ω₂ volume 0 (max (T - t) 0)) :
    IntervalIntegrable (fun s => if s ≤ t then ω₁ s else ω₂ (s - t)) volume 0 T := by
  let ωg : ℝ → E n := fun s => if s ≤ t then ω₁ s else ω₂ (s - t)
  rcases le_or_gt T t with hTt | htT
  · have hsub : IntervalIntegrable ω₁ volume 0 T :=
      h1.mono_set (by rw [uIcc_of_le hT, uIcc_of_le ht]; exact Icc_subset_Icc le_rfl hTt)
    refine hsub.congr (fun s hs => ?_)
    rw [uIoc_of_le hT] at hs
    simp [hs.2.trans hTt]
  · have h_ot : IntervalIntegrable ωg volume 0 t := by
      refine h1.congr fun s hs => ?_
      rw [uIoc_of_le ht] at hs
      simp [ωg, hs.2]
    have h_tT : IntervalIntegrable ωg volume t T := by
      have hmax : max (T - t) 0 = T - t := max_eq_left (by linarith)
      rw [hmax] at h2
      have h2' : IntervalIntegrable (fun s => ω₂ (s - t)) volume t T := by
        simpa [sub_self, add_comm t, add_sub_cancel_right] using h2.comp_sub_right t
      refine h2'.congr fun s hs => ?_
      rw [uIoc_of_le htT.le] at hs
      simp [ωg, not_le.mpr hs.1]
    exact h_ot.trans h_tT

private lemma discountedLagrangianAction_glue {n : ℕ}
    {L : E n → E n → ℝ} {lam : ℝ} {x : E n} {t : ℝ} (ht : 0 ≤ t)
    {ω₁ ω₂ : ℝ → E n}
    (hω₁_int : IntervalIntegrable ω₁ volume 0 t)
    (hL₁_int : IntervalIntegrable
      (fun s => Real.exp (-(lam * s)) * L (path x 0 ω₁ s) (-ω₁ s)) volume 0 t)
    (hω₂ : DiscountedLagrangianAdmissible L lam (path x 0 ω₁ t) ω₂) :
    let ωg : ℝ → E n := fun s => if s ≤ t then ω₁ s else ω₂ (s - t)
    DiscountedLagrangianAdmissible L lam x ωg ∧
      discountedLagrangianAction L lam x ωg =
        (∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) * L (path x 0 ω₁ s) (-ω₁ s)) +
          Real.exp (-(lam * t)) * discountedLagrangianAction L lam (path x 0 ω₁ t) ω₂ := by
  let ωg : ℝ → E n := fun s => if s ≤ t then ω₁ s else ω₂ (s - t)
  have hωg_loc : ∀ T, 0 ≤ T → IntervalIntegrable ωg volume 0 T := fun T hT =>
    intervalIntegrable_ite_of_Icc ht hT hω₁_int (hω₂.1 (max (T - t) 0) (le_max_right _ _))
  have hpath_le : ∀ s, 0 ≤ s → s ≤ t → path x 0 ωg s = path x 0 ω₁ s := by
    intro s hs hst
    unfold path
    congr 1
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr => ?_)
    rw [uIoc_of_le hs] at hr
    simp [ωg, hr.2.trans hst]
  have hpath_gt : ∀ s, t ≤ s → path x 0 ωg s = path (path x 0 ω₁ t) 0 ω₂ (s - t) := by
    intro s hts
    have h1 : IntervalIntegrable ωg volume 0 t := hωg_loc t ht
    have h2 : IntervalIntegrable ωg volume t s := h1.symm.trans (hωg_loc s (ht.trans hts))
    have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have h0t : (∫ r in (0 : ℝ)..t, ωg r) = ∫ r in (0 : ℝ)..t, ω₁ r := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr => ?_)
      rw [uIoc_of_le ht] at hr; simp [ωg, hr.2]
    have h_ts : (∫ r in t..s, ωg r) = ∫ r in (0 : ℝ)..(s - t), ω₂ r := by
      have hcongr : (∫ r in t..s, ωg r) = ∫ r in t..s, ω₂ (r - t) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr => ?_)
        rw [uIoc_of_le hts] at hr
        simp [ωg, not_le.mpr hr.1]
      rw [hcongr]; simp
    unfold path
    rw [← hadj, ← add_assoc, ← h0t, ← h_ts]
  let g : ℝ → ℝ := fun s => Real.exp (-(lam * s)) * L (path x 0 ωg s) (-ωg s)
  let g₁ : ℝ → ℝ := fun s => Real.exp (-(lam * s)) * L (path x 0 ω₁ s) (-ω₁ s)
  let g₂ : ℝ → ℝ := fun s => Real.exp (-(lam * s)) * L (path (path x 0 ω₁ t) 0 ω₂ s) (-ω₂ s)
  have hg_Ioc : IntegrableOn g (Set.Ioc 0 t) volume := by
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hL₁_int).congr_fun
      (fun s hs => ?_) measurableSet_Ioc
    dsimp only [g, g₁]
    rw [hpath_le s hs.1.le hs.2]
    simp [ωg, hs.2]
  have hg_Ioi_t : IntegrableOn g (Set.Ioi t) volume := by
    have h2s : IntegrableOn (fun s => Real.exp (-(lam * t)) * g₂ (s - t)) (Set.Ioi t) volume :=
      (integrableOn_Ioi_shift_sub hω₂.2).const_mul (Real.exp (-(lam * t)))
    refine h2s.congr_fun (fun s hs => ?_) measurableSet_Ioi
    have hts : t < s := Set.mem_Ioi.mp hs
    dsimp only [g, g₂]
    rw [hpath_gt s hts.le]
    have hexp : Real.exp (-(lam * s)) = Real.exp (-(lam * t)) * Real.exp (-(lam * (s - t))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, mul_assoc]
    simp [ωg, not_le.mpr hts]
  have hg_Ioi : IntegrableOn g (Set.Ioi 0) volume := by
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 t ∪ Set.Ioi t := (Set.Ioc_union_Ioi_eq_Ioi ht).symm
    rw [hsplit]
    exact hg_Ioc.union hg_Ioi_t
  refine ⟨⟨hωg_loc, hg_Ioi⟩, ?_⟩
  change (∫ s in Set.Ioi 0, g s) = _
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 t ∪ Set.Ioi t := (Set.Ioc_union_Ioi_eq_Ioi ht).symm
  rw [hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hg_Ioc hg_Ioi_t]
  have hpart1 : (∫ s in Set.Ioc 0 t, g s) = ∫ s in (0 : ℝ)..t, g₁ s := by
    rw [← intervalIntegral.integral_of_le ht]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => ?_)
    rw [uIoc_of_le ht] at hs
    dsimp only [g, g₁]
    rw [hpath_le s hs.1.le hs.2]
    simp [ωg, hs.2]
  have hpart2 : (∫ s in Set.Ioi t, g s) =
      Real.exp (-(lam * t)) * ∫ s in Set.Ioi 0, g₂ s := by
    rw [setIntegral_Ioi_shift_right t, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs_pos : 0 < s := Set.mem_Ioi.mp hs
    dsimp only [g, g₂]
    rw [hpath_gt (s + t) (by linarith)]
    have hexp : Real.exp (-(lam * (s + t))) = Real.exp (-(lam * t)) * Real.exp (-(lam * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hnot : ¬ s + t ≤ t := by linarith
    simp [ωg, hnot, hexp, mul_assoc]
  rw [hpart1, hpart2]
  rfl

/-! ### Non-vacuity and basic bounds (Item 1) -/

/-- The constant zero velocity `0` is `DiscountedLagrangianAdmissible` for every `L`, `lam > 0`,
and starting point `x` (used to show nonemptiness of the action set; no printed source). -/
theorem discountedLagrangianAdmissible_zero {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) :
    DiscountedLagrangianAdmissible L lam x 0 := by
  refine ⟨fun T _ => intervalIntegrable_const, ?_⟩
  have hpath0 : ∀ s, path x 0 (0 : ℝ → E n) s = x := fun s => by simp [path]
  simp only [hpath0, Pi.zero_apply, neg_zero]
  exact (integrableOn_exp_neg_mul_Ioi hlam).1.mul_const (L x 0)

/-- When `0 < lam` and `cL ≤ L`, every admissible velocity `ω` has action at least `cL / lam`
(no printed source). -/
theorem discountedLagrangianAction_ge {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam cL : ℝ} (hlam : 0 < lam) (hL_lb : ∀ z v, cL ≤ L z v)
    {x : EuclideanSpace ℝ (Fin n)} {ω : ℝ → EuclideanSpace ℝ (Fin n)}
    (hω : DiscountedLagrangianAdmissible L lam x ω) :
    cL / lam ≤ discountedLagrangianAction L lam x ω := by
  have hexp := integrableOn_exp_neg_mul_Ioi hlam
  have hdom : IntegrableOn (fun s : ℝ => cL * Real.exp (-(lam * s))) (Set.Ioi 0) volume :=
    hexp.1.const_mul cL
  have hle : (∫ s in Set.Ioi (0 : ℝ), cL * Real.exp (-(lam * s))) ≤
      discountedLagrangianAction L lam x ω := by
    refine setIntegral_mono_on hdom hω.2 measurableSet_Ioi fun s _ => ?_
    rw [mul_comm cL]
    exact mul_le_mul_of_nonneg_left (hL_lb (path x 0 ω s) (-ω s)) (Real.exp_pos _).le
  have hval : (∫ s in Set.Ioi (0 : ℝ), cL * Real.exp (-(lam * s))) = cL / lam := by
    rw [integral_const_mul, hexp.2]; ring
  linarith

/-- Under `0 < lam` and `cL ≤ L`, the admissible discounted action set is bounded below by
`cL / lam`, so `discountedLagrangianValue` is a genuine infimum rather than a junk `sInf`
(no printed source). -/
theorem discountedLagrangianValue_bddBelow {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam cL : ℝ} (hlam : 0 < lam) (hL_lb : ∀ z v, cL ≤ L z v)
    (x : EuclideanSpace ℝ (Fin n)) :
    BddBelow {r : ℝ | ∃ ω, DiscountedLagrangianAdmissible L lam x ω ∧
      r = discountedLagrangianAction L lam x ω} := by
  refine ⟨cL / lam, ?_⟩
  rintro r ⟨ω, hω, rfl⟩
  exact discountedLagrangianAction_ge hlam hL_lb hω

/-- For `0 < lam`, `cL ≤ L`, and any admissible `ω`,
`discountedLagrangianValue L lam x ≤ discountedLagrangianAction L lam x ω` (no printed source). -/
theorem discountedLagrangianValue_le_action {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam cL : ℝ} (hlam : 0 < lam) (hL_lb : ∀ z v, cL ≤ L z v)
    {x : EuclideanSpace ℝ (Fin n)} {ω : ℝ → EuclideanSpace ℝ (Fin n)}
    (hω : DiscountedLagrangianAdmissible L lam x ω) :
    discountedLagrangianValue L lam x ≤ discountedLagrangianAction L lam x ω :=
  csInf_le (discountedLagrangianValue_bddBelow hlam hL_lb x) ⟨ω, hω, rfl⟩

/-- Uniform bounds on the discounted Lagrangian value function: under `0 < lam`, `cL ≤ L z v`,
and `L z 0 ≤ M`, `cL / lam ≤ discountedLagrangianValue L lam x ≤ M / lam` (no printed source). -/
theorem discountedLagrangianValue_bounds {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam cL M : ℝ} (hlam : 0 < lam)
    (hL_lb : ∀ z v, cL ≤ L z v) (hL0 : ∀ z, L z 0 ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    cL / lam ≤ discountedLagrangianValue L lam x ∧
      discountedLagrangianValue L lam x ≤ M / lam := by
  have hne : {r : ℝ | ∃ ω, DiscountedLagrangianAdmissible L lam x ω ∧
      r = discountedLagrangianAction L lam x ω}.Nonempty :=
    ⟨_, 0, discountedLagrangianAdmissible_zero L hlam x, rfl⟩
  constructor
  · exact le_csInf hne fun r ⟨ω, hω, hr⟩ => hr ▸ discountedLagrangianAction_ge hlam hL_lb hω
  · have hle := discountedLagrangianValue_le_action hlam hL_lb
      (discountedLagrangianAdmissible_zero L hlam x)
    have hact0 : discountedLagrangianAction L lam x 0 = L x 0 / lam := by
      dsimp only [discountedLagrangianAction]
      have hpath0 : ∀ s, path x 0 (0 : ℝ → E n) s = x := fun s => by simp [path]
      simp only [hpath0, Pi.zero_apply, neg_zero]
      rw [MeasureTheory.integral_mul_const (L x 0) (fun s => Real.exp (-(lam * s))),
        (integrableOn_exp_neg_mul_Ioi hlam).2]
      ring
    rw [hact0] at hle
    exact hle.trans (div_le_div_of_nonneg_right (hL0 x) hlam.le)

/-! ### Dynamic Programming Principle (Item 2: Lagrangian form of Tran Theorem 2.6) -/

/-- Splitting an admissible velocity `ω` at `t ≥ 0` preserves admissibility for the shifted
velocity `s ↦ ω (s + t)` from `path x 0 ω t`, and splits `discountedLagrangianAction` into the
integral on `[0, t]` plus `e^{-λ t}` times the shifted action
(Tran, *Hamilton–Jacobi Equations: Theory and Applications*, proof of Theorem 2.6,
`chapter2-HJ.tex`, lines 230–252). -/
theorem discountedLagrangianAction_split {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t)
    {ω : ℝ → EuclideanSpace ℝ (Fin n)} (hω : DiscountedLagrangianAdmissible L lam x ω) :
    DiscountedLagrangianAdmissible L lam (path x 0 ω t) (fun s => ω (s + t)) ∧
      discountedLagrangianAction L lam x ω =
        (∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) * L (path x 0 ω s) (-ω s)) +
          Real.exp (-(lam * t)) *
            discountedLagrangianAction L lam (path x 0 ω t) (fun s => ω (s + t)) := by
  let g : ℝ → ℝ := fun s => Real.exp (-(lam * s)) * L (path x 0 ω s) (-ω s)
  have hω_shift_loc : ∀ T, 0 ≤ T → IntervalIntegrable (fun s => ω (s + t)) volume 0 T := by
    intro T hT
    have hts : IntervalIntegrable ω volume t (T + t) :=
      (hω.1 t ht).symm.trans (hω.1 (T + t) (by linarith))
    simpa using hts.comp_add_right t
  have hshift_Ioi : IntegrableOn (fun s => g (s + t)) (Set.Ioi 0) volume :=
    integrableOn_Ioi_shift_right (hω.2.mono_set (Set.Ioi_subset_Ioi ht))
  have hg_shift_eq : ∀ s ∈ Set.Ioi (0 : ℝ),
      Real.exp (-(lam * s)) *
          L (path (path x 0 ω t) 0 (fun r => ω (r + t)) s) (-ω (s + t)) =
        Real.exp (lam * t) * g (s + t) := by
    intro s hs
    have hs0 : (0 : ℝ) ≤ s := (Set.mem_Ioi.mp hs).le
    rw [path_shift x hω.1 ht hs0]
    dsimp only [g]
    have hexp : Real.exp (-(lam * s)) = Real.exp (lam * t) * Real.exp (-(lam * (s + t))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, mul_assoc]
  have hL_shift_Ioi : IntegrableOn
      (fun s => Real.exp (-(lam * s)) *
        L (path (path x 0 ω t) 0 (fun r => ω (r + t)) s) (-ω (s + t)))
      (Set.Ioi 0) volume := by
    have hm : IntegrableOn (fun s => Real.exp (lam * t) * g (s + t)) (Set.Ioi 0) volume :=
      hshift_Ioi.const_mul (Real.exp (lam * t))
    exact hm.congr_fun (fun s hs => (hg_shift_eq s hs).symm) measurableSet_Ioi
  refine ⟨⟨hω_shift_loc, hL_shift_Ioi⟩, ?_⟩
  have hg_Ioc : IntegrableOn g (Set.Ioc 0 t) volume :=
    hω.2.mono_set Set.Ioc_subset_Ioi_self
  have hg_Ioi_t : IntegrableOn g (Set.Ioi t) volume :=
    hω.2.mono_set (Set.Ioi_subset_Ioi ht)
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 t ∪ Set.Ioi t := (Set.Ioc_union_Ioi_eq_Ioi ht).symm
  have h1 : discountedLagrangianAction L lam x ω =
      (∫ s in Set.Ioc 0 t, g s) + ∫ s in Set.Ioi t, g s := by
    dsimp only [discountedLagrangianAction]
    rw [hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hg_Ioc hg_Ioi_t]
  have h2 : (∫ s in Set.Ioc 0 t, g s) = ∫ s in (0 : ℝ)..t, g s :=
    (intervalIntegral.integral_of_le ht).symm
  have h3 : (∫ s in Set.Ioi t, g s) = Real.exp (-(lam * t)) *
      discountedLagrangianAction L lam (path x 0 ω t) (fun s => ω (s + t)) := by
    rw [setIntegral_Ioi_shift_right t]
    dsimp only [discountedLagrangianAction]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [hg_shift_eq s hs, ← mul_assoc, ← Real.exp_add]
    simp
  rw [h1, h2, h3]

/-- Upper half of the discounted Lagrangian DPP for any finite-time `L¹` velocity segment `ω₁` on
`[0, t]` with integrable discounted Lagrangian on `0..t`: gluing an `ε`-optimal tail gives
`u(x) ≤ ∫₀ᵗ e^{-λ s} L(γ₁(s), -ω₁(s)) ds + e^{-λ t} u(γ₁(t))`
(Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 2.6 proof lines 256–300). -/
theorem discountedLagrangianValue_le_segment {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam cL : ℝ} (hlam : 0 < lam) (hL_lb : ∀ z v, cL ≤ L z v)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t)
    {ω₁ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hω₁_int : IntervalIntegrable ω₁ volume 0 t)
    (hL₁_int : IntervalIntegrable
      (fun s => Real.exp (-(lam * s)) * L (path x 0 ω₁ s) (-ω₁ s)) volume 0 t) :
    discountedLagrangianValue L lam x ≤
      (∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) * L (path x 0 ω₁ s) (-ω₁ s)) +
        Real.exp (-(lam * t)) * discountedLagrangianValue L lam (path x 0 ω₁ t) := by
  have hexp_pos : 0 < Real.exp (-(lam * t)) := Real.exp_pos _
  suffices hε : ∀ ε > 0, discountedLagrangianValue L lam x - Real.exp (-(lam * t)) * ε ≤
      (∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) * L (path x 0 ω₁ s) (-ω₁ s)) +
        Real.exp (-(lam * t)) * discountedLagrangianValue L lam (path x 0 ω₁ t) by
    by_contra hlt
    push Not at hlt
    let rhs := (∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) * L (path x 0 ω₁ s) (-ω₁ s)) +
      Real.exp (-(lam * t)) * discountedLagrangianValue L lam (path x 0 ω₁ t)
    let ε := (discountedLagrangianValue L lam x - rhs) / (2 * Real.exp (-(lam * t)))
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
    have h1 := hε ε hε_pos
    have h2 : Real.exp (-(lam * t)) * ε = (discountedLagrangianValue L lam x - rhs) / 2 := by
      dsimp only [ε]; field_simp [hexp_pos.ne']
    linarith
  intro ε hε
  have hne : {r : ℝ | ∃ ω₂, DiscountedLagrangianAdmissible L lam (path x 0 ω₁ t) ω₂ ∧
      r = discountedLagrangianAction L lam (path x 0 ω₁ t) ω₂}.Nonempty :=
    ⟨_, 0, discountedLagrangianAdmissible_zero L hlam (path x 0 ω₁ t), rfl⟩
  obtain ⟨_, ⟨ω₂, hω₂, rfl⟩, hnear⟩ := exists_lt_of_csInf_lt hne
    (lt_add_of_pos_right (discountedLagrangianValue L lam (path x 0 ω₁ t)) hε)
  obtain ⟨hglue_adm, hglue_eq⟩ := discountedLagrangianAction_glue ht hω₁_int hL₁_int hω₂
  have hle := (discountedLagrangianValue_le_action hlam hL_lb hglue_adm).trans_eq hglue_eq
  nlinarith

/-- **Dynamic Programming Principle (Lagrangian form)** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, Theorem 2.6, label `DPP`, `chapter2-HJ.tex`, lines 222–228; proof lines
230–301): for `λ > 0`, `cL ≤ L`, `x ∈ ℝⁿ`, and `0 ≤ t`,
`u(x) = inf_ω (∫₀ᵗ e^{-λ s} L(path x 0 ω s, -ω s) ds + e^{-λ t} u(path x 0 ω t))`. -/
theorem discountedLagrangianValue_dpp {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam cL : ℝ} (hlam : 0 < lam) (hL_lb : ∀ z v, cL ≤ L z v)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    discountedLagrangianValue L lam x =
      sInf {r : ℝ | ∃ ω, DiscountedLagrangianAdmissible L lam x ω ∧
        r = (∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) * L (path x 0 ω s) (-ω s)) +
          Real.exp (-(lam * t)) * discountedLagrangianValue L lam (path x 0 ω t)} := by
  let S_rhs : Set ℝ := {r : ℝ | ∃ ω, DiscountedLagrangianAdmissible L lam x ω ∧
    r = (∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) * L (path x 0 ω s) (-ω s)) +
      Real.exp (-(lam * t)) * discountedLagrangianValue L lam (path x 0 ω t)}
  have hne_rhs : S_rhs.Nonempty := ⟨_, 0, discountedLagrangianAdmissible_zero L hlam x, rfl⟩
  have hbdd_rhs : BddBelow S_rhs := by
    refine ⟨cL / lam, ?_⟩
    rintro r ⟨ω, hω, rfl⟩
    have hL_int : IntervalIntegrable
        (fun s => Real.exp (-(lam * s)) * L (path x 0 ω s) (-ω s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
        (hω.2.mono_set Set.Ioc_subset_Ioi_self)
    have hexp_int : IntervalIntegrable (fun s : ℝ => cL * Real.exp (-(lam * s))) volume 0 t :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).intervalIntegrable 0 t
        |>.const_mul cL
    have h1 : cL * ((1 - Real.exp (-(lam * t))) / lam) ≤
        ∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) * L (path x 0 ω s) (-ω s) := by
      have hm := intervalIntegral.integral_mono_on ht hexp_int hL_int fun s _ => by
        rw [mul_comm cL]
        exact mul_le_mul_of_nonneg_left (hL_lb (path x 0 ω s) (-ω s)) (Real.exp_pos _).le
      rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul_zero_to hlam t] at hm
      exact hm
    have h2 : cL / lam ≤ discountedLagrangianValue L lam (path x 0 ω t) := by
      have hne_t : {r : ℝ | ∃ ω', DiscountedLagrangianAdmissible L lam (path x 0 ω t) ω' ∧
          r = discountedLagrangianAction L lam (path x 0 ω t) ω'}.Nonempty :=
        ⟨_, 0, discountedLagrangianAdmissible_zero L hlam _, rfl⟩
      exact le_csInf hne_t fun _ ⟨ω', hω', hr⟩ => hr ▸ discountedLagrangianAction_ge hlam hL_lb hω'
    have h3 : Real.exp (-(lam * t)) * (cL / lam) ≤
        Real.exp (-(lam * t)) * discountedLagrangianValue L lam (path x 0 ω t) :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    have hid : cL * ((1 - Real.exp (-(lam * t))) / lam) + Real.exp (-(lam * t)) * (cL / lam) =
        cL / lam := by ring
    linarith
  apply le_antisymm
  · refine le_csInf hne_rhs ?_
    rintro _ ⟨ω, hω, rfl⟩
    have hL_int : IntervalIntegrable
        (fun s => Real.exp (-(lam * s)) * L (path x 0 ω s) (-ω s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
        (hω.2.mono_set Set.Ioc_subset_Ioi_self)
    exact discountedLagrangianValue_le_segment hlam hL_lb x ht (hω.1 t ht) hL_int
  · have hne_lhs : {r : ℝ | ∃ ω, DiscountedLagrangianAdmissible L lam x ω ∧
        r = discountedLagrangianAction L lam x ω}.Nonempty :=
      ⟨_, 0, discountedLagrangianAdmissible_zero L hlam x, rfl⟩
    refine le_csInf hne_lhs ?_
    rintro _ ⟨ω, hω, rfl⟩
    obtain ⟨hω_shift, hsplit⟩ := discountedLagrangianAction_split ht hω
    have hle_t := discountedLagrangianValue_le_action hlam hL_lb hω_shift
    have hrhs_le : sInf S_rhs ≤
        (∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) * L (path x 0 ω s) (-ω s)) +
          Real.exp (-(lam * t)) * discountedLagrangianValue L lam (path x 0 ω t) :=
      csInf_le hbdd_rhs ⟨ω, hω, rfl⟩
    nlinarith [Real.exp_pos (-(lam * t))]

/-! ### Boundedness and Lipschitz regularity (Item 3, analogue of Theorem 2.9) -/

/-- Uniform bound for the discounted Lagrangian value function when `L = lagrangianOfHamiltonian H`
(no printed source). -/
theorem exists_abs_le_discountedLagrangianValue {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    ∃ C : ℝ, ∀ x, |discountedLagrangianValue (lagrangianOfHamiltonian H) lam x| ≤ C := by
  obtain ⟨cL, hL_lb⟩ := lagrangianOfHamiltonian_lower_bound hH_bdd hH_conv hH_sup
  obtain ⟨M₀, hM₀⟩ := lagrangianOfHamiltonian_bounded_on_ball hH_bdd hH_conv hH_sup zero_lt_one
  have hL0 : ∀ z, lagrangianOfHamiltonian H z 0 ≤ M₀ := fun z =>
    (abs_le.mp (hM₀ z 0 (by simp))).2
  refine ⟨max |cL / lam| |M₀ / lam|, fun x => ?_⟩
  have hbd := discountedLagrangianValue_bounds hlam hL_lb hL0 x
  exact abs_le.mpr
    ⟨by linarith [neg_abs_le (cL / lam), le_max_left |cL / lam| |M₀ / lam|],
     by linarith [le_abs_self (M₀ / lam), le_max_right |cL / lam| |M₀ / lam|]⟩

/-- Global Lipschitz continuity of the discounted Lagrangian value function for
`L = lagrangianOfHamiltonian H` (project analogue of Tran Theorem 2.9, no printed source):
using constant velocity `(y - x) / ‖x - y‖` of unit speed on `[0, ‖x - y‖]` and the upper half of
the DPP (`discountedLagrangianValue_le_segment`). -/
theorem exists_lipschitzWith_discountedLagrangianValue {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    ∃ K : NNReal,
      LipschitzWith K (discountedLagrangianValue (lagrangianOfHamiltonian H) lam) := by
  let L := lagrangianOfHamiltonian H
  let u := discountedLagrangianValue L lam
  obtain ⟨cL, hL_lb⟩ := lagrangianOfHamiltonian_lower_bound hH_bdd hH_conv hH_sup
  obtain ⟨M₁, hM₁⟩ := lagrangianOfHamiltonian_bounded_on_ball hH_bdd hH_conv hH_sup two_pos
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg (L 0 0)).trans (hM₁ 0 0 (by simp))
  have hL_cont : Continuous (Function.uncurry L) :=
    continuous_of_uniformContinuousOn_balls fun R hR =>
      lagrangianOfHamiltonian_uniformContinuousOn_ball hH_bdd hH_uc hH_conv hH_sup hR
  obtain ⟨C, hC⟩ := exists_abs_le_discountedLagrangianValue hlam hH_bdd hH_conv hH_sup
  have hC_nn : 0 ≤ C := (abs_nonneg (u 0)).trans (hC 0)
  let K0 : ℝ := M₁ + lam * C
  have hK0_nn : 0 ≤ K0 := by positivity
  refine ⟨K0.toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal K0 hK0_nn]
  have hstep : ∀ a b : E n, u a - u b ≤ K0 * ‖a - b‖ := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · let δ : ℝ := ‖a - b‖
      have hδ_pos : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
      let v : E n := δ⁻¹ • (b - a)
      have hv_norm : ‖v‖ = 1 := by
        dsimp only [v]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ_pos), norm_sub_rev]
        exact inv_mul_cancel₀ hδ_pos.ne'
      have hnv_lt : ‖-v‖ < 2 := by rw [norm_neg, hv_norm]; norm_num
      let ω₁ : ℝ → E n := fun _ => v
      have hpath_end : path a 0 ω₁ δ = b := by
        simp only [path, ω₁, intervalIntegral.integral_const, sub_zero, v, smul_smul,
          mul_inv_cancel₀ hδ_pos.ne', one_smul, add_sub_cancel]
      let g₁ : ℝ → ℝ := fun s =>
        Real.exp (-(lam * s)) * Function.uncurry L (path a 0 ω₁ s, -v)
      have hg₁_eq : ∀ s, Real.exp (-(lam * s)) * L (path a 0 ω₁ s) (-ω₁ s) = g₁ s :=
        fun _ => rfl
      have hL_cont_s : Continuous g₁ := by
        have hpath_cont : Continuous (path a 0 ω₁) := by
          have : path a 0 ω₁ = fun s => a + s • v := funext fun s => by simp [path, ω₁]
          rw [this]; exact continuous_const.add (continuous_id.smul continuous_const)
        exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
          (hL_cont.comp (hpath_cont.prodMk continuous_const))
      have hdpp_le := discountedLagrangianValue_le_segment hlam hL_lb a hδ_pos.le
        intervalIntegrable_const
            ((hL_cont_s.intervalIntegrable 0 δ).congr fun s _ => (hg₁_eq s).symm)
      rw [hpath_end] at hdpp_le
      have hint_ub : (∫ s in (0 : ℝ)..δ, Real.exp (-(lam * s)) * L (path a 0 ω₁ s) (-ω₁ s)) ≤
          M₁ * δ := by
        have hM₁_int : IntervalIntegrable (fun _ : ℝ => M₁) volume 0 δ := intervalIntegrable_const
        have hm := intervalIntegral.integral_mono_on hδ_pos.le
          ((hL_cont_s.intervalIntegrable 0 δ).congr fun s _ => (hg₁_eq s).symm)
          hM₁_int fun s hs => by
          have hexp_le : Real.exp (-(lam * s)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
          have hL_le : L (path a 0 ω₁ s) (-ω₁ s) ≤ M₁ :=
            (abs_le.mp (hM₁ (path a 0 ω₁ s) (-v) hnv_lt)).2
          nlinarith [Real.exp_pos (-(lam * s)), hM₁_nn]
        simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hm
      have hexp_diff : 1 - Real.exp (-(lam * δ)) ≤ lam * δ := by
        linarith [Real.add_one_le_exp (-(lam * δ))]
      have hub_diff : (Real.exp (-(lam * δ)) - 1) * u b ≤ lam * C * δ := by
        have hnonneg : 0 ≤ 1 - Real.exp (-(lam * δ)) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
        have hub_abs : |u b| ≤ C := hC b
        have hub_lb : -u b ≤ C := (neg_le.mp (abs_le.mp hub_abs).1)
        calc (Real.exp (-(lam * δ)) - 1) * u b = (1 - Real.exp (-(lam * δ))) * (-u b) := by ring
          _ ≤ (1 - Real.exp (-(lam * δ))) * C := mul_le_mul_of_nonneg_left hub_lb hnonneg
          _ ≤ (lam * δ) * C := mul_le_mul_of_nonneg_right hexp_diff hC_nn
          _ = lam * C * δ := by ring
      have hu_diff : u a - u b ≤
          (∫ s in (0 : ℝ)..δ, Real.exp (-(lam * s)) * L (path a 0 ω₁ s) (-ω₁ s)) +
            (Real.exp (-(lam * δ)) - 1) * u b := by
        change discountedLagrangianValue L lam a - u b ≤ _; dsimp only [u] at *; linarith
      have : K0 * ‖a - b‖ = M₁ * δ + lam * C * δ := by dsimp only [K0, δ]; ring
      linarith
  have hyx := hstep y x
  rw [norm_sub_rev y x] at hyx
  exact abs_le.mpr ⟨by linarith [hyx], hstep x y⟩

end PDEBase.Control
