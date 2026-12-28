/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.ControlledODE

/-!
# Existence of the trajectory of a measurable control

In Section 2.1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter2-HJ.tex`, lines 44–73, the ODE labelled `Lec13ODE`), the book asserts that for every
measurable control `v` and every initial point `x` the controlled ODE has a unique solution on
`[0, ∞)`, in the integral form displayed at line 71. The book gives no proof. Uniqueness is
`PDEBase.Control.controlledODE_unique`; this file proves existence, by Picard iteration.

Mathlib's Picard–Lindelöf theorem (`Mathlib/Analysis/ODE/PicardLindelof.lean`) is not usable here:
its structure `IsPicardLindelof` requires the vector field to be continuous in time, which a
merely measurable control does not give.

## Proof used

Picard iteration. Let `P y t = x + ∫₀ᵗ b (y s, v s) ds`. The iterates `yₖ = Pᵏ (const x)` are
continuous on `[0, ∞)`, and `‖yₖ₊₁ t - yₖ t‖ ≤ (C t)^(k+1) / (k+1)!`, so `yₖ t` converges for every
`t ≥ 0` to a limit `y t`. The limit is `C`-Lipschitz, hence continuous on `[0, ∞)`, and passing to
the limit in `yₖ₊₁ = P yₖ` by dominated convergence (the integrand is bounded by `C`) gives
`y = P y`.

## Main results

* `controlledODE_exists`: existence of a continuous solution on `[0, ∞)` of the integral equation.
* `controlledODE_exists_unique_lipschitz`: existence, uniqueness among continuous solutions, and
  the Lipschitz bound in time, packaged together.
-/

open MeasureTheory Set Filter
open scoped Topology Nat

namespace PDEBase.Control

/-- The Picard map `y ↦ (t ↦ x + ∫₀ᵗ b (y τ, v τ) dτ)` of the controlled ODE of Tran,
Section 2.1 (`chapter2-HJ.tex`, lines 44–73). Auxiliary for the existence proof. -/
private noncomputable def picard {n : ℕ} {V : Type*}
    (b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)) (v : ℝ → V)
    (x : EuclideanSpace ℝ (Fin n)) (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    ℝ → EuclideanSpace ℝ (Fin n) :=
  fun t => x + ∫ τ in (0 : ℝ)..t, b (y τ) (v τ)

section Existence

variable {n : ℕ} {V : Type*} [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
  {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)} {C : ℝ}
  {v : ℝ → V} {x : EuclideanSpace ℝ (Fin n)}

private lemma picard_lip (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C) (hv : Measurable v)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy : ContinuousOn y (Set.Ici 0))
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ‖picard b v x y t - picard b v x y s‖ ≤ C * |t - s| := by
  have hi := fun r (hr : 0 ≤ r) => intervalIntegrable_controlled_rhs hb_cont hb_bound hv hy hr
  have h : picard b v x y t - picard b v x y s = ∫ τ in s..t, b (y τ) (v τ) := by
    unfold picard
    rw [add_sub_add_left_eq_sub]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hi s hs) ((hi s hs).symm.trans (hi t ht))
    exact (eq_sub_of_add_eq' hadj).symm
  rw [h]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ => hb_bound (y τ) (v τ)

private lemma continuousOn_of_lip {f : ℝ → EuclideanSpace ℝ (Fin n)} (hC : 0 ≤ C)
    (h : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ‖f t - f s‖ ≤ C * |t - s|) :
    ContinuousOn f (Set.Ici 0) := by
  have : LipschitzOnWith C.toNNReal f (Set.Ici 0) :=
    LipschitzOnWith.of_dist_le_mul fun t ht s hs => by
      simpa [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hC] using h t s ht hs
  exact this.continuousOn

private lemma picard_dist_le (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C) (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    (hv : Measurable v)
    {y z : ℝ → EuclideanSpace ℝ (Fin n)} (hy : ContinuousOn y (Set.Ici 0))
    (hz : ContinuousOn z (Set.Ici 0)) {A : ℝ} {k : ℕ}
    (h : ∀ s : ℝ, 0 ≤ s → ‖y s - z s‖ ≤ A * (C * s) ^ k / (k !))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖picard b v x y t - picard b v x z t‖ ≤ A * (C * t) ^ (k + 1) / ((k + 1) !) := by
  have hiy := intervalIntegrable_controlled_rhs hb_cont hb_bound hv hy ht
  have hiz := intervalIntegrable_controlled_rhs hb_cont hb_bound hv hz ht
  have hdiff : picard b v x y t - picard b v x z t =
      ∫ τ in (0 : ℝ)..t, (b (y τ) (v τ) - b (z τ) (v τ)) := by
    unfold picard
    rw [intervalIntegral.integral_sub hiy hiz]
    abel
  have hint : IntervalIntegrable (fun τ => ‖b (y τ) (v τ) - b (z τ) (v τ)‖)
      MeasureTheory.volume 0 t := (hiy.sub hiz).norm
  have hpoly : Continuous fun s : ℝ => C * (A * (C * s) ^ k / (k !)) := by fun_prop
  have hmono : (∫ τ in (0 : ℝ)..t, ‖b (y τ) (v τ) - b (z τ) (v τ)‖) ≤
      ∫ τ in (0 : ℝ)..t, C * (A * (C * τ) ^ k / (k !)) := by
    refine intervalIntegral.integral_mono_on ht hint (hpoly.intervalIntegrable _ _) ?_
    intro τ hτ
    calc ‖b (y τ) (v τ) - b (z τ) (v τ)‖ ≤ C * ‖y τ - z τ‖ := hb_lip _ _ _
      _ ≤ C * (A * (C * τ) ^ k / (k !)) := by
        have hC : 0 ≤ C := (norm_nonneg _).trans (hb_bound 0 (v 0))
        exact mul_le_mul_of_nonneg_left (h τ hτ.1) hC
  have hcalc : (∫ τ in (0 : ℝ)..t, C * (A * (C * τ) ^ k / (k !))) =
      A * (C * t) ^ (k + 1) / ((k + 1) !) := by
    have hfun : (fun τ : ℝ => C * (A * (C * τ) ^ k / (k !))) =
        fun τ => (C * A * C ^ k / (k !)) * τ ^ k := by
      funext τ; rw [mul_pow]; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
    have hk : ((k ! : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [hdiff]
  exact (intervalIntegral.norm_integral_le_integral_norm ht).trans (hmono.trans hcalc.le)

/-- Existence for the controlled ODE of Tran, Section 2.1 (`chapter2-HJ.tex`, lines 44–73, the
equation `Lec13ODE` and the solution notion at line 71): if `b` is continuous, bounded by `C` and
`C`-Lipschitz in the space variable uniformly in the control, `V` is a compact metric space and
`v : ℝ → V` is measurable, then for every `x` there is a curve `y`, continuous on `[0, ∞)`, with
`y t = x + ∫₀ᵗ b (y s, v s) ds` for all `t ≥ 0`.

The hypotheses are exactly those of `controlledODE_unique` (a single constant `C` for the bound and
the Lipschitz constant, as in the book), so together the two give the book's "unique solution".
The book states the control on `[0, ∞)`; here it is a measurable `v : ℝ → V`, of which only the
restriction to `[0, ∞)` matters. The book gives no proof; this one is Picard iteration. -/
theorem controlledODE_exists
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    (hv : Measurable v) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn y (Set.Ici 0) ∧
      ∀ t, 0 ≤ t → y t = x + ∫ τ in (0 : ℝ)..t, b (y τ) (v τ) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb_bound 0 (v 0))
  -- the Picard iterates
  set iter : ℕ → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun k => (picard b v x)^[k] (fun _ => x) with hiter
  have iter_zero : iter 0 = fun _ => x := rfl
  have iter_succ : ∀ k, iter (k + 1) = picard b v x (iter k) := fun k =>
    Function.iterate_succ_apply' (picard b v x) k (fun _ => x)
  have iter_cont : ∀ k, ContinuousOn (iter k) (Set.Ici 0) := by
    intro k
    induction k with
    | zero => rw [iter_zero]; exact continuousOn_const
    | succ k ih =>
      rw [iter_succ]
      exact continuousOn_of_lip hC fun t s ht hs => picard_lip hb_cont hb_bound hv ih ht hs
  have iter_lip' : ∀ (k : ℕ) (t s : ℝ), 0 ≤ t → 0 ≤ s → ‖iter k t - iter k s‖ ≤ C * |t - s| := by
    intro k t s ht hs
    cases k with
    | zero => rw [iter_zero]; simp only [sub_self, norm_zero]; positivity
    | succ k => rw [iter_succ]; exact picard_lip hb_cont hb_bound hv (iter_cont k) ht hs
  -- the increments
  have iter_diff : ∀ (k : ℕ) (s : ℝ), 0 ≤ s →
      ‖iter (k + 1) s - iter k s‖ ≤ (C * s) ^ (k + 1) / ((k + 1) !) := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have h := picard_lip (x := x) (v := v) hb_cont hb_bound hv
        (continuousOn_const (c := x) (s := Set.Ici (0 : ℝ))) hs le_rfl
      rw [iter_succ, iter_zero]
      simp only [picard, intervalIntegral.integral_same, add_zero, sub_zero] at h ⊢
      simpa [abs_of_nonneg hs] using h
    | succ k ih =>
      intro s hs
      have e1 : iter (k + 1 + 1) s = picard b v x (iter (k + 1)) s := by rw [iter_succ (k + 1)]
      have e2 : iter (k + 1) s = picard b v x (iter k) s := by rw [iter_succ k]
      rw [e1]
      conv_lhs => arg 1; arg 2; rw [e2]
      have := picard_dist_le (x := x) hb_cont hb_bound hb_lip hv (iter_cont (k + 1))
        (iter_cont k) (A := 1) (k := k + 1) (fun r hr => by simpa using ih r hr) hs
      simpa using this
  -- the limit
  have hsum : ∀ t : ℝ, 0 ≤ t → Summable fun k : ℕ => iter (k + 1) t - iter k t := by
    intro t ht
    have hg : Summable fun k : ℕ => (C * t) ^ (k + 1) / ((k + 1) !) :=
      (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (C * t))
    exact Summable.of_norm_bounded hg fun k => iter_diff k t ht
  set y : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t => x + ∑' k : ℕ, (iter (k + 1) t - iter k t) with hy
  have hT : ∀ t : ℝ, 0 ≤ t → Tendsto (fun N => iter N t) atTop (𝓝 (y t)) := by
    intro t ht
    have h1 := (hsum t ht).hasSum.tendsto_sum_nat
    have h2 := (tendsto_const_nhds (x := x)).add h1
    refine h2.congr fun N => ?_
    rw [Finset.sum_range_sub (fun k => iter k t) N, iter_zero]
    abel
  have hy_lip : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ‖y t - y s‖ ≤ C * |t - s| := by
    intro t s ht hs
    exact le_of_tendsto' (((hT t ht).sub (hT s hs)).norm) fun N => iter_lip' N t s ht hs
  have hy_cont : ContinuousOn y (Set.Ici 0) := continuousOn_of_lip hC hy_lip
  refine ⟨y, hy_cont, fun t ht => ?_⟩
  -- pass to the limit in `iter (N + 1) = picard (iter N)`
  have hL : Tendsto (fun N => iter (N + 1) t) atTop (𝓝 (y t)) :=
    (hT t ht).comp (tendsto_add_atTop_nat 1)
  have hdct : Tendsto (fun N => ∫ τ in (0 : ℝ)..t, b (iter N τ) (v τ)) atTop
      (𝓝 (∫ τ in (0 : ℝ)..t, b (y τ) (v τ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => C) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun N =>
        (intervalIntegrable_controlled_rhs hb_cont hb_bound hv (iter_cont N)
          ht).1.aestronglyMeasurable |>.mono_set (by rw [Set.uIoc_of_le ht])
    · exact Eventually.of_forall fun N => Eventually.of_forall fun τ _ => hb_bound _ _
    · refine Eventually.of_forall fun τ hτ => ?_
      rw [Set.uIoc_of_le ht] at hτ
      have hcont : Continuous fun z => b z (v τ) :=
        hb_cont.comp (continuous_id.prodMk continuous_const)
      exact (hcont.tendsto (y τ)).comp (hT τ hτ.1.le)
  have hR : Tendsto (fun N => iter (N + 1) t) atTop (𝓝 (x + ∫ τ in (0 : ℝ)..t, b (y τ) (v τ))) := by
    have := (tendsto_const_nhds (x := x)).add hdct
    refine this.congr fun N => ?_
    rw [iter_succ]; rfl
  exact tendsto_nhds_unique hL hR

/-- Existence, uniqueness and the Lipschitz bound for the controlled ODE of Tran, Section 2.1
(`chapter2-HJ.tex`, lines 44–73, with Lemma 2.2(a) at lines 76–79): under the hypotheses of
`controlledODE_exists`, there is a trajectory `y`, continuous on `[0, ∞)`, solving the integral
equation, which is `C`-Lipschitz in time on `[0, ∞)`, and any curve continuous on `[0, ∞)` that
solves the same integral equation agrees with `y` on `[0, ∞)`. This is the book's "unique
solution" together with Lemma 2.2(a). -/
theorem controlledODE_exists_unique_lipschitz
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    (hv : Measurable v) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn y (Set.Ici 0) ∧
      (∀ t, 0 ≤ t → y t = x + ∫ τ in (0 : ℝ)..t, b (y τ) (v τ)) ∧
      (∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ‖y t - y s‖ ≤ C * |t - s|) ∧
      ∀ z : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn z (Set.Ici 0) →
        (∀ t, 0 ≤ t → z t = x + ∫ τ in (0 : ℝ)..t, b (z τ) (v τ)) →
        ∀ t, 0 ≤ t → z t = y t := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb_bound 0 (v 0))
  obtain ⟨y, hy_cont, hy_eq⟩ := controlledODE_exists hb_cont hb_bound hb_lip hv x
  refine ⟨y, hy_cont, hy_eq, fun t s ht hs => ?_, fun z hz hz_eq t ht => ?_⟩
  · exact controlledODE_lipschitz_time hb_bound
      (fun r hr => intervalIntegrable_controlled_rhs hb_cont hb_bound hv hy_cont hr) hy_eq ht hs
  · exact controlledODE_unique hC hb_bound hb_lip
      (fun r hr => intervalIntegrable_controlled_rhs hb_cont hb_bound hv hz hr)
      (fun r hr => intervalIntegrable_controlled_rhs hb_cont hb_bound hv hy_cont hr)
      hz_eq hy_eq ht

end Existence

end PDEBase.Control
