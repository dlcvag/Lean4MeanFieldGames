/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.AubryLagrangianMetric

/-!
# Action curves: the actions of `freeTimeActionValues` along curves on a time interval

Helper file for `PDEBase.Control.AubryLagrangian`, for Theorems 7.42, 7.46 and 7.47 of Hung V.
Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-weakkam.tex`, lines
1800–2097).

The actions of `freeTimeActionValues` are written with the paths `path x t ω`, anchored at the end
time. The proofs of the loop characterization of the Aubry set cut, glue and shift curves, so this
file states them for a curve `γ` with velocity `ω` on an interval `[a, b]`
(`PDEBase.Control.IsActionCurve`): the action of the curve is a member of
`freeTimeActionValues L c (γ b) (γ a)` (`PDEBase.Control.IsActionCurve.mem`), every member is the
action of such a curve (`PDEBase.Control.exists_isActionCurve_of_mem`), and a curve restricts to
a subinterval, glues with another, and shifts in time.

## Main declarations

* `PDEBase.Control.IsActionCurve`
* `PDEBase.Control.IsActionCurve.mem`, `PDEBase.Control.exists_isActionCurve_of_mem`
* `PDEBase.Control.IsActionCurve.restrict`, `PDEBase.Control.IsActionCurve.glue`,
  `PDEBase.Control.IsActionCurve.shift`
* `PDEBase.Control.IsActionCurve.sub_le`: a periodic Lipschitz subsolution is bounded by the
  action of every curve. -/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral

open scoped RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.Control

open PDEBase.HamiltonJacobi AnalysisBase.Domains

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-- A curve `γ` with velocity `ω` on `[a, b]`, `a < b`: `ω` is integrable, `γ s = γ a + ∫ₐˢ ω` on
`[a, b]`, and the action integrand `L(γ, ω)` is integrable. Its action is
`∫ₐᵇ (L(γ, ω) + c)` (`actionOf`). -/
structure IsActionCurve (L : Euc n → Euc n → ℝ) (γ ω : ℝ → Euc n) (a b : ℝ) : Prop where
  lt : a < b
  int_vel : IntervalIntegrable ω volume a b
  int_lag : IntervalIntegrable (fun s => L (γ s) (ω s)) volume a b
  eq_int : ∀ s ∈ Icc a b, γ s = γ a + ∫ σ in a..s, ω σ

/-- The action `∫ₐᵇ (L(γ, ω) + c)` of a curve. -/
def actionOf (L : Euc n → Euc n → ℝ) (c : ℝ) (γ ω : ℝ → Euc n) (a b : ℝ) : ℝ :=
  ∫ s in a..b, (L (γ s) (ω s) + c)

/-- The velocity of a path `path x t ω` is integrable on every subinterval of `[0, t]`, and
the path is the primitive of it from time `0`. -/
lemma path_eq_zero_add {x : Euc n} {t : ℝ} {ω : ℝ → Euc n} (hω : IntervalIntegrable ω volume 0 t)
    (ht : 0 ≤ t) {s : ℝ} (hs : s ∈ Icc 0 t) :
    path x t ω s = path x t ω 0 + ∫ σ in (0 : ℝ)..s, ω σ := by
  have h1 : IntervalIntegrable ω volume t 0 := hω.symm
  have h2 : IntervalIntegrable ω volume 0 s :=
    hω.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2)
  unfold path
  rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals h1 h2]

/-- A function integrable on `[a, b]` is integrable between any two points of `[a, b]`. -/
lemma intervalIntegrable_of_mem_Icc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a b p q : ℝ}
    (h : IntervalIntegrable f volume a b) (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) :
    IntervalIntegrable f volume p q := by
  have hab : a ≤ b := hp.1.trans hp.2
  exact h.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab]))

/-- Every action of `freeTimeActionValues` is the action of a curve. -/
lemma exists_isActionCurve_of_mem {c r : ℝ} {x y : Euc n}
    (hr : r ∈ freeTimeActionValues L c x y) :
    ∃ (t : ℝ) (ω : ℝ → Euc n) (k : Fin n → ℤ), IsActionCurve L (path x t ω) ω 0 t ∧
      path x t ω 0 = y + latticeVec k ∧ path x t ω t = x ∧
      actionOf L c (path x t ω) ω 0 t = r := by
  obtain ⟨t, ht, ω, ⟨hω1, hω2⟩, ⟨k, hk⟩, rfl⟩ := hr
  refine ⟨t, ω, k, ⟨ht, hω1, hω2, fun s hs => ?_⟩, hk, path_self _ _ _, rfl⟩
  exact path_eq_zero_add hω1 ht.le hs

namespace IsActionCurve

variable {γ ω : ℝ → Euc n} {a b : ℝ}

/-- The curve is continuous on `[a, b]`. -/
lemma continuousOn (h : IsActionCurve L γ ω a b) : ContinuousOn γ (Icc a b) := by
  have hc : ContinuousOn (fun s => γ a + ∫ σ in a..s, ω σ) (Icc a b) := by
    refine continuousOn_const.add ?_
    have := intervalIntegral.continuousOn_primitive_interval' h.int_vel left_mem_uIcc
    rwa [uIcc_of_le h.lt.le] at this
  exact hc.congr h.eq_int

/-- The action integrand `L(γ, ω) + c` is integrable. -/
lemma int_lag_add (h : IsActionCurve L γ ω a b) (c : ℝ) :
    IntervalIntegrable (fun s => L (γ s) (ω s) + c) volume a b :=
  h.int_lag.add intervalIntegrable_const

/-- The curve, read as a path anchored at its end time: there is a velocity `ω'` on `[0, b - a]`
with `path (γ b) (b - a) ω'` running from `γ a` to `γ b`, of the same action. -/
lemma exists_path (h : IsActionCurve L γ ω a b) (c : ℝ) :
    ∃ ω' : ℝ → Euc n, CauchyAdmissible L (γ b) (b - a) ω' ∧
      path (γ b) (b - a) ω' 0 = γ a ∧
      actionOf L c γ ω a b =
        ∫ s in (0 : ℝ)..(b - a), (L (path (γ b) (b - a) ω' s) (ω' s) + c) := by
  have hab := h.lt
  have hpath : ∀ s ∈ Icc (0 : ℝ) (b - a),
      path (γ b) (b - a) (fun σ => ω (σ + a)) s = γ (s + a) := by
    intro s hs
    have hsa : s + a ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have h1 : IntervalIntegrable ω volume a b := h.int_vel
    have h2 : IntervalIntegrable ω volume b (s + a) :=
      intervalIntegrable_of_mem_Icc h.int_vel hb hsa
    simp only [path]
    rw [intervalIntegral.integral_comp_add_right ω a, sub_add_cancel, h.eq_int _ hsa,
      h.eq_int b hb, add_assoc, intervalIntegral.integral_add_adjacent_intervals h1 h2]
  refine ⟨fun σ => ω (σ + a), ⟨?_, ?_⟩, ?_, ?_⟩
  · have h0 := h.int_vel.comp_add_right a
    rwa [sub_self] at h0
  · have h0 := h.int_lag.comp_add_right a
    rw [sub_self] at h0
    refine h0.congr fun τ hτ => ?_
    rw [uIoc_of_le (by linarith)] at hτ
    change L (γ (τ + a)) (ω (τ + a)) =
      L (path (γ b) (b - a) (fun σ => ω (σ + a)) τ) (ω (τ + a))
    rw [hpath τ ⟨hτ.1.le, hτ.2⟩]
  · rw [hpath 0 ⟨le_rfl, by linarith⟩, zero_add]
  · unfold actionOf
    have e : ∫ s in (0 : ℝ)..(b - a),
        (L (path (γ b) (b - a) (fun σ => ω (σ + a)) s) (ω (s + a)) + c) =
        ∫ s in (0 : ℝ)..(b - a), (L (γ (s + a)) (ω (s + a)) + c) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (by linarith)] at hs
      simp only [hpath s hs]
    beta_reduce
    rw [e, intervalIntegral.integral_comp_add_right (fun s => L (γ s) (ω s) + c) a]
    simp

/-- **The action of a curve is an action of `freeTimeActionValues`**: it belongs to
`freeTimeActionValues L c (γ b) (γ a)`, with the zero lattice vector. -/
lemma mem (h : IsActionCurve L γ ω a b) (c : ℝ) :
    actionOf L c γ ω a b ∈ freeTimeActionValues L c (γ b) (γ a) := by
  obtain ⟨ω', hadm, h0, heq⟩ := h.exists_path c
  exact ⟨b - a, by linarith [h.lt], ω', hadm, ⟨0, by rw [h0]; ext i; simp⟩, heq⟩

/-- **Step 1 for curves**: a periodic Lipschitz subsolution is bounded by the action of every
curve. -/
lemma sub_le (hL : IsPeriodicTonelli L θ) {c : ℝ} {u : Euc n → ℝ}
    (hu : u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c)
    (h : IsActionCurve L γ ω a b) : u (γ b) - u (γ a) ≤ actionOf L c γ ω a b :=
  sub_le_of_mem_freeTimeActionValues hL hu (h.mem c)

/-- `S(γ b, γ a)` is bounded by the action of every curve. -/
lemma metric_le (hL : IsPeriodicTonelli L θ) {c : ℝ} (hc : IsCellConstant (hamOfTonelli L) 0 c)
    (h : IsActionCurve L γ ω a b) :
    periodicMetricSubsolution (hamOfTonelli L) c (γ b) (γ a) ≤ actionOf L c γ ω a b :=
  (isGLB_freeTimeAction_aux hL hc (γ b) (γ a)).1 (h.mem c)

/-- A curve restricts to a subinterval. -/
lemma restrict (h : IsActionCurve L γ ω a b) {a' b' : ℝ} (ha : a ≤ a') (hab : a' < b')
    (hb : b' ≤ b) : IsActionCurve L γ ω a' b' where
  lt := hab
  int_vel := intervalIntegrable_of_mem_Icc h.int_vel ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩
  int_lag := intervalIntegrable_of_mem_Icc h.int_lag ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩
  eq_int s hs := by
    have hs' : s ∈ Icc a b := ⟨ha.trans hs.1, hs.2.trans hb⟩
    have ha' : a' ∈ Icc a b := ⟨ha, hab.le.trans hb⟩
    have haa : a ∈ Icc a b := ⟨le_rfl, h.lt.le⟩
    rw [h.eq_int s hs', h.eq_int a' ha', add_assoc,
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_mem_Icc h.int_vel haa ha')
        (intervalIntegrable_of_mem_Icc h.int_vel ha' hs')]

/-- The action of a curve splits at an intermediate time. -/
lemma actionOf_split (h : IsActionCurve L γ ω a b) (c : ℝ) {m : ℝ} (hm : m ∈ Icc a b) :
    actionOf L c γ ω a b = actionOf L c γ ω a m + actionOf L c γ ω m b := by
  unfold actionOf
  rw [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_mem_Icc (h.int_lag_add c) ⟨le_rfl, h.lt.le⟩ hm)
    (intervalIntegrable_of_mem_Icc (h.int_lag_add c) hm ⟨h.lt.le, le_rfl⟩)]

/-- **Gluing** two curves at a common point. -/
lemma glue {γ₁ ω₁ γ₂ ω₂ : ℝ → Euc n} {a m b : ℝ} (h₁ : IsActionCurve L γ₁ ω₁ a m)
    (h₂ : IsActionCurve L γ₂ ω₂ m b) (hm : γ₁ m = γ₂ m) :
    IsActionCurve L (fun s => if s ≤ m then γ₁ s else γ₂ s)
      (fun s => if s ≤ m then ω₁ s else ω₂ s) a b := by
  have hv1 : IntervalIntegrable (fun s => if s ≤ m then ω₁ s else ω₂ s) volume a m :=
    h₁.int_vel.congr (fun s hs => by
      rw [uIoc_of_le h₁.lt.le] at hs
      simp [hs.2])
  have hv2 : IntervalIntegrable (fun s => if s ≤ m then ω₁ s else ω₂ s) volume m b :=
    h₂.int_vel.congr (fun s hs => by
      rw [uIoc_of_le h₂.lt.le] at hs
      have := not_le.mpr hs.1
      simp [this])
  refine ⟨h₁.lt.trans h₂.lt, hv1.trans hv2, ?_, ?_⟩
  · have e1 : IntervalIntegrable
        (fun s => L (if s ≤ m then γ₁ s else γ₂ s) (if s ≤ m then ω₁ s else ω₂ s)) volume a m :=
      h₁.int_lag.congr (fun s hs => by
        rw [uIoc_of_le h₁.lt.le] at hs
        simp [hs.2])
    have e2 : IntervalIntegrable
        (fun s => L (if s ≤ m then γ₁ s else γ₂ s) (if s ≤ m then ω₁ s else ω₂ s)) volume m b :=
      h₂.int_lag.congr (fun s hs => by
        rw [uIoc_of_le h₂.lt.le] at hs
        have := not_le.mpr hs.1
        simp [this])
    exact e1.trans e2
  · intro s hs
    have h1m : ∀ r ∈ Icc a m, (if r ≤ m then γ₁ r else γ₂ r) = γ₁ r := fun r hr => by
      simp [hr.2]
    have hint1 : ∀ r ∈ Icc a m, ∫ σ in a..r, (if σ ≤ m then ω₁ σ else ω₂ σ) = ∫ σ in a..r, ω₁ σ :=
      fun r hr => by
        refine intervalIntegral.integral_congr fun σ hσ => ?_
        rw [uIcc_of_le hr.1] at hσ
        simp [hσ.2.trans hr.2]
    have hint1m : ∫ σ in a..m, (if σ ≤ m then ω₁ σ else ω₂ σ) = ∫ σ in a..m, ω₁ σ :=
      hint1 m ⟨h₁.lt.le, le_rfl⟩
    simp only [h1m a ⟨le_rfl, h₁.lt.le⟩]
    by_cases hsm : s ≤ m
    · simp only [hsm, ↓reduceIte]
      rw [hint1 s ⟨hs.1, hsm⟩]
      exact h₁.eq_int s ⟨hs.1, hsm⟩
    · simp only [hsm, ↓reduceIte]
      have hms : m ≤ s := (not_le.mp hsm).le
      have hint2 : ∫ σ in m..s, (if σ ≤ m then ω₁ σ else ω₂ σ) = ∫ σ in m..s, ω₂ σ := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun σ hσ => ?_)
        rw [uIoc_of_le hms] at hσ
        have := not_le.mpr hσ.1
        simp [this]
      have hv2s : IntervalIntegrable (fun σ => if σ ≤ m then ω₁ σ else ω₂ σ) volume m s :=
        intervalIntegrable_of_mem_Icc hv2 ⟨le_rfl, h₂.lt.le⟩ ⟨hms, hs.2⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) hv1 hv2s, hint1m, hint2,
        h₂.eq_int s ⟨hms, hs.2⟩, ← hm, h₁.eq_int m ⟨h₁.lt.le, le_rfl⟩, add_assoc]

/-- The action of a glued curve is the sum of the actions. -/
lemma actionOf_glue {γ₁ ω₁ γ₂ ω₂ : ℝ → Euc n} {a m b : ℝ} (h₁ : IsActionCurve L γ₁ ω₁ a m)
    (h₂ : IsActionCurve L γ₂ ω₂ m b) (hm : γ₁ m = γ₂ m) (c : ℝ) :
    actionOf L c (fun s => if s ≤ m then γ₁ s else γ₂ s)
      (fun s => if s ≤ m then ω₁ s else ω₂ s) a b =
      actionOf L c γ₁ ω₁ a m + actionOf L c γ₂ ω₂ m b := by
  have hg := h₁.glue h₂ hm
  rw [hg.actionOf_split c ⟨h₁.lt.le, h₂.lt.le⟩]
  congr 1
  · unfold actionOf
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le h₁.lt.le] at hs
    simp [hs.2]
  · unfold actionOf
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => ?_)
    rw [uIoc_of_le h₂.lt.le] at hs
    have := not_le.mpr hs.1
    simp [this]

/-- A curve shifted in time. -/
lemma shift (h : IsActionCurve L γ ω a b) (d : ℝ) :
    IsActionCurve L (fun s => γ (s - d)) (fun s => ω (s - d)) (a + d) (b + d) where
  lt := by linarith [h.lt]
  int_vel := h.int_vel.comp_sub_right d
  int_lag := h.int_lag.comp_sub_right d
  eq_int s hs := by
    have hs' : s - d ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [add_sub_cancel_right]
    rw [h.eq_int _ hs', intervalIntegral.integral_comp_sub_right ω d]
    simp

/-- The action of a shifted curve is the action of the curve. -/
lemma actionOf_shift (c : ℝ) (d : ℝ) :
    actionOf L c (fun s => γ (s - d)) (fun s => ω (s - d)) (a + d) (b + d) =
      actionOf L c γ ω a b := by
  unfold actionOf
  rw [intervalIntegral.integral_comp_sub_right (fun s => L (γ s) (ω s) + c) d]
  simp

/-- A curve translated by a lattice vector is a curve, of the same action, when `L` is
periodic. -/
lemma add_lattice (hL : IsPeriodicTonelli L θ) (h : IsActionCurve L γ ω a b) (k : Fin n → ℤ) :
    IsActionCurve L (fun s => γ s + latticeVec k) ω a b where
  lt := h.lt
  int_vel := h.int_vel
  int_lag := by
    have hLper : ∀ (z w : Euc n), L (z + latticeVec k) w = L z w := fun z w =>
      hL.periodic w k z
    simpa only [hLper] using h.int_lag
  eq_int s hs := by
    show γ s + latticeVec k = γ a + latticeVec k + ∫ σ in a..s, ω σ
    rw [h.eq_int s hs]
    abel

/-- The action of a curve translated by a lattice vector. -/
lemma actionOf_add_lattice (hL : IsPeriodicTonelli L θ) (c : ℝ) (k : Fin n → ℤ) :
    actionOf L c (fun s => γ s + latticeVec k) ω a b = actionOf L c γ ω a b := by
  have hLper : ∀ (z w : Euc n), L (z + latticeVec k) w = L z w := fun z w =>
    hL.periodic w k z
  simp only [actionOf, hLper]

end IsActionCurve

end PDEBase.Control

end
