/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.AubryLoopsEstimates

/-!
# Loops on the torus as curves, and their concatenation

Helper file for `PDEBase.Control.AubryLagrangian`, for Theorem 7.42 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter-weakkam.tex`, lines 1800–1959).

A loop at `y` of duration `t > δ` (`PDEBase.HamiltonJacobi.loopActionValues`) is a curve on
`[0, t]` that starts at `y + k`, `k ∈ ℤⁿ`, and ends at `y`. This file moves between the two,
concatenates loops (`PDEBase.Control.loopActionValues_add`), repeats them, which is the book's
remark that the condition on loops holds for all `δ > 0` if and only if it holds for one
(`chapter-weakkam.tex`, lines 1925–1934), and appends to a curve a straight segment back to the
base point, as in Step 2 of the proof of Theorem 7.42.

## Main declarations

* `PDEBase.Control.exists_curve_of_mem_loop`, `PDEBase.Control.mem_loop_of_curve`
* `PDEBase.Control.loopActionValues_add`, `PDEBase.Control.loopActionValues_nsmul`
* `PDEBase.Control.exists_lower_bound_loops`
* `PDEBase.Control.isActionCurve_segment`, `PDEBase.Control.exists_loop_of_curve_add_segment` -/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral

open scoped RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.Control

open PDEBase.HamiltonJacobi AnalysisBase.Domains

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

lemma latticeVec_add' (k k' : Fin n → ℤ) : latticeVec (k + k') = latticeVec k + latticeVec k' := by
  ext i
  simp [latticeVec]

/-- A loop action is the action of a curve on `[0, t]`, `t > δ`, from `y + k` to `y`. -/
lemma exists_curve_of_mem_loop {c δ r : ℝ} {y : Euc n} (hδ : 0 < δ)
    (hr : r ∈ loopActionValues L c δ y) :
    ∃ (t : ℝ) (ω : ℝ → Euc n) (k : Fin n → ℤ), δ < t ∧ IsActionCurve L (path y t ω) ω 0 t ∧
      path y t ω 0 = y + latticeVec k ∧ path y t ω t = y ∧
      actionOf L c (path y t ω) ω 0 t = r := by
  obtain ⟨t, ht, ω, ⟨hω1, hω2⟩, ⟨k, hk⟩, rfl⟩ := hr
  exact ⟨t, ω, k, ht, ⟨hδ.trans ht, hω1, hω2, fun s hs =>
    path_eq_zero_add hω1 (hδ.trans ht).le hs⟩, hk, path_self _ _ _, rfl⟩

/-- The action of a curve on `[0, t]`, `t > δ`, from `y + k` to `y`, is a loop action. -/
lemma mem_loop_of_curve {c δ : ℝ} {y : Euc n} {γ ω : ℝ → Euc n} {t : ℝ} {k : Fin n → ℤ}
    (h : IsActionCurve L γ ω 0 t) (hδ : δ < t) (hstart : γ 0 = y + latticeVec k)
    (hend : γ t = y) : actionOf L c γ ω 0 t ∈ loopActionValues L c δ y := by
  obtain ⟨ω', hadm, hpath0, heq⟩ := h.exists_path c
  simp only [hend, sub_zero] at hadm hpath0 heq
  exact ⟨t, hδ, ω', hadm, ⟨k, by rw [hpath0, hstart]⟩, heq⟩

/-- The loops of longer duration form a smaller set. -/
lemma loopActionValues_mono {c δ δ' : ℝ} {y : Euc n} (h : δ ≤ δ') :
    loopActionValues L c δ' y ⊆ loopActionValues L c δ y := by
  rintro r ⟨t, ht, rest⟩
  exact ⟨t, lt_of_le_of_lt h ht, rest⟩

/-- **Concatenation of two curves that are loops at `y`.** -/
lemma exists_curve_add (hL : IsPeriodicTonelli L θ) {y : Euc n}
    {γ₁ ω₁ γ₂ ω₂ : ℝ → Euc n} {t₁ t₂ : ℝ} {k₁ k₂ : Fin n → ℤ}
    (h₁ : IsActionCurve L γ₁ ω₁ 0 t₁) (h₂ : IsActionCurve L γ₂ ω₂ 0 t₂)
    (hs₁ : γ₁ 0 = y + latticeVec k₁) (he₁ : γ₁ t₁ = y)
    (hs₂ : γ₂ 0 = y + latticeVec k₂) (he₂ : γ₂ t₂ = y) (c : ℝ) :
    ∃ γ ω : ℝ → Euc n, IsActionCurve L γ ω 0 (t₁ + t₂) ∧ γ 0 = y + latticeVec (k₁ + k₂) ∧
      γ (t₁ + t₂) = y ∧
      actionOf L c γ ω 0 (t₁ + t₂) = actionOf L c γ₁ ω₁ 0 t₁ + actionOf L c γ₂ ω₂ 0 t₂ := by
  have hA := h₁.add_lattice hL k₂
  have hB : IsActionCurve L (fun s => γ₂ (s - t₁)) (fun s => ω₂ (s - t₁)) t₁ (t₁ + t₂) := by
    have := h₂.shift t₁
    rwa [zero_add, add_comm t₂ t₁] at this
  have hm : (fun s => γ₁ s + latticeVec k₂) t₁ = (fun s => γ₂ (s - t₁)) t₁ := by
    simp only [sub_self]
    rw [he₁, hs₂]
  have hg := hA.glue hB hm
  refine ⟨_, _, hg, ?_, ?_, ?_⟩
  · have h0 : (0 : ℝ) ≤ t₁ := h₁.lt.le
    simp only [h0, ↓reduceIte, hs₁, latticeVec_add']
    abel
  · have h0 : ¬ (t₁ + t₂ ≤ t₁) := by
      have := h₂.lt
      linarith
    simp only [h0, ↓reduceIte, add_sub_cancel_left, he₂]
  · rw [IsActionCurve.actionOf_glue hA hB hm, IsActionCurve.actionOf_add_lattice hL c k₂]
    have e : actionOf L c (fun s => γ₂ (s - t₁)) (fun s => ω₂ (s - t₁)) t₁ (t₁ + t₂) =
        actionOf L c γ₂ ω₂ 0 t₂ := by
      have := IsActionCurve.actionOf_shift (L := L) (γ := γ₂) (ω := ω₂) (a := 0) (b := t₂) c t₁
      rwa [zero_add, add_comm t₂ t₁] at this
    rw [e]

/-- **Concatenation of loops**: the sum of a loop action of duration `> δ₁` and one of duration
`> δ₂` is a loop action of duration `> δ₁ + δ₂`. -/
lemma loopActionValues_add (hL : IsPeriodicTonelli L θ) {c δ₁ δ₂ r₁ r₂ : ℝ} {y : Euc n}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (h₁ : r₁ ∈ loopActionValues L c δ₁ y)
    (h₂ : r₂ ∈ loopActionValues L c δ₂ y) : r₁ + r₂ ∈ loopActionValues L c (δ₁ + δ₂) y := by
  obtain ⟨t₁, ω₁, k₁, ht₁, hc₁, hs₁, he₁, rfl⟩ := exists_curve_of_mem_loop hδ₁ h₁
  obtain ⟨t₂, ω₂, k₂, ht₂, hc₂, hs₂, he₂, rfl⟩ := exists_curve_of_mem_loop hδ₂ h₂
  obtain ⟨γ, ω, hγ, hs, he, hact⟩ := exists_curve_add hL hc₁ hc₂ hs₁ he₁ hs₂ he₂ c
  rw [← hact]
  exact mem_loop_of_curve hγ (by linarith) hs he

/-- **Repetition of a loop**: `m` times a loop action of duration `> δ` is a loop action of
duration `> m δ`. -/
lemma loopActionValues_nsmul (hL : IsPeriodicTonelli L θ) {c δ r : ℝ} {y : Euc n}
    (hδ : 0 < δ) (h : r ∈ loopActionValues L c δ y) (m : ℕ) :
    ((m : ℝ) + 1) * r ∈ loopActionValues L c (((m : ℝ) + 1) * δ) y := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have hpos : 0 < ((m : ℝ) + 1) * δ := by positivity
    have := loopActionValues_add hL hpos hδ ih h
    have e1 : ((m : ℝ) + 1) * r + r = (((m + 1 : ℕ) : ℝ) + 1) * r := by push_cast; ring
    have e2 : ((m : ℝ) + 1) * δ + δ = (((m + 1 : ℕ) : ℝ) + 1) * δ := by push_cast; ring
    rwa [e1, e2] at this

/-- **The lower bound for loops of one duration gives one for every duration** (the book's remark,
`chapter-weakkam.tex`, lines 1925–1934): if the loops of duration `> δ` have action at least
`a > 0`, then for every `σ > 0` the loops of duration `> σ` have action at least some `a' > 0`. -/
lemma exists_lower_bound_loops (hL : IsPeriodicTonelli L θ) {c δ a : ℝ} {y : Euc n}
    (hδ : 0 < δ) (ha : 0 < a) (hlow : ∀ r ∈ loopActionValues L c δ y, a ≤ r) {σ : ℝ}
    (hσ : 0 < σ) : ∃ a' : ℝ, 0 < a' ∧ ∀ r ∈ loopActionValues L c σ y, a' ≤ r := by
  obtain ⟨m, hm⟩ := exists_nat_ge (δ / σ)
  have hmσ : δ ≤ ((m : ℝ) + 1) * σ := by
    have : δ / σ ≤ m := hm
    rw [div_le_iff₀ hσ] at this
    nlinarith
  refine ⟨a / ((m : ℝ) + 1), by positivity, fun r hr => ?_⟩
  have h1 := loopActionValues_nsmul hL hσ hr m
  have h2 := loopActionValues_mono (L := L) (c := c) (y := y) hmσ h1
  have h3 := hlow _ h2
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **The straight segment** from `x` to `z` in time `τ`, on `[t, t + τ]`. -/
lemma isActionCurve_segment (hL : IsPeriodicTonelli L θ) (x z : Euc n) {τ : ℝ} (hτ : 0 < τ)
    (t : ℝ) :
    IsActionCurve L (fun s => x + ((s - t) / τ) • (z - x)) (fun _ => (1 / τ) • (z - x)) t
      (t + τ) where
  lt := by linarith
  int_vel := intervalIntegrable_const
  int_lag := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact hL.contDiff.continuous.comp (by fun_prop : Continuous fun s : ℝ =>
      (x + ((s - t) / τ) • (z - x), (1 / τ) • (z - x)))
  eq_int s hs := by
    have h0 : (t - t) / τ = 0 := by simp
    change x + ((s - t) / τ) • (z - x) =
      x + ((t - t) / τ) • (z - x) + ∫ σ in t..s, (1 / τ) • (z - x)
    rw [h0, zero_smul, add_zero, intervalIntegral.integral_const, smul_smul,
      show (s - t) / τ = (s - t) * (1 / τ) by ring]

/-- The action of the straight segment is at most `τ (M + c)` when its speed is at most `1` and
`L ≤ M` there. -/
lemma actionOf_segment_le (hL : IsPeriodicTonelli L θ) {M c : ℝ}
    (hM : ∀ x v : Euc n, ‖v‖ ≤ 1 → L x v ≤ M) (x z : Euc n) {τ : ℝ} (hτ : 0 < τ)
    (hz : ‖z - x‖ ≤ τ) (t : ℝ) :
    actionOf L c (fun s => x + ((s - t) / τ) • (z - x)) (fun _ => (1 / τ) • (z - x)) t (t + τ) ≤
      τ * (M + c) := by
  have hseg := isActionCurve_segment hL x z hτ t
  have hv : ‖(1 / τ) • (z - x)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [one_div, inv_mul_le_iff₀ hτ]
    linarith
  calc actionOf L c (fun s => x + ((s - t) / τ) • (z - x)) (fun _ => (1 / τ) • (z - x)) t (t + τ)
      ≤ ∫ s in t..(t + τ), (M + c) := by
        refine intervalIntegral.integral_mono_on (by linarith) (hseg.int_lag_add c)
          intervalIntegrable_const (fun s _ => ?_)
        have := hM (x + ((s - t) / τ) • (z - x)) ((1 / τ) • (z - x)) hv
        linarith
    _ = τ * (M + c) := by simp; ring

/-- **A curve followed by the straight segment back to `y`** is a loop at `y` of duration
`t + τ`, of action the sum. -/
lemma exists_loop_of_curve_add_segment (hL : IsPeriodicTonelli L θ) {y x : Euc n}
    {γ ω : ℝ → Euc n} {t : ℝ} {k : Fin n → ℤ} (h : IsActionCurve L γ ω 0 t)
    (hstart : γ 0 = y + latticeVec k) (hend : γ t = x) {τ : ℝ} (hτ : 0 < τ) (c : ℝ) :
    ∃ γ' ω' : ℝ → Euc n, IsActionCurve L γ' ω' 0 (t + τ) ∧ γ' 0 = y + latticeVec k ∧
      γ' (t + τ) = y ∧
      actionOf L c γ' ω' 0 (t + τ) = actionOf L c γ ω 0 t +
        actionOf L c (fun s => x + ((s - t) / τ) • (y - x)) (fun _ => (1 / τ) • (y - x)) t
          (t + τ) := by
  have hseg := isActionCurve_segment hL x y hτ t
  have hm : γ t = (fun s => x + ((s - t) / τ) • (y - x)) t := by
    simp [hend]
  have hg := h.glue hseg hm
  refine ⟨_, _, hg, ?_, ?_, ?_⟩
  · have h0 : (0 : ℝ) ≤ t := h.lt.le
    simp only [h0, ↓reduceIte, hstart]
  · have h0 : ¬ (t + τ ≤ t) := by linarith
    simp only [h0, ↓reduceIte]
    have : (t + τ - t) / τ = 1 := by field_simp; ring
    rw [this]
    simp
  · exact IsActionCurve.actionOf_glue h hseg hm c

end PDEBase.Control

end
