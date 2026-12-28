/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

/-!
# Convex conjugates and subdifferentials

Basic subgradient optimality, monotonicity, and Fenchel conjugacy for proper extended-real
functions on real normed spaces. All finite-value arithmetic is reduced to real arithmetic;
points outside the effective domain contribute bottom to the defining supremum.
-/

open scoped NNReal

namespace AnalysisBase.Convex

/-- A zero subgradient characterizes global minimizers at a finite point. -/
theorem zero_mem_subdifferential_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal)
    (hf : IsProper f) (x : E) (hx : f x < ⊤) :
    (0 : StrongDual ℝ E) ∈ subdifferential f x ↔ ∀ y, f x ≤ f y := by
  simp [subdifferential, hf.1 x, ne_of_lt hx]

/-- Subgradients of a function form a monotone relation. -/
theorem subdifferential_monotone {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal)
    (x y : E) (p q : StrongDual ℝ E)
    (hp : p ∈ subdifferential f x) (hq : q ∈ subdifferential f y) :
    0 ≤ (p - q) (x - y) := by
  obtain ⟨hxb, hxt, hp⟩ := hp
  obtain ⟨hyb, hyt, hq⟩ := hq
  have hpx := hp y
  have hqy := hq x
  rw [← EReal.coe_toReal hxt hxb, ← EReal.coe_toReal hyt hyb,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hpx hqy
  simp only [map_sub] at hpx hqy
  simp only [sub_apply, map_sub]
  linarith

/-- A finite point of a proper function gives a finite lower bound for its conjugate. -/
theorem conjugate_ne_bot {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (p : StrongDual ℝ E) : conjugate f p ≠ ⊥ := by
  obtain ⟨x, hx⟩ := hf.2
  have h := le_iSup (fun y => (p y : EReal) - f y) x
  rw [← EReal.coe_toReal hx (hf.1 x), ← EReal.coe_sub] at h
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h

/-- The Fenchel–Young inequality holds without convexity of the proper function. -/
theorem fenchel_young {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (x : E) (p : StrongDual ℝ E) :
    (p x : EReal) ≤ f x + conjugate f p := by
  have h : (p x : EReal) - f x ≤ conjugate f p :=
    le_iSup (fun y => (p y : EReal) - f y) x
  have := (EReal.sub_le_iff_le_add (Or.inl (hf.1 x))
    (Or.inr (conjugate_ne_bot f hf p))).mp h
  simpa only [add_comm] using this

/-- Taking conjugates reverses pointwise order. -/
theorem conjugate_antitone {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : E → EReal)
    (hf : IsProper f) (hg : IsProper g) (hfg : ∀ x, f x ≤ g x) (p : StrongDual ℝ E) :
    conjugate g p ≤ conjugate f p := by
  exact iSup_mono fun x => EReal.sub_le_sub le_rfl (hfg x)

/-- An affine minorant with slope `p` is equivalent to an upper bound on the conjugate at `p`. -/
theorem affine_minorant_iff_conjugate_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (p : StrongDual ℝ E) (c : ℝ) :
    (∀ x, ((p x - c : ℝ) : EReal) ≤ f x) ↔ conjugate f p ≤ (c : EReal) := by
  simp only [conjugate, iSup_le_iff, EReal.coe_sub]
  apply forall_congr'
  intro x
  rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot c))
      (Or.inl (EReal.coe_ne_top c)),
    EReal.sub_le_iff_le_add (Or.inr (EReal.coe_ne_top c))
      (Or.inr (EReal.coe_ne_bot c)), add_comm]

/-- Equality in Fenchel–Young characterizes subgradients, including the finite-domain guard. -/
theorem fenchel_equality {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (x : E) (p : StrongDual ℝ E) :
    p ∈ subdifferential f x ↔ f x + conjugate f p = (p x : EReal) := by
  have h_at (hx : f x ≠ ⊤) :
      p ∈ subdifferential f x ↔
        conjugate f p ≤ ((p x - (f x).toReal : ℝ) : EReal) := by
    rw [← affine_minorant_iff_conjugate_le f hf p]
    change (f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y, f x + (p (y - x) : EReal) ≤ f y) ↔ _
    simp only [ne_eq, hf.1 x, hx, not_false_eq_true, true_and]
    apply forall_congr'
    intro y
    rw [← EReal.coe_toReal hx (hf.1 x), ← EReal.coe_add, map_sub]
    simp only [EReal.toReal_coe]
    ring_nf
  constructor
  · intro hp
    have hx := hp.2.1
    apply le_antisymm ?_ (fenchel_young f hf x p)
    have hconj := (h_at hx).mp hp
    rw [EReal.coe_sub, EReal.coe_toReal hx (hf.1 x)] at hconj
    have h := (EReal.le_sub_iff_add_le (Or.inl (hf.1 x)) (Or.inl hx)).mp hconj
    simpa only [add_comm] using h
  · intro h
    have hx : f x ≠ ⊤ :=
      ((EReal.add_ne_top_iff_ne_top₂ (hf.1 x) (conjugate_ne_bot f hf p)).mp
        (h ▸ EReal.coe_ne_top (p x))).1
    apply (h_at hx).mpr
    rw [EReal.coe_sub, EReal.coe_toReal hx (hf.1 x)]
    apply (EReal.le_sub_iff_add_le (Or.inl (hf.1 x)) (Or.inl hx)).mpr
    rw [add_comm, h]

/-- The conjugate is convex on its finite domain, even when that domain is empty. -/
theorem conjugate_convex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f) :
    ConvexOn ℝ {p | conjugate f p < ⊤} (fun p => (conjugate f p).toReal) := by
  have hbot := conjugate_ne_bot f hf
  have hbound (p q : StrongDual ℝ E) (hp : conjugate f p < ⊤)
      (hq : conjugate f q < ⊤) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hab : a + b = 1) :
      conjugate f (a • p + b • q) ≤
        ((a * (conjugate f p).toReal + b * (conjugate f q).toReal : ℝ) : EReal) := by
    refine iSup_le fun x => ?_
    by_cases hx : f x = ⊤
    · simp [hx]
    have hfx := EReal.coe_toReal hx (hf.1 x)
    have hpv : p x - (f x).toReal ≤ (conjugate f p).toReal := by
      apply EReal.coe_le_coe_iff.mp
      rw [EReal.coe_sub, hfx, EReal.coe_toReal (ne_of_lt hp) (hbot p)]
      exact le_iSup (fun y => (p y : EReal) - f y) x
    have hqv : q x - (f x).toReal ≤ (conjugate f q).toReal := by
      apply EReal.coe_le_coe_iff.mp
      rw [EReal.coe_sub, hfx, EReal.coe_toReal (ne_of_lt hq) (hbot q)]
      exact le_iSup (fun y => (q y : EReal) - f y) x
    rw [← hfx, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    change a * p x + b * q x - (f x).toReal ≤ _
    have habf : (a + b) * (f x).toReal = (f x).toReal := by rw [hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hpv ha, mul_le_mul_of_nonneg_left hqv hb]
  refine ⟨?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    exact (hbound p q hp hq a b ha hb hab).trans_lt (EReal.coe_lt_top _)
  · intro p hp q hq a b ha hb hab
    simpa only [EReal.toReal_coe, smul_eq_mul] using
      EReal.toReal_le_toReal (hbound p q hp hq a b ha hb hab)
        (hbot (a • p + b • q)) (EReal.coe_ne_top _)

/-- The conjugate is lower semicontinuous for both the norm and weak-star topologies. -/
theorem conjugate_lowerSemicontinuous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f) :
    LowerSemicontinuous (conjugate f) ∧
      LowerSemicontinuous (fun p : WeakDual ℝ E => conjugate f p.toStrongDual) := by
  constructor
  · apply lowerSemicontinuous_iSup
    intro x
    simpa only [sub_eq_add_neg, Function.comp_def, ContinuousLinearMap.apply_apply] using
      EReal.lowerSemicontinuous_add.comp
        ((continuous_coe_real_ereal.comp
          (ContinuousLinearMap.apply ℝ ℝ x).continuous).prodMk
          (continuous_const : Continuous (fun _ : StrongDual ℝ E => -f x)))
  · apply lowerSemicontinuous_iSup
    intro x
    simpa only [sub_eq_add_neg, Function.comp_def, WeakDual.toStrongDual_apply] using
      EReal.lowerSemicontinuous_add.comp
        ((continuous_coe_real_ereal.comp
          (WeakDual.eval_continuous (𝕜 := ℝ) x)).prodMk
          (continuous_const : Continuous (fun _ : WeakDual ℝ E => -f x)))

end AnalysisBase.Convex
