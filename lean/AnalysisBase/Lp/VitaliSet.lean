/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# A set that is not Lebesgue measurable (Vitali set)

Friedman, *Foundations of Modern Analysis* (1982), Section 1.6, Theorem 1.6.1 (p. 14, proof p. 15).

There exists a subset of `ℝ` that is not Lebesgue measurable (`¬ NullMeasurableSet s volume`),
and in particular not Borel measurable (`¬ MeasurableSet s`).

In Mathlib, the measurable space on `ℝ` is the Borel `σ`-algebra, and Lebesgue measurable sets
(the completion of `volume`) are characterized by `NullMeasurableSet s volume`.
-/

namespace AnalysisBase.Lp

open MeasureTheory Set

private def ratDiffSetoid : Setoid ℝ where
  r x y := ∃ q : ℚ, x - y = (q : ℝ)
  iseqv :=
    { refl := fun x => ⟨0, by simp⟩
      symm := fun ⟨q, hq⟩ => ⟨-q, by push_cast; linarith⟩
      trans := fun ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ => ⟨q₁ + q₂, by push_cast; linarith⟩ }

private lemma exists_ratDiff_mem_Icc_half (x : ℝ) :
    ∃ y ∈ Icc (0 : ℝ) (1 / 2), ratDiffSetoid.r x y := by
  let f : ℝ := x - (⌊x⌋ : ℝ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le x)
  have hf1 : f < 1 := by
    have := Int.lt_floor_add_one x
    dsimp only [f]
    linarith
  by_cases h : f ≤ 1 / 2
  · refine ⟨f, ⟨hf0, h⟩, ⟨(⌊x⌋ : ℚ), ?_⟩⟩
    dsimp only [f]
    push_cast
    ring
  · push Not at h
    refine ⟨f - 1 / 2, ⟨by linarith, by linarith⟩, ⟨(⌊x⌋ : ℚ) + 1 / 2, ?_⟩⟩
    dsimp only [f]
    push_cast
    ring

/-- **Friedman, Theorem 1.6.1 (p. 14):**
There exists a subset `s : Set ℝ` that is not Lebesgue measurable (`¬ NullMeasurableSet s volume`).

Following Friedman's proof (p. 15), we choose one representative in `[0, 1/2]` from each coset of
`ℚ` in `ℝ` to form `F ⊆ [0, 1/2]`. If `F` were Lebesgue measurable, the translates
`F_k = F + 1/(k + 2)` (`k : ℕ`) would be pairwise disjoint, contained in `[0, 1]`, and each have
measure `volume F`, forcing `volume F = 0`; then the countable union of rational translates
`⋃ q : ℚ, (· + q) '' F = ℝ` would have measure `0`, contradicting `volume (univ : Set ℝ) = ⊤`. -/
theorem exists_not_nullMeasurableSet_real :
    ∃ s : Set ℝ, ¬ NullMeasurableSet s volume := by
  have hex : ∀ c : Quotient ratDiffSetoid,
      ∃ y ∈ Icc (0 : ℝ) (1 / 2), Quotient.mk ratDiffSetoid y = c := fun c => by
    induction c using Quotient.inductionOn with
    | h x =>
      obtain ⟨y, hy, hxy⟩ := exists_ratDiff_mem_Icc_half x
      exact ⟨y, hy, (Quotient.sound hxy).symm⟩
  choose rep hrep_mem hrep_mk using hex
  let F : Set ℝ := range rep
  refine ⟨F, fun hF => ?_⟩
  -- Translates F_k = (· + 1/(k+2)) '' F for k : ℕ are pairwise disjoint and lie in [0, 1]
  let Fk : ℕ → Set ℝ := fun k => (fun x : ℝ => x + (1 : ℝ) / ((k : ℝ) + 2)) '' F
  have hFk_disj : Pairwise (Function.onFun Disjoint Fk) := by
    intro k j hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨x₁, ⟨c₁, rfl⟩, hx₁⟩ ⟨x₂, ⟨c₂, rfl⟩, hx₂⟩
    have hdiff : ratDiffSetoid.r (rep c₁) (rep c₂) := by
      refine ⟨(1 : ℚ) / ((j : ℚ) + 2) - (1 : ℚ) / ((k : ℚ) + 2), ?_⟩
      push_cast
      linarith
    have hc : c₁ = c₂ := by
      rw [← hrep_mk c₁, ← hrep_mk c₂]
      exact Quotient.sound hdiff
    subst hc
    have heq : (1 : ℝ) / ((k : ℝ) + 2) = (1 : ℝ) / ((j : ℝ) + 2) := by linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hkj : (k : ℝ) + 2 = (j : ℝ) + 2 := by
      have h1 := (div_eq_div_iff hk_pos.ne' hj_pos.ne').mp heq
      linarith
    have : k = j := by exact_mod_cast (by linarith : (k : ℝ) = (j : ℝ))
    exact hne this
  have hFk_sub : (⋃ k : ℕ, Fk k) ⊆ Icc (0 : ℝ) 1 := by
    refine iUnion_subset fun k => ?_
    rintro z ⟨_, ⟨c, rfl⟩, rfl⟩
    have hc := hrep_mem c
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk_le : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hk_pos two_pos]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨by positivity [hc.1], by linarith [hc.2]⟩
  have htrans_pre : ∀ c : ℝ,
      (fun x : ℝ => x + c) '' F = (fun x : ℝ => x + (-c)) ⁻¹' F := fun c => by
    ext z
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨x, hx, hxz⟩ => by rwa [← hxz, add_neg_cancel_right],
      fun hz => ⟨z + (-c), hz, neg_add_cancel_right z c⟩⟩
  have hFk_null : ∀ k : ℕ, NullMeasurableSet (Fk k) volume := fun k => by
    dsimp only [Fk]
    rw [htrans_pre]
    exact hF.preimage (measurePreserving_add_right volume _).quasiMeasurePreserving
  have hFk_meas : ∀ k : ℕ, volume (Fk k) = volume F := fun k => by
    dsimp only [Fk]
    rw [htrans_pre, measure_preimage_add_right]
  -- Countable additivity forces volume F = 0
  have hsum_le : (∑' _ : ℕ, volume F) ≤ 1 := by
    calc (∑' _ : ℕ, volume F)
        = ∑' k : ℕ, volume (Fk k) := by simp_rw [hFk_meas]
      _ = volume (⋃ k : ℕ, Fk k) :=
          (measure_iUnion₀ (hFk_disj.mono fun _ _ h => h.aedisjoint) hFk_null).symm
      _ ≤ volume (Icc (0 : ℝ) 1) := measure_mono hFk_sub
      _ = 1 := by simp [Real.volume_Icc]
  have hF_zero : volume F = 0 := by
    by_contra hne
    have htop : (∑' _ : ℕ, volume F) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hne
    rw [htop] at hsum_le
    simp at hsum_le
  -- Rational translates G_q = (· + q) '' F cover ℝ and each has measure 0
  let Gq : ℚ → Set ℝ := fun q => (fun x : ℝ => x + (q : ℝ)) '' F
  have hGq_cover : (⋃ q : ℚ, Gq q) = univ := by
    refine eq_univ_of_forall fun x => ?_
    let c : Quotient ratDiffSetoid := Quotient.mk ratDiffSetoid x
    have hrel : ratDiffSetoid.r x (rep c) := by
      apply Quotient.exact
      exact (hrep_mk c).symm
    obtain ⟨q, hq⟩ := hrel
    exact mem_iUnion.mpr ⟨q, rep c, ⟨c, rfl⟩, by linarith⟩
  have hGq_zero : ∀ q : ℚ, volume (Gq q) = 0 := fun q => by
    dsimp only [Gq]
    rw [htrans_pre, measure_preimage_add_right, hF_zero]
  have huniv_zero : volume (univ : Set ℝ) ≤ 0 := by
    calc volume (univ : Set ℝ)
        = volume (⋃ q : ℚ, Gq q) := by rw [hGq_cover]
      _ ≤ ∑' q : ℚ, volume (Gq q) := measure_iUnion_le Gq
      _ = 0 := by simp [hGq_zero]
  have huniv_top : volume (univ : Set ℝ) = ⊤ := Real.volume_univ
  rw [huniv_top] at huniv_zero
  simp at huniv_zero

/-- Corollary of Friedman Theorem 1.6.1 (p. 14): there exists a subset of `ℝ` that is not
Borel measurable (`¬ MeasurableSet s`). -/
theorem exists_not_measurableSet_real :
    ∃ s : Set ℝ, ¬ MeasurableSet s := by
  obtain ⟨s, hs⟩ := exists_not_nullMeasurableSet_real
  exact ⟨s, fun hm => hs hm.nullMeasurableSet⟩

end AnalysisBase.Lp
