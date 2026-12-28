/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Weakly and Weak-* Convergent Sequences

This module proves the fundamental boundedness, norm lower semicontinuity, and weak–strong pairing
properties for weakly convergent sequences in a real normed space and weak-* convergent sequences in
the dual of a real Banach space (Brezis, Propositions 3.5 and 3.13).

## Main results

* `AnalysisBase.FunctionalAnalysis.isBounded_range_of_weakStar_tendsto`: a weak-* convergent
  sequence in the dual of a Banach space is bounded.
* `AnalysisBase.FunctionalAnalysis.norm_le_liminf_of_weakStar_tendsto`: the dual norm is weak-*
  sequentially lower semicontinuous on the dual of a Banach space.
* `AnalysisBase.FunctionalAnalysis.tendsto_apply_of_weakStar_tendsto_of_tendsto`: pairing a weak-*
  convergent sequence of functionals with a norm-convergent sequence in a Banach space.
* `AnalysisBase.FunctionalAnalysis.isBounded_range_of_weakly_tendsto`: a weakly convergent sequence
  in a normed space is bounded.
* `AnalysisBase.FunctionalAnalysis.norm_le_liminf_of_weakly_tendsto`: the norm is weakly
  sequentially lower semicontinuous in a normed space.
* `AnalysisBase.FunctionalAnalysis.tendsto_apply_of_weakly_tendsto_of_tendsto`: pairing a weakly
  convergent sequence with a norm-convergent sequence of functionals.
-/

open Filter Topology

namespace AnalysisBase.FunctionalAnalysis

/-- **Weak-* convergent sequences of functionals on a Banach space are bounded.** -/
theorem isBounded_range_of_weakStar_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℕ → StrongDual ℝ E} {f₀ : StrongDual ℝ E}
    (hweak : ∀ x : E, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) :
    Bornology.IsBounded (Set.range f) := by
  have h_ptwise : ∀ x : E, ∃ C : ℝ, ∀ n : ℕ, ‖f n x‖ ≤ C := by
    intro x
    obtain ⟨C, hC⟩ :=
      isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ (hweak x))
    exact ⟨C, fun n => hC (f n x) ⟨n, rfl⟩⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus h_ptwise
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C', ?_⟩
  rintro _ ⟨n, rfl⟩
  exact hC' n

/-- **The dual norm is weak-* sequentially lower semicontinuous** on the dual of a Banach
space. -/
theorem norm_le_liminf_of_weakStar_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℕ → StrongDual ℝ E} {f₀ : StrongDual ℝ E}
    (hweak : ∀ x : E, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) :
    ‖f₀‖ ≤ liminf (fun n => ‖f n‖) atTop := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_weakStar_tendsto hweak)
  have h_bdd_above : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖f n‖) :=
    ⟨C, eventually_map.mpr (Eventually.of_forall fun n => hC (f n) ⟨n, rfl⟩)⟩
  have h_cobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n => ‖f n‖) :=
    h_bdd_above.isCobounded_ge
  have h_nonneg : 0 ≤ liminf (fun n => ‖f n‖) atTop :=
    le_liminf_of_le h_cobdd (Eventually.of_forall fun n => norm_nonneg (f n))
  refine f₀.opNorm_le_bound h_nonneg fun x => ?_
  rcases eq_or_lt_of_le (norm_nonneg x) with hx_zero | hx_pos
  · have hx0 : x = 0 := norm_eq_zero.mp hx_zero.symm
    simp [hx0]
  · rw [← div_le_iff₀ hx_pos]
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    have hc_mul : c * ‖x‖ < ‖f₀ x‖ := (lt_div_iff₀ hx_pos).mp hc
    have h_ev : ∀ᶠ n in atTop, c * ‖x‖ < ‖f n x‖ :=
      (hweak x).norm.eventually (eventually_gt_nhds hc_mul)
    have h_ev_le : ∀ᶠ n in atTop, c ≤ ‖f n‖ := by
      filter_upwards [h_ev] with n hn
      have h_le : c * ‖x‖ ≤ ‖f n‖ * ‖x‖ := hn.le.trans ((f n).le_opNorm x)
      exact le_of_mul_le_mul_right h_le hx_pos
    exact le_liminf_of_le h_cobdd h_ev_le

/-- **Weak-*–strong pairing.** On a Banach space, if `f n` converges weak-* to `f₀` and `u n`
converges in norm to `x`, then `f n (u n)` converges to `f₀ x`. -/
theorem tendsto_apply_of_weakStar_tendsto_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℕ → StrongDual ℝ E} {f₀ : StrongDual ℝ E}
    (hweak : ∀ x : E, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x)))
    {u : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => f n (u n)) atTop (𝓝 (f₀ x)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_weakStar_tendsto hweak)
  let M : ℝ := max C 0
  have hM_bound : ∀ n : ℕ, ‖f n (u n - x)‖ ≤ M * ‖u n - x‖ := by
    intro n
    have hfn : ‖f n‖ ≤ M := (hC (f n) ⟨n, rfl⟩).trans (le_max_left C 0)
    exact ((f n).le_opNorm (u n - x)).trans
      (mul_le_mul_of_nonneg_right hfn (norm_nonneg (u n - x)))
  have hu_sub : Tendsto (fun n => ‖u n - x‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hu
  have h_zero : Tendsto (fun n => M * ‖u n - x‖) atTop (𝓝 0) := by
    simpa [mul_zero] using hu_sub.const_mul M
  have h_diff : Tendsto (fun n => f n (u n - x)) atTop (𝓝 0) :=
    squeeze_zero_norm hM_bound h_zero
  have h_sum := h_diff.add (hweak x)
  have h_eq : (fun n => f n (u n - x) + f n x) = fun n => f n (u n) := by
    ext n
    rw [map_sub, sub_add_cancel]
  rwa [h_eq, zero_add] at h_sum

/-- **Weakly convergent sequences are bounded.** -/
theorem isBounded_range_of_weakly_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {x : E}
    (hweak : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) :
    Bornology.IsBounded (Set.range u) := by
  let J := NormedSpace.inclusionInDoubleDual ℝ E
  have h_ws : ∀ f : StrongDual ℝ E, Tendsto (fun n => (J (u n)) f) atTop (𝓝 ((J x) f)) :=
    hweak
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_weakStar_tendsto h_ws)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h_norm : ‖J (u n)‖ = ‖u n‖ :=
    (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := E)).norm_map (u n)
  rw [← h_norm]
  exact hC (J (u n)) ⟨n, rfl⟩

/-- **The norm is weakly sequentially lower semicontinuous:** a weak limit has norm at most the
lower limit of the norms. -/
theorem norm_le_liminf_of_weakly_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {x : E}
    (hweak : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) :
    ‖x‖ ≤ liminf (fun n => ‖u n‖) atTop := by
  let J := NormedSpace.inclusionInDoubleDual ℝ E
  have h_ws : ∀ f : StrongDual ℝ E, Tendsto (fun n => (J (u n)) f) atTop (𝓝 ((J x) f)) :=
    hweak
  have h_le := norm_le_liminf_of_weakStar_tendsto h_ws
  have h_norm : ∀ y : E, ‖J y‖ = ‖y‖ :=
    (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := E)).norm_map
  simpa [h_norm] using h_le

/-- **Weak–strong pairing.** If `u n` converges weakly to `x` and the functionals `f n` converge
in norm to `f₀`, then `f n (u n)` converges to `f₀ x`. -/
theorem tendsto_apply_of_weakly_tendsto_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {x : E}
    (hweak : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x)))
    {f : ℕ → StrongDual ℝ E} {f₀ : StrongDual ℝ E} (hf : Tendsto f atTop (𝓝 f₀)) :
    Tendsto (fun n => f n (u n)) atTop (𝓝 (f₀ x)) := by
  let J := NormedSpace.inclusionInDoubleDual ℝ E
  have h_ws : ∀ g : StrongDual ℝ E, Tendsto (fun n => (J (u n)) g) atTop (𝓝 ((J x) g)) :=
    hweak
  exact tendsto_apply_of_weakStar_tendsto_of_tendsto h_ws hf

end AnalysisBase.FunctionalAnalysis
