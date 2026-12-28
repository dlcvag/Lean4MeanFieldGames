/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Global Cauchy–Lipschitz theorem, integral Grönwall inequality, and flow stability

This module formalizes the global Cauchy–Lipschitz–Picard theorem for autonomous Lipschitz vector
fields on Banach spaces on the half-line `[0, +∞)`, together with the integral form of Grönwall's
inequality for continuous functions and exponential flow stability with respect to initial data,
following Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
Section 7.2 (printed pp. 184–185):

* `AnalysisBase.TimeSpaces.gronwall_integral_le`: the integral form of Grönwall's inequality for a
  continuous real-valued function on `[a, b]`, proved from Mathlib's differential Grönwall lemma
  `le_gronwallBound_of_liminf_deriv_right_le`.
* `AnalysisBase.TimeSpaces.lipschitz_flow_stability`: exponential stability
  `‖u t - v t‖ ≤ exp (L * t) * ‖u 0 - v 0‖` on `[0, +∞)` for solutions of `u' = F ∘ u` with
  `L`-Lipschitz vector field `F`, proved from `dist_le_of_trajectories_ODE` (which rests on
  `norm_le_gronwallBound_of_norm_deriv_right_le`).
* `AnalysisBase.TimeSpaces.exists_unique_global_cauchy_lipschitz`: global existence, `C¹`
  regularity, and uniqueness on `[0, +∞)` for `u'(t) = F(u(t))`, `u(0) = u₀`, proved by iterating
  Mathlib's local `IsPicardLindelof` existence with uniform step `(L + 1)⁻¹` and gluing via
  `ODE_solution_unique`.
-/

open Set
open scoped NNReal Topology

namespace AnalysisBase.TimeSpaces

/-- **Integral form of Grönwall's inequality.** If a continuous function `φ : ℝ → ℝ` on `[a, b]`
satisfies `φ t ≤ C + L * ∫ s in a..t, φ s` for all `t ∈ [a, b]` with `0 ≤ L`, then
`φ t ≤ C * exp (L * (t - a))` for all `t ∈ [a, b]`. -/
theorem gronwall_integral_le {φ : ℝ → ℝ} {a b C L : ℝ}
    (hL : 0 ≤ L) (hφ : ContinuousOn φ (Icc a b))
    (hbound : ∀ t ∈ Icc a b, φ t ≤ C + L * ∫ s in a..t, φ s) :
    ∀ t ∈ Icc a b, φ t ≤ C * Real.exp (L * (t - a)) := by
  intro t ht
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simpa using hbound t ht
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  let I : ℝ → ℝ := fun x => ∫ s in a..x, φ s
  have hI_deriv_Icc : ∀ x ∈ Icc a b, HasDerivWithinAt I (φ x) (Icc a b) x := by
    intro x hx
    have : Fact (x ∈ Icc a b) := ⟨hx⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hφ.mono (uIcc_subset_Icc ha_mem hx)).intervalIntegrable)
      (hφ.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
      (hφ x hx)
  have hI_cont : ContinuousOn I (Icc a b) := HasDerivWithinAt.continuousOn hI_deriv_Icc
  have hI_deriv_right : ∀ x ∈ Ico a b, HasDerivWithinAt I (φ x) (Ici x) x := by
    intro x hx
    have hx_Icc : x ∈ Icc a b := Ico_subset_Icc_self hx
    have h_sub : Ico x b ⊆ Icc a b := fun y hy => ⟨hx.1.trans hy.1, hy.2.le⟩
    have h_nhds : Ico x b ∈ 𝓝[Ici x] x := by
      rw [← Ici_inter_Iio]
      exact inter_mem_nhdsWithin _ (Iio_mem_nhds hx.2)
    exact ((hI_deriv_Icc x hx_Icc).mono h_sub).mono_of_mem_nhdsWithin h_nhds
  have hI_le : I t ≤ gronwallBound 0 L C (t - a) :=
    le_gronwallBound_of_liminf_deriv_right_le hI_cont
      (fun x hx _r hr => (hI_deriv_right x hx).liminf_right_slope_le hr)
      (by simp [I])
      (fun x hx => by
        have hb := hbound x (Ico_subset_Icc_self hx)
        linarith)
      t ht
  have hgb : gronwallBound 0 L C (t - a) = C / L * (Real.exp (L * (t - a)) - 1) := by
    simp [gronwallBound_of_K_ne_0 hL_pos.ne']
  have hmul : L * I t ≤ L * (C / L * (Real.exp (L * (t - a)) - 1)) :=
    mul_le_mul_of_nonneg_left (hI_le.trans_eq hgb) hL
  have hcancel : L * (C / L * (Real.exp (L * (t - a)) - 1)) = C * Real.exp (L * (t - a)) - C := by
    have hL_ne : L ≠ 0 := hL_pos.ne'
    field_simp [hL_ne]
  linarith [hbound t ht, hmul, hcancel]

/-- **Exponential stability of a globally Lipschitz flow.** Any two solutions `u, v` on `[0, +∞)`
of `u'(t) = F(u(t))` for an `L`-Lipschitz vector field `F : E → E` satisfy
`‖u t - v t‖ ≤ exp (L * t) * ‖u 0 - v 0‖` for all `t ∈ [0, +∞)`. -/
theorem lipschitz_flow_stability {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {L : ℝ≥0} (hF : LipschitzWith L F) {u v : ℝ → E}
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (F (u t)) (Ici 0) t)
    (hv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v (F (v t)) (Ici 0) t) :
    ∀ t ∈ Ici (0 : ℝ), ‖u t - v t‖ ≤ Real.exp (L * t) * ‖u 0 - v 0‖ := by
  intro t ht
  have ht0 : (0 : ℝ) ≤ t := ht
  have hu_cont : ContinuousOn u (Icc 0 t) :=
    (HasDerivWithinAt.continuousOn hu).mono Icc_subset_Ici_self
  have hv_cont : ContinuousOn v (Icc 0 t) :=
    (HasDerivWithinAt.continuousOn hv).mono Icc_subset_Ici_self
  have hu_right : ∀ s ∈ Ico 0 t, HasDerivWithinAt u (F (u s)) (Ici s) s :=
    fun s hs => (hu s hs.1).mono (Ici_subset_Ici.mpr hs.1)
  have hv_right : ∀ s ∈ Ico 0 t, HasDerivWithinAt v (F (v s)) (Ici s) s :=
    fun s hs => (hv s hs.1).mono (Ici_subset_Ici.mpr hs.1)
  have hdist :=
    dist_le_of_trajectories_ODE (v := fun _ => F) (fun _ => hF) hu_cont hu_right hv_cont hv_right
      (le_refl (dist (u 0) (v 0))) t ⟨ht0, le_rfl⟩
  simpa [dist_eq_norm, mul_comm] using hdist

section CauchyLipschitzHelpers

private lemma exists_local_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} {L : ℝ≥0} (hF : LipschitzWith L F) (t₀ : ℝ) (x₀ : E) :
    let δ : ℝ := ((L : ℝ) + 1)⁻¹
    ∃ w : ℝ → E, w t₀ = x₀ ∧
      ∀ t ∈ Icc t₀ (t₀ + δ), HasDerivWithinAt w (F (w t)) (Icc t₀ (t₀ + δ)) t := by
  intro δ
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := inv_pos.mpr hL1
  let a : ℝ≥0 := ‖F x₀‖₊
  let M : ℝ≥0 := (L + 1) * a
  have ht₀ : t₀ ∈ Icc t₀ (t₀ + δ) := ⟨le_rfl, by linarith⟩
  have hb : ∀ x ∈ Metric.closedBall x₀ a, ‖F x‖ ≤ M := by
    intro x hx
    have hx' : ‖x - x₀‖ ≤ ‖F x₀‖ := by simpa [Metric.mem_closedBall, dist_eq_norm, a] using hx
    calc
      ‖F x‖ ≤ ‖F x - F x₀‖ + ‖F x₀‖ := norm_le_norm_sub_add (F x) (F x₀)
      _ ≤ (L : ℝ) * ‖x - x₀‖ + ‖F x₀‖ := by gcongr; exact hF.norm_sub_le x x₀
      _ ≤ (L : ℝ) * ‖F x₀‖ + ‖F x₀‖ := by gcongr
      _ = (M : ℝ) := by
        simp [M, a]
        ring
  have hm : (M : ℝ) * max (t₀ + δ - t₀) (t₀ - t₀) ≤ (a : ℝ) - (0 : ℝ≥0) := by
    have hcalc : (M : ℝ) * δ = (a : ℝ) := by
      change (((L : ℝ) + 1) * (a : ℝ)) * ((L : ℝ) + 1)⁻¹ = (a : ℝ)
      field_simp [hL1.ne']
    simp [max_eq_left hδ_pos.le, hcalc]
  have hPL : IsPicardLindelof (fun _ => F) ⟨t₀, ht₀⟩ x₀ a 0 M L :=
    IsPicardLindelof.of_time_independent hb hF.lipschitzOnWith hm
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private lemma unique_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {L : ℝ≥0} (hF : LipschitzWith L F) {b : ℝ} {f g : ℝ → E}
    (hf : ∀ t ∈ Icc 0 b, HasDerivWithinAt f (F (f t)) (Icc 0 b) t)
    (hg : ∀ t ∈ Icc 0 b, HasDerivWithinAt g (F (g t)) (Icc 0 b) t)
    (h0 : f 0 = g 0) :
    EqOn f g (Icc 0 b) := by
  have to_right : ∀ {w : ℝ → E},
      (∀ t ∈ Icc 0 b, HasDerivWithinAt w (F (w t)) (Icc 0 b) t) →
      ∀ t ∈ Ico 0 b, HasDerivWithinAt w (F (w t)) (Ici t) t := by
    intro w hw t ht
    have h_sub : Ico t b ⊆ Icc 0 b := fun s hs => ⟨ht.1.trans hs.1, hs.2.le⟩
    have h_nhds : Ico t b ∈ 𝓝[Ici t] t := by
      rw [← Ici_inter_Iio]
      exact inter_mem_nhdsWithin _ (Iio_mem_nhds ht.2)
    exact ((hw t (Ico_subset_Icc_self ht)).mono h_sub).mono_of_mem_nhdsWithin h_nhds
  exact ODE_solution_unique (v := fun _ => F) (fun _ => hF)
    (HasDerivWithinAt.continuousOn hf) (to_right hf)
    (HasDerivWithinAt.continuousOn hg) (to_right hg) h0

private lemma exists_on_Icc_nsmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} {L : ℝ≥0} (hF : LipschitzWith L F) (u₀ : E) :
    let δ : ℝ := ((L : ℝ) + 1)⁻¹
    ∀ n : ℕ, ∃ u : ℝ → E, u 0 = u₀ ∧
      ∀ t ∈ Icc 0 (((n : ℝ) + 1) * δ),
        HasDerivWithinAt u (F (u t)) (Icc 0 (((n : ℝ) + 1) * δ)) t := by
  intro δ
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := inv_pos.mpr hL1
  intro n
  induction n with
  | zero =>
    simpa [zero_add, one_mul] using exists_local_step hF 0 u₀
  | succ n ih =>
    obtain ⟨u, hu0, hu⟩ := ih
    set T : ℝ := ((n : ℝ) + 1) * δ
    have hT_pos : 0 < T := by positivity
    obtain ⟨w, hwT, hw⟩ := exists_local_step hF T (u T)
    let g : ℝ → E := fun t => if t ≤ T then u t else w t
    have hg_left : ∀ t ∈ Icc 0 T, g t = u t := fun t ht => ite_eq_left ht.2
    have hg_right : ∀ t ∈ Icc T (T + δ), g t = w t := by
      intro t ht
      by_cases hle : t ≤ T
      · have h_eq : t = T := le_antisymm hle ht.1
        subst h_eq
        simp [g, hwT]
      · simp [g, hle]
    have hg_deriv_left : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (F (g t)) (Icc 0 T) t := by
      intro t ht
      have hd := (hu t ht).congr_of_mem hg_left ht
      rwa [← hg_left t ht] at hd
    have hg_deriv_right : ∀ t ∈ Icc T (T + δ), HasDerivWithinAt g (F (g t)) (Icc T (T + δ)) t := by
      intro t ht
      have hd := (hw t ht).congr_of_mem hg_right ht
      rwa [← hg_right t ht] at hd
    have hT_next : (((n + 1 : ℕ) : ℝ) + 1) * δ = T + δ := by
      simp [T]
      ring
    refine ⟨g, ?_, ?_⟩
    · simp [g, hT_pos.le, hu0]
    · rw [hT_next]
      intro t ht
      rcases lt_trichotomy t T with hlt | heq | hgt
      · have h_nhds : Icc 0 T ∈ 𝓝[Icc 0 (T + δ)] t := by
          refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt)) ?_
          intro s hs
          exact ⟨hs.1.1, hs.2.le⟩
        exact (hg_deriv_left t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin h_nhds
      · rw [heq]
        have hunion : Icc 0 T ∪ Icc T (T + δ) = Icc 0 (T + δ) :=
          Icc_union_Icc_eq_Icc hT_pos.le (by linarith)
        rw [← hunion]
        exact (hg_deriv_left T ⟨hT_pos.le, le_rfl⟩).union
          (hg_deriv_right T ⟨le_rfl, by linarith⟩)
      · have h_nhds : Icc T (T + δ) ∈ 𝓝[Icc 0 (T + δ)] t := by
          refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hgt)) ?_
          intro s hs
          exact ⟨hs.2.le, hs.1.2⟩
        exact (hg_deriv_right t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin h_nhds

end CauchyLipschitzHelpers

/-- **Global Cauchy–Lipschitz–Picard theorem on `[0, +∞)`** (Brezis, Theorem 7.3). For a globally
`L`-Lipschitz vector field `F : E → E` on a real Banach space `E` and any initial datum `u₀ ∈ E`,
there exists a `C¹` solution `u : ℝ → E` on `[0, +∞)` of `u'(t) = F(u(t))`, `u(0) = u₀`, and it is
unique on `[0, +∞)`. -/
theorem exists_unique_global_cauchy_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : E → E} {L : ℝ≥0}
    (hF : LipschitzWith L F) (u₀ : E) :
    ∃ u : ℝ → E, ContDiffOn ℝ 1 u (Ici 0) ∧ u 0 = u₀ ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (F (u t)) (Ici 0) t) ∧
      ∀ v : ℝ → E, v 0 = u₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v (F (v t)) (Ici 0) t) →
        EqOn v u (Ici 0) := by
  let δ : ℝ := ((L : ℝ) + 1)⁻¹
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := inv_pos.mpr hL1
  choose uSeq huSeq0 huSeq using exists_on_Icc_nsmul hF u₀
  have huSeq_coherent : ∀ {n m : ℕ}, n ≤ m →
      EqOn (uSeq n) (uSeq m) (Icc 0 (((n : ℝ) + 1) * δ)) := by
    intro n m hnm
    have hsub : Icc 0 (((n : ℝ) + 1) * δ) ⊆ Icc 0 (((m : ℝ) + 1) * δ) := by
      refine Icc_subset_Icc_right ?_
      have hnm' : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
      nlinarith
    exact unique_on_Icc hF (huSeq n)
      (fun t ht => (huSeq m t (hsub ht)).mono hsub)
      ((huSeq0 n).trans (huSeq0 m).symm)
  let idx : ℝ → ℕ := fun t => ⌊max t 0 / δ⌋₊
  let u : ℝ → E := fun t => uSeq (idx t) t
  have ht_lt_idx : ∀ t : ℝ, 0 ≤ t → t < (((idx t : ℝ) + 1) * δ) := by
    intro t ht0
    have hfloor : t / δ < (idx t : ℝ) + 1 := by
      simpa [idx, max_eq_left ht0] using Nat.lt_floor_add_one (t / δ)
    exact (div_lt_iff₀ hδ_pos).mp hfloor
  have hu_eq_seq : ∀ (n : ℕ), EqOn u (uSeq n) (Icc 0 (((n : ℝ) + 1) * δ)) := by
    intro n t ht
    have ht_idx : t ∈ Icc 0 (((idx t : ℝ) + 1) * δ) := ⟨ht.1, (ht_lt_idx t ht.1).le⟩
    have h1 := huSeq_coherent (le_max_right n (idx t)) ht_idx
    have h2 := huSeq_coherent (le_max_left n (idx t)) ht
    exact h1.trans h2.symm
  have hu0 : u 0 = u₀ := by
    have h0_mem : (0 : ℝ) ∈ Icc 0 ((((0 : ℕ) : ℝ) + 1) * δ) := ⟨le_rfl, by positivity⟩
    rw [hu_eq_seq 0 h0_mem, huSeq0 0]
  have hu_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (F (u t)) (Ici 0) t := by
    intro t ht
    let n : ℕ := idx t
    have hlt : t < ((n : ℝ) + 1) * δ := ht_lt_idx t ht
    have ht_mem : t ∈ Icc 0 (((n : ℝ) + 1) * δ) := ⟨ht, hlt.le⟩
    have hd_Icc : HasDerivWithinAt u (F (u t)) (Icc 0 (((n : ℝ) + 1) * δ)) t := by
      have hd := (huSeq n t ht_mem).congr_of_mem (hu_eq_seq n) ht_mem
      rwa [← hu_eq_seq n ht_mem] at hd
    have h_nhds : Icc 0 (((n : ℝ) + 1) * δ) ∈ 𝓝[Ici 0] t := by
      refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt)) ?_
      intro s hs
      exact ⟨hs.1, hs.2.le⟩
    exact hd_Icc.mono_of_mem_nhdsWithin h_nhds
  have hu_c1 : ContDiffOn ℝ 1 u (Ici 0) := by
    have hs : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
    rw [contDiffOn_one_iff_derivWithin hs]
    refine ⟨fun t ht => (hu_deriv t ht).differentiableWithinAt, ?_⟩
    have hu_cont : ContinuousOn u (Ici 0) := HasDerivWithinAt.continuousOn hu_deriv
    have hFu_cont : ContinuousOn (fun t => F (u t)) (Ici 0) :=
      hF.continuous.comp_continuousOn hu_cont
    exact hFu_cont.congr fun t ht => (hu_deriv t ht).derivWithin (hs t ht)
  refine ⟨u, hu_c1, hu0, hu_deriv, ?_⟩
  intro v hv0 hv_deriv t ht
  have hstab := lipschitz_flow_stability hF hv_deriv hu_deriv t ht
  have hzero : ‖v t - u t‖ ≤ 0 := by simpa [hv0, hu0] using hstab
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

end AnalysisBase.TimeSpaces
