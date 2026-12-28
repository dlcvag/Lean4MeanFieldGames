/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Global Cauchy-Lipschitz-Picard theorem

Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011),
Theorem 7.3 (p. 184): let `E` be a Banach space and `F : E → E` a Lipschitz map. For every
`u₀ ∈ E` there is a unique `u ∈ C¹([0, ∞); E)` with `u' = F(u)` on `[0, ∞)` and `u(0) = u₀`.

Brezis proves this by a contraction in a weighted space of continuous functions. Here we use
Mathlib's local Picard-Lindelöf theorem (`IsPicardLindelof`) and its Gronwall uniqueness
(`ODE_solution_unique_of_mem_Icc_right`): since `F` is globally Lipschitz, the local step length
`1 / (2 K)` does not depend on the initial point, so solutions on `[0, n / (2K)]` can be glued
for all `n` (`glue`).
-/

open Set Metric
open scoped NNReal

namespace AnalysisBase.FunctionalAnalysis

section Step

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- One local step of uniform length: if `F` is `K`-Lipschitz, `K ≥ 1`, then for every initial
point `x` there is a solution of `v' = F(v)`, `v 0 = x`, on `[0, 1 / (2 K)]`. -/
private theorem exists_local_step {F : E → E} {K : ℝ≥0} (hK : 1 ≤ K) (hF : LipschitzWith K F) (x : E) :
    ∃ v : ℝ → E, v 0 = x ∧ ∀ t ∈ Icc (0 : ℝ) (1 / (2 * (K : ℝ))),
      HasDerivWithinAt v (F (v t)) (Icc 0 (1 / (2 * (K : ℝ)))) t := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast lt_of_lt_of_le one_pos hK
  set δ : ℝ := 1 / (2 * (K : ℝ)) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  let a : ℝ≥0 := 2 * (‖F x‖₊ + 1) / K
  let L' : ℝ≥0 := ‖F x‖₊ + K * a
  have hPL : IsPicardLindelof (fun (_ : ℝ) (y : E) => F y) (tmin := 0) (tmax := δ)
      ⟨0, le_rfl, hδ0⟩ x a 0 L' K := by
    refine ⟨fun t _ => hF.lipschitzOnWith, fun y _ => continuousOn_const, fun t _ y hy => ?_, ?_⟩
    · have h1 : dist (F y) (F x) ≤ K * dist y x := hF.dist_le_mul y x
      have h2 : dist y x ≤ a := mem_closedBall.1 hy
      have h3 : ‖F y‖ ≤ ‖F x‖ + dist (F y) (F x) := by
        rw [dist_eq_norm]; exact norm_le_norm_add_norm_sub' (F y) (F x)
      have h4 : (K : ℝ) * dist y x ≤ K * a := by gcongr
      show ‖F y‖ ≤ ((‖F x‖₊ + K * a : ℝ≥0) : ℝ)
      push_cast
      linarith
    · show (L' : ℝ) * max (δ - 0) (0 - 0) ≤ (a : ℝ) - ((0 : ℝ≥0) : ℝ)
      have hm : max (δ - 0) (0 - 0) = δ := by
        rw [sub_zero, sub_zero]; exact max_eq_left hδ0
      rw [hm, hδ, NNReal.coe_zero, sub_zero]
      simp only [L']
      simp only [a]
      push_cast
      have hn : (0 : ℝ) ≤ ‖F x‖ := norm_nonneg _
      field_simp
      nlinarith
  obtain ⟨α, h0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, h0, hα⟩

end Step

section Glue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gluing of local solutions: `glue s δ u₀ n` is a function `ℝ → E` which starts at `u₀` and,
on each `[k δ, (k+1) δ]`, `k < n`, follows the local solution `s x` started at the value `x` the
previous piece reached. Beyond `n δ` it is not used. -/
noncomputable def glue (s : E → ℝ → E) (δ : ℝ) (u₀ : E) : ℕ → ℝ → E
  | 0 => fun _ => u₀
  | n + 1 => fun t =>
      if t ≤ n * δ then glue s δ u₀ n t else s (glue s δ u₀ n (n * δ)) (t - n * δ)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem glue_succ_of_le {s : E → ℝ → E} {δ : ℝ} {u₀ : E} {n : ℕ} {t : ℝ} (h : t ≤ n * δ) :
    glue s δ u₀ (n + 1) t = glue s δ u₀ n t := by
  simp [glue, h]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem glue_eq_of_le {s : E → ℝ → E} {δ : ℝ} (hδ : 0 ≤ δ) {u₀ : E} {n m : ℕ} (hnm : n ≤ m)
    {t : ℝ} (ht : t ≤ n * δ) : glue s δ u₀ m t = glue s δ u₀ n t := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [glue_succ_of_le (ht.trans (by gcongr)), ih]

private theorem hasDerivWithinAt_shift {v : ℝ → E} {d : E} {δ N t : ℝ}
    (h : HasDerivWithinAt v d (Icc 0 δ) (t - N)) :
    HasDerivWithinAt (fun s => v (s - N)) d (Icc N (N + δ)) t := by
  have h1 : HasDerivWithinAt (fun s : ℝ => s - N) 1 (Icc N (N + δ)) t :=
    (hasDerivWithinAt_id t _).sub_const N
  have hmaps : Set.MapsTo (fun s : ℝ => s - N) (Icc N (N + δ)) (Icc 0 δ) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h2 : HasDerivWithinAt (v ∘ fun s : ℝ => s - N) ((1 : ℝ) • d) (Icc N (N + δ)) t :=
    HasDerivWithinAt.scomp t h h1 hmaps
  rw [one_smul] at h2
  exact h2

private theorem hasDerivWithinAt_of_eq_singleton {f : ℝ → E} {f' : E} {x : ℝ} :
    HasDerivWithinAt f f' {x} x := by
  rw [hasDerivWithinAt_iff_isLittleO, nhdsWithin_singleton]
  simp

/-- The glued function solves `u' = F(u)` on `[0, n δ]`, provided each local piece `s x` starts at
`x` and solves it on `[0, δ]`. -/
private theorem glue_hasDerivWithinAt {F : E → E} {s : E → ℝ → E} {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ x, s x 0 = x ∧ ∀ t ∈ Icc (0 : ℝ) δ, HasDerivWithinAt (s x) (F (s x t)) (Icc 0 δ) t)
    (u₀ : E) (n : ℕ) :
    glue s δ u₀ n 0 = u₀ ∧ ∀ t ∈ Icc (0 : ℝ) (n * δ),
      HasDerivWithinAt (glue s δ u₀ n) (F (glue s δ u₀ n t)) (Icc 0 (n * δ)) t := by
  induction n with
  | zero =>
    refine ⟨rfl, fun t ht => ?_⟩
    have : t = 0 := by simpa using ht
    subst this
    simp only [Nat.cast_zero, zero_mul, Icc_self]
    exact hasDerivWithinAt_of_eq_singleton
  | succ n ih =>
    obtain ⟨ih0, ih1⟩ := ih
    set N : ℝ := n * δ with hN
    have hN0 : 0 ≤ N := by positivity
    set g := glue s δ u₀ (n + 1) with hg
    set x := glue s δ u₀ n N with hx
    obtain ⟨hs0, hs1⟩ := hs x
    have hg0 : g 0 = u₀ := by
      rw [hg, glue_succ_of_le (by simpa using hN0)]; exact ih0
    have hgN : g N = x := glue_succ_of_le le_rfl
    -- left piece
    have hleft : ∀ t ∈ Icc 0 N, HasDerivWithinAt g (F (g t)) (Icc 0 N) t := by
      intro t ht
      have h := ih1 t ht
      have heq : g t = glue s δ u₀ n t := glue_succ_of_le ht.2
      rw [heq]
      exact h.congr (fun y hy => glue_succ_of_le hy.2) heq
    -- right piece
    have hrightEq : ∀ t ∈ Icc N (N + δ), g t = s x (t - N) := by
      intro t ht
      rcases ht.1.eq_or_lt with h | h
      · subst h; rw [hgN, sub_self, hs0]
      · have : ¬ t ≤ (n : ℝ) * δ := not_le.2 h
        rw [hg]
        simp only [glue, this, ↓reduceIte]
        rfl
    have hright : ∀ t ∈ Icc N (N + δ), HasDerivWithinAt g (F (g t)) (Icc N (N + δ)) t := by
      intro t ht
      have h := hasDerivWithinAt_shift (hs1 (t - N) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (N := N) (t := t)
      rw [hrightEq t ht]
      exact h.congr (fun y hy => hrightEq y hy) (hrightEq t ht)
    refine ⟨hg0, fun t ht => ?_⟩
    have hset : ((n + 1 : ℕ) : ℝ) * δ = N + δ := by push_cast; rw [hN]; ring
    rw [hset] at ht ⊢
    obtain ⟨ht0, ht1⟩ := ht
    rcases lt_trichotomy t N with h | h | h
    · refine (hleft t ⟨ht0, h.le⟩).mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin.2 ⟨Iio N, isOpen_Iio, h, fun y hy => ⟨hy.2.1, hy.1.le⟩⟩
    · have := (hleft t ⟨ht0, h.le⟩).union (hright t ⟨h.ge, ht1⟩)
      rwa [Icc_union_Icc_eq_Icc hN0 (le_add_of_nonneg_right hδ.le)] at this
    · refine (hright t ⟨h.le, ht1⟩).mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin.2 ⟨Ioi N, isOpen_Ioi, h, fun y hy => ⟨hy.1.le, hy.2.2⟩⟩

end Glue

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- `IsSolution F u₀ u`: `u : ℝ → E` restricted to `[0, ∞)` is a `C¹` solution of
`du/dt = F(u)`, `u(0) = u₀` (derivatives at `0` are one-sided, as for Brezis's
`C¹([0, +∞); E)`). -/
def IsSolution (F : E → E) (u₀ : E) (u : ℝ → E) : Prop :=
  u 0 = u₀ ∧ ContDiffOn ℝ 1 u (Ici 0) ∧
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (F (u t)) (Ici 0) t

omit [CompleteSpace E] in
/-- A solution of the ODE on `[0, ∞)` with Lipschitz `F` is `C¹` there. -/
private theorem contDiffOn_of_hasDerivWithinAt {F : E → E} {L : ℝ≥0} (hF : LipschitzWith L F)
    {u : ℝ → E} (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (F (u t)) (Ici 0) t) :
    ContDiffOn ℝ 1 u (Ici 0) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  have hcont : ContinuousOn u (Ici 0) := fun t ht => (hu t ht).continuousWithinAt
  refine ⟨fun t ht => (hu t ht).differentiableWithinAt, ?_⟩
  have : EqOn (derivWithin u (Ici 0)) (fun t => F (u t)) (Ici 0) := fun t ht =>
    (hu t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  exact (hF.continuous.comp_continuousOn hcont).congr this

omit [CompleteSpace E] in
/-- Uniqueness for the ODE `u' = F(u)` on `[0, ∞)` with `F` Lipschitz: two solutions with the
same initial value agree on `[0, ∞)`. Rests on Mathlib's `ODE_solution_unique_of_mem_Icc_right`. -/
private theorem eqOn_of_hasDerivWithinAt {F : E → E} {L : ℝ≥0} (hF : LipschitzWith L F) {u w : ℝ → E}
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (F (u t)) (Ici 0) t)
    (hw : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w (F (w t)) (Ici 0) t) (h0 : u 0 = w 0) :
    EqOn u w (Ici 0) := fun t ht =>
  ODE_solution_unique_of_mem_Icc_right (b := t) (v := fun _ => F) (s := fun _ => univ)
    (fun _ _ => hF.lipschitzOnWith)
    (fun y hy => (hu y hy.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun y hy => (hu y hy.1).mono (Ici_subset_Ici.2 hy.1))
    (fun _ _ => mem_univ _)
    (fun y hy => (hw y hy.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun y hy => (hw y hy.1).mono (Ici_subset_Ici.2 hy.1))
    (fun _ _ => mem_univ _) h0 ⟨ht, le_rfl⟩

/-- Brezis, Theorem 7.3 (Cauchy, Lipschitz, Picard) (p. 184): let `E` be a Banach space and
`F : E → E` Lipschitz (`LipschitzWith L F`). For every `u₀ ∈ E` there is a unique solution
`u ∈ C¹([0, +∞); E)` of `du/dt = F(u)` on `[0, +∞)`, `u(0) = u₀`.

`u` is a function `ℝ → E` of which only the restriction to `[0, ∞)` matters, so uniqueness is
stated as agreement on `[0, ∞)` (`Set.EqOn`). `IsSolution` is the book's problem (4) with `u`
`C¹` on `[0, ∞)` and one-sided derivative at `0`. Brezis's contraction in a weighted space is
replaced by Mathlib's local Picard-Lindelöf theorem glued along intervals of the uniform length
`1 / (2 max(L, 1))` (`glue_hasDerivWithinAt`), with uniqueness from Mathlib's Grönwall
argument (`eqOn_of_hasDerivWithinAt`). -/
theorem exists_unique_solution_of_lipschitz {F : E → E} {L : ℝ≥0} (hF : LipschitzWith L F)
    (u₀ : E) :
    ∃ u : ℝ → E, IsSolution F u₀ u ∧ ∀ w : ℝ → E, IsSolution F u₀ w → EqOn w u (Ici 0) := by
  set K : ℝ≥0 := max L 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hF' : LipschitzWith K F := hF.weaken (le_max_left _ _)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast lt_of_lt_of_le one_pos hK1
  set δ : ℝ := 1 / (2 * (K : ℝ)) with hδ
  have hδ0 : 0 < δ := by positivity
  choose s hs using fun x => exists_local_step hK1 hF' x
  have hglue := glue_hasDerivWithinAt (F := F) hδ0 hs u₀
  set u : ℝ → E := fun t => glue s δ u₀ ⌈t / δ⌉₊ t with hu
  have hu_eq : ∀ (n : ℕ) (t : ℝ), t ≤ n * δ → u t = glue s δ u₀ n t := by
    intro n t ht
    have hm : t ≤ (⌈t / δ⌉₊ : ℝ) * δ := by
      have := Nat.le_ceil (t / δ)
      calc t = t / δ * δ := by field_simp
        _ ≤ _ := by gcongr
    rcases le_total ⌈t / δ⌉₊ n with h | h
    · exact (glue_eq_of_le hδ0.le h hm).symm ▸ rfl
    · exact glue_eq_of_le hδ0.le h ht
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (F (u t)) (Ici 0) t := by
    intro t ht
    set n : ℕ := ⌈t / δ⌉₊ + 1 with hn
    have htn : t < n * δ := by
      have hm : t ≤ (⌈t / δ⌉₊ : ℝ) * δ := by
        have := Nat.le_ceil (t / δ)
        calc t = t / δ * δ := by field_simp
          _ ≤ _ := by gcongr
      rw [hn]; push_cast; nlinarith
    have h := (hglue n).2 t ⟨ht, htn.le⟩
    have hmem : Icc 0 ((n : ℝ) * δ) ∈ nhdsWithin t (Ici 0) :=
      mem_nhdsWithin.2 ⟨Iio (n * δ), isOpen_Iio, htn, fun y hy => ⟨hy.2, hy.1.le⟩⟩
    have h2 := h.mono_of_mem_nhdsWithin hmem
    have hev : u =ᶠ[nhdsWithin t (Ici 0)] glue s δ u₀ n :=
      Filter.eventuallyEq_of_mem hmem (fun y hy => hu_eq n y hy.2)
    rw [← hu_eq n t htn.le] at h2
    exact h2.congr_of_eventuallyEq hev (hu_eq n t htn.le)
  have hu0 : u 0 = u₀ := by
    rw [hu_eq 1 0 (by simp; exact hδ0.le)]
    exact (hglue 1).1
  refine ⟨u, ⟨hu0, contDiffOn_of_hasDerivWithinAt hF hderiv, hderiv⟩, ?_⟩
  rintro w ⟨hw0, -, hw⟩
  exact eqOn_of_hasDerivWithinAt hF hw hderiv (hw0.trans hu0.symm)

end Main

end AnalysisBase.FunctionalAnalysis
