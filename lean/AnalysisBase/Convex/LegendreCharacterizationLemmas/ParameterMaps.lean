/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.ExtendedRealConvexity
import AnalysisBase.Convex.Biconjugation
import AnalysisBase.Convex.AffineCollineation
import AnalysisBase.Convex.LegendreCharacterizationLemmas.Basic

/-!
# Parameter maps and Lemma C.8

Second part of `AnalysisBase.Convex.LegendreCharacterizationLemmas`: the parameter maps `G₁`
and `G₂`, Remark C.7, and Lemma C.8.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology Matrix
open scoped Affine

namespace AnalysisBase.Convex

/-! ### Parameter maps `G₁` and `G₂`, Remark C.7, and Lemma C.8 -/

/-- The parameter map `G₁ : ℝⁿ × ℝ → ℝⁿ × ℝ` (`appendix-L-characterization.tex`, lines 245–248)
sending `(z, c)` to the unique `(a, s)` with `T (deltaFn z c) = affineFn a s`. -/
noncomputable def deltaToAffineMap {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T) :
    EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ :=
  fun p =>
    let h := orderReversingInvolution_deltaFn_exists_affineFn hT p.1 p.2
    (h.choose, h.choose_spec.choose)

/-- The parameter map `G₂ : ℝⁿ × ℝ → ℝⁿ × ℝ` (`appendix-L-characterization.tex`, lines 249–252)
sending `(a, s)` to the unique `(z, c)` with `T (affineFn a s) = deltaFn z c`. -/
noncomputable def affineToDeltaMap {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T) :
    EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ :=
  fun q =>
    let h := orderReversingInvolution_affineFn_exists_deltaFn hT q.1 q.2
    (h.choose, h.choose_spec.choose)

/-- An order-reversing involution maps a delta-type function to the affine function with
parameters `deltaToAffineMap hT p`. -/
lemma T_deltaFn_eq_affineFn {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    T (deltaFn p.1 p.2) = affineFn (deltaToAffineMap hT p).1 (deltaToAffineMap hT p).2 :=
  (orderReversingInvolution_deltaFn_exists_affineFn hT p.1 p.2).choose_spec.choose_spec

private lemma T_affineFn_eq_deltaFn {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T) (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    T (affineFn q.1 q.2) = deltaFn (affineToDeltaMap hT q).1 (affineToDeltaMap hT q).2 :=
  (orderReversingInvolution_affineFn_exists_deltaFn hT q.1 q.2).choose_spec.choose_spec

private lemma affineToDeltaMap_deltaToAffineMap {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    affineToDeltaMap hT (deltaToAffineMap hT p) = p := by
  have h1 := T_affineFn_eq_deltaFn hT (deltaToAffineMap hT p)
  rw [← T_deltaFn_eq_affineFn hT p, hT.2.1 (deltaFn_mem_cvxClass p.1 p.2)] at h1
  have h2 := eq_of_deltaFn_eq_deltaFn h1.symm
  exact Prod.ext h2.1 h2.2

private lemma deltaToAffineMap_affineToDeltaMap {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T) (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    deltaToAffineMap hT (affineToDeltaMap hT q) = q := by
  have h1 := T_deltaFn_eq_affineFn hT (affineToDeltaMap hT q)
  rw [← T_affineFn_eq_deltaFn hT q, hT.2.1 (affineFn_mem_cvxClass q.1 q.2)] at h1
  have h2 := eq_of_affineFn_eq_affineFn h1.symm
  exact Prod.ext h2.1 h2.2

/-- `deltaToAffineMap` is injective. -/
lemma deltaToAffineMap_injective {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T) : Function.Injective (deltaToAffineMap hT) :=
  Function.LeftInverse.injective (affineToDeltaMap_deltaToAffineMap hT)

/-- `deltaToAffineMap` is surjective. -/
lemma deltaToAffineMap_surjective {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T) : Function.Surjective (deltaToAffineMap hT) :=
  Function.RightInverse.surjective (deltaToAffineMap_affineToDeltaMap hT)

/-- `deltaToAffineMap` preserves the slope along a vertical line and reverses the order of the
offsets. -/
lemma deltaToAffineMap_vertical {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T) (z : EuclideanSpace ℝ (Fin n)) (c₁ c₂ : ℝ) :
    (deltaToAffineMap hT (z, c₁)).1 = (deltaToAffineMap hT (z, c₂)).1 ∧
      (c₁ ≤ c₂ ↔ (deltaToAffineMap hT (z, c₂)).2 ≤ (deltaToAffineMap hT (z, c₁)).2) := by
  have hmono : ∀ u v : ℝ, u ≤ v →
      (deltaToAffineMap hT (z, v)).1 = (deltaToAffineMap hT (z, u)).1 ∧
        (deltaToAffineMap hT (z, v)).2 ≤ (deltaToAffineMap hT (z, u)).2 := by
    intro u v huv
    have hle : deltaFn z u ≤ deltaFn z v := fun x => by
      by_cases hx : x = z
      · subst hx; simpa [deltaFn_self] using huv
      · simp [deltaFn_ne hx]
    have hTle := hT.2.2 (deltaFn_mem_cvxClass z u) (deltaFn_mem_cvxClass z v) hle
    rw [T_deltaFn_eq_affineFn hT (z, u), T_deltaFn_eq_affineFn hT (z, v)] at hTle
    exact eq_of_affineFn_le_affineFn hTle
  have h1 : (deltaToAffineMap hT (z, c₁)).1 = (deltaToAffineMap hT (z, c₂)).1 := by
    rcases le_total c₁ c₂ with h | h
    · exact (hmono c₁ c₂ h).1.symm
    · exact (hmono c₂ c₁ h).1
  refine ⟨h1, ⟨fun h => (hmono c₁ c₂ h).2, fun h => ?_⟩⟩
  have hle : affineFn (deltaToAffineMap hT (z, c₂)).1 (deltaToAffineMap hT (z, c₂)).2 ≤
      affineFn (deltaToAffineMap hT (z, c₁)).1 (deltaToAffineMap hT (z, c₁)).2 := by
    intro x
    rw [h1]
    simp only [affineFn, EReal.coe_le_coe_iff]
    linarith
  rw [← T_deltaFn_eq_affineFn hT (z, c₂), ← T_deltaFn_eq_affineFn hT (z, c₁),
    ← orderReversingInvolution_le_iff hT (deltaFn_mem_cvxClass z c₁)
      (deltaFn_mem_cvxClass z c₂)] at hle
  exact (eq_of_deltaFn_le_deltaFn hle).2

private lemma affineToDeltaMap_vertical {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T) (a : EuclideanSpace ℝ (Fin n)) (s₁ s₂ : ℝ) :
    (affineToDeltaMap hT (a, s₁)).1 = (affineToDeltaMap hT (a, s₂)).1 ∧
      (s₁ ≤ s₂ ↔ (affineToDeltaMap hT (a, s₂)).2 ≤ (affineToDeltaMap hT (a, s₁)).2) := by
  have hmono : ∀ u v : ℝ, u ≤ v →
      (affineToDeltaMap hT (a, v)).1 = (affineToDeltaMap hT (a, u)).1 ∧
        (affineToDeltaMap hT (a, v)).2 ≤ (affineToDeltaMap hT (a, u)).2 := by
    intro u v huv
    have hle : affineFn a u ≤ affineFn a v := fun x => by
      simp only [affineFn, EReal.coe_le_coe_iff]; linarith
    have hTle := hT.2.2 (affineFn_mem_cvxClass a u) (affineFn_mem_cvxClass a v) hle
    rw [T_affineFn_eq_deltaFn hT (a, u), T_affineFn_eq_deltaFn hT (a, v)] at hTle
    exact eq_of_deltaFn_le_deltaFn hTle
  have h1 : (affineToDeltaMap hT (a, s₁)).1 = (affineToDeltaMap hT (a, s₂)).1 := by
    rcases le_total s₁ s₂ with h | h
    · exact (hmono s₁ s₂ h).1.symm
    · exact (hmono s₂ s₁ h).1
  refine ⟨h1, ⟨fun h => (hmono s₁ s₂ h).2, fun h => ?_⟩⟩
  have hle : deltaFn (affineToDeltaMap hT (a, s₂)).1 (affineToDeltaMap hT (a, s₂)).2 ≤
      deltaFn (affineToDeltaMap hT (a, s₁)).1 (affineToDeltaMap hT (a, s₁)).2 := by
    intro x
    rw [h1]
    by_cases hx : x = (affineToDeltaMap hT (a, s₂)).1
    · subst hx; simpa [deltaFn_self] using h
    · simp [deltaFn_ne hx]
  rw [← T_affineFn_eq_deltaFn hT (a, s₂), ← T_affineFn_eq_deltaFn hT (a, s₁),
    ← orderReversingInvolution_le_iff hT (affineFn_mem_cvxClass a s₁)
      (affineFn_mem_cvxClass a s₂)] at hle
  exact (eq_of_affineFn_le_affineFn hle).2

/-- Explicit formula for `ˇmin (deltaFn z₁ c₁, deltaFn z₂ c₂)` when `z₁ ≠ z₂`. -/
private noncomputable def segInfFn {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin n)) (c₁ c₂ : ℝ) :
    EuclideanSpace ℝ (Fin n) → EReal :=
  fun x => by
    classical
    exact if h : ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • z₁ + t • z₂ = x then
      (((1 - h.choose) * c₁ + h.choose * c₂ : ℝ) : EReal)
    else ⊤

private lemma segInfFn_unique_param {n : ℕ} {z₁ z₂ : EuclideanSpace ℝ (Fin n)} (hne : z₁ ≠ z₂)
    {t₁ t₂ : ℝ} (heq : (1 - t₁) • z₁ + t₁ • z₂ = (1 - t₂) • z₁ + t₂ • z₂) : t₁ = t₂ := by
  have h : (t₁ - t₂) • (z₂ - z₁) = 0 := by
    have h1 : (1 - t₁) • z₁ + t₁ • z₂ - ((1 - t₂) • z₁ + t₂ • z₂) = 0 := sub_eq_zero.mpr heq
    rw [← h1]
    module
  rcases smul_eq_zero.mp h with ht | hz
  · linarith
  · exact absurd (sub_eq_zero.mp hz).symm hne

private lemma segInfFn_eval {n : ℕ} {z₁ z₂ : EuclideanSpace ℝ (Fin n)} (hne : z₁ ≠ z₂)
    (c₁ c₂ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    segInfFn z₁ z₂ c₁ c₂ ((1 - t) • z₁ + t • z₂) = (((1 - t) * c₁ + t * c₂ : ℝ) : EReal) := by
  classical
  have hex : ∃ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • z₁ + s • z₂ = (1 - t) • z₁ + t • z₂ :=
    ⟨t, ht, rfl⟩
  simp only [segInfFn, hex, ↓reduceDIte]
  have heq : hex.choose = t := segInfFn_unique_param hne hex.choose_spec.2
  rw [heq]

private lemma segInfFn_of_not_mem {n : ℕ} {z₁ z₂ x : EuclideanSpace ℝ (Fin n)} {c₁ c₂ : ℝ}
    (h : ¬ ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • z₁ + t • z₂ = x) :
    segInfFn z₁ z₂ c₁ c₂ x = ⊤ := by
  classical
  simp only [segInfFn, h, ↓reduceDIte]

private lemma segInfFn_mem_cvxClass {n : ℕ} {z₁ z₂ : EuclideanSpace ℝ (Fin n)} (hne : z₁ ≠ z₂)
    (c₁ c₂ : ℝ) : segInfFn z₁ z₂ c₁ c₂ ∈ CvxClass n := by
  have hepi : {q : EuclideanSpace ℝ (Fin n) × ℝ | segInfFn z₁ z₂ c₁ c₂ q.1 ≤ (q.2 : EReal)} =
      {q : EuclideanSpace ℝ (Fin n) × ℝ |
        ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • z₁ + t • z₂ = q.1 ∧
          (1 - t) * c₁ + t * c₂ ≤ q.2} := by
    ext ⟨x, r⟩
    simp only [mem_ofPred_eq]
    constructor
    · intro hle
      by_cases hex : ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • z₁ + t • z₂ = x
      · obtain ⟨t, ht, rfl⟩ := hex
        rw [segInfFn_eval hne c₁ c₂ ht, EReal.coe_le_coe_iff] at hle
        exact ⟨t, ht, rfl, hle⟩
      · rw [segInfFn_of_not_mem hex] at hle
        exact absurd hle (not_le.mpr (EReal.coe_lt_top r))
    · rintro ⟨t, ht, rfl, hle⟩
      rw [segInfFn_eval hne c₁ c₂ ht, EReal.coe_le_coe_iff]
      exact hle
  refine ⟨?_, ?_, Or.inl fun x => ?_⟩
  · rw [erealConvex_iff_convex_realEpigraph, hepi]
    rintro ⟨x₁, r₁⟩ ⟨t₁, ht₁, hx₁, hr₁⟩ ⟨x₂, r₂⟩ ⟨t₂, ht₂, hx₂, hr₂⟩ u v hu hv huv
    refine ⟨u * t₁ + v * t₂, ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩, ?_, ?_⟩
    · change (1 - (u * t₁ + v * t₂)) • z₁ + (u * t₁ + v * t₂) • z₂ = u • x₁ + v • x₂
      dsimp only at hx₁ hx₂
      rw [← hx₁, ← hx₂]
      have h1 : 1 - (u * t₁ + v * t₂) = u * (1 - t₁) + v * (1 - t₂) := by linarith
      rw [h1]
      module
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      have h1 : 1 - (u * t₁ + v * t₂) = u * (1 - t₁) + v * (1 - t₂) := by linarith
      rw [h1]
      nlinarith
  · rw [lowerSemicontinuous_iff_isClosed_realEpigraph, hepi]
    rw [← isSeqClosed_iff_isClosed]
    intro u q hu htend
    choose t ht_mem ht_eq ht_le using hu
    obtain ⟨t₀, ht₀_mem, φ, hφ_mono, htφ⟩ :=
      isCompact_Icc.tendsto_subseq ht_mem
    have hsub : Tendsto (u ∘ φ) atTop (𝓝 q) := htend.comp hφ_mono.tendsto_atTop
    have hx_tend : Tendsto (fun k => (1 - t (φ k)) • z₁ + t (φ k) • z₂) atTop
        (𝓝 ((1 - t₀) • z₁ + t₀ • z₂)) :=
      ((continuous_const.sub continuous_id).smul continuous_const |>.add
        (continuous_id.smul continuous_const)).continuousAt.tendsto.comp htφ
    have hx_tend' : Tendsto (fun k => (1 - t (φ k)) • z₁ + t (φ k) • z₂) atTop (𝓝 q.1) := by
      have : (fun k => (1 - t (φ k)) • z₁ + t (φ k) • z₂) = fun k => (u (φ k)).1 :=
        funext fun k => ht_eq (φ k)
      rw [this]
      exact (continuous_fst.continuousAt.tendsto).comp hsub
    have hq1 : (1 - t₀) • z₁ + t₀ • z₂ = q.1 := tendsto_nhds_unique hx_tend hx_tend'
    have hr_tend : Tendsto (fun k => (1 - t (φ k)) * c₁ + t (φ k) * c₂) atTop
        (𝓝 ((1 - t₀) * c₁ + t₀ * c₂)) :=
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).continuousAt.tendsto.comp htφ
    have hq2_tend : Tendsto (fun k => (u (φ k)).2) atTop (𝓝 q.2) :=
      (continuous_snd.continuousAt.tendsto).comp hsub
    have hq2 : (1 - t₀) * c₁ + t₀ * c₂ ≤ q.2 :=
      le_of_tendsto_of_tendsto hr_tend hq2_tend (Eventually.of_forall fun k => ht_le (φ k))
    exact ⟨t₀, ht₀_mem, hq1, hq2⟩
  · classical
    unfold segInfFn
    split_ifs
    · exact EReal.coe_ne_bot _
    · exact top_ne_bot

private lemma convexEnvelopeInf_pair_deltaFn {n : ℕ}
    {z₁ z₂ : EuclideanSpace ℝ (Fin n)} (hne : z₁ ≠ z₂) (c₁ c₂ : ℝ) :
    convexEnvelopeInf (fun b : Bool => if b then deltaFn z₁ c₁ else deltaFn z₂ c₂) =
      segInfFn z₁ z₂ c₁ c₂ := by
  apply le_antisymm
  · intro x
    refine iSup_le fun g => ?_
    by_cases hex : ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • z₁ + t • z₂ = x
    · obtain ⟨t, ht, rfl⟩ := hex
      rw [segInfFn_eval hne c₁ c₂ ht]
      have h1 : (z₁, c₁) ∈ {q : EuclideanSpace ℝ (Fin n) × ℝ | g.1 q.1 ≤ (q.2 : EReal)} := by
        have := g.2.2 true z₁; simpa [deltaFn_self] using this
      have h2 : (z₂, c₂) ∈ {q : EuclideanSpace ℝ (Fin n) × ℝ | g.1 q.1 ≤ (q.2 : EReal)} := by
        have := g.2.2 false z₂; simpa [deltaFn_self] using this
      have hepi := (erealConvex_iff_convex_realEpigraph g.1).mp g.2.1.1
      have hcomb := hepi h1 h2 (sub_nonneg.mpr ht.2) ht.1 (by ring)
      simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hcomb
    · rw [segInfFn_of_not_mem hex]
      exact le_top
  · refine le_convexEnvelopeInf (segInfFn_mem_cvxClass hne c₁ c₂) fun b => ?_
    cases b with
    | true =>
      intro x
      by_cases hx : x = z₁
      · subst x
        have h0 : (1 - (0 : ℝ)) • z₁ + (0 : ℝ) • z₂ = z₁ := by simp
        have hval := segInfFn_eval hne c₁ c₂ (t := 0) ⟨le_rfl, zero_le_one⟩
        rw [h0] at hval
        simp [hval, deltaFn_self]
      · simp [deltaFn_ne hx]
    | false =>
      intro x
      by_cases hx : x = z₂
      · subst x
        have h1 : (1 - (1 : ℝ)) • z₁ + (1 : ℝ) • z₂ = z₂ := by simp
        have hval := segInfFn_eval hne c₁ c₂ (t := 1) ⟨zero_le_one, le_rfl⟩
        rw [h1] at hval
        simp [hval, deltaFn_self]
      · simp [deltaFn_ne hx]

private lemma ereal_coe_max (a b : ℝ) : ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]

private lemma mem_segment_of_affine_le_max {n : ℕ}
    {a a₁ a₂ : EuclideanSpace ℝ (Fin n)} {s s₁ s₂ : ℝ}
    (hle : ∀ x : EuclideanSpace ℝ (Fin n),
      inner ℝ a x + s ≤ max (inner ℝ a₁ x + s₁) (inner ℝ a₂ x + s₂)) :
    a ∈ segment ℝ a₁ a₂ := by
  by_contra hnot
  have hconv : Convex ℝ (segment ℝ a₁ a₂) := convex_segment a₁ a₂
  have hseg_eq : segment ℝ a₁ a₂ = (fun t : ℝ => (1 - t) • a₁ + t • a₂) '' Set.Icc (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨u, v, hu, hv, huv, rfl⟩
      exact ⟨v, ⟨hv, by linarith⟩, by rw [show u = 1 - v by linarith]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, rfl⟩
  have hclosed : IsClosed (segment ℝ a₁ a₂) := by
    rw [hseg_eq]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  obtain ⟨f, u, hf_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
  let v : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
  have hfv : ∀ y, f y = inner ℝ v y := fun y => by
    change f y = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v y
    simp [v]
  have h1 : inner ℝ a₁ v < u := by
    rw [real_inner_comm, ← hfv]; exact hf_lt a₁ (left_mem_segment ℝ a₁ a₂)
  have h2 : inner ℝ a₂ v < u := by
    rw [real_inner_comm, ← hfv]; exact hf_lt a₂ (right_mem_segment ℝ a₁ a₂)
  have ha : u < inner ℝ a v := by
    rw [real_inner_comm, ← hfv]; exact hu_lt
  let M : ℝ := max (inner ℝ a₁ v) (inner ℝ a₂ v)
  have hM_lt : M < inner ℝ a v := lt_trans (max_lt h1 h2) ha
  have hgap : 0 < inner ℝ a v - M := sub_pos.mpr hM_lt
  let t : ℝ := (|max s₁ s₂ - s| + 1) / (inner ℝ a v - M)
  have ht : 0 < t := div_pos (by positivity) hgap
  have h := hle (t • v)
  rw [inner_smul_right, inner_smul_right, inner_smul_right] at h
  have hmax : max (t * inner ℝ a₁ v + s₁) (t * inner ℝ a₂ v + s₂) ≤ t * M + max s₁ s₂ :=
    max_le
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.le) (le_max_left _ _))
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.le) (le_max_right _ _))
  have hval : t * (inner ℝ a v - M) = |max s₁ s₂ - s| + 1 := div_mul_cancel₀ _ hgap.ne'
  have habs : max s₁ s₂ - s ≤ |max s₁ s₂ - s| := le_abs_self _
  linarith

private lemma deltaToAffineMap_image_segment_subset {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T)
    (p₁ p₂ : EuclideanSpace ℝ (Fin n) × ℝ) :
    deltaToAffineMap hT '' segment ℝ p₁ p₂ ⊆
      segment ℝ (deltaToAffineMap hT p₁) (deltaToAffineMap hT p₂) := by
  rintro q ⟨p, hp, rfl⟩
  obtain ⟨u, v, hu, hv, huv, hp_eq⟩ := hp
  rcases p₁ with ⟨z₁, c₁⟩
  rcases p₂ with ⟨z₂, c₂⟩
  rcases p with ⟨z, c⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at hp_eq
  rcases hp_eq with ⟨hz_eq, hc_eq⟩
  let q₁ := deltaToAffineMap hT (z₁, c₁)
  let q₂ := deltaToAffineMap hT (z₂, c₂)
  let q₀ := deltaToAffineMap hT (z, c)
  by_cases hz12 : z₁ = z₂
  · subst hz12
    have hz_eq' : z = z₁ := by
      rw [← hz_eq, ← add_smul, huv, one_smul]
    subst hz_eq'
    have h1 := deltaToAffineMap_vertical hT z c₁ c
    have h2 := deltaToAffineMap_vertical hT z c₂ c
    have h12 := deltaToAffineMap_vertical hT z c₁ c₂
    have ha1 : q₁.1 = q₀.1 := h1.1
    have ha2 : q₂.1 = q₀.1 := h2.1
    -- c lies between c₁ and c₂, so q₀.2 lies between q₁.2 and q₂.2
    have hmem_s : q₀.2 ∈ segment ℝ q₁.2 q₂.2 := by
      rw [segment_eq_uIcc]
      rcases le_total c₁ c₂ with hle | hle
      · have hc_ge : c₁ ≤ c := by
          have : c₁ = u * c₁ + v * c₁ := by linear_combination -c₁ * huv
          nlinarith [mul_le_mul_of_nonneg_left hle hv]
        have hc_le : c ≤ c₂ := by
          have : c₂ = u * c₂ + v * c₂ := by linear_combination -c₂ * huv
          nlinarith [mul_le_mul_of_nonneg_left hle hu]
        have hs1 : q₀.2 ≤ q₁.2 := h1.2.mp hc_ge
        have hs2 : q₂.2 ≤ q₀.2 := (deltaToAffineMap_vertical hT z c c₂).2.mp hc_le
        exact ⟨le_trans (min_le_right _ _) hs2, le_trans hs1 (le_max_left _ _)⟩
      · have hc_ge : c₂ ≤ c := by
          have : c₂ = u * c₂ + v * c₂ := by linear_combination -c₂ * huv
          nlinarith [mul_le_mul_of_nonneg_left hle hu]
        have hc_le : c ≤ c₁ := by
          have : c₁ = u * c₁ + v * c₁ := by linear_combination -c₁ * huv
          nlinarith [mul_le_mul_of_nonneg_left hle hv]
        have hs1 : q₁.2 ≤ q₀.2 := (deltaToAffineMap_vertical hT z c c₁).2.mp hc_le
        have hs2 : q₀.2 ≤ q₂.2 := h2.2.mp hc_ge
        exact ⟨le_trans (min_le_left _ _) hs1, le_trans hs2 (le_max_right _ _)⟩
    obtain ⟨α, β, hα, hβ, hαβ, hs_eq⟩ := hmem_s
    refine ⟨α, β, hα, hβ, hαβ, Prod.ext ?_ hs_eq⟩
    change α • q₁.1 + β • q₂.1 = q₀.1
    rw [ha1, ha2, ← add_smul, hαβ, one_smul]
  · -- Non-vertical case: z₁ ≠ z₂
    have ha12 : q₁.1 ≠ q₂.1 := by
      intro heq
      have h1 := affineToDeltaMap_vertical hT q₁.1 q₁.2 q₂.2
      have hp1 : affineToDeltaMap hT (q₁.1, q₁.2) = (z₁, c₁) :=
        affineToDeltaMap_deltaToAffineMap hT (z₁, c₁)
      have hp2 : affineToDeltaMap hT (q₁.1, q₂.2) = (z₂, c₂) := by
        rw [heq]; exact affineToDeltaMap_deltaToAffineMap hT (z₂, c₂)
      have hz1 : (affineToDeltaMap hT (q₁.1, q₁.2)).1 = z₁ := congrArg Prod.fst hp1
      have hz2 : (affineToDeltaMap hT (q₁.1, q₂.2)).1 = z₂ := congrArg Prod.fst hp2
      exact hz12 (hz1.symm.trans (h1.1.trans hz2))
    let f : Bool → EuclideanSpace ℝ (Fin n) → EReal :=
      fun b => if b then deltaFn z₁ c₁ else deltaFn z₂ c₂
    have hf : ∀ b, f b ∈ CvxClass n := fun b => by
      cases b <;> simp [f, deltaFn_mem_cvxClass]
    have hTenv := orderReversingInvolution_convexEnvelopeInf hT hf
    rw [convexEnvelopeInf_pair_deltaFn hz12 c₁ c₂] at hTenv
    have hsup_eq : (fun x => ⨆ b, T (f b) x) =
        fun x => max (affineFn q₁.1 q₁.2 x) (affineFn q₂.1 q₂.2 x) := by
      ext x
      rw [iSup_bool_eq]
      simp only [f, ↓reduceIte, Bool.false_eq_true]
      rw [T_deltaFn_eq_affineFn hT (z₁, c₁), T_deltaFn_eq_affineFn hT (z₂, c₂)]
    rw [hsup_eq] at hTenv
    have hu_eq : u = 1 - v := by linarith
    have hseg_le : segInfFn z₁ z₂ c₁ c₂ ≤ deltaFn z c := by
      intro x
      by_cases hx : x = z
      · subst hx
        rw [deltaFn_self, ← hz_eq, hu_eq, segInfFn_eval hz12 c₁ c₂ ⟨hv, by linarith⟩, ← hc_eq,
          hu_eq]
      · rw [deltaFn_ne hx]; exact le_top
    have hTle : affineFn q₀.1 q₀.2 ≤
        fun x => max (affineFn q₁.1 q₁.2 x) (affineFn q₂.1 q₂.2 x) := by
      rw [← hTenv, ← T_deltaFn_eq_affineFn hT (z, c)]
      exact hT.2.2 (segInfFn_mem_cvxClass hz12 c₁ c₂) (deltaFn_mem_cvxClass z c) hseg_le
    have hreal_le : ∀ x : EuclideanSpace ℝ (Fin n),
        inner ℝ q₀.1 x + q₀.2 ≤ max (inner ℝ q₁.1 x + q₁.2) (inner ℝ q₂.1 x + q₂.2) := by
      intro x
      have hx := hTle x
      simp only [affineFn] at hx
      rw [← ereal_coe_max, EReal.coe_le_coe_iff] at hx
      exact hx
    obtain ⟨α, β, hα, hβ, hαβ, ha_eq⟩ := mem_segment_of_affine_le_max hreal_le
    let s₀ : ℝ := α * q₁.2 + β * q₂.2
    -- Show q₀.2 ≤ s₀ by evaluating at a point x₀ where q₁ and q₂ coincide
    have hs_le : q₀.2 ≤ s₀ := by
      have hnorm : 0 < ‖q₁.1 - q₂.1‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ha12))
      let x₀ : EuclideanSpace ℝ (Fin n) := ((q₂.2 - q₁.2) / ‖q₁.1 - q₂.1‖ ^ 2) • (q₁.1 - q₂.1)
      have heq_x0 : inner ℝ q₁.1 x₀ + q₁.2 = inner ℝ q₂.1 x₀ + q₂.2 := by
        have hdiff : inner ℝ (q₁.1 - q₂.1) x₀ = q₂.2 - q₁.2 := by
          rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm.ne']
        rw [inner_sub_left] at hdiff
        linarith
      have hx0 := hreal_le x₀
      rw [heq_x0, max_self] at hx0
      have ha_x0 : inner ℝ q₀.1 x₀ = α * inner ℝ q₁.1 x₀ + β * inner ℝ q₂.1 x₀ := by
        rw [← ha_eq, inner_add_left, inner_smul_left, inner_smul_left]; simp
      have hcomb : α * (inner ℝ q₁.1 x₀ + q₁.2) + β * (inner ℝ q₂.1 x₀ + q₂.2) =
          inner ℝ q₂.1 x₀ + q₂.2 := by
        rw [heq_x0]; linear_combination (inner ℝ q₂.1 x₀ + q₂.2) * hαβ
      linarith
    -- Show s₀ ≤ q₀.2 using the book's δ₁ / δ₂ argument
    have hs_ge : s₀ ≤ q₀.2 := by
      by_contra hlt
      push Not at hlt
      have hs0_le : affineFn q₀.1 s₀ ≤
          fun x => max (affineFn q₁.1 q₁.2 x) (affineFn q₂.1 q₂.2 x) := by
        intro x
        simp only [affineFn]
        rw [← ereal_coe_max, EReal.coe_le_coe_iff]
        have ha_x : inner ℝ q₀.1 x = α * inner ℝ q₁.1 x + β * inner ℝ q₂.1 x := by
          rw [← ha_eq, inner_add_left, inner_smul_left, inner_smul_left]; simp
        set M := max (inner ℝ q₁.1 x + q₁.2) (inner ℝ q₂.1 x + q₂.2)
        have h1 : α * (inner ℝ q₁.1 x + q₁.2) ≤ α * M :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hα
        have h2 : β * (inner ℝ q₂.1 x + q₂.2) ≤ β * M :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hβ
        have hM : α * M + β * M = M := by linear_combination M * hαβ
        dsimp only [s₀]
        linarith
      have hT_ge : segInfFn z₁ z₂ c₁ c₂ ≤ T (affineFn q₀.1 s₀) := by
        rw [← hT.2.1 (segInfFn_mem_cvxClass hz12 c₁ c₂)]
        exact hT.2.2 (affineFn_mem_cvxClass q₀.1 s₀) (hT.1 (segInfFn_mem_cvxClass hz12 c₁ c₂))
          (hTenv ▸ hs0_le)
      rw [T_affineFn_eq_deltaFn hT (q₀.1, s₀)] at hT_ge
      have hv_rel := affineToDeltaMap_vertical hT q₀.1 q₀.2 s₀
      have hback : affineToDeltaMap hT (q₀.1, q₀.2) = (z, c) :=
        affineToDeltaMap_deltaToAffineMap hT (z, c)
      have hz_same : (affineToDeltaMap hT (q₀.1, s₀)).1 = z :=
        hv_rel.1.symm.trans (congrArg Prod.fst hback)
      have hc_lt : (affineToDeltaMap hT (q₀.1, s₀)).2 < c := by
        have hle_c : (affineToDeltaMap hT (q₀.1, s₀)).2 ≤ (affineToDeltaMap hT (q₀.1, q₀.2)).2 :=
          hv_rel.2.mp hlt.le
        rw [congrArg Prod.snd hback] at hle_c
        refine lt_of_le_of_ne hle_c fun heq => ?_
        have hge_s : s₀ ≤ q₀.2 :=
          (affineToDeltaMap_vertical hT q₀.1 s₀ q₀.2).2.mpr
            (by rw [congrArg Prod.snd hback, heq])
        linarith
      have heval := hT_ge z
      rw [hz_same, deltaFn_self] at heval
      rw [← hz_eq, hu_eq, segInfFn_eval hz12 c₁ c₂ ⟨hv, by linarith⟩,
        ← hu_eq, hc_eq, EReal.coe_le_coe_iff] at heval
      linarith
    have hs_eq : α * q₁.2 + β * q₂.2 = q₀.2 := le_antisymm hs_ge hs_le
    exact ⟨α, β, hα, hβ, hαβ, Prod.ext ha_eq hs_eq⟩

private lemma affineToDeltaMap_image_segment_subset {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T)
    (q₁ q₂ : EuclideanSpace ℝ (Fin n) × ℝ) :
    affineToDeltaMap hT '' segment ℝ q₁ q₂ ⊆
      segment ℝ (affineToDeltaMap hT q₁) (affineToDeltaMap hT q₂) := by
  rintro p ⟨q, hq, rfl⟩
  obtain ⟨α, β, hα, hβ, hαβ, hq_eq⟩ := hq
  rcases q₁ with ⟨a₁, s₁⟩
  rcases q₂ with ⟨a₂, s₂⟩
  rcases q with ⟨a, s⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at hq_eq
  rcases hq_eq with ⟨ha_eq, hs_eq⟩
  let p₁ := affineToDeltaMap hT (a₁, s₁)
  let p₂ := affineToDeltaMap hT (a₂, s₂)
  let p₀ := affineToDeltaMap hT (a, s)
  by_cases ha12 : a₁ = a₂
  · subst ha12
    have ha_eq' : a = a₁ := by rw [← ha_eq, ← add_smul, hαβ, one_smul]
    subst ha_eq'
    have h1 := affineToDeltaMap_vertical hT a s₁ s
    have h2 := affineToDeltaMap_vertical hT a s₂ s
    have hz1 : p₁.1 = p₀.1 := h1.1
    have hz2 : p₂.1 = p₀.1 := h2.1
    have hmem_c : p₀.2 ∈ segment ℝ p₁.2 p₂.2 := by
      rw [segment_eq_uIcc]
      rcases le_total s₁ s₂ with hle | hle
      · have hs_ge : s₁ ≤ s := by
          have : s₁ = α * s₁ + β * s₁ := by linear_combination -s₁ * hαβ
          nlinarith [mul_le_mul_of_nonneg_left hle hβ]
        have hs_le : s ≤ s₂ := by
          have : s₂ = α * s₂ + β * s₂ := by linear_combination -s₂ * hαβ
          nlinarith [mul_le_mul_of_nonneg_left hle hα]
        have hc1 : p₀.2 ≤ p₁.2 := h1.2.mp hs_ge
        have hc2 : p₂.2 ≤ p₀.2 := (affineToDeltaMap_vertical hT a s s₂).2.mp hs_le
        exact ⟨le_trans (min_le_right _ _) hc2, le_trans hc1 (le_max_left _ _)⟩
      · have hs_ge : s₂ ≤ s := by
          have : s₂ = α * s₂ + β * s₂ := by linear_combination -s₂ * hαβ
          nlinarith [mul_le_mul_of_nonneg_left hle hα]
        have hs_le : s ≤ s₁ := by
          have : s₁ = α * s₁ + β * s₁ := by linear_combination -s₁ * hαβ
          nlinarith [mul_le_mul_of_nonneg_left hle hβ]
        have hc1 : p₁.2 ≤ p₀.2 := (affineToDeltaMap_vertical hT a s s₁).2.mp hs_le
        have hc2 : p₀.2 ≤ p₂.2 := h2.2.mp hs_ge
        exact ⟨le_trans (min_le_left _ _) hc1, le_trans hc2 (le_max_right _ _)⟩
    obtain ⟨u, v, hu, hv, huv, hc_eq⟩ := hmem_c
    refine ⟨u, v, hu, hv, huv, Prod.ext ?_ hc_eq⟩
    change u • p₁.1 + v • p₂.1 = p₀.1
    rw [hz1, hz2, ← add_smul, huv, one_smul]
  · -- Non-vertical case: a₁ ≠ a₂, hence p₁.1 ≠ p₂.1
    have hz12 : p₁.1 ≠ p₂.1 := by
      intro heq
      have h1 := deltaToAffineMap_vertical hT p₁.1 p₁.2 p₂.2
      have hq1 : deltaToAffineMap hT (p₁.1, p₁.2) = (a₁, s₁) :=
        deltaToAffineMap_affineToDeltaMap hT (a₁, s₁)
      have hq2 : deltaToAffineMap hT (p₁.1, p₂.2) = (a₂, s₂) := by
        rw [heq]; exact deltaToAffineMap_affineToDeltaMap hT (a₂, s₂)
      have ha1 : (deltaToAffineMap hT (p₁.1, p₁.2)).1 = a₁ := congrArg Prod.fst hq1
      have ha2 : (deltaToAffineMap hT (p₁.1, p₂.2)).1 = a₂ := congrArg Prod.fst hq2
      exact ha12 (ha1.symm.trans (h1.1.trans ha2))
    let f : Bool → EuclideanSpace ℝ (Fin n) → EReal :=
      fun b => if b then deltaFn p₁.1 p₁.2 else deltaFn p₂.1 p₂.2
    have hf : ∀ b, f b ∈ CvxClass n := fun b => by
      cases b <;> simp [f, deltaFn_mem_cvxClass]
    have hTenv := orderReversingInvolution_convexEnvelopeInf hT hf
    rw [convexEnvelopeInf_pair_deltaFn hz12 p₁.2 p₂.2] at hTenv
    have hsup_eq : (fun x => ⨆ b, T (f b) x) =
        fun x => max (affineFn a₁ s₁ x) (affineFn a₂ s₂ x) := by
      ext x
      rw [iSup_bool_eq]
      have hT1 : T (deltaFn p₁.1 p₁.2) = affineFn a₁ s₁ := by
        rw [← T_affineFn_eq_deltaFn hT (a₁, s₁), hT.2.1 (affineFn_mem_cvxClass a₁ s₁)]
      have hT2 : T (deltaFn p₂.1 p₂.2) = affineFn a₂ s₂ := by
        rw [← T_affineFn_eq_deltaFn hT (a₂, s₂), hT.2.1 (affineFn_mem_cvxClass a₂ s₂)]
      simp only [f, ↓reduceIte, Bool.false_eq_true, hT1, hT2]
    rw [hsup_eq] at hTenv
    have haff_le : affineFn a s ≤ fun x => max (affineFn a₁ s₁ x) (affineFn a₂ s₂ x) := by
      intro x
      simp only [affineFn]
      rw [← ereal_coe_max, EReal.coe_le_coe_iff]
      have ha_x : inner ℝ a x = α * inner ℝ a₁ x + β * inner ℝ a₂ x := by
        rw [← ha_eq, inner_add_left, inner_smul_left, inner_smul_left]; simp
      set M := max (inner ℝ a₁ x + s₁) (inner ℝ a₂ x + s₂)
      have h1 : α * (inner ℝ a₁ x + s₁) ≤ α * M :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hα
      have h2 : β * (inner ℝ a₂ x + s₂) ≤ β * M :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hβ
      have hM : α * M + β * M = M := by linear_combination M * hαβ
      linarith
    have hT_ge : segInfFn p₁.1 p₂.1 p₁.2 p₂.2 ≤ deltaFn p₀.1 p₀.2 := by
      rw [← T_affineFn_eq_deltaFn hT (a, s), ← hT.2.1 (segInfFn_mem_cvxClass hz12 p₁.2 p₂.2)]
      exact hT.2.2 (affineFn_mem_cvxClass a s) (hT.1 (segInfFn_mem_cvxClass hz12 p₁.2 p₂.2))
        (hTenv ▸ haff_le)
    have heval := hT_ge p₀.1
    rw [deltaFn_self] at heval
    have hex : ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • p₁.1 + t • p₂.1 = p₀.1 := by
      by_contra hno
      rw [segInfFn_of_not_mem hno] at heval
      exact not_le.mpr (EReal.coe_lt_top p₀.2) heval
    obtain ⟨t, ht, hz_eq⟩ := hex
    rw [← hz_eq, segInfFn_eval hz12 p₁.2 p₂.2 ht, EReal.coe_le_coe_iff] at heval
    let c' : ℝ := (1 - t) * p₁.2 + t * p₂.2
    -- Show c' = p₀.2
    have hc_eq : c' = p₀.2 := by
      refine le_antisymm heval ?_
      by_contra hlt
      push Not at hlt
      have hseg_le' : segInfFn p₁.1 p₂.1 p₁.2 p₂.2 ≤ deltaFn p₀.1 c' := by
        intro x
        by_cases hx : x = p₀.1
        · subst hx; rw [deltaFn_self, ← hz_eq, segInfFn_eval hz12 p₁.2 p₂.2 ht]
        · rw [deltaFn_ne hx]; exact le_top
      have hTle' : T (deltaFn p₀.1 c') ≤
          fun x => max (affineFn a₁ s₁ x) (affineFn a₂ s₂ x) := by
        rw [← hTenv]
        exact hT.2.2 (segInfFn_mem_cvxClass hz12 p₁.2 p₂.2) (deltaFn_mem_cvxClass p₀.1 c') hseg_le'
      rw [T_deltaFn_eq_affineFn hT (p₀.1, c')] at hTle'
      have hv_rel := deltaToAffineMap_vertical hT p₀.1 c' p₀.2
      have hback : deltaToAffineMap hT (p₀.1, p₀.2) = (a, s) :=
        deltaToAffineMap_affineToDeltaMap hT (a, s)
      have ha_same : (deltaToAffineMap hT (p₀.1, c')).1 = a :=
        hv_rel.1.trans (congrArg Prod.fst hback)
      have hs_gt : s < (deltaToAffineMap hT (p₀.1, c')).2 := by
        have hge_s : (deltaToAffineMap hT (p₀.1, p₀.2)).2 ≤ (deltaToAffineMap hT (p₀.1, c')).2 :=
          hv_rel.2.mp hlt.le
        rw [congrArg Prod.snd hback] at hge_s
        refine lt_of_le_of_ne hge_s fun heq => ?_
        have hle_c : p₀.2 ≤ c' :=
          (deltaToAffineMap_vertical hT p₀.1 p₀.2 c').2.mpr
            (by rw [congrArg Prod.snd hback, heq])
        linarith
      -- Evaluate at x₀ where affineFn a₁ s₁ x₀ = affineFn a₂ s₂ x₀
      have hnorm : 0 < ‖a₁ - a₂‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ha12))
      let x₀ : EuclideanSpace ℝ (Fin n) := ((s₂ - s₁) / ‖a₁ - a₂‖ ^ 2) • (a₁ - a₂)
      have heq_x0 : inner ℝ a₁ x₀ + s₁ = inner ℝ a₂ x₀ + s₂ := by
        have hdiff : inner ℝ (a₁ - a₂) x₀ = s₂ - s₁ := by
          rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm.ne']
        rw [inner_sub_left] at hdiff
        linarith
      have hx0 := hTle' x₀
      rw [ha_same] at hx0
      simp only [affineFn] at hx0
      rw [← ereal_coe_max, EReal.coe_le_coe_iff, heq_x0, max_self] at hx0
      have ha_x0 : inner ℝ a x₀ = α * inner ℝ a₁ x₀ + β * inner ℝ a₂ x₀ := by
        rw [← ha_eq, inner_add_left, inner_smul_left, inner_smul_left]; simp
      have hcomb : α * (inner ℝ a₁ x₀ + s₁) + β * (inner ℝ a₂ x₀ + s₂) =
          inner ℝ a₂ x₀ + s₂ := by
        rw [heq_x0]; linear_combination (inner ℝ a₂ x₀ + s₂) * hαβ
      linarith
    exact ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, Prod.ext hz_eq hc_eq⟩

/-- **Lemma C.8 (for `G₁`)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-L-characterization.tex`, lines 254–256):
`G₁ = deltaToAffineMap hT` maps every closed line segment in `ℝⁿ × ℝ` onto the closed line segment
between the images of its endpoints. -/
theorem orderReversingInvolution_deltaToAffineMap_image_segment {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T)
    (p₁ p₂ : EuclideanSpace ℝ (Fin n) × ℝ) :
    deltaToAffineMap hT '' segment ℝ p₁ p₂ =
      segment ℝ (deltaToAffineMap hT p₁) (deltaToAffineMap hT p₂) := by
  refine subset_antisymm (deltaToAffineMap_image_segment_subset hT p₁ p₂) fun q hq => ?_
  have hp : affineToDeltaMap hT q ∈ segment ℝ p₁ p₂ := by
    have hsub := affineToDeltaMap_image_segment_subset hT
      (deltaToAffineMap hT p₁) (deltaToAffineMap hT p₂)
    rw [affineToDeltaMap_deltaToAffineMap hT p₁, affineToDeltaMap_deltaToAffineMap hT p₂] at hsub
    exact hsub ⟨q, hq, rfl⟩
  exact ⟨affineToDeltaMap hT q, hp, deltaToAffineMap_affineToDeltaMap hT q⟩

/-- **Lemma C.8 (for `G₂`)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-L-characterization.tex`, lines 254–256):
`G₂ = affineToDeltaMap hT` maps every closed line segment in `ℝⁿ × ℝ` onto the closed line segment
between the images of its endpoints. -/
theorem orderReversingInvolution_affineToDeltaMap_image_segment {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T)
    (q₁ q₂ : EuclideanSpace ℝ (Fin n) × ℝ) :
    affineToDeltaMap hT '' segment ℝ q₁ q₂ =
      segment ℝ (affineToDeltaMap hT q₁) (affineToDeltaMap hT q₂) := by
  refine subset_antisymm (affineToDeltaMap_image_segment_subset hT q₁ q₂) fun p hp => ?_
  have hq : deltaToAffineMap hT p ∈ segment ℝ q₁ q₂ := by
    have hsub := deltaToAffineMap_image_segment_subset hT
      (affineToDeltaMap hT q₁) (affineToDeltaMap hT q₂)
    rw [deltaToAffineMap_affineToDeltaMap hT q₁, deltaToAffineMap_affineToDeltaMap hT q₂] at hsub
    exact hsub ⟨p, hp, rfl⟩
  exact ⟨deltaToAffineMap hT p, hq, affineToDeltaMap_deltaToAffineMap hT p⟩

end AnalysisBase.Convex
