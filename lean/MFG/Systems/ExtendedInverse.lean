/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Modifications copyright (c) 2026 Diogo Gomes.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbdulRahman M. Alharbi, Diogo Gomes
-/
import Mathlib
import MFG.Spec.Systems.ExtendedInverse

/-!
# Extended inverse of a strictly increasing coupling

For `g : ℝ → ℝ` continuous and strictly increasing on `[0, ∞)` and unbounded above there, the
extended inverse `g⁻¹ : ℝ → [0, ∞)` equals `0` below `g 0` and inverts `g` above it. It recovers a
density `m ≥ 0` from the complementarity conditions `m ≥ 0`, `g m ≥ z`, `m (g m - z) = 0`.

## Main results

* `MFG.Systems.g_extendedInverse`: `g (g⁻¹ z) = z` for `z ≥ g 0`.
* `MFG.Systems.existsUnique_isExtendedInverse`: the extended inverse exists and is unique.
* `MFG.Systems.monotone_extendedInverse`, `MFG.Systems.continuous_extendedInverse`
* `MFG.Systems.complementarity_iff_eq_extendedInverse`
* `MFG.Systems.extendedInverse_rpow_bounds`: two-sided power bounds on `g⁻¹` when `g` has
  two-sided power growth.

Adapted, with paper references removed, from a private formalization; the owner's records hold
the source file and commit.
-/

noncomputable section

namespace MFG.Systems

open Filter Metric Set

/-- Elementary `x^β` inversion helper: if `0 < β`, `0 ≤ a`, `0 ≤ m`, `0 ≤ b`, and
`a ≤ m^β + b`, then `2 ^ (-1 / β) * a ^ (1 / β) - b ^ (1 / β) ≤ m`. -/
private lemma rpow_lb_invert {a m b β : ℝ} (hβ : 0 < β) (ha : 0 ≤ a) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (h : a ≤ m ^ β + b) :
    2 ^ (-1 / β) * a ^ (1 / β) - b ^ (1 / β) ≤ m := by
  have h2 : a ≤ 2 * max (m ^ β) b := by linarith [le_max_left (m ^ β) b, le_max_right (m ^ β) b]
  have hpow : a ^ (1 / β) ≤ (2 * max (m ^ β) b) ^ (1 / β) :=
    Real.rpow_le_rpow ha h2 (by positivity)
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_right hb)] at hpow
  have hmax : (max (m ^ β) b) ^ (1 / β) ≤ m + b ^ (1 / β) := by
    rcases le_total (m ^ β) b with hmb | hbm
    · rw [max_eq_right hmb]
      exact le_add_of_nonneg_left hm
    · rw [max_eq_left hbm, ← Real.rpow_mul hm, mul_one_div_cancel hβ.ne', Real.rpow_one]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
  have hpow2 : a ^ (1 / β) ≤ 2 ^ (1 / β) * (m + b ^ (1 / β)) :=
    hpow.trans (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) _))
  have hinv_pos : 0 < (2 : ℝ) ^ (1 / β) := Real.rpow_pos_of_pos (by norm_num) _
  have h2inv : (2 : ℝ) ^ (-1 / β) = (2 ^ (1 / β))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by norm_num)]
  rw [h2inv]
  have hdiv : (2 ^ (1 / β))⁻¹ * a ^ (1 / β) ≤ m + b ^ (1 / β) := by
    calc (2 ^ (1 / β))⁻¹ * a ^ (1 / β)
        ≤ (2 ^ (1 / β))⁻¹ * (2 ^ (1 / β) * (m + b ^ (1 / β))) := by gcongr
      _ = m + b ^ (1 / β) := by field_simp [hinv_pos.ne']
  linarith

/-- Elementary `x^β` upper-bound inversion helper: if `0 < β`, `0 ≤ a`, `0 ≤ m`, `0 ≤ b`, and
`m^β ≤ a + b`, then `m ≤ 2 ^ (1 / β) * a ^ (1 / β) + 2 ^ (1 / β) * b ^ (1 / β)`. -/
private lemma rpow_ub_invert {a m b β : ℝ} (hβ : 0 < β) (ha : 0 ≤ a) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (h : m ^ β ≤ a + b) :
    m ≤ 2 ^ (1 / β) * a ^ (1 / β) + 2 ^ (1 / β) * b ^ (1 / β) := by
  have h2 : m ^ β ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hpow : (m ^ β) ^ (1 / β) ≤ (2 * max a b) ^ (1 / β) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hm β) h2 (by positivity)
  rw [← Real.rpow_mul hm, mul_one_div_cancel hβ.ne', Real.rpow_one,
    Real.mul_rpow (by norm_num) (le_max_of_le_left ha)] at hpow
  have hmax : (max a b) ^ (1 / β) ≤ a ^ (1 / β) + b ^ (1 / β) := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
    · rw [max_eq_left hba]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
  calc m ≤ 2 ^ (1 / β) * (max a b) ^ (1 / β) := hpow
    _ ≤ 2 ^ (1 / β) * (a ^ (1 / β) + b ^ (1 / β)) :=
        mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) _)
    _ = 2 ^ (1 / β) * a ^ (1 / β) + 2 ^ (1 / β) * b ^ (1 / β) := by ring


/-! ### The Extended Inverse `g⁻¹`  -/

section ExtendedInverse

lemma extendedInverse_nonneg (g : ℝ → ℝ) (z : ℝ) : 0 ≤ extendedInverse g z := by
  classical
  unfold extendedInverse
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact le_rfl

lemma extendedInverse_of_lt {g : ℝ → ℝ} (hg_mono : StrictMonoOn g (Ici 0)) {z : ℝ}
    (hz : z < g 0) : extendedInverse g z = 0 := by
  classical
  unfold extendedInverse
  split_ifs with h
  · exfalso
    rcases h with ⟨m, hm0, hgm⟩
    rcases eq_or_lt_of_le hm0 with rfl | hm_pos
    · linarith
    · have := hg_mono (mem_Ici.mpr le_rfl) hm0 hm_pos
      linarith
  · rfl

lemma extendedInverse_apply_g {g : ℝ → ℝ} (hg_mono : StrictMonoOn g (Ici 0)) {m : ℝ}
    (hm : 0 ≤ m) : extendedInverse g (g m) = m := by
  classical
  unfold extendedInverse
  have hex : ∃ m' : ℝ, 0 ≤ m' ∧ g m' = g m := ⟨m, hm, rfl⟩
  split_ifs
  exact hg_mono.injOn (Classical.choose_spec hex).1 hm (Classical.choose_spec hex).2

lemma extendedInverse_g_zero {g : ℝ → ℝ} (hg_mono : StrictMonoOn g (Ici 0)) :
    extendedInverse g (g 0) = 0 :=
  extendedInverse_apply_g hg_mono le_rfl

/-- Continuity on `[0, ∞)` and unboundedness above there give `[g 0, ∞) ⊆ g([0, ∞))`. -/
lemma exists_preimage_ge_g_zero {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0))
    (hg_unbdd : ¬BddAbove (g '' Ici 0)) {z : ℝ} (hz : g 0 ≤ z) :
    ∃ m : ℝ, 0 ≤ m ∧ g m = z := by
  obtain ⟨_, ⟨M, hM, rfl⟩, hzM⟩ := not_bddAbove_iff.mp hg_unbdd z
  obtain ⟨m, hm_icc, hgm⟩ :=
    intermediate_value_Icc (mem_Ici.mp hM) (hg_cont.mono Icc_subset_Ici_self) ⟨hz, hzM.le⟩
  exact ⟨m, hm_icc.1, hgm⟩

/-- The lower power bound `C⁻¹ m ^ β - C ≤ g m`, with `β > 0`, makes `g` unbounded above on
`[0, ∞)`. -/
lemma not_bddAbove_of_rpow_growth {g : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hg_growth : ∃ C : ℝ, 1 < C ∧ ∀ m : ℝ, 0 ≤ m → C⁻¹ * m ^ β - C ≤ g m ∧ g m ≤ C * m ^ β + C) :
    ¬BddAbove (g '' Ici 0) := by
  rw [not_bddAbove_iff]
  intro z
  obtain ⟨C, hC, hS3⟩ := hg_growth
  let A : ℝ := C * max (z + 1 + C) 0
  have hA_nn : 0 ≤ A := mul_nonneg (by linarith) (le_max_right _ _)
  let M : ℝ := max 1 (A ^ (1 / β) + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_ge : A ^ (1 / β) < M :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hM_rpow : A ≤ M ^ β := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hA_nn _) hM_ge.le hβ.le
    rwa [← Real.rpow_mul hA_nn, one_div_mul_cancel hβ.ne', Real.rpow_one] at hpow
  have hgM : z + 1 ≤ g M := by
    have hlb := (hS3 M hM_pos.le).1
    have hle1 : C * (z + 1 + C) ≤ M ^ β :=
      le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)) hM_rpow
    have hle2 : z + 1 + C ≤ C⁻¹ * M ^ β := by
      calc z + 1 + C = C⁻¹ * (C * (z + 1 + C)) := by field_simp [(by linarith : C ≠ 0)]
        _ ≤ C⁻¹ * M ^ β := mul_le_mul_of_nonneg_left hle1 (by positivity)
    linarith
  exact ⟨g M, ⟨M, mem_Ici.mpr hM_pos.le, rfl⟩, by linarith⟩

/-- Under continuity, strict monotonicity and unboundedness above on `[0, ∞)`, the extended
inverse `g⁻¹` is well-defined and unique. -/
theorem existsUnique_isExtendedInverse {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_mono : StrictMonoOn g (Ici 0))
    (hg_unbdd : ¬BddAbove (g '' Ici 0)) :
    ∃! gInv : ℝ → ℝ, IsExtendedInverse g gInv := by
  refine ⟨extendedInverse g, ⟨extendedInverse_nonneg g, fun z hz ↦ ?_,
    fun z hz ↦ extendedInverse_of_lt hg_mono hz⟩, fun gInv hgInv ↦ ?_⟩
  · classical
    unfold extendedInverse
    have hex := exists_preimage_ge_g_zero hg_cont hg_unbdd hz
    split_ifs
    exact (Classical.choose_spec hex).2
  · ext z
    rcases lt_or_ge z (g 0) with hz | hz
    · rw [hgInv.2.2 z hz, extendedInverse_of_lt hg_mono hz]
    · have hex := exists_preimage_ge_g_zero hg_cont hg_unbdd hz
      obtain ⟨m, hm0, hgm⟩ := hex
      have h1 : g (gInv z) = g m := (hgInv.2.1 z hz).trans hgm.symm
      have h2 : extendedInverse g z = m := by
        rw [← hgm]
        exact extendedInverse_apply_g hg_mono hm0
      rw [h2]
      exact hg_mono.injOn (hgInv.1 z) hm0 h1

/-- `g (g⁻¹ z) = z` for `z ≥ g 0`. -/
theorem g_extendedInverse {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_mono : StrictMonoOn g (Ici 0))
    (hg_unbdd : ¬BddAbove (g '' Ici 0))
    {z : ℝ} (hz : g 0 ≤ z) :
    g (extendedInverse g z) = z := by
  classical
  let _ := hg_mono
  unfold extendedInverse
  have hex := exists_preimage_ge_g_zero hg_cont hg_unbdd hz
  split_ifs
  exact (Classical.choose_spec hex).2

/-- The extended inverse is monotone. -/
theorem monotone_extendedInverse {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_mono : StrictMonoOn g (Ici 0))
    (hg_unbdd : ¬BddAbove (g '' Ici 0)) :
    Monotone (extendedInverse g) := by
  intro z₁ z₂ hz
  rcases lt_or_ge z₁ (g 0) with hz₁ | hz₁
  · rw [extendedInverse_of_lt hg_mono hz₁]
    exact extendedInverse_nonneg g z₂
  · have hz₂ : g 0 ≤ z₂ := hz₁.trans hz
    have h1 := extendedInverse_nonneg g z₁
    have h2 := extendedInverse_nonneg g z₂
    have hg12 : g (extendedInverse g z₁) ≤ g (extendedInverse g z₂) := by
      rw [g_extendedInverse hg_cont hg_mono hg_unbdd hz₁,
        g_extendedInverse hg_cont hg_mono hg_unbdd hz₂]
      exact hz
    exact (hg_mono.le_iff_le h1 h2).mp hg12

/-- The extended inverse is continuous. -/
theorem continuous_extendedInverse {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_mono : StrictMonoOn g (Ici 0))
    (hg_unbdd : ¬BddAbove (g '' Ici 0)) :
    Continuous (extendedInverse g) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rcases lt_trichotomy z₀ (g 0) with hz_lt | rfl | hz_gt
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨g 0 - z₀, sub_pos.mpr hz_lt, fun z hdist ↦ ?_⟩
    have hz1 : z < g 0 := by
      rw [Real.dist_eq] at hdist
      linarith [(abs_lt.mp hdist).2]
    rw [Real.dist_eq, extendedInverse_of_lt hg_mono hz1, extendedInverse_of_lt hg_mono hz_lt,
      sub_self, abs_zero]
    exact hε
  · rw [Metric.continuousAt_iff]
    intro ε hε
    let δ := g (ε / 2) - g 0
    have hδ_pos : 0 < δ :=
      sub_pos.mpr (hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith)) (by linarith))
    refine ⟨δ, hδ_pos, fun z hdist ↦ ?_⟩
    rw [Real.dist_eq, extendedInverse_g_zero hg_mono, sub_zero]
    rcases lt_or_ge z (g 0) with hlt | hge
    · rw [extendedInverse_of_lt hg_mono hlt, abs_zero]
      exact hε
    · have hz_lt : z < g (ε / 2) := by
        rw [Real.dist_eq] at hdist
        linarith [(abs_lt.mp hdist).2]
      have hgz : g (extendedInverse g z) = z := g_extendedInverse hg_cont hg_mono hg_unbdd hge
      have hm_lt : extendedInverse g z < ε / 2 :=
        (hg_mono.lt_iff_lt (extendedInverse_nonneg g z) (mem_Ici.mpr (by linarith))).mp
          (by rwa [hgz])
      rw [abs_of_nonneg (extendedInverse_nonneg g z)]
      linarith
  · rw [Metric.continuousAt_iff]
    intro ε hε
    let m₀ := extendedInverse g z₀
    have hm₀_nn : 0 ≤ m₀ := extendedInverse_nonneg g z₀
    have hgm₀ : g m₀ = z₀ := g_extendedInverse hg_cont hg_mono hg_unbdd hz_gt.le
    have hm₀_pos : 0 < m₀ := by
      rcases eq_or_lt_of_le hm₀_nn with h0 | hpos
      · exfalso
        rw [← h0] at hgm₀
        linarith
      · exact hpos
    let m₁ := max 0 (m₀ - ε / 2)
    let m₂ := m₀ + ε / 2
    have hm₁_nn : 0 ≤ m₁ := le_max_left _ _
    have hm₁_lt : m₁ < m₀ := max_lt hm₀_pos (by linarith)
    have hm₂_lt : m₀ < m₂ := by dsimp [m₂]; linarith
    have hm₂_nn : 0 ≤ m₂ := by dsimp [m₂]; linarith
    have h1 : g m₁ < z₀ := by rw [← hgm₀]; exact hg_mono hm₁_nn hm₀_nn hm₁_lt
    have h2 : z₀ < g m₂ := by rw [← hgm₀]; exact hg_mono hm₀_nn hm₂_nn hm₂_lt
    let δ := min (min (z₀ - g m₁) (g m₂ - z₀)) (z₀ - g 0)
    have hδ_pos : 0 < δ := lt_min (lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)) (sub_pos.mpr hz_gt)
    refine ⟨δ, hδ_pos, fun z hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hleft : g m₁ < z := by
      linarith [(abs_lt.mp hdist).1,
        (min_le_left (min (z₀ - g m₁) (g m₂ - z₀)) (z₀ - g 0)).trans
          (min_le_left (z₀ - g m₁) (g m₂ - z₀))]
    have hright : z < g m₂ := by
      linarith [(abs_lt.mp hdist).2,
        (min_le_left (min (z₀ - g m₁) (g m₂ - z₀)) (z₀ - g 0)).trans
          (min_le_right (z₀ - g m₁) (g m₂ - z₀))]
    have hge0 : g 0 ≤ z := by
      linarith [(abs_lt.mp hdist).1, min_le_right (min (z₀ - g m₁) (g m₂ - z₀)) (z₀ - g 0)]
    have hgz : g (extendedInverse g z) = z := g_extendedInverse hg_cont hg_mono hg_unbdd hge0
    have hm_gt : m₁ < extendedInverse g z :=
      (hg_mono.lt_iff_lt hm₁_nn (extendedInverse_nonneg g z)).mp (by rwa [hgz])
    have hm_lt : extendedInverse g z < m₂ :=
      (hg_mono.lt_iff_lt (extendedInverse_nonneg g z) hm₂_nn).mp (by rwa [hgz])
    have hm₁_ge : m₀ - ε / 2 ≤ m₁ := le_max_right _ _
    dsimp [m₂] at hm_lt
    change |extendedInverse g z - m₀| < ε
    rw [abs_lt]
    constructor <;> linarith

/-- Pointwise complementarity equivalence:
`m ≥ 0 ∧ -z + g m ≥ 0 ∧ m * (-z + g m) = 0 ↔ m = g⁻¹(z)`. -/
theorem complementarity_iff_eq_extendedInverse {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_mono : StrictMonoOn g (Ici 0))
    (hg_unbdd : ¬BddAbove (g '' Ici 0))
    (m z : ℝ) :
    (0 ≤ m ∧ 0 ≤ -z + g m ∧ m * (-z + g m) = 0) ↔ m = extendedInverse g z := by
  constructor
  · rintro ⟨hm0, hge, hmul⟩
    rcases mul_eq_zero.mp hmul with rfl | hzero
    · have hz : z ≤ g 0 := by linarith
      rcases eq_or_lt_of_le hz with rfl | hz_lt
      · exact (extendedInverse_g_zero hg_mono).symm
      · exact (extendedInverse_of_lt hg_mono hz_lt).symm
    · have hgm : g m = z := by linarith
      rw [← hgm]
      exact (extendedInverse_apply_g hg_mono hm0).symm
  · rintro rfl
    refine ⟨extendedInverse_nonneg g z, ?_, ?_⟩
    · rcases lt_or_ge z (g 0) with hz | hz
      · rw [extendedInverse_of_lt hg_mono hz]; linarith
      · rw [g_extendedInverse hg_cont hg_mono hg_unbdd hz]; linarith
    · rcases lt_or_ge z (g 0) with hz | hz
      · rw [extendedInverse_of_lt hg_mono hz]; simp
      · rw [g_extendedInverse hg_cont hg_mono hg_unbdd hz]; ring

end ExtendedInverse

/-- Power bounds: `(z - g 0)₊^{1/β} / C - C ≤ g⁻¹ z ≤ C (z - g 0)₊^{1/β} + C`. -/
theorem extendedInverse_rpow_bounds {g : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hg_cont : ContinuousOn g (Ici 0)) (hg_mono : StrictMonoOn g (Ici 0))
    (hg_growth : ∃ C : ℝ, 1 < C ∧ ∀ m : ℝ, 0 ≤ m → C⁻¹ * m ^ β - C ≤ g m ∧ g m ≤ C * m ^ β + C) :
    ∃ C : ℝ, 1 < C ∧ ∀ z : ℝ,
      (max (z - g 0) 0) ^ (1 / β) / C - C ≤ extendedInverse g z ∧
      extendedInverse g z ≤ C * (max (z - g 0) 0) ^ (1 / β) + C := by
  obtain ⟨C₀, hC₀, hS3⟩ := hg_growth
  let K₀ : ℝ := C₀ + |g 0| + 1
  have hK₀_pos : 0 < K₀ := by positivity
  let a₂ : ℝ := (2 : ℝ) ^ (1 / β) * C₀ ^ (1 / β)
  let c₀ : ℝ := (2 : ℝ) ^ (1 / β) * (C₀ * K₀) ^ (1 / β) + (K₀ / C₀) ^ (1 / β) + 1
  let C : ℝ := max (max a₂ c₀ + 1) (max a₂ 2)
  have hC_gt : 1 < C :=
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ 2) (le_max_right _ _))
  refine ⟨C, hC_gt, fun z ↦ ?_⟩
  rcases le_or_gt z (g 0) with hz | hz
  · have hpos0 : max (z - g 0) 0 = 0 := max_eq_right (sub_nonpos.mpr hz)
    have hrpow0 : (0 : ℝ) ^ (1 / β) = 0 := Real.zero_rpow (by positivity)
    have hginv0 : extendedInverse g z = 0 := by
      rcases eq_or_lt_of_le hz with rfl | hlt
      · exact extendedInverse_g_zero hg_mono
      · exact extendedInverse_of_lt hg_mono hlt
    rw [hpos0, hrpow0, hginv0, zero_div, mul_zero]
    constructor <;> linarith
  · have hpos_gt : 0 < z - g 0 := sub_pos.mpr hz
    have hmax_eq : max (z - g 0) 0 = z - g 0 := max_eq_left hpos_gt.le
    rw [hmax_eq]
    set m := extendedInverse g z
    have hm_nn : 0 ≤ m := extendedInverse_nonneg g z
    have hgm : g m = z := g_extendedInverse hg_cont hg_mono
      (not_bddAbove_of_rpow_growth hβ ⟨C₀, hC₀, hS3⟩) hz.le
    have hS3m := hS3 m hm_nn
    rw [hgm] at hS3m
    have hg0_le : -g 0 ≤ |g 0| := neg_le_abs (g 0)
    have hg0_le' : g 0 ≤ |g 0| := le_abs_self (g 0)
    have hub_raw : C₀⁻¹ * (z - g 0) ≤ m ^ β + K₀ / C₀ := by
      have hz_ub : z - g 0 ≤ C₀ * m ^ β + K₀ := by linarith [hS3m.2]
      calc C₀⁻¹ * (z - g 0) ≤ C₀⁻¹ * (C₀ * m ^ β + K₀) :=
            mul_le_mul_of_nonneg_left hz_ub (by positivity)
        _ = m ^ β + K₀ / C₀ := by field_simp [(by linarith : C₀ ≠ 0)]
    have hlb_inv := rpow_lb_invert hβ (mul_nonneg (by positivity) hpos_gt.le) hm_nn
      (div_nonneg hK₀_pos.le (by linarith)) hub_raw
    rw [Real.mul_rpow (by positivity) hpos_gt.le] at hlb_inv
    have h2inv_eq : (2 : ℝ) ^ (-1 / β) * (C₀⁻¹) ^ (1 / β) = a₂⁻¹ := by
      dsimp [a₂]
      rw [neg_div, Real.rpow_neg (by norm_num), Real.inv_rpow (by linarith), mul_inv]
    rw [← mul_assoc, h2inv_eq] at hlb_inv
    have ha₂_pos : 0 < a₂ := by dsimp [a₂]; positivity
    have hC_ge_a₂ : a₂ ≤ C := le_trans (le_max_left _ 2) (le_max_right _ _)
    have hinv_C_le : C⁻¹ ≤ a₂⁻¹ := inv_anti₀ ha₂_pos hC_ge_a₂
    have hrpow_pos_nn : 0 ≤ (z - g 0) ^ (1 / β) := Real.rpow_nonneg hpos_gt.le _
    have hdiv_le : (z - g 0) ^ (1 / β) / C ≤ a₂⁻¹ * (z - g 0) ^ (1 / β) := by
      rw [div_eq_mul_inv, mul_comm ((z - g 0) ^ (1 / β)) C⁻¹]
      exact mul_le_mul_of_nonneg_right hinv_C_le hrpow_pos_nn
    have hK_le_C : (K₀ / C₀) ^ (1 / β) ≤ C := by
      have h1 : (K₀ / C₀) ^ (1 / β) ≤ c₀ := by
        dsimp [c₀]
        linarith [show 0 ≤ (2 : ℝ) ^ (1 / β) * (C₀ * K₀) ^ (1 / β) from by positivity]
      exact h1.trans (le_trans (le_max_right a₂ c₀) (le_trans (by linarith) (le_max_left _ _)))
    have hlb_final : (z - g 0) ^ (1 / β) / C - C ≤ m := by linarith
    have hlb_raw : m ^ β ≤ C₀ * (z - g 0) + C₀ * K₀ := by
      have hz_lb : C₀⁻¹ * m ^ β - C₀ ≤ z := hS3m.1
      have : C₀⁻¹ * m ^ β ≤ (z - g 0) + K₀ := by linarith
      calc m ^ β = C₀ * (C₀⁻¹ * m ^ β) := by field_simp [(by linarith : C₀ ≠ 0)]
        _ ≤ C₀ * ((z - g 0) + K₀) := mul_le_mul_of_nonneg_left this (by linarith)
        _ = C₀ * (z - g 0) + C₀ * K₀ := by ring
    have hub_inv := rpow_ub_invert hβ (mul_nonneg (by linarith) hpos_gt.le) hm_nn
      (mul_nonneg (by linarith) hK₀_pos.le) hlb_raw
    rw [Real.mul_rpow (by linarith) hpos_gt.le] at hub_inv
    have hc₀_le : (2 : ℝ) ^ (1 / β) * (C₀ * K₀) ^ (1 / β) ≤ C := by
      have h1 : (2 : ℝ) ^ (1 / β) * (C₀ * K₀) ^ (1 / β) ≤ c₀ := by
        dsimp [c₀]
        linarith [Real.rpow_nonneg (div_nonneg hK₀_pos.le (by linarith : 0 ≤ C₀)) (1 / β)]
      exact h1.trans (le_trans (le_max_right a₂ c₀) (le_trans (by linarith) (le_max_left _ _)))
    have hub_final : m ≤ C * (z - g 0) ^ (1 / β) + C := by
      calc m ≤ a₂ * (z - g 0) ^ (1 / β) + (2 : ℝ) ^ (1 / β) * (C₀ * K₀) ^ (1 / β) := by
            dsimp [a₂]; linarith
        _ ≤ C * (z - g 0) ^ (1 / β) + C := add_le_add
            (mul_le_mul_of_nonneg_right hC_ge_a₂ hrpow_pos_nn) hc₀_le
    exact ⟨hlb_final, hub_final⟩


end MFG.Systems
