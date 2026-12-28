/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Extension of a locally bounded functional from a dense space of test fields

Let `X` be a locally compact Hausdorff space, `T ⊆ C_c(X, F)` a subspace and `Λ : T → ℝ` linear
and bounded for the sup norm on the fields supported in each compact set. If every compactly
supported continuous field is a uniform limit of elements of `T` with supports in one compact set,
then `Λ` extends to a linear functional on `C_c(X, F)` with the same local bounds
(`exists_local_extension`).

This is step 2 of the proof of Theorem 5.1 of Evans–Gariepy (printed p. 195), where `Λ` is defined
on `C¹_c` fields and Theorem 1.38 needs a functional on `C_c`. The extension of `Λ` is the limit of
`Λ g'` along such approximations `g'`, which is unique by the local bound.
-/

set_option autoImplicit false

open Set Filter
open scoped CompactlySupported Topology

namespace AnalysisBase.FunctionalAnalysis

variable {X F : Type*} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem tsupport_cc_add (g h : C_c(X, F)) :
    tsupport (⇑(g + h)) ⊆ tsupport (g : X → F) ∪ tsupport (h : X → F) := by
  rw [CompactlySupportedContinuousMap.coe_add]
  exact tsupport_add _ _

theorem tsupport_cc_sub (g h : C_c(X, F)) :
    tsupport (⇑(g - h)) ⊆ tsupport (g : X → F) ∪ tsupport (h : X → F) := by
  have : (⇑(g - h) : X → F) = (g : X → F) + (-(h : X → F)) := by
    funext x; simp [sub_eq_add_neg]
  rw [this]
  refine (tsupport_add _ _).trans ?_
  rw [tsupport_neg]

theorem tsupport_cc_smul (c : ℝ) (g : C_c(X, F)) :
    tsupport (⇑(c • g)) ⊆ tsupport (g : X → F) :=
  closure_mono (fun x hx => by
    simp only [Function.mem_support, CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply,
      ne_eq] at hx ⊢
    intro h; exact hx (by rw [h, smul_zero]))

section Extension

variable (T : Submodule ℝ C_c(X, F)) (Λ : T →ₗ[ℝ] ℝ)

/-- `r` is the limit of `Λ g'` along elements `g'` of `T` supported in `K` that converge
uniformly to `g`. -/
def IsLimitOn (K : Set X) (g : C_c(X, F)) (r : ℝ) : Prop :=
  ∀ ε > 0, ∃ g' : T, tsupport (⇑(g' : C_c(X, F))) ⊆ K ∧
    (∀ x, ‖(g' : C_c(X, F)) x - g x‖ ≤ ε) ∧ |Λ g' - r| ≤ ε

variable {T Λ}

/-- The local bound of `Λ`: on the fields supported in `K` and bounded by `M`, `|Λ g| ≤ C M`. -/
def LocalBound (T : Submodule ℝ C_c(X, F)) (Λ : T →ₗ[ℝ] ℝ) : Prop :=
  ∀ K : Set X, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : T) (M : ℝ), 0 ≤ M →
    (∀ x, ‖(g : C_c(X, F)) x‖ ≤ M) → tsupport (⇑(g : C_c(X, F))) ⊆ K → |Λ g| ≤ C * M

theorem IsLimitOn.add {K₁ K₂ : Set X} {g h : C_c(X, F)} {r s : ℝ} (hg : IsLimitOn T Λ K₁ g r)
    (hh : IsLimitOn T Λ K₂ h s) : IsLimitOn T Λ (K₁ ∪ K₂) (g + h) (r + s) := by
  intro ε hε
  obtain ⟨g', hg'K, hg'e, hg'r⟩ := hg (ε / 2) (by positivity)
  obtain ⟨h', hh'K, hh'e, hh'r⟩ := hh (ε / 2) (by positivity)
  refine ⟨g' + h', ?_, fun x => ?_, ?_⟩
  · refine (tsupport_cc_add _ _).trans (union_subset_union hg'K hh'K)
  · have := norm_add_le ((g' : C_c(X, F)) x - g x) ((h' : C_c(X, F)) x - h x)
    calc ‖((g' + h' : T) : C_c(X, F)) x - (g + h) x‖
        = ‖((g' : C_c(X, F)) x - g x) + ((h' : C_c(X, F)) x - h x)‖ := by
          simp only [Submodule.coe_add, CompactlySupportedContinuousMap.coe_add, Pi.add_apply]
          congr 1; abel
      _ ≤ ε := by linarith [hg'e x, hh'e x]
  · rw [map_add]
    calc |Λ g' + Λ h' - (r + s)| = |(Λ g' - r) + (Λ h' - s)| := by congr 1; ring
      _ ≤ |Λ g' - r| + |Λ h' - s| := abs_add_le _ _
      _ ≤ ε := by linarith

theorem IsLimitOn.smul {K : Set X} {g : C_c(X, F)} {r : ℝ} (hg : IsLimitOn T Λ K g r) (c : ℝ) :
    IsLimitOn T Λ K (c • g) (c * r) := by
  intro ε hε
  obtain ⟨g', hg'K, hg'e, hg'r⟩ := hg (ε / (|c| + 1)) (by positivity)
  refine ⟨c • g', (tsupport_cc_smul c _).trans hg'K, fun x => ?_, ?_⟩
  · have h1 : ‖((c • g' : T) : C_c(X, F)) x - (c • g) x‖ = |c| * ‖(g' : C_c(X, F)) x - g x‖ := by
      simp only [Submodule.coe_smul, CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    rw [h1]
    calc |c| * ‖(g' : C_c(X, F)) x - g x‖ ≤ |c| * (ε / (|c| + 1)) :=
          mul_le_mul_of_nonneg_left (hg'e x) (abs_nonneg c)
      _ ≤ ε := by
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg c]
  · rw [map_smul, smul_eq_mul, ← mul_sub, abs_mul]
    calc |c| * |Λ g' - r| ≤ |c| * (ε / (|c| + 1)) :=
          mul_le_mul_of_nonneg_left hg'r (abs_nonneg c)
      _ ≤ ε := by
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg c]

theorem IsLimitOn.eq (hloc : LocalBound T Λ) {K₁ K₂ : Set X} (h₁ : IsCompact K₁)
    (h₂ : IsCompact K₂) {g : C_c(X, F)} {r s : ℝ} (hr : IsLimitOn T Λ K₁ g r)
    (hs : IsLimitOn T Λ K₂ g s) : r = s := by
  obtain ⟨C, hC0, hC⟩ := hloc (K₁ ∪ K₂) (h₁.union h₂)
  have key : ∀ ε > 0, |r - s| ≤ (2 + 2 * C) * ε := by
    intro ε hε
    obtain ⟨g₁, hg₁K, hg₁e, hg₁r⟩ := hr ε hε
    obtain ⟨g₂, hg₂K, hg₂e, hg₂r⟩ := hs ε hε
    have hd := hC (g₁ - g₂) (2 * ε) (by positivity) (fun x => by
      have := norm_sub_le_norm_sub_add_norm_sub ((g₁ : C_c(X, F)) x) (g x) ((g₂ : C_c(X, F)) x)
      simp only [Submodule.coe_sub, CompactlySupportedContinuousMap.coe_sub, Pi.sub_apply]
      rw [norm_sub_rev (g x)] at this
      linarith [hg₁e x, hg₂e x]) (by
      refine (tsupport_cc_sub _ _).trans (union_subset_union hg₁K hg₂K))
    rw [map_sub] at hd
    calc |r - s| = |(r - Λ g₁) + (Λ g₁ - Λ g₂) + (Λ g₂ - s)| := by congr 1; ring
      _ ≤ |r - Λ g₁| + |Λ g₁ - Λ g₂| + |Λ g₂ - s| := abs_add_three _ _ _
      _ ≤ (2 + 2 * C) * ε := by
          rw [abs_sub_comm r]
          nlinarith [hd, hg₁r, hg₂r]
  by_contra hne
  have hpos : 0 < |r - s| := abs_pos.2 (sub_ne_zero.2 hne)
  have h2C : 0 < 2 + 2 * C := by positivity
  have := key (|r - s| / (2 * (2 + 2 * C))) (by positivity)
  have e : (2 + 2 * C) * (|r - s| / (2 * (2 + 2 * C))) = |r - s| / 2 := by field_simp
  rw [e] at this
  linarith

theorem exists_isLimitOn (hloc : LocalBound T Λ)
    (hdense : ∀ (g : C_c(X, F)) (K : Set X), IsCompact K → tsupport (g : X → F) ⊆ interior K →
      ∀ ε > 0, ∃ g' : T, tsupport (⇑(g' : C_c(X, F))) ⊆ K ∧
        ∀ x, ‖(g' : C_c(X, F)) x - g x‖ ≤ ε)
    {g : C_c(X, F)} {K : Set X} (hK : IsCompact K) (hg : tsupport (g : X → F) ⊆ interior K) :
    ∃ r, IsLimitOn T Λ K g r := by
  obtain ⟨C, hC0, hC⟩ := hloc K hK
  choose g' hg'K hg'e using fun k : ℕ => hdense g K hK hg (1 / ((k : ℝ) + 1)) (by positivity)
  set u : ℕ → ℝ := fun k => Λ (g' k) with hu
  have hbd : ∀ k l, |u k - u l| ≤ C * (1 / ((k : ℝ) + 1) + 1 / ((l : ℝ) + 1)) := by
    intro k l
    have hd := hC (g' k - g' l) (1 / ((k : ℝ) + 1) + 1 / ((l : ℝ) + 1)) (by positivity)
      (fun x => by
        have := norm_sub_le_norm_sub_add_norm_sub ((g' k : C_c(X, F)) x) (g x)
          ((g' l : C_c(X, F)) x)
        simp only [Submodule.coe_sub, CompactlySupportedContinuousMap.coe_sub, Pi.sub_apply]
        rw [norm_sub_rev (g x)] at this
        linarith [hg'e k x, hg'e l x])
      ((tsupport_cc_sub _ _).trans
        ((union_subset_union (hg'K k) (hg'K l)).trans (by rw [union_self])))
    rwa [map_sub] at hd
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / ε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    refine (hbd m n).trans_lt ?_
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h3 : 2 * C / ε < (N : ℝ) + 1 := by linarith
    have h4 : C * (2 * (1 / ((N : ℝ) + 1))) < ε := by
      have h3' : 2 * C < ((N : ℝ) + 1) * ε := (div_lt_iff₀ hε).1 (by linarith)
      calc C * (2 * (1 / ((N : ℝ) + 1))) = 2 * C / ((N : ℝ) + 1) := by field_simp
        _ < ε := (div_lt_iff₀ hNpos).2 (by linarith)
    calc C * (1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)) ≤ C * (2 * (1 / ((N : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (by linarith) hC0
      _ < ε := h4
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨r, fun ε hε => ?_⟩
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hr ε hε
  refine ⟨g' (max N k₀), hg'K _, fun x => ?_, ?_⟩
  · refine (hg'e _ x).trans ?_
    have : 1 / (((max N k₀ : ℕ) : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by
        have := Nat.cast_le (α := ℝ) |>.2 (le_max_right N k₀); linarith)
    linarith
  · have := hN (max N k₀) (le_max_left _ _)
    rw [Real.dist_eq] at this
    exact this.le

/-- **Extension of a locally bounded functional.** -/
theorem exists_local_extension (hloc : LocalBound T Λ)
    (hcpt : ∀ K : Set X, IsCompact K → ∃ K' : Set X, IsCompact K' ∧ K ⊆ interior K')
    (hdense : ∀ (g : C_c(X, F)) (K : Set X), IsCompact K → tsupport (g : X → F) ⊆ interior K →
      ∀ ε > 0, ∃ g' : T, tsupport (⇑(g' : C_c(X, F))) ⊆ K ∧
        ∀ x, ‖(g' : C_c(X, F)) x - g x‖ ≤ ε) :
    ∃ L : C_c(X, F) →ₗ[ℝ] ℝ, (∀ g : T, L g = Λ g) ∧
      ∀ K : Set X, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C_c(X, F)) (M : ℝ), 0 ≤ M →
        (∀ x, ‖g x‖ ≤ M) → tsupport (g : X → F) ⊆ K → |L g| ≤ C * M := by
  classical
  have hex : ∀ g : C_c(X, F), ∃ r, ∃ K, IsCompact K ∧ IsLimitOn T Λ K g r := fun g => by
    obtain ⟨K', hK', hgK'⟩ := hcpt _ g.hasCompactSupport.isCompact
    obtain ⟨r, hr⟩ := exists_isLimitOn hloc hdense hK' hgK'
    exact ⟨r, K', hK', hr⟩
  set L0 : C_c(X, F) → ℝ := fun g => Classical.choose (hex g) with hL0
  have hL0spec : ∀ g, ∃ K, IsCompact K ∧ IsLimitOn T Λ K g (L0 g) := fun g =>
    Classical.choose_spec (hex g)
  have hL0eq : ∀ {g : C_c(X, F)} {K : Set X} {r : ℝ}, IsCompact K → IsLimitOn T Λ K g r →
      L0 g = r := fun {g K r} hK hr => by
    obtain ⟨K₀, hK₀, h₀⟩ := hL0spec g
    exact IsLimitOn.eq hloc hK₀ hK h₀ hr
  let L : C_c(X, F) →ₗ[ℝ] ℝ :=
    { toFun := L0
      map_add' := fun g h => by
        obtain ⟨K₁, hK₁, h₁⟩ := hL0spec g
        obtain ⟨K₂, hK₂, h₂⟩ := hL0spec h
        exact hL0eq (hK₁.union hK₂) (h₁.add h₂)
      map_smul' := fun c g => by
        obtain ⟨K₁, hK₁, h₁⟩ := hL0spec g
        exact hL0eq hK₁ (h₁.smul c) }
  refine ⟨L, fun g => ?_, fun K hK => ?_⟩
  · refine hL0eq (g := (g : C_c(X, F))) (K := tsupport (⇑(g : C_c(X, F))))
      (r := Λ g) (g : C_c(X, F)).hasCompactSupport.isCompact ?_
    intro ε hε
    exact ⟨g, subset_rfl, fun x => by simp [hε.le], by simp [hε.le]⟩
  · obtain ⟨K', hK', hKK'⟩ := hcpt K hK
    obtain ⟨C, hC0, hC⟩ := hloc K' hK'
    refine ⟨C, hC0, fun g M hM hgM hgK => ?_⟩
    obtain ⟨r, hr⟩ := exists_isLimitOn hloc hdense hK' (hgK.trans hKK')
    have hLg : L g = r := hL0eq hK' hr
    show |L0 g| ≤ C * M
    change |L g| ≤ C * M
    rw [hLg]
    have key : ∀ ε > 0, |r| ≤ C * M + (C + 1) * ε := by
      intro ε hε
      obtain ⟨g', hg'K, hg'e, hg'r⟩ := hr ε hε
      have hb := hC g' (M + ε) (by positivity) (fun x => by
        have := norm_le_norm_add_norm_sub' ((g' : C_c(X, F)) x) (g x)
        linarith [hgM x, hg'e x]) hg'K
      calc |r| ≤ |Λ g'| + |Λ g' - r| := by
            have := abs_sub_abs_le_abs_sub r (Λ g')
            rw [abs_sub_comm] at this
            linarith
        _ ≤ C * (M + ε) + ε := add_le_add hb hg'r
        _ = C * M + (C + 1) * ε := by ring
    by_contra hlt
    have hlt := not_le.1 hlt
    have hCp : 0 < C + 1 := by positivity
    have := key ((|r| - C * M) / (2 * (C + 1))) (by
      have : 0 < |r| - C * M := by linarith
      positivity)
    have e : (C + 1) * ((|r| - C * M) / (2 * (C + 1))) = (|r| - C * M) / 2 := by field_simp
    rw [e] at this
    linarith

end Extension

end AnalysisBase.FunctionalAnalysis
