/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.Conjugate

/-!
# Shared Lemmas for Convex Conjugacy

`EReal` arithmetic and subdifferential lemmas shared by the proofs of Fenchel–Rockafellar duality
and of the conjugate of a sum:

* `AnalysisBase.Convex.coe_sub_coe_sub_self`, `AnalysisBase.Convex.coe_sub_iInf`: subtracting
  from a real number in `EReal`.
* `AnalysisBase.Convex.perturbation_integrand_eq`: decomposition of the perturbation conjugate
  integrand.
* `AnalysisBase.Convex.iSup_add_iSup_of_ne_bot`: supremum of an independent sum in `EReal`.
* `AnalysisBase.Convex.subdifferential_zero_nonempty_of_bdd_ball`: a proper function with convex
  epigraph that is bounded above on a ball around `0` has a subgradient at `0`.
-/

open Filter Topology Set
open scoped NNReal

namespace AnalysisBase.Convex

/-- For any real `r : ℝ`, `t ↦ (r : EReal) - t` is an involution on `EReal`. -/
theorem coe_sub_coe_sub_self (r : ℝ) (t : EReal) :
    (r : EReal) - ((r : EReal) - t) = t := by
  induction t using EReal.rec with
  | bot =>
    change (r : EReal) - ((r : EReal) + ⊤) = ⊥
    rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot r)]
    rfl
  | coe a =>
    rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    ring
  | top =>
    change (r : EReal) - ⊥ = ⊤
    exact EReal.add_top_of_ne_bot (EReal.coe_ne_bot r)

/-- Subtracting an infimum from a real number in `EReal` equals the supremum of the differences. -/
theorem coe_sub_iInf {ι : Type*} (r : ℝ) (h : ι → EReal) :
    (r : EReal) - (⨅ i, h i) = ⨆ i, ((r : EReal) - h i) := by
  refine le_antisymm ?_ (iSup_le fun i => EReal.sub_le_sub le_rfl (iInf_le h i))
  set u : EReal := ⨆ i, ((r : EReal) - h i)
  have h_le_i : ∀ i, (r : EReal) - u ≤ h i := by
    intro i
    have hi : (r : EReal) - h i ≤ u := le_iSup (fun j => (r : EReal) - h j) i
    calc
      (r : EReal) - u ≤ (r : EReal) - ((r : EReal) - h i) := EReal.sub_le_sub le_rfl hi
      _ = h i := coe_sub_coe_sub_self r (h i)
  have h_le_inf : (r : EReal) - u ≤ ⨅ i, h i := le_iInf h_le_i
  calc
    (r : EReal) - (⨅ i, h i) ≤ (r : EReal) - ((r : EReal) - u) :=
      EReal.sub_le_sub le_rfl h_le_inf
    _ = u := coe_sub_coe_sub_self r u

/-- Pointwise decomposition of the perturbation conjugate integrand when `f x ≠ ⊥` and `g y ≠ ⊥`. -/
theorem perturbation_integrand_eq {a b c d : EReal} {ra rc : ℝ}
    (ha : a = (ra : EReal)) (hc : c = (rc : EReal)) (hb : b ≠ ⊥) (hd : d ≠ ⊥) :
    ((ra + rc : ℝ) : EReal) - (b + d) = (a - b) + (c - d) := by
  rw [ha, hc]
  induction b using EReal.rec with
  | bot => exact (hb rfl).elim
  | coe rb =>
    induction d using EReal.rec with
    | bot => exact (hd rfl).elim
    | coe rd =>
      simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      ring
    | top =>
      rw [EReal.coe_add_top, ← EReal.coe_sub]
      rfl
  | top =>
    rw [EReal.top_add_of_ne_bot hd]
    change ⊥ = ⊥ + ((rc : EReal) - d)
    exact (EReal.bot_add _).symm

/-- Supremum of an independent sum in `EReal` when neither supremum is `⊥`. -/
theorem iSup_add_iSup_of_ne_bot {α β : Type*} (u : α → EReal) (v : β → EReal)
    (hu : (⨆ i, u i) ≠ ⊥) (hv : (⨆ j, v j) ≠ ⊥) :
    (⨆ i, ⨆ j, u i + v j) = (⨆ i, u i) + (⨆ j, v j) := by
  refine le_antisymm ?_ ?_
  · exact iSup_le fun i => iSup_le fun j => add_le_add (le_iSup u i) (le_iSup v j)
  · set U := ⨆ i, u i
    set V := ⨆ j, v j
    have h_step1 : ∀ i, u i ≠ ⊥ → u i + V ≤ ⨆ i', ⨆ j', u i' + v j' := by
      intro i hui
      rcases eq_or_ne (u i) ⊤ with hui_top | hui_top
      · obtain ⟨j₀, hj₀⟩ : ∃ j, v j ≠ ⊥ := by
          by_contra! h_all_bot
          exact hv (by simp [V, h_all_bot])
        calc
          u i + V ≤ ⊤ := le_top
          _ = u i + v j₀ := by rw [hui_top, EReal.top_add_of_ne_bot hj₀]
          _ ≤ ⨆ i', ⨆ j', u i' + v j' :=
            le_iSup_of_le i (le_iSup (fun j' => u i + v j') j₀)
      · lift u i to ℝ using ⟨hui_top, hui⟩ with ru hru
        by_contra! h_lt
        set S := ⨆ i', ⨆ j', u i' + v j'
        have hS_ne_top : S ≠ ⊤ := ne_top_of_lt h_lt
        have hS_ne_bot : S ≠ ⊥ := by
          obtain ⟨j₀, hj₀⟩ : ∃ j, v j ≠ ⊥ := by
            by_contra! h_all_bot
            exact hv (by simp [V, h_all_bot])
          intro hS_bot
          have h_le : (ru : EReal) + v j₀ ≤ S := by
            rw [hru]
            exact le_iSup_of_le i (le_iSup (fun j' => u i + v j') j₀)
          rw [hS_bot] at h_le
          induction hvj : v j₀ using EReal.rec with
          | bot => exact hj₀ hvj
          | coe rv =>
            rw [hvj, ← EReal.coe_add] at h_le
            exact EReal.coe_ne_bot _ (le_bot_iff.mp h_le)
          | top =>
            rw [hvj, EReal.coe_add_top] at h_le
            exact top_ne_bot (le_bot_iff.mp h_le)
        lift S to ℝ using ⟨hS_ne_top, hS_ne_bot⟩ with rS hrS
        have hV_le : V ≤ ((rS - ru : ℝ) : EReal) := by
          refine iSup_le fun j => ?_
          rcases eq_or_ne (v j) ⊥ with hvj_bot | hvj_bot
          · rw [hvj_bot]
            exact bot_le
          have h_ij : (ru : EReal) + v j ≤ (rS : EReal) := by
            rw [hru, hrS]
            exact le_iSup_of_le i (le_iSup (fun j' => u i + v j') j)
          rcases eq_or_ne (v j) ⊤ with hvj_top | hvj_top
          · rw [hvj_top, EReal.coe_add_top] at h_ij
            exact (not_le_of_gt (EReal.coe_lt_top rS) h_ij).elim
          · lift v j to ℝ using ⟨hvj_top, hvj_bot⟩ with rv hrv
            rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h_ij
            rw [EReal.coe_le_coe_iff]
            linarith
        have h_add_le : (ru : EReal) + V ≤ (rS : EReal) := by
          calc
            (ru : EReal) + V ≤ (ru : EReal) + ((rS - ru : ℝ) : EReal) :=
              add_le_add le_rfl hV_le
            _ = (rS : EReal) := by
              rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
              ring
        exact h_lt.not_ge h_add_le
    set S := ⨆ i', ⨆ j', u i' + v j'
    rcases eq_or_ne V ⊤ with hV_top | hV_top
    · obtain ⟨i₀, hi₀⟩ : ∃ i, u i ≠ ⊥ := by
        by_contra! h_all_bot
        exact hu (by simp [U, h_all_bot])
      calc
        U + V ≤ ⊤ := le_top
        _ = u i₀ + V := by rw [hV_top, EReal.add_top_of_ne_bot hi₀]
        _ ≤ S := h_step1 i₀ hi₀
    · lift V to ℝ using ⟨hV_top, hv⟩ with rV hrV
      by_contra! h_lt
      have hS_ne_top : S ≠ ⊤ := ne_top_of_lt h_lt
      obtain ⟨i₀, hi₀⟩ : ∃ i, u i ≠ ⊥ := by
        by_contra! h_all_bot
        exact hu (by simp [U, h_all_bot])
      have hS_ne_bot : S ≠ ⊥ := by
        intro hS_bot
        have h0 := h_step1 i₀ hi₀
        rw [hS_bot] at h0
        rcases eq_or_ne (u i₀) ⊤ with hi₀_top | hi₀_top
        · rw [hi₀_top, EReal.top_add_coe] at h0
          exact top_ne_bot (le_bot_iff.mp h0)
        · lift u i₀ to ℝ using ⟨hi₀_top, hi₀⟩ with ru₀ hru₀
          rw [← EReal.coe_add] at h0
          exact EReal.coe_ne_bot _ (le_bot_iff.mp h0)
      lift S to ℝ using ⟨hS_ne_top, hS_ne_bot⟩ with rS hrS
      have hU_le : U ≤ ((rS - rV : ℝ) : EReal) := by
        refine iSup_le fun i => ?_
        rcases eq_or_ne (u i) ⊥ with hui_bot | hui_bot
        · rw [hui_bot]
          exact bot_le
        have h_i := h_step1 i hui_bot
        rcases eq_or_ne (u i) ⊤ with hui_top | hui_top
        · rw [hui_top, EReal.top_add_coe] at h_i
          exact (not_le_of_gt (EReal.coe_lt_top rS) h_i).elim
        · lift u i to ℝ using ⟨hui_top, hui_bot⟩ with ru hru
          rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h_i
          rw [EReal.coe_le_coe_iff]
          linarith
      have h_add_le : U + (rV : EReal) ≤ (rS : EReal) := by
        calc
          U + (rV : EReal) ≤ ((rS - rV : ℝ) : EReal) + (rV : EReal) :=
            add_le_add hU_le le_rfl
          _ = (rS : EReal) := by
            rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
            ring
      exact h_lt.not_ge h_add_le

/-- If a proper function `V : F → EReal` with convex real epigraph is finite at `0` and bounded
above on a ball around `0`, then `subdifferential V 0` is nonempty. -/
theorem subdifferential_zero_nonempty_of_bdd_ball {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : F → EReal} (hV : IsProper V)
    (hEV_conv : Convex ℝ {p : F × ℝ | V p.1 ≤ (p.2 : EReal)})
    (hV0_top : V 0 < ⊤) {r M : ℝ} (hr : 0 < r)
    (hbdd : ∀ z ∈ Metric.ball (0 : F) r, V z ≤ (M : EReal)) :
    (subdifferential V 0).Nonempty := by
  let E_V : Set (F × ℝ) := {p : F × ℝ | V p.1 ≤ (p.2 : EReal)}
  lift V 0 to ℝ using ⟨hV0_top.ne, hV.1 0⟩ with v₀ hv₀
  let M' : ℝ := max M v₀ + 1
  have hv₀_lt_M' : v₀ < M' := lt_of_le_of_lt (le_max_right M v₀) (lt_add_one _)
  have hM_lt_M' : M < M' := lt_of_le_of_lt (le_max_left M v₀) (lt_add_one _)
  have h_int_M' : ((0 : F), M') ∈ interior E_V := by
    rw [mem_interior_iff_mem_nhds]
    have hs : Metric.ball (0 : F) r ∈ 𝓝 (0 : F) := Metric.ball_mem_nhds 0 hr
    have ht : Set.Ici M ∈ 𝓝 M' := Ici_mem_nhds hM_lt_M'
    refine Filter.mem_of_superset (prod_mem_nhds hs ht) ?_
    rintro ⟨z, t⟩ ⟨hz, ht_ge⟩
    exact (hbdd z hz).trans (EReal.coe_le_coe_iff.mpr ht_ge)
  have h_not_int : ((0 : F), v₀) ∉ interior E_V := by
    intro h_mem
    rw [mem_interior_iff_mem_nhds] at h_mem
    have h_pull : {t : ℝ | ((0 : F), t) ∈ E_V} ∈ 𝓝 v₀ :=
      (continuous_const.prodMk continuous_id).continuousAt h_mem
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h_pull
    have h_in : v₀ - ε / 2 ∈ Metric.ball v₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have : v₀ - ε / 2 - v₀ = -(ε / 2) := by ring
      rw [this, abs_neg, abs_of_pos (half_pos hε)]
      linarith
    have h_le : (v₀ : EReal) ≤ ((v₀ - ε / 2 : ℝ) : EReal) := by
      rw [hv₀]
      exact hball h_in
    have h_le_real := EReal.coe_le_coe_iff.mp h_le
    linarith
  obtain ⟨L, hL⟩ :=
    geometric_hahn_banach_point_open hEV_conv.interior isOpen_interior h_not_int
  let ψ : StrongDual ℝ F := L.comp (ContinuousLinearMap.inl ℝ F ℝ)
  let α : ℝ := L (0, 1)
  have hL_decomp : ∀ (z : F) (t : ℝ), L (z, t) = ψ z + α * t := by
    intro z t
    have h_eq : ((z, t) : F × ℝ) = (z, 0) + t • (0, 1) := by ext <;> simp
    rw [h_eq, map_add, map_smul, smul_eq_mul]
    change ψ z + t * α = ψ z + α * t
    ring
  have hα : 0 < α := by
    have h1 := hL ((0 : F), M') h_int_M'
    rw [hL_decomp 0 v₀, hL_decomp 0 M', map_zero, zero_add, zero_add] at h1
    have h_pos : 0 < α * (M' - v₀) := by linarith
    exact pos_of_mul_pos_left h_pos (by linarith)
  have hL_le : ∀ p ∈ E_V, L ((0 : F), v₀) ≤ L p := by
    rintro ⟨z, t⟩ hzt
    by_contra! h_lt
    set d : ℝ := L ((0 : F), v₀) - L (z, t)
    have hd : 0 < d := sub_pos.mpr h_lt
    set δ : ℝ := L ((0 : F), M') - L ((0 : F), v₀)
    have hδ : 0 < δ := sub_pos.mpr (hL ((0 : F), M') h_int_M')
    have h_denom : 0 < d + 2 * δ := by linarith
    let a : ℝ := d / (d + 2 * δ)
    let b : ℝ := 2 * δ / (d + 2 * δ)
    have ha : 0 < a := div_pos hd h_denom
    have hb : 0 ≤ b := div_nonneg (by linarith) h_denom.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div, div_self h_denom.ne']
    have h_comb : a • ((0 : F), M') + b • (z, t) ∈ interior E_V :=
      hEV_conv.combo_interior_self_mem_interior h_int_M' hzt ha hb hab
    have h_sep := hL _ h_comb
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h_sep
    have h_diff1 : L ((0 : F), M') = L ((0 : F), v₀) + δ := by dsimp [δ]; ring
    have h_diff2 : L (z, t) = L ((0 : F), v₀) - d := by dsimp [d]; ring
    have h_bd : b * d = 2 * (a * δ) := by dsimp [a, b]; ring
    have h_rhs :
        a * L ((0 : F), M') + b * L (z, t) = L ((0 : F), v₀) + a * δ - b * d := by
      rw [h_diff1, h_diff2]
      calc
        a * (L ((0 : F), v₀) + δ) + b * (L ((0 : F), v₀) - d) =
            (a + b) * L ((0 : F), v₀) + a * δ - b * d := by ring
        _ = L ((0 : F), v₀) + a * δ - b * d := by rw [hab, one_mul]
    rw [h_rhs, h_bd] at h_sep
    have haδ : 0 < a * δ := mul_pos ha hδ
    linarith
  refine ⟨(-α⁻¹) • ψ, ?_⟩
  refine ⟨by rw [← hv₀]; exact EReal.coe_ne_bot v₀, by rw [← hv₀]; exact EReal.coe_ne_top v₀, ?_⟩
  intro z
  rcases eq_or_ne (V z) ⊤ with hz_top | hz_top
  · rw [hz_top]
    exact le_top
  lift V z to ℝ using ⟨hz_top, hV.1 z⟩ with vz hvz
  have h_mem : (z, vz) ∈ E_V := by simp [E_V, ← hvz]
  have h_ineq := hL_le (z, vz) h_mem
  rw [hL_decomp 0 v₀, hL_decomp z vz, map_zero, zero_add] at h_ineq
  have hα_inv : 0 < α⁻¹ := inv_pos.mpr hα
  have h_mul := mul_le_mul_of_nonneg_left h_ineq hα_inv.le
  have h_cancel_0 : α⁻¹ * (α * v₀) = v₀ := by
    calc
      α⁻¹ * (α * v₀) = (α⁻¹ * α) * v₀ := by ring
      _ = v₀ := by rw [inv_mul_cancel₀ hα.ne', one_mul]
  have h_cancel_z : α⁻¹ * (ψ z + α * vz) = α⁻¹ * ψ z + vz := by
    calc
      α⁻¹ * (ψ z + α * vz) = α⁻¹ * ψ z + (α⁻¹ * α) * vz := by ring
      _ = α⁻¹ * ψ z + vz := by rw [inv_mul_cancel₀ hα.ne', one_mul]
  rw [h_cancel_0, h_cancel_z] at h_mul
  rw [← hv₀, sub_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
  simp only [smul_apply, smul_eq_mul]
  linarith

end AnalysisBase.Convex
