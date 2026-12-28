/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.Front
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.Glb

/-!
# Remark 2.50: the front propagation formula with unit speed paths

Tran, *Hamilton–Jacobi Equations: Theory and Applications*, `chapter2-HJ.tex`, lines 1900–1907:
under the hypotheses of Theorem 2.49, `m₁(x)` is also the infimum of `∫₀ᵀ 1 / a(ξ(s)) ds` over
paths `ξ` from `0` to `x` with `‖ξ'‖ ≤ 1` almost everywhere. The book obtains it from
Theorem 2.49 by a change of variable; here it is proved in the same way as Theorem 2.49, by
Step 1 (the mollified subsolution along the path) and the dynamic programming principle.

## Main declarations

* `PDEBase.HamiltonJacobi.unitSpeedSet`: the set of costs `∫₀ᵀ 1 / a(ξ(s)) ds`.
* `PDEBase.HamiltonJacobi.unitSpeed_isGLB_aux`: `m₁(x)` is its infimum.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal RealInnerProductSpace Interval

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- The costs `∫₀ᵀ 1 / a(ξ(s)) ds` of the paths `ξ`, absolutely continuous on `[0, T]` with
`ξ(0) = 0`, `ξ(T) = x` and `‖ξ'‖ ≤ 1` almost everywhere (Tran, Remark 2.50). -/
def unitSpeedSet {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set ℝ :=
  {A | ∃ T : ℝ, 0 < T ∧ ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n),
    AbsolutelyContinuousOnInterval ξ 0 T ∧ ξ 0 = 0 ∧ ξ T = x ∧
    (∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) T)), ‖deriv ξ s‖ ≤ 1) ∧
    A = ∫ s in (0 : ℝ)..T, 1 / a (ξ s)}

/-- `1 / a` along an absolutely continuous path is interval integrable when `a` is continuous and
positive. -/
theorem intervalIntegrable_one_div_comp {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_cont : Continuous a) {α : ℝ} (hα : 0 < α) (haα : ∀ x, α ≤ a x)
        {ξ : ℝ → EuclideanSpace ℝ (Fin n)}
    {s t : ℝ} (hξ : ContinuousOn ξ (uIcc s t)) :
    IntervalIntegrable (fun r => 1 / a (ξ r)) volume s t := by
  refine ContinuousOn.intervalIntegrable ?_
  refine continuousOn_const.div (ha_cont.comp_continuousOn hξ) fun r _ => ?_
  exact (lt_of_lt_of_le hα (haα _)).ne'

/-- **Step 1 of Remark 2.50**: a Lipschitz subsolution of `a(x) ‖Dv‖ = 1` satisfies
`v(x) - v(0) ≤ ∫₀ᵀ 1 / a(ξ)` along every unit speed path from `0` to `x`. -/
theorem sub_le_of_mem_unitSpeedSet {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ} {α β : ℝ}
    (ha_uc : UniformContinuous a) (hα : 0 < α) (haα : ∀ x, α ≤ a x) (haβ : ∀ x, a x ≤ β)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : v ∈ globalLipschitzSubsolutions (fun (y p : EuclideanSpace ℝ (Fin n)) => a y * ‖p‖) 1)
    {x : EuclideanSpace ℝ (Fin n)} {A : ℝ} (hA : A ∈ unitSpeedSet a x) :
    v x - v 0 ≤ A := by
  obtain ⟨hbdd, huc, hconv⟩ := front_hyps ha_uc hα haα haβ
  obtain ⟨⟨K, hK⟩, hsub⟩ := hv
  obtain ⟨T, hT, ξ, hac, hξ0, hξT, hd, rfl⟩ := hA
  have hint := intervalIntegrable_one_div_comp ha_uc.continuous hα haα
    (uIcc_of_le hT.le ▸ hac.continuousOn : ContinuousOn ξ (uIcc 0 T))
  have key := subsolution_sub_le_integral_of_ac (H := fun y p => a y * ‖p‖) (μ := 1) hbdd huc
    hconv hK hsub hT hac (F := fun s => 1 / a (ξ s)) hint (C := 1 / α) (by
      filter_upwards [hd] with s hs q η hη hq
      have hapos : 0 < a (ξ s) := lt_of_lt_of_le hα (haα _)
      have h1 : inner ℝ q (deriv ξ s) ≤ ‖q‖ := by
        calc inner ℝ q (deriv ξ s) ≤ ‖q‖ * ‖deriv ξ s‖ := real_inner_le_norm q _
          _ ≤ ‖q‖ * 1 := mul_le_mul_of_nonneg_left hs (norm_nonneg q)
          _ = ‖q‖ := mul_one _
      have h2 : ‖q‖ ≤ (1 + η) / a (ξ s) := by
        rw [le_div_iff₀ hapos]; linarith
      have h3 : (1 + η) / a (ξ s) = 1 / a (ξ s) + η / a (ξ s) := by ring
      have h4 : η / a (ξ s) ≤ η / α := div_le_div_of_nonneg_left hη hα (haα _)
      have h5 : 1 / α * η = η / α := by ring
      linarith)
  rw [hξT, hξ0] at key
  exact key

/-- Dynamic programming for the unit speed costs: a cost `A₀` of reaching `y`, followed by a
straight segment from `y` to `x` of duration `T' ≥ ‖x - y‖` along which `a ≥ κ`, gives a cost
`A ≤ A₀ + T' / κ` of reaching `x`. -/
theorem unitSpeedSet_dpp {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ}
    (ha_cont : Continuous a) (hα : 0 < α) (haα : ∀ x, α ≤ a x)
    {y x : EuclideanSpace ℝ (Fin n)} {κ T' A₀ : ℝ} (hκ : 0 < κ) (hT' : 0 < T')
    (hxy : ‖x - y‖ ≤ T') (hseg : ∀ r ∈ Set.Icc (0 : ℝ) 1, κ ≤ a (y + r • (x - y)))
    (hA₀ : A₀ ∈ unitSpeedSet a y) : ∃ A ∈ unitSpeedSet a x, A ≤ A₀ + T' / κ := by
  obtain ⟨T, hT, ξ, hac, hξ0, hξT, hd, rfl⟩ := hA₀
  set ζ : ℝ → EuclideanSpace ℝ (Fin n) := concatPath ξ (segPath y x T T') T with hζ
  have hint₁ := intervalIntegrable_one_div_comp ha_cont hα haα
    (uIcc_of_le hT.le ▸ hac.continuousOn : ContinuousOn ξ (uIcc 0 T))
  have hσcont : Continuous (segPath y x T T') := by
    obtain ⟨M, hM⟩ := exists_lipschitzWith_segPath y x T T'
    exact hM.continuous
  have hint₂ : IntervalIntegrable (fun r => 1 / a (segPath y x T T' r)) volume T (T + T') :=
    intervalIntegrable_one_div_comp ha_cont hα haα hσcont.continuousOn
  obtain ⟨hintζ, hsum⟩ := integral_concatPath (fun z _ => 1 / a z) (γ := ξ)
    (σ := segPath y x T T') hT.le hT'.le hint₁ hint₂
  refine ⟨∫ s in (0 : ℝ)..(T + T'), 1 / a (ζ s), ⟨T + T', by linarith, ζ, ?_, ?_, ?_, ?_, rfl⟩, ?_⟩
  · exact absolutelyContinuousOnInterval_concatPath hT.le hT'.le hac
      (absolutelyContinuousOnInterval_segPath y x T T' _ _) (by rw [hξT, segPath_start])
  · rw [hζ, concatPath_apply_left _ _ hT.le]; exact hξ0
  · rw [hζ, concatPath_apply_right _ _ (by linarith), segPath_end y x hT'.ne']
  · rw [ae_restrict_iff' measurableSet_Ioo] at hd ⊢
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ T := by
      rw [ae_iff]; simpa using (measure_singleton T : volume {T} = 0)
    filter_upwards [hd, hne] with s hs hst hmem
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · rw [hζ, deriv_concatPath_left _ _ hlt]
      exact hs ⟨hmem.1, hlt⟩
    · rw [hζ, deriv_concatPath_right _ _ hgt, deriv_segPath, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 1 / T'), one_div, inv_mul_le_iff₀ hT']
      linarith
  · have hsum' : ∫ s in (0 : ℝ)..(T + T'), 1 / a (ζ s) =
        (∫ s in (0 : ℝ)..T, 1 / a (ξ s)) + ∫ s in T..(T + T'), 1 / a (segPath y x T T' s) :=
      hsum
    rw [hsum']
    have hle : ∫ s in T..(T + T'), 1 / a (segPath y x T T' s) ≤ T' / κ := by
      have hmono : ∫ s in T..(T + T'), 1 / a (segPath y x T T' s) ≤
          ∫ s in T..(T + T'), 1 / κ := by
        refine intervalIntegral.integral_mono_on (by linarith) hint₂ intervalIntegrable_const
          fun s hs => ?_
        have hr : (s - T) / T' ∈ Set.Icc (0 : ℝ) 1 := by
          constructor
          · exact div_nonneg (by linarith [hs.1]) hT'.le
          · rw [div_le_one hT']; linarith [hs.2]
        have := hseg _ hr
        have hfa : a (segPath y x T T' s) = a (y + ((s - T) / T') • (x - y)) := rfl
        rw [hfa]
        exact one_div_le_one_div_of_le hκ this
      calc _ ≤ ∫ s in T..(T + T'), 1 / κ := hmono
        _ = T' / κ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have : T + T' - T = T' := by ring
          rw [this]; ring
    linarith

/-- **Remark 2.50, the proof** (Tran, `chapter2-HJ.tex`, lines 1900–1907): under the hypotheses of
Theorem 2.49, `m₁(x)` is the infimum of the costs `∫₀ᵀ 1 / a(ξ)` of unit speed paths from `0`
to `x`. -/
theorem unitSpeed_isGLB_aux {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ} {α β : ℝ}
    (ha_uc : UniformContinuous a) (hα : 0 < α) (haα : ∀ x, α ≤ a x) (haβ : ∀ x, a x ≤ β)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsGLB (unitSpeedSet a x) (maximalSubsolution (fun y p => a y * ‖p‖) 1 x) := by
  have ha_cont := ha_uc.continuous
  set S : EuclideanSpace ℝ (Fin n) → Set ℝ := fun y => unitSpeedSet a y with hS
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun y => sInf (S y) with hw
  have hnonneg : ∀ y, ∀ A ∈ S y, 0 ≤ A := by
    rintro y A ⟨T, hT, ξ, -, -, -, -, rfl⟩
    refine intervalIntegral.integral_nonneg hT.le fun s _ => ?_
    exact (one_div_pos.mpr (lt_of_lt_of_le hα (haα _))).le
  have hbdd : ∀ y, BddBelow (S y) := fun y => ⟨0, hnonneg y⟩
  have hS0 : ∀ T : ℝ, 0 < T → ∫ s in (0 : ℝ)..T, 1 /
      a ((fun _ : ℝ => (0 : EuclideanSpace ℝ (Fin n))) s)
      ∈ S 0 := by
    intro T hT
    refine ⟨T, hT, fun _ => 0, ?_, rfl, rfl, ?_, rfl⟩
    · exact (LipschitzWith.const (0 : EuclideanSpace ℝ (Fin n))).lipschitzOnWith
        |>.absolutelyContinuousOnInterval
    · refine Filter.Eventually.of_forall fun s => ?_
      simp
  have hS0val : ∀ T : ℝ, 0 < T → (∫ s in (0 : ℝ)..T,
      1 / a ((fun _ : ℝ => (0 : EuclideanSpace ℝ (Fin n))) s)) = T / a 0 := by
    intro T hT
    simp [div_eq_mul_inv]
  have hne : ∀ y, (S y).Nonempty := by
    intro y
    obtain ⟨A, hA, -⟩ := unitSpeedSet_dpp (a := a) (y := 0) (x := y) (κ := α) (T' := ‖y - 0‖ + 1)
      (A₀ := _) ha_cont hα haα hα (by positivity) (by linarith) (fun r _ => haα _) (hS0 1 one_pos)
    exact ⟨A, hA⟩
  have hdpp : ∀ y x' : EuclideanSpace ℝ (Fin n), ∀ κ : ℝ, 0 < κ →
      (∀ r ∈ Set.Icc (0 : ℝ) 1, κ ≤ a (y + r • (x' - y))) → w x' ≤ w y + ‖x' - y‖ / κ := by
    intro y x' κ hκ hseg
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hT : 0 < ‖x' - y‖ + κ * ε := by positivity
    have h1 : w x' - (‖x' - y‖ + κ * ε) / κ ≤ w y := by
      refine le_csInf (hne y) fun A₀ hA₀ => ?_
      obtain ⟨A, hA, hAle⟩ :=
          unitSpeedSet_dpp ha_cont hα haα hκ hT (by have := mul_pos hκ hε; linarith) hseg hA₀
      have := csInf_le (hbdd x') hA
      have h2 : w x' ≤ A := this
      linarith
    have : (‖x' - y‖ + κ * ε) / κ = ‖x' - y‖ / κ + ε := by field_simp
    linarith
  have hwlip : ∀ x' y, w x' ≤ w y + ‖x' - y‖ / α := fun x' y =>
    hdpp y x' α hα (fun r _ => haα _)
  have hwloc := front_loc_of_dpp (a := a) (W := w) hdpp
  have hwG : w ∈ globalLipschitzSubsolutions
      (fun (y p : EuclideanSpace ℝ (Fin n)) => a y * ‖p‖) 1 :=
    mem_globalLipschitzSubsolutions_front ha_cont hα haα hwlip hwloc
  have hw0 : w 0 = 0 := by
    refine le_antisymm ?_ (le_csInf (hne 0) (hnonneg 0))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := csInf_le (hbdd 0) (hS0 (α * ε) (by positivity))
    have h2 : w 0 ≤ _ := h1
    rw [hS0val _ (by positivity)] at h2
    have h3 : α * ε / a 0 ≤ ε := by
      rw [div_le_iff₀ (lt_of_lt_of_le hα (haα 0))]
      nlinarith [haα 0]
    linarith
  exact isGLB_maximalSubsolution_of hwG hw0 (hne x) rfl fun v hv A hA =>
    sub_le_of_mem_unitSpeedSet ha_uc hα haα haβ hv hA

end PDEBase.HamiltonJacobi

end
