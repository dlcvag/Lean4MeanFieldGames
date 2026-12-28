/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.BoxEndpointBounds

/-!
# Poincaré–Wirtinger on a closed box at `p = ∞`

The proof telescopes along coordinate segments and averages the resulting oscillation bound.
It first obtains the sum of side lengths times the corresponding derivative norms, then weakens
this to the constant of the finite-exponent challenge. This is a project lemma, modeled on
Evans, §5.8.1, Theorem 1, rather than a specialization of that theorem's `C¹` domain statement.
-/

open MeasureTheory Set Filter Finset
open scoped ENNReal Topology

namespace AnalysisBase.Sobolev

private theorem box_enorm_sub_le_sum_top {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hlt : ∀ j, a j < b j) {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) {x y : Fin (n + 1) → ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖u x - u y‖ₑ ≤ ∑ i : Fin (n + 1), ENNReal.ofReal (b i - a i) *
      eLpNorm (fun w => fderiv ℝ u w (Pi.single i 1)) ⊤ (volume.restrict (Icc a b)) := by
  classical
  let z : ℕ → (Fin (n + 1) → ℝ) := fun k j => if j.val < k then x j else y j
  have hz : ∀ k, z k ∈ Icc a b := by
    intro k
    constructor <;> intro j <;> dsimp [z] <;> split_ifs
    · exact hx.1 j
    · exact hy.1 j
    · exact hx.2 j
    · exact hy.2 j
  have hz0 : z 0 = y := by ext j; simp [z]
  have hzn : z (n + 1) = x := by ext j; simp [z, j.isLt]
  have hstep (i : Fin (n + 1)) :
      edist (u (z i.val)) (u (z (i.val + 1))) ≤ ENNReal.ofReal (b i - a i) *
        eLpNorm (fun w => fderiv ℝ u w (Pi.single i 1)) ⊤
          (volume.restrict (Icc a b)) := by
    have hupdate : z (i.val + 1) = Function.update (z i.val) i (x i) := by
      ext j
      by_cases hji : j = i
      · subst j; simp [z]
      · have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
        simp only [Function.update_of_ne hji, z]
        have hc : (j.val < i.val + 1) ↔ (j.val < i.val) := by omega
        simp only [hc]
    have hzi : z i.val i = y i := by simp [z]
    have htrans : i.removeNth (z i.val) ∈
        Icc (a ∘ i.succAbove) (b ∘ i.succAbove) :=
      ⟨fun j => (hz i.val).1 (i.succAbove j),
        fun j => (hz i.val).2 (i.succAbove j)⟩
    have h := BoxEndpoint.enorm_insertNth_sub_le hlt i hu htrans
      (show x i ∈ Icc (a i) (b i) from ⟨hx.1 i, hx.2 i⟩)
      (show z i.val i ∈ Icc (a i) (b i) from ⟨(hz i.val).1 i, (hz i.val).2 i⟩)
    rw [Fin.insertNth_removeNth, Fin.insertNth_self_removeNth, ← hupdate, hzi] at h
    rw [edist_comm, edist_eq_enorm_sub]
    refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact abs_le.mpr ⟨by linarith [hx.1 i, hy.2 i], by linarith [hx.2 i, hy.1 i]⟩
  have htel := edist_le_range_sum_edist (fun k => u (z k)) (n + 1)
  rw [hz0, hzn, edist_comm, edist_eq_enorm_sub, ← Fin.sum_univ_eq_sum_range] at htel
  exact htel.trans (Finset.sum_le_sum fun i _ => hstep i)

private theorem box_enorm_sub_average_le {n : ℕ} {a b : Fin n → ℝ}
    (hlt : ∀ j, a j < b j) {u : (Fin n → ℝ) → ℝ} (hu : ContinuousOn u (Icc a b))
    {C : ℝ≥0∞} {x : Fin n → ℝ} (hbound : ∀ y ∈ Icc a b, ‖u x - u y‖ₑ ≤ C) :
    ‖u x - ⨍ y in Icc a b, u y‖ₑ ≤ C := by
  by_cases hC : C = ⊤
  · simp [hC]
  have hvol0 : volume (Icc a b) ≠ 0 := by
    rw [Real.volume_Icc_pi]
    exact Finset.prod_ne_zero_iff.mpr fun j _ =>
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hlt j))).ne'
  have hvoltop : volume (Icc a b) ≠ ⊤ := by
    rw [Real.volume_Icc_pi]
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  let ν : Measure (Fin n → ℝ) := (volume (Icc a b))⁻¹ • volume.restrict (Icc a b)
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
          ENNReal.inv_mul_cancel hvol0 hvoltop]⟩
  have hu_int : Integrable u ν :=
    (hu.integrableOn_Icc).smul_measure (ENNReal.inv_ne_top.mpr hvol0)
  have heq : u x - ⨍ y in Icc a b, u y = ∫ y, (u x - u y) ∂ν := by
    rw [setAverage_eq', integral_sub (integrable_const (u x)) hu_int]
    congr 1
    simp
  have hae : ∀ᵐ y ∂ν, ‖u x - u y‖ ≤ C.toReal := by
    have hmem : ∀ᵐ y ∂ν, y ∈ Icc a b :=
      Measure.ae_smul_measure_le _ (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hmem] with y hy
    exact (ENNReal.ofReal_le_iff_le_toReal hC).mp (by
      simpa only [ofReal_norm] using hbound y hy)
  rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hC, heq]
  simpa using norm_integral_le_of_norm_le_const hae

/-- Poincaré–Wirtinger inequality at the endpoint p = ∞ for a function that is `C¹` near a
closed box, with the explicit constant `2 ^ n * ∑ j, (b j - a j)`. -/
theorem box_c1_poincare_wirtinger_top {n : ℕ} {a b : Fin n → ℝ} (hle : a ≤ b)
    {u : (Fin n → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) :
    eLpNorm (fun x => u x - ⨍ y in Icc a b, u y) ⊤ (volume.restrict (Icc a b)) ≤
      (2 ^ n : ℝ≥0∞) * (∑ j : Fin n, ENNReal.ofReal (b j - a j)) *
        ∑ i : Fin n,
          eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) ⊤ (volume.restrict (Icc a b)) := by
  classical
  by_cases hbox : ∀ j, a j < b j
  swap
  · push Not at hbox
    obtain ⟨j, hj⟩ := hbox
    rw [BoxEndpoint.eLpNorm_restrict_Icc_eq_zero_of_le j hj]
    exact zero_le
  have hu_cont : ContinuousOn u (Icc a b) :=
    fun x hx => (hu x hx).continuousAt.continuousWithinAt
  cases n with
  | zero =>
    have hu_const : u = fun _ => u default :=
      funext fun y => congrArg u (Subsingleton.elim y _)
    have hvol0 : volume (Icc a b) ≠ 0 := by simp [Real.volume_Icc_pi]
    have hvoltop : volume (Icc a b) ≠ ⊤ := by simp [Real.volume_Icc_pi]
    have hzero : (fun x => u x - ⨍ y in Icc a b, u y) = 0 := by
      funext x
      rw [hu_const, setAverage_const hvol0 hvoltop (u default), sub_self]
      rfl
    rw [hzero, eLpNorm_zero]
    exact zero_le
  | succ n =>
    refine BoxEndpoint.eLpNorm_top_restrict_le_of_forall measurableSet_Icc
      (hu_cont.sub continuousOn_const) fun x hx => ?_
    refine (box_enorm_sub_average_le hbox hu_cont
      (fun y hy => box_enorm_sub_le_sum_top hbox hu hx hy)).trans ?_
    calc
      (∑ i : Fin (n + 1), ENNReal.ofReal (b i - a i) *
          eLpNorm (fun w => fderiv ℝ u w (Pi.single i 1)) ⊤ (volume.restrict (Icc a b))) ≤
          (∑ j : Fin (n + 1), ENNReal.ofReal (b j - a j)) *
            ∑ i : Fin (n + 1),
              eLpNorm (fun w => fderiv ℝ u w (Pi.single i 1)) ⊤
                (volume.restrict (Icc a b)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => mul_le_mul' ?_ le_rfl
        exact Finset.single_le_sum (f := fun j => ENNReal.ofReal (b j - a j))
          (fun _ _ => zero_le) hi
      _ ≤ _ := by
        have hpow : (1 : ℝ≥0∞) ≤ 2 ^ (n + 1) := by
          norm_cast
          exact Nat.one_le_two_pow
        simpa only [one_mul, mul_assoc] using
          mul_le_mul' hpow (le_refl ((∑ j : Fin (n + 1), ENNReal.ofReal (b j - a j)) *
            ∑ i : Fin (n + 1),
              eLpNorm (fun w => fderiv ℝ u w (Pi.single i 1)) ⊤
                (volume.restrict (Icc a b))))

end AnalysisBase.Sobolev
