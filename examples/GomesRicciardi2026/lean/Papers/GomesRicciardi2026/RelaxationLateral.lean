/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedSmooth
import Papers.GomesRicciardi2026.DualityUnique
import AnalysisBase.BoundedVariation.BoxBVTraces

/-!
# The lateral term of `thm:duality` (packet P8, paper 1776–1784, `eq:convJ`)

Record: `docs/proposals/GR-RELAXATION.md`. No definition is new.

The paper: `v^ε → v` in `L¹(0,T;W^{1,1}(Ω))`, so by the trace theorem the traces converge in
`L¹((0,T) × ∂Ω)`, and `∫∫ j v^ε → ∫∫ j v` (`eq:convJ`). The lateral trace `uLat` of a pair in the
BV class is the `L¹` Sobolev trace of `(v, ∇v)` (`GR-BV-1`, `HasBoxBV.uLat_ae_eq_cylTrace_one`),
and `cylTrace` is a bounded linear map (`GR-BOX-2`).

* `norm_sub_eq_eLpNorm_toReal`: the `L¹` norm of a difference of classes;
* `tendsto_lateral_of_C1`: `v_n ∈ C¹(Q̄_T)` with `v_n → v` in `L¹` and `∂ᵢ v_n → gᵢ` in `L¹`
  (where `v` is in the BV class with spatial gradient `g`) give `∫∫ j v_n → ∫∫ j uLat`, for `j`
  bounded.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open AnalysisBase.Sobolev.BoxSobolev AnalysisBase.BoundedVariation

namespace GomesRicciardiChallenge

/-- The `L¹` norm of a difference of two classes is the `eLpNorm` of the difference of any
representatives. -/
theorem norm_sub_eq_eLpNorm_toReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F G : Lp ℝ 1 μ) {f g : α → ℝ} (hF : F =ᵐ[μ] f) (hG : G =ᵐ[μ] g) :
    ‖F - G‖ = (eLpNorm (fun x => f x - g x) 1 μ).toReal := by
  rw [Lp.norm_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub F G, hF, hG] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]

section Lateral

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ}

/-- **`eq:convJ`**: if `v_k ∈ C¹(Q̄_T)` converge to a BV function `v` (gradient `g`) in `L¹` with
gradients converging in `L¹`, then `∫∫ j v_k → ∫∫ j uLat`, for `j` bounded on the lateral
boundary. -/
theorem tendsto_lateral_of_C1 (hab : ∀ i, a i < b i) (hT : 0 < T) {j : SpaceTime (n + 1) → ℝ}
    (hj : MemLp j ⊤ (lateralMeasure a b T)) {d : RelaxedData (n + 1)}
    (hd : IsAnisoBV a b T d.v d.g d.τ d.u0 d.uEnd d.uLat) {v : ℕ → C1Cyl a b T}
    (h1 : Tendsto (fun k => eLpNorm (fun z => (v k).val z - d.v z) 1 (cylMeasure a b T)) atTop
      (𝓝 0))
    (hg : ∀ i, Tendsto (fun k => eLpNorm (fun z => (v k).grad z i - d.g z i) 1
      (cylMeasure a b T)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, j z * (v k).val z ∂(lateralMeasure a b T)) atTop
      (𝓝 (∫ z, j z * d.uLat z ∂(lateralMeasure a b T))) := by
  have hBV : ∀ k, HasBoxBV a b T (v k).val (v k).grad
      ((cylMeasure a b T).withDensityᵥ (v k).dt) (fun x => (v k).val (0, x))
      (fun x => (v k).val (T, x)) (v k).val := fun k =>
    ((v k).isAnisoBV hab hT).toHasBoxBV
  choose w hw1 hw2 hw3 using fun k => (hBV k).uLat_ae_eq_cylTrace_one hab
  obtain ⟨w0, hw01, hw02, hw03⟩ := hd.toHasBoxBV.uLat_ae_eq_cylTrace_one hab
  -- strong convergence in `BoxCylW1p`
  have hnorm : ∀ k, ‖w k - w0‖ ≤ ‖cylValue (w k - w0)‖ + ∑ i, ‖cylGradient i (w k - w0)‖ := by
    intro k
    have hr : (0 : ℝ) ≤ ‖cylValue (w k - w0)‖ + ∑ i, ‖cylGradient i (w k - w0)‖ :=
      add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => norm_nonneg _)
    rw [norm_cylW1p_le_iff _ hr]
    refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => norm_nonneg _), fun i => ?_⟩
    exact le_add_of_nonneg_of_le (norm_nonneg _)
      (Finset.single_le_sum (f := fun i => ‖cylGradient i (w k - w0)‖)
        (fun i _ => norm_nonneg _) (Finset.mem_univ i))
  have hval : ∀ k, ‖cylValue (w k - w0)‖ =
      (eLpNorm (fun z => (v k).val z - d.v z) 1 (cylMeasure a b T)).toReal := by
    intro k
    rw [map_sub]
    exact norm_sub_eq_eLpNorm_toReal _ _ (hw1 k) hw01
  have hgrad : ∀ k i, ‖cylGradient i (w k - w0)‖ =
      (eLpNorm (fun z => (v k).grad z i - d.g z i) 1 (cylMeasure a b T)).toReal := by
    intro k i
    rw [map_sub]
    exact norm_sub_eq_eLpNorm_toReal _ _ (hw2 k i) (hw02 i)
  have hconv : Tendsto w atTop (𝓝 w0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun k => ‖cylValue (w k - w0)‖ + ∑ i, ‖cylGradient i (w k - w0)‖) atTop
        (𝓝 0) := by
      have e1 : Tendsto (fun k => ‖cylValue (w k - w0)‖) atTop (𝓝 0) := by
        simp only [hval]
        have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
        rw [ENNReal.toReal_zero] at this
        exact this
      have e2 : Tendsto (fun k => ∑ i, ‖cylGradient i (w k - w0)‖) atTop (𝓝 0) := by
        have : ∀ i, Tendsto (fun k => ‖cylGradient i (w k - w0)‖) atTop (𝓝 0) := by
          intro i
          simp only [hgrad]
          have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hg i)
          rw [ENNReal.toReal_zero] at this
          exact this
        simpa using tendsto_finsetSum _ fun i _ => this i
      simpa using e1.add e2
    exact squeeze_zero (fun k => norm_nonneg _) hnorm h0
  have hlim := tendsto_lateral_of_tendsto hab T ENNReal.one_ne_top hj hconv
  have hL : ∀ k, ∫ z, j z * (v k).val z ∂(lateralMeasure a b T) =
      ∫ z, cylTrace hab T ENNReal.one_ne_top (w k) z * j z ∂(lateralMeasure a b T) := by
    intro k
    refine integral_congr_ae ?_
    filter_upwards [hw3 k] with z hz
    rw [mul_comm, ← hz]
  have hL0 : ∫ z, j z * d.uLat z ∂(lateralMeasure a b T) =
      ∫ z, cylTrace hab T ENNReal.one_ne_top w0 z * j z ∂(lateralMeasure a b T) := by
    refine integral_congr_ae ?_
    filter_upwards [hw03] with z hz
    rw [mul_comm, ← hz]
  simp only [hL, hL0]
  exact hlim

end Lateral

section General

variable {N : ℕ} {a b : Point N} {T : ℝ}

/-- `tendsto_lateral_of_C1` for a positive dimension `N`. -/
theorem tendsto_lateral_of_C1_gen (hN : 0 < N) (hab : ∀ i, a i < b i) (hT : 0 < T)
    {j : SpaceTime N → ℝ} (hj : MemLp j ⊤ (lateralMeasure a b T)) {d : RelaxedData N}
    (hd : IsAnisoBV a b T d.v d.g d.τ d.u0 d.uEnd d.uLat) {v : ℕ → C1Cyl a b T}
    (h1 : Tendsto (fun k => eLpNorm (fun z => (v k).val z - d.v z) 1 (cylMeasure a b T)) atTop
      (𝓝 0))
    (hg : ∀ i, Tendsto (fun k => eLpNorm (fun z => (v k).grad z i - d.g z i) 1
      (cylMeasure a b T)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, j z * (v k).val z ∂(lateralMeasure a b T)) atTop
      (𝓝 (∫ z, j z * d.uLat z ∂(lateralMeasure a b T))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact tendsto_lateral_of_C1 hab hT hj hd h1 hg

end General

end GomesRicciardiChallenge
end
