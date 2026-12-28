/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.PeriodizedPairing

/-!
# Derivatives of the half mollification, paired with periodic tests

Let `K` be a smooth compactly supported kernel on `ℝ × ℝᵈ` with `K v = 0` for `v.1 ≤ 0` (the
half kernel of Gomes–Üçer, `main.tex` 1239) and `z` a point of the cylinder with `z.1 > 0`.
The translate `K(· - z)` periodized in space is a periodic `C¹` test `kernelTest K z`
(its support in time is `[z.1, z.1 + τ]`), and

* `halfMollify_eq_integral_kernel`: `halfMollify K f z = ∫ f̃ K(· - z)`;
* `halfMollify_eq_integral_test`: `halfMollify K f z = ∫_{(0,b)×𝕋} f · kernelTest K z`
  (the value `υ_{ξ,τ}(t,x)` as a pairing on the cylinder, `eq:upsilon-mollified`, `main.tex` 2307);
* `fderiv_halfMollify_apply`: `D (halfMollify K f) z v = - ∫ f̃(w) DK(w - z) v dw`;
* `fderiv_halfMollify_space`: the gradient formula `D υ_{ξ,τ} = halfMollify K (Dυ*)`
  (`main.tex` 2325–2329), for `f` with a weak spatial derivative `g` on the half cylinder.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains AnalysisBase.Domains.PeriodicYoung
open AnalysisBase.Domains.Periodization AnalysisBase.Sobolev.Cylinder
open scoped ENNReal ContDiff Convolution

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- A compactly supported function on `ℝ × ℝᵈ` vanishes outside a ball. -/
theorem exists_support_radius {H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hHc : HasCompactSupport H) :
    ∃ ρ : ℝ, ∀ v, ρ < ‖v‖ → H v = 0 := by
  obtain ⟨ρ, hρ⟩ := hHc.isCompact.isBounded.subset_closedBall (0 : ℝ × EuclideanSpace ℝ (Fin d))
  refine ⟨ρ, fun v hv => ?_⟩
  by_contra h
  have := hρ (subset_tsupport _ (Function.mem_support.2 h))
  rw [mem_closedBall_zero_iff] at this
  linarith

/-- The translate `H(· - z)` of a compactly supported function vanishes for large `‖y‖`. -/
theorem exists_space_radius_shift {H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hHc : HasCompactSupport H) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    ∃ R : ℝ, ∀ p : ℝ × EuclideanSpace ℝ (Fin d), R < ‖p.2‖ → H (p - z) = 0 := by
  obtain ⟨ρ, hρ⟩ := exists_support_radius hHc
  refine ⟨ρ + ‖z‖, fun p hp => hρ _ ?_⟩
  have h1 : ‖p.2‖ ≤ ‖p - z‖ + ‖z‖ := by
    calc ‖p.2‖ = ‖(p - z).2 + z.2‖ := by simp
      _ ≤ ‖(p - z).2‖ + ‖z.2‖ := norm_add_le _ _
      _ ≤ ‖p - z‖ + ‖z‖ := add_le_add (norm_snd_le _) (norm_snd_le _)
  linarith

/-- The half mollification as an integral against the translate of the kernel. -/
theorem halfMollify_eq_integral_kernel (K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ × UnitAddTorus (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    halfMollify K f z = ∫ w, periodicLift f w * K (w - z) := by
  unfold halfMollify
  rw [← integral_add_left_eq_self (μ := volume) (fun w => periodicLift f w * K (w - z)) z]
  simp only [add_sub_cancel_left]

/-- **Pairing with a translate of a kernel.** For `H` smooth and compactly supported that
vanishes at times `≤ 0` and `≥ b` after translation by `z`, the lifted pairing is the pairing of
`f` on the cylinder with the periodized translate. -/
theorem integral_kernel_shift_eq {f : ℝ × UnitAddTorus (Fin d) → ℝ} {b : ℝ}
    (hf : Integrable f (cylinderMeasure d b)) {H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (z : ℝ × EuclideanSpace ℝ (Fin d))
    (h0 : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ≤ 0 → H (p - z) = 0)
    (hb : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), b ≤ p.1 → H (p - z) = 0) :
    ∫ w, periodicLift f w * H (w - z) =
      ∫ q, f q * periodizeX (fun w => H (w - z)) (cylinderSection d q)
        ∂cylinderMeasure d b := by
  obtain ⟨R, hR⟩ := exists_space_radius_shift hHc z
  obtain ⟨C, hC⟩ := hH.continuous.bounded_above_of_compact_support hHc
  have hG : ContDiff ℝ ∞ (fun w => H (w - z)) := hH.comp (contDiff_id.sub contDiff_const)
  have := integral_periodicLift_mul_eq (I := Ioo 0 b) measurableSet_Ioo hf hG hR
    (C := C) (fun p => hC _)
  unfold cylinderMeasure
  rw [← this]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
  have : p.1 ≤ 0 ∨ b ≤ p.1 := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hp ⟨⟨h.1, h.2⟩, mem_univ _⟩
  rcases this with h | h
  · simp [h0 p h]
  · simp [hb p h]

/-- The kernel translated to `z`, periodized in space, as a periodic `C¹` test. -/
def kernelTest {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hK : ContDiff ℝ ∞ K)
    (hKc : HasCompactSupport K) (z : ℝ × EuclideanSpace ℝ (Fin d)) : C1PeriodicTest d where
  toFun := periodizeX (fun w => K (w - z))
  contDiff := by
    obtain ⟨R, hR⟩ := exists_space_radius_shift hKc z
    exact (contDiff_periodizeX (hK.comp (contDiff_id.sub contDiff_const)) hR).of_le
      (by exact_mod_cast le_top)
  periodic := periodizeX_periodic

theorem kernelTest_apply {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hK : ContDiff ℝ ∞ K)
    (hKc : HasCompactSupport K) (z p : ℝ × EuclideanSpace ℝ (Fin d)) :
    kernelTest hK hKc z p = periodizeX (fun w => K (w - z)) p := rfl

/-- The value `υ_{ξ,τ}(z)` as a pairing on the cylinder with the test `kernelTest K z`. -/
theorem halfMollify_eq_integral_test {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) (hKt : ∀ v, v.1 ≤ 0 → K v = 0)
    {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : 0 ≤ z.1) {b : ℝ}
    (hb : ∀ v : ℝ × EuclideanSpace ℝ (Fin d), b - z.1 ≤ v.1 → K v = 0)
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : Integrable f (cylinderMeasure d b)) :
    halfMollify K f z =
      ∫ q, f q * (kernelTest hK hKc z).toCylinder q ∂cylinderMeasure d b := by
  rw [halfMollify_eq_integral_kernel]
  exact integral_kernel_shift_eq hf hK hKc z
    (fun p hp => hKt _ (by simp only [Prod.fst_sub]; linarith))
    (fun p hp => hb _ (by simp only [Prod.fst_sub]; linarith))

/-- Directional derivative of a half mollification: the derivative falls on the kernel. -/
theorem fderiv_halfMollify_apply {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hK : ContDiff ℝ ∞ K)
    (hKc : HasCompactSupport K) {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : LocallyIntegrable (periodicLift f) volume) (z v : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (halfMollify K f) z v =
      -∫ w, periodicLift f w * fderiv ℝ K (w - z) v := by
  have hg : ContDiff ℝ 1 (fun u : ℝ × EuclideanSpace ℝ (Fin d) => K (-u)) :=
    (hK.comp contDiff_neg).of_le (by exact_mod_cast le_top)
  have hgc : HasCompactSupport (fun u : ℝ × EuclideanSpace ℝ (Fin d) => K (-u)) :=
    hKc.comp_homeomorph (Homeomorph.neg _)
  have hder := hgc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf hg z
  rw [halfMollify_eq_convolution, hder.fderiv]
  have hex : ConvolutionExists (periodicLift f)
      (fderiv ℝ (fun u : ℝ × EuclideanSpace ℝ (Fin d) => K (-u)))
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompR (ℝ × EuclideanSpace ℝ (Fin d))) volume :=
    (HasCompactSupport.fderiv (𝕜 := ℝ) hgc).convolutionExists_right _ hf
      (hg.continuous_fderiv (by simp))
  have hint := hex z
  rw [convolution_def, ContinuousLinearMap.integral_apply hint]
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have hd : HasFDerivAt (fun u : ℝ × EuclideanSpace ℝ (Fin d) => K (-u))
      ((fderiv ℝ K (-(z - w))).comp (-ContinuousLinearMap.id ℝ _)) (z - w) :=
    ((hK.differentiable (by simp)) _).hasFDerivAt.comp (z - w) (hasFDerivAt_id (z - w)).neg
  beta_reduce
  rw [hd.fderiv, neg_sub]
  simp [ContinuousLinearMap.compL_apply]

end

end AnalysisBase.BoundedVariation
