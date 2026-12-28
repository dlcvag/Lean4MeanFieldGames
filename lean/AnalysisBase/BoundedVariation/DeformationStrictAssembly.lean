/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationStrictTensor

/-!
# Assembling mollified pieces of a vector field

For a locally finite smooth partition `ζᵢ` of unity on an open set and vector fields `wᵢ`, the
assembly `Σᵢ ζᵢ wᵢ` is smooth on the set, and is `L¹`-close to a field `u` as soon as the errors
`‖wᵢ - u‖_{L¹}` are summable. This is the vector version of the assembly used for `BV` in
`SmoothVariation`.

* `DeformationStrict.smooth_sum`: smoothness of the assembly on the set.
* `DeformationStrict.l1_bound`: the `L¹` estimate of the assembly.
* `DeformationStrict.ofBound`: rescaling a smooth symmetric compactly supported
  tensor field of Frobenius norm at most `C` to a unit one.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Convolution ContDiff

namespace AnalysisBase.BoundedVariation.DeformationStrict

variable {d : ℕ}

/-- The assembly of a locally finite smooth partition is smooth on the domain. -/
theorem smooth_sum {Ω : Set (E d)} {ζ : ℕ → E d → ℝ} {w : ℕ → E d → E d}
    (hζ : ∀ i, ContDiff ℝ ∞ (ζ i)) (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (hloc : ∀ x ∈ Ω, ∃ N, ∀ᶠ y in 𝓝 x, ∀ i, N ≤ i → ζ i y = 0) :
    ContDiffOn ℝ ∞ (fun x => ∑ᶠ i, ζ i x • w i x) Ω := by
  intro x hx
  obtain ⟨N, hN⟩ := hloc x hx
  have hfin : (fun y => ∑ᶠ i, ζ i y • w i y) =ᶠ[𝓝 x]
      fun y => ∑ i ∈ Finset.range N, ζ i y • w i y := by
    filter_upwards [hN] with y hy
    apply finsum_eq_sum_of_support_subset
    intro i hi
    by_contra hn
    have hiN : N ≤ i := Nat.le_of_not_gt (by simpa using hn)
    exact hi (by simp [hy i hiN])
  have h : ContDiffAt ℝ ∞ (fun y => ∑ i ∈ Finset.range N, ζ i y • w i y) x :=
    (ContDiff.sum fun i _ => (hζ i).smul (hw i)).contDiffAt
  exact (h.congr_of_eventuallyEq hfin).contDiffWithinAt

theorem error_le_tsum {ζ : ℕ → E d → ℝ} {w : ℕ → E d → E d} {u : E d → E d} {x : E d}
    (hζ : ∀ i, 0 ≤ ζ i x ∧ ζ i x ≤ 1)
    (hloc : ∃ N, (∀ i, N ≤ i → ζ i x = 0) ∧ (∑ i ∈ Finset.range N, ζ i x) = 1) :
    ‖(∑ᶠ i, ζ i x • w i x) - u x‖ₑ ≤ ∑' i, ‖w i x - u x‖ₑ := by
  classical
  obtain ⟨N, hz, hs⟩ := hloc
  have hv : (∑ᶠ i, ζ i x • w i x) = ∑ i ∈ Finset.range N, ζ i x • w i x := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    by_contra hn
    have hiN : N ≤ i := Nat.le_of_not_gt (by simpa using hn)
    exact hi (by simp [hz i hiN])
  have he : (∑ i ∈ Finset.range N, ζ i x • w i x) - u x =
      ∑ i ∈ Finset.range N, ζ i x • (w i x - u x) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul]
  rw [hv, he]
  refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
    (ENNReal.sum_le_tsum _))
  rw [enorm_smul]
  have hi : ‖ζ i x‖ₑ ≤ 1 := by
    rw [Real.enorm_eq_ofReal (hζ i).1]
    simpa using ENNReal.ofReal_le_ofReal (hζ i).2
  simpa only [one_mul] using mul_le_mul' hi (le_refl ‖w i x - u x‖ₑ)

/-- Summable global smoothing errors control the assembled approximation in `L¹`. -/
theorem l1_bound {Ω : Set (E d)} (hΩ : IsOpen Ω) {ζ : ℕ → E d → ℝ} {w : ℕ → E d → E d}
    {u : E d → E d}
    (hζs : ∀ i, ContDiff ℝ ∞ (ζ i)) (hws : ∀ i, ContDiff ℝ ∞ (w i))
    (hζnn : ∀ i x, 0 ≤ ζ i x)
    (hsum : ∀ N x, (∑ i ∈ Finset.range N, ζ i x) ≤ 1)
    (hloc : ∀ x ∈ Ω, ∃ N, ∀ᶠ y in 𝓝 x,
      (∀ i, N ≤ i → ζ i y = 0) ∧ (∑ i ∈ Finset.range N, ζ i y) = 1)
    (hu : Integrable u volume) {ε : ℕ → ℝ≥0∞}
    (herr : ∀ i, (∫⁻ x, ‖w i x - u x‖ₑ) ≤ ε i)
    (hε : (∑' i, ε i) < ⊤) :
    IntegrableOn (fun x => ∑ᶠ i, ζ i x • w i x) Ω ∧
      eLpNorm ((fun x => ∑ᶠ i, ζ i x • w i x) - u) 1 (volume.restrict Ω)
        ≤ ∑' i, ε i := by
  classical
  let v : E d → E d := fun x => ∑ᶠ i, ζ i x • w i x
  change IntegrableOn v Ω ∧ eLpNorm (v - u) 1 (volume.restrict Ω) ≤ ∑' i, ε i
  have hv : ContDiffOn ℝ ∞ v Ω := by
    apply smooth_sum hζs hws
    intro x hx
    obtain ⟨N, hN⟩ := hloc x hx
    exact ⟨N, hN.mono (fun _ hy => hy.1)⟩
  have hm : AEStronglyMeasurable (v - u) (volume.restrict Ω) :=
    (hv.continuousOn.aestronglyMeasurable hΩ.measurableSet).sub
      hu.aestronglyMeasurable.restrict
  have hp (x : E d) (hx : x ∈ Ω) :
      ‖v x - u x‖ₑ ≤ ∑' i, ‖w i x - u x‖ₑ := by
    apply error_le_tsum
    · intro i
      refine ⟨hζnn i x, ?_⟩
      exact (Finset.single_le_sum (fun j _ => hζnn j x)
        (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans (hsum (i + 1) x)
    · obtain ⟨N, hN⟩ := hloc x hx
      exact ⟨N, hN.self_of_nhds⟩
  have hb : (∫⁻ x in Ω, ‖v x - u x‖ₑ) ≤ ∑' i, ε i := by
    calc
      (∫⁻ x in Ω, ‖v x - u x‖ₑ) ≤ ∫⁻ x in Ω, ∑' i, ‖w i x - u x‖ₑ :=
        setLIntegral_mono' hΩ.measurableSet hp
      _ = ∑' i, ∫⁻ x in Ω, ‖w i x - u x‖ₑ :=
        lintegral_tsum (fun i =>
          ((hws i).continuous.aestronglyMeasurable.sub hu.aestronglyMeasurable).restrict.enorm)
      _ ≤ ∑' i, ε i := ENNReal.tsum_le_tsum (fun i =>
        (setLIntegral_le_lintegral Ω (fun x => ‖w i x - u x‖ₑ)).trans (herr i))
  have hi : Integrable (v - u) (volume.restrict Ω) :=
    ⟨hm, hasFiniteIntegral_iff_enorm.mpr (hb.trans_lt hε)⟩
  refine ⟨?_, ?_⟩
  · change Integrable v (volume.restrict Ω)
    convert hi.add (hu.restrict (s := Ω)) using 1
    ext x
    simp
  · rw [eLpNorm_one_eq_lintegral_enorm hm]
    exact hb

/-- Rescale a smooth symmetric compactly supported tensor field of Frobenius norm at most `C`
to a symmetric unit tensor field. -/
noncomputable def ofBound {Ω : Set (E d)} {C : ℝ} (hC : 0 < C)
    (F : Fin d → Fin d → E d → ℝ) (hs : ∀ a b, ContDiff ℝ ∞ (F a b))
    (hc : ∀ a b, HasCompactSupport (F a b)) (hi : ∀ a b, tsupport (F a b) ⊆ Ω)
    (hsym : ∀ a b, F a b = F b a) (hb : ∀ x, ∑ a, ∑ b, F a b x ^ 2 ≤ C ^ 2) :
    SymUnitTensorField d Ω where
  val a b x := C⁻¹ * F a b x
  smooth a b := contDiff_const.mul (hs a b)
  compact a b := (hc a b).mul_left
  inside a b := tsupport_mul_subset_right.trans (hi a b)
  symm a b := by funext x; simp [hsym a b]
  bound x := by
    have h1 : ∀ a b, (C⁻¹ * F a b x) ^ 2 = (C⁻¹) ^ 2 * F a b x ^ 2 := fun a b => by ring
    simp_rw [h1, ← Finset.mul_sum]
    calc (C⁻¹) ^ 2 * ∑ a, ∑ b, F a b x ^ 2 ≤ (C⁻¹) ^ 2 * C ^ 2 :=
          mul_le_mul_of_nonneg_left (hb x) (sq_nonneg _)
      _ = 1 := by field_simp

end AnalysisBase.BoundedVariation.DeformationStrict
