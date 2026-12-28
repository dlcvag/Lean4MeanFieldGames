/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.CoareaMatrix

/-!
# The cylinder `B = A × B(1)` of Case 2 of the coarea formula

Evans and Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
proof of Theorem 3.10, Case 2, steps 7 to 9 (pp. 137 to 138). On `ℝ^{m+n} = ℝ^m × ℝ^n`, with
coordinates `(w, x)` (`w` the first `m` coordinates), `g(w, x) = f(x) + ε w`, `p(w, x) = w` and
`B = {(w, x) | x ∈ A, |w| < 1}`. This file has the identification `ℝ^m × ℝ^n ≃ ℝ^{m+n}`
as a measure preserving map (so `ℒ^{m+n}(B) = α(m) ℒⁿ(A)`), the Lipschitz constant of `g`, its
derivative, and Claim #2 (the slice of `B ∩ g⁻¹{y}` over `p⁻¹{w}`).
-/

set_option linter.unusedSectionVars false

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set Module Metric
open scoped ENNReal NNReal RealInnerProductSpace

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

theorem norm_fstCoords_le {m n : ℕ} (z : 𝔼(m + n)) : ‖fstCoords m n z‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
  have h : ∑ i : Fin m, ‖(fstCoords m n z) i‖ ^ 2 = ∑ i : Fin m, ‖z (Fin.castAdd n i)‖ ^ 2 := rfl
  rw [h]
  have : 0 ≤ ∑ j : Fin n, ‖z (Fin.natAdd m j)‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  linarith

/-- The identification `ℝ^m × ℝ^n ≃ ℝ^{m+n}` is a linear isometry for the `ℓ²` product norm. -/
noncomputable def appendIsometryEquiv (m n : ℕ) : WithLp 2 (𝔼 m × 𝔼 n) ≃ₗᵢ[ℝ] 𝔼(m + n) :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := appendLin m n ∘ₗ (WithLp.linearEquiv 2 ℝ (𝔼 m × 𝔼 n)).toLinearMap
      norm_map' := fun x => by
        have h1 := norm_appendLin_sq x.ofLp.1 x.ofLp.2
        have h2 : ‖x‖ ^ 2 = ‖x.ofLp.1‖ ^ 2 + ‖x.ofLp.2‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
        refine le_antisymm (le_of_sq_le_sq ?_ (norm_nonneg _))
          (le_of_sq_le_sq ?_ (norm_nonneg _))
        · simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
          rw [show (WithLp.linearEquiv 2 ℝ (𝔼 m × 𝔼 n)) x = x.ofLp from rfl]
          rw [h1, h2]
        · simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
          rw [show (WithLp.linearEquiv 2 ℝ (𝔼 m × 𝔼 n)) x = x.ofLp from rfl]
          rw [h1, h2] }
    (by
      rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (𝔼 m × 𝔼 n)), Module.finrank_prod]
      simp)

/-- `(w, x) ↦ (w, x)` as a measurable equivalence `ℝ^m × ℝ^n ≃ ℝ^{m+n}`. -/
noncomputable def appendMeasEquiv (m n : ℕ) : 𝔼 m × 𝔼 n ≃ᵐ 𝔼(m + n) :=
  (MeasurableEquiv.toLp 2 (𝔼 m × 𝔼 n)).trans
    (appendIsometryEquiv m n).toHomeomorph.toMeasurableEquiv

theorem appendMeasEquiv_apply {m n : ℕ} (p : 𝔼 m × 𝔼 n) :
    appendMeasEquiv m n p = appendLin m n p := rfl

theorem measurePreserving_appendMeasEquiv (m n : ℕ) :
    MeasurePreserving (appendMeasEquiv m n) volume volume :=
  (appendIsometryEquiv m n).measurePreserving.comp (WithLp.volume_preserving_toLp (𝔼 m) (𝔼 n))

theorem appendMeasEquiv_symm_apply {m n : ℕ} (z : 𝔼(m + n)) :
    (appendMeasEquiv m n).symm z = (fstCoords m n z, sndCoords (lastEmb m n) z) := by
  rw [MeasurableEquiv.symm_apply_eq, appendMeasEquiv_apply, appendLin_coords]

/-- The cylinder `B = B(1) × A ⊆ ℝ^m × ℝ^n = ℝ^{m+n}` (coordinates `(w, x)`). -/
def slab (m n : ℕ) (A : Set 𝔼 n) : Set 𝔼(m + n) :=
  {z | fstCoords m n z ∈ ball (0 : 𝔼 m) 1 ∧ sndCoords (lastEmb m n) z ∈ A}

theorem measurableSet_slab {m n : ℕ} {A : Set 𝔼 n} (hA : MeasurableSet A) :
    MeasurableSet (slab m n A) := by
  have h1 : Measurable (fun z : 𝔼(m + n) => fstCoords m n z) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have h2 : Measurable (fun z : 𝔼(m + n) => sndCoords (lastEmb m n) z) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  exact (h1 measurableSet_ball).inter (h2 hA)

/-- `ℒ^{m+n}(B(1) × A) = α(m) ℒⁿ(A)`. -/
theorem volume_slab {m n : ℕ} (A : Set 𝔼 n) :
    volume (slab m n A) = volume (ball (0 : 𝔼 m) 1) * volume A := by
  have he := (measurePreserving_appendMeasEquiv m n).symm (appendMeasEquiv m n)
  have hs : slab m n A = (appendMeasEquiv m n).symm ⁻¹' (ball (0 : 𝔼 m) 1 ×ˢ A) := by
    ext z
    simp [slab, appendMeasEquiv_symm_apply, mem_prod]
  rw [hs, he.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod]

/-- `g(w, x) = f(x) + ε w` on `ℝ^{m+n}` (coordinates `(w, x)`). -/
noncomputable def gmap {m n : ℕ} (f : 𝔼 n → 𝔼 m) (ε : ℝ) (z : 𝔼(m + n)) : 𝔼 m :=
  f (sndCoords (lastEmb m n) z) + ε • fstCoords m n z

theorem lipschitzWith_gmap {m n : ℕ} {f : 𝔼 n → 𝔼 m} {K : ℝ≥0} (hf : LipschitzWith K f) {ε : ℝ}
    (hε : 0 ≤ ε) : LipschitzWith (K + ε.toNNReal) (gmap f ε) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  simp only [gmap, dist_eq_norm]
  have h1 : ‖f (sndCoords (lastEmb m n) z) - f (sndCoords (lastEmb m n) z')‖ ≤
      K * ‖z - z'‖ := by
    have := hf.dist_le_mul (sndCoords (lastEmb m n) z) (sndCoords (lastEmb m n) z')
    rw [dist_eq_norm, dist_eq_norm, ← map_sub] at this
    exact this.trans (by gcongr; exact norm_sndCoords_le _ _)
  have h2 : ‖fstCoords m n z - fstCoords m n z'‖ ≤ ‖z - z'‖ := by
    rw [← map_sub]; exact norm_fstCoords_le _
  have e : f (sndCoords (lastEmb m n) z) + ε • fstCoords m n z -
      (f (sndCoords (lastEmb m n) z') + ε • fstCoords m n z') =
      (f (sndCoords (lastEmb m n) z) - f (sndCoords (lastEmb m n) z')) +
        ε • (fstCoords m n z - fstCoords m n z') := by
    rw [smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hε]
  push_cast
  rw [Real.coe_toNNReal ε hε]
  nlinarith [mul_le_mul_of_nonneg_left h2 hε]

theorem hasFDerivAt_gmap {m n : ℕ} {f : 𝔼 n → 𝔼 m} {z : 𝔼(m + n)}
    (hf : DifferentiableAt ℝ f (sndCoords (lastEmb m n) z)) (ε : ℝ) :
    HasFDerivAt (gmap f ε)
      ((fderiv ℝ f (sndCoords (lastEmb m n) z)).comp (sndL (lastEmb m n)) + ε • fstL m n) z := by
  have h1 : HasFDerivAt (fun z : 𝔼(m + n) => f (sndL (lastEmb m n) z))
      ((fderiv ℝ f (sndL (lastEmb m n) z)).comp (sndL (lastEmb m n))) z :=
    HasFDerivAt.comp z (hf.hasFDerivAt) (sndL (lastEmb m n)).hasFDerivAt
  exact h1.add ((fstL m n).hasFDerivAt.const_smul ε)

theorem fderiv_gmap_eq {m n : ℕ} {f : 𝔼 n → 𝔼 m} {z : 𝔼(m + n)}
    (hf : DifferentiableAt ℝ f (sndCoords (lastEmb m n) z)) (ε : ℝ) :
    (fderiv ℝ (gmap f ε) z : 𝔼(m + n) →ₗ[ℝ] 𝔼 m) =
      dgMap (fderiv ℝ f (sndCoords (lastEmb m n) z) : 𝔼 n →ₗ[ℝ] 𝔼 m) ε := by
  rw [(hasFDerivAt_gmap hf ε).fderiv]
  ext1 v
  simp [dgMap, sndL_apply, fstL_apply]

/-- **Claim #2** (Evans–Gariepy, p. 138): the slice `B ∩ g⁻¹{y} ∩ p⁻¹{w}` is empty if `w ∉ B(1)`
and an isometric copy of `A ∩ f⁻¹{y - ε w}` otherwise, so has the same `H^k` measure. -/
theorem measure_slab_slice {m n : ℕ} (f : 𝔼 n → 𝔼 m) (ε : ℝ) (A : Set 𝔼 n) (k : ℕ) (y w : 𝔼 m) :
    (μHE[k] : Measure 𝔼(m + n)) (slab m n A ∩ gmap f ε ⁻¹' {y} ∩ fstCoords m n ⁻¹' {w}) =
      (ball (0 : 𝔼 m) 1).indicator (fun w => (μHE[k] : Measure 𝔼 n) (A ∩ f ⁻¹' {y - ε • w})) w := by
  by_cases hw : w ∈ ball (0 : 𝔼 m) 1
  · rw [indicator_of_mem hw]
    have hiso : Isometry (fun x : 𝔼 n => appendLin m n (w, x)) := by
      refine Isometry.of_dist_eq fun x x' => ?_
      rw [dist_eq_norm, dist_eq_norm]
      have : appendLin m n (w, x) - appendLin m n (w, x') = appendLin m n (0, x - x') := by
        rw [← map_sub]; simp
      rw [this]
      refine le_antisymm (le_of_sq_le_sq ?_ (norm_nonneg _)) (le_of_sq_le_sq ?_ (norm_nonneg _))
        <;> rw [norm_appendLin_sq] <;> simp
    rw [← hiso.euclideanHausdorffMeasure_image]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨⟨_, hzx⟩, hzy⟩, hzw⟩
      have hzw' : fstCoords m n z = w := hzw
      refine ⟨sndCoords (lastEmb m n) z, ⟨hzx, ?_⟩, ?_⟩
      · have : f (sndCoords (lastEmb m n) z) + ε • w = y := by
          simpa [gmap, hzw'] using hzy
        simp only [mem_preimage, mem_singleton_iff]
        rw [← this]; abel
      · simp only
        rw [← hzw']
        exact appendLin_coords z
    · rintro ⟨x, ⟨hxA, hxy⟩, rfl⟩
      simp only [mem_preimage, mem_singleton_iff] at hxy
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simpa [fstCoords_appendLin] using hw
      · simpa [sndCoords_lastEmb_appendLin] using hxA
      · simp only [mem_preimage, mem_singleton_iff, gmap, fstCoords_appendLin,
          sndCoords_lastEmb_appendLin, hxy]
        abel
      · simp [fstCoords_appendLin]
  · rw [indicator_of_notMem hw]
    have : slab m n A ∩ gmap f ε ⁻¹' {y} ∩ fstCoords m n ⁻¹' {w} = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => hw ?_
      have : fstCoords m n z = w := hz.2
      rw [← this]; exact hz.1.1.1
    rw [this]; exact measure_empty

/-- The slice measure, composed with `(w, y) ↦ y - ε w`, is a.e. measurable on `ℝ^m × ℝ^m`. -/
theorem aemeasurable_comp_sub_smul {m : ℕ} {H : 𝔼 m → ℝ≥0∞} (hH : AEMeasurable H volume)
    (ε : ℝ) :
    AEMeasurable (fun p : 𝔼 m × 𝔼 m => H (p.2 - ε • p.1)) (volume.prod volume) := by
  have hq : QuasiMeasurePreserving (fun p : 𝔼 m × 𝔼 m => p.2 - ε • p.1)
      (volume.prod volume) volume := by
    refine QuasiMeasurePreserving.prod_of_right (by fun_prop) ?_
    exact Filter.Eventually.of_forall fun w =>
      (measurePreserving_sub_right volume (ε • w)).quasiMeasurePreserving
  exact hH.comp_quasiMeasurePreserving hq

end AnalysisBase.GeometricMeasure
