/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.GeometricMeasure.AreaFormula
import AnalysisBase.Interface.GeometricMeasure.LipschitzHausdorff
import AnalysisBase.GeometricMeasure.CoareaMatrix

/-!
# The image of the set where the Jacobian vanishes is `Hⁿ`-null

Evans and Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 3.8, Case 2, steps 5 to 7 (printed pp. 120 to 122): if `f : ℝⁿ → ℝᵐ` is Lipschitz and
`A` is a measurable set of points where `Df` exists and `Jf = 0`, then `Hⁿ(f(A)) = 0`.

The proof is the book's. For `0 < ε ≤ 1` the map `g(x) = (εx, f(x))` into `ℝ^{n+m}` is injective,
and `f = p ∘ g` for the 1-Lipschitz projection `p` onto the last `m` coordinates. So
`Hⁿ(f(A)) ≤ Hⁿ(g(A)) = ∫_A Jg`, and `Jg ≤ C ε` on `A` (the book's Claim 2). Letting `ε → 0` gives
the result.

Deviations from the book. (1) The book's equality `Hⁿ(g(A)) = ∫_A Jg` comes from Case 1 for `g`;
here it is the interface lemma `lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image`, the
same statement for maps injective on a measurable set with injective derivative. (2) The book
states Claim 2 and proves it by the Binet–Cauchy formula; here `Jg` is a Jacobian of the matrix
lemma `jacGE_dgMap_le` of the coarea formula (a rank-one correction), applied to the adjoint of
`Df(x)`, with the roles of `n` and `m` exchanged.
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set Module
open scoped ENNReal NNReal Topology

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- The map `x ↦ (ε x, f x)` into `ℝ^{n+m}` (the book's `g`, with its blocks in the other order). -/
noncomputable def stackMap {n m : ℕ} (ε : ℝ) (f : 𝔼 n → 𝔼 m) (x : 𝔼 n) : 𝔼 (n + m) :=
  appendLin n m (ε • x, f x)

theorem stackMap_injective {n m : ℕ} {ε : ℝ} (hε : ε ≠ 0) (f : 𝔼 n → 𝔼 m) :
    Function.Injective (stackMap ε f) := by
  intro x y hxy
  have h := appendLin_injective n m hxy
  have h1 : ε • x = ε • y := congrArg Prod.fst h
  exact smul_right_injective _ hε h1

theorem sndCoords_stackMap {n m : ℕ} (ε : ℝ) (f : 𝔼 n → 𝔼 m) (x : 𝔼 n) :
    sndCoords (lastEmb n m) (stackMap ε f x) = f x :=
  sndCoords_lastEmb_appendLin _ _

theorem lipschitzWith_sndCoords {n m : ℕ} :
    LipschitzWith 1 (sndCoords (lastEmb n m) : 𝔼 (n + m) → 𝔼 m) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  simpa using norm_sndCoords_le (lastEmb n m) (x - y)

theorem hasFDerivAt_stackMap {n m : ℕ} (ε : ℝ) {f : 𝔼 n → 𝔼 m} {x : 𝔼 n}
    (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt (stackMap ε f)
      ((appendL n m).comp ((ε • ContinuousLinearMap.id ℝ (𝔼 n)).prod (fderiv ℝ f x))) x := by
  have h1 : HasFDerivAt (fun x : 𝔼 n => (ε • x, f x))
      ((ε • ContinuousLinearMap.id ℝ (𝔼 n)).prod (fderiv ℝ f x)) x :=
    ((ε • ContinuousLinearMap.id ℝ (𝔼 n)).hasFDerivAt).prodMk hf.hasFDerivAt
  exact (appendL n m).hasFDerivAt.comp x h1

theorem fderiv_stackMap_apply {n m : ℕ} (ε : ℝ) {f : 𝔼 n → 𝔼 m} {x : 𝔼 n}
    (hf : DifferentiableAt ℝ f x) (v : 𝔼 n) :
    fderiv ℝ (stackMap ε f) x v = appendLin n m (ε • v, fderiv ℝ f x v) := by
  rw [(hasFDerivAt_stackMap ε hf).fderiv]
  simp [appendL_apply]

theorem differentiableAt_stackMap {n m : ℕ} (ε : ℝ) {f : 𝔼 n → 𝔼 m} {x : 𝔼 n}
    (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (stackMap ε f) x :=
  (hasFDerivAt_stackMap ε hf).differentiableAt

theorem injective_fderiv_stackMap {n m : ℕ} {ε : ℝ} (hε : ε ≠ 0) {f : 𝔼 n → 𝔼 m} {x : 𝔼 n}
    (hf : DifferentiableAt ℝ f x) : Function.Injective (fderiv ℝ (stackMap ε f) x) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [fderiv_stackMap_apply ε hf] at hv
  have h := appendLin_injective n m (hv.trans (map_zero (appendLin n m)).symm)
  have h1 : ε • v = 0 := congrArg Prod.fst h
  exact (smul_eq_zero.1 h1).resolve_left hε

/-- The book's Claim 2 (p. 121): where `Jf = 0` and `f` is `K`-Lipschitz,
`Jg ≤ ε (K² + ε²)^{(n-1)/2}`. -/
theorem normDet_fderiv_stackMap_le {n m : ℕ} {K : ℝ≥0} {f : 𝔼 n → 𝔼 m} (hf : LipschitzWith K f)
    {ε : ℝ} (hε : 0 < ε) {x : 𝔼 n} (hx : DifferentiableAt ℝ f x)
    (hJ : (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet = 0) :
    (fderiv ℝ (stackMap ε f) x : 𝔼 n →ₗ[ℝ] 𝔼 (n + m)).normDet ≤
      ε * (Real.sqrt ((K : ℝ) ^ 2 + ε ^ 2)) ^ (n - 1) := by
  set L : 𝔼 m →ₗ[ℝ] 𝔼 n := LinearMap.adjoint (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m) with hL
  have hDf : ∀ v, ‖(fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m) v‖ ≤ K * ‖v‖ := fun v =>
    ((fderiv ℝ f x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg v))
  have hLK : ∀ v, ‖L v‖ ≤ K * ‖v‖ := norm_adjoint_le hDf
  have hLJ : jacGE L = 0 := by
    rw [jacGE_eq_normDet_adjoint, hL, LinearMap.adjoint_adjoint]
    exact hJ
  have hadj : LinearMap.adjoint (dgMap L ε) =
      (fderiv ℝ (stackMap ε f) x : 𝔼 n →ₗ[ℝ] 𝔼 (n + m)) := by
    refine LinearMap.ext fun v => ?_
    rw [adjoint_dgMap, hL, LinearMap.adjoint_adjoint]
    exact (fderiv_stackMap_apply ε hx v).symm
  have h := jacGE_dgMap_le L hLK hLJ hε
  rwa [jacGE_eq_normDet_adjoint, hadj] at h

/-- The bound of the book's step 6 for one `ε`: `Hⁿ(f(A)) ≤ ε C ℒⁿ(A)`, with
`C = (K² + 1)^{(n-1)/2}`, for a measurable set `A` of points where `Df` exists and `Jf = 0`. -/
theorem euclideanHausdorffMeasure_image_le_of_normDet_eq_zero {n m : ℕ} {K : ℝ≥0}
    {f : 𝔼 n → 𝔼 m} (hf : LipschitzWith K f) {A : Set (𝔼 n)} (hA : MeasurableSet A)
    (hd : ∀ x ∈ A, DifferentiableAt ℝ f x)
    (hJ : ∀ x ∈ A, (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet = 0) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    (μHE[n] : Measure (𝔼 m)) (f '' A) ≤
      ENNReal.ofReal ε *
        (ENNReal.ofReal ((Real.sqrt ((K : ℝ) ^ 2 + 1)) ^ (n - 1)) * volume A) := by
  have hε0 : ε ≠ 0 := hε.ne'
  have h1 : f '' A = sndCoords (lastEmb n m) '' (stackMap ε f '' A) := by
    rw [Set.image_image]
    exact Set.image_congr fun x _ => (sndCoords_stackMap ε f x).symm
  have h2 : (μHE[n] : Measure (𝔼 m)) (sndCoords (lastEmb n m) '' (stackMap ε f '' A)) ≤
      (μHE[n] : Measure (𝔼 (n + m))) (stackMap ε f '' A) := by
    simpa using euclideanHausdorffMeasure_image_le_of_lipschitzOnWith
      (lipschitzWith_sndCoords (n := n) (m := m)).lipschitzOnWith
      (s := stackMap ε f '' A) n
  have h3 : ∫⁻ x in A, ENNReal.ofReal
      (fderiv ℝ (stackMap ε f) x : 𝔼 n →ₗ[ℝ] 𝔼 (n + m)).normDet =
      (μHE[n] : Measure (𝔼 (n + m))) (stackMap ε f '' A) := by
    have h := lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image (f := stackMap ε f)
      hA (fun x hx => differentiableAt_stackMap ε (hd x hx))
      (fun x hx => injective_fderiv_stackMap hε0 (hd x hx)) (stackMap_injective hε0 f).injOn
    rwa [finrank_euclideanSpace_fin] at h
  have h4 : ∫⁻ x in A, ENNReal.ofReal
      (fderiv ℝ (stackMap ε f) x : 𝔼 n →ₗ[ℝ] 𝔼 (n + m)).normDet ≤
      ∫⁻ _ in A, ENNReal.ofReal (ε * (Real.sqrt ((K : ℝ) ^ 2 + 1)) ^ (n - 1)) := by
    refine setLIntegral_mono' hA fun x hx => ENNReal.ofReal_le_ofReal ?_
    refine (normDet_fderiv_stackMap_le hf hε (hd x hx) (hJ x hx)).trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt ?_) _) hε.le
    nlinarith
  rw [h1]
  refine h2.trans (h3.symm.le.trans (h4.trans ?_))
  rw [setLIntegral_const, ENNReal.ofReal_mul hε.le, mul_assoc]

/-- **Case 2 of Theorem 3.8** (Evans–Gariepy, p. 120, steps 5 to 7): if `f` is Lipschitz and `A` is
a measurable set of points where `Df` exists and `Jf = 0`, then `Hⁿ(f(A)) = 0`. -/
theorem euclideanHausdorffMeasure_image_eq_zero_of_normDet_eq_zero {n m : ℕ} {K : ℝ≥0}
    {f : 𝔼 n → 𝔼 m} (hf : LipschitzWith K f) {A : Set (𝔼 n)} (hA : MeasurableSet A)
    (hd : ∀ x ∈ A, DifferentiableAt ℝ f x)
    (hJ : ∀ x ∈ A, (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet = 0) :
    (μHE[n] : Measure (𝔼 m)) (f '' A) = 0 := by
  have hbdd : ∀ B : Set (𝔼 n), MeasurableSet B → B ⊆ A → volume B ≠ ∞ →
      (μHE[n] : Measure (𝔼 m)) (f '' B) = 0 := by
    intro B hBm hBA hBfin
    have hc : ENNReal.ofReal ((Real.sqrt ((K : ℝ) ^ 2 + 1)) ^ (n - 1)) * volume B ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin
    have hbound : ∀ i : ℕ, (μHE[n] : Measure (𝔼 m)) (f '' B) ≤
        ENNReal.ofReal (1 / ((i : ℝ) + 1)) *
          (ENNReal.ofReal ((Real.sqrt ((K : ℝ) ^ 2 + 1)) ^ (n - 1)) * volume B) := fun i =>
      euclideanHausdorffMeasure_image_le_of_normDet_eq_zero hf hBm
        (fun x hx => hd x (hBA hx)) (fun x hx => hJ x (hBA hx)) (by positivity)
        (by rw [div_le_one (by positivity)]; linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)])
    have h0 : Filter.Tendsto (fun i : ℕ => ENNReal.ofReal (1 / ((i : ℝ) + 1)))
        Filter.atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlim := ENNReal.Tendsto.const_mul h0 (Or.inr hc)
    simp only [mul_zero] at hlim
    exact le_antisymm
      (ge_of_tendsto' hlim fun i => (hbound i).trans_eq (mul_comm _ _)) bot_le
  have hcover : f '' A = ⋃ j : ℕ, f '' (A ∩ Metric.ball (0 : 𝔼 n) j) := by
    rw [← image_iUnion, ← inter_iUnion]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_iUnion, Metric.mem_ball, dist_zero_right]
    exact ⟨fun hx => ⟨hx, exists_nat_gt _⟩, fun h => h.1⟩
  rw [hcover]
  exact measure_iUnion_null fun j =>
    hbdd _ (hA.inter Metric.isOpen_ball.measurableSet) inter_subset_left
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne

end AnalysisBase.GeometricMeasure
