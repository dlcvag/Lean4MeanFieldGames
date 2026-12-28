/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.CoareaSlab
import AnalysisBase.GeometricMeasure.CoareaCase1
import AnalysisBase.GeometricMeasure.CoareaSliceBound

/-!
# The coarea formula, Case 2: `A ⊆ {Jf = 0}`

Evans and Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
proof of Theorem 3.10, Case 2 (pp. 137 to 139), for `f : ℝ^{m+k} → ℝ^m` (so `n = m + k`) and a
measurable `A` of finite measure at each point of which `f` is differentiable with `[[Df]] = 0`.

The proof follows the book: `g(w, x) = f(x) + ε w` on `ℝ^{m+n}` (`CoareaSlab`), the matrix lemma
`ε^m ≤ Jg ≤ C ε` (`CoareaMatrix`), the translation `y ↦ y - ε w` and Fubini (step 7), Claim #2
(`measure_slab_slice`), the Remark of p. 132 (step 9, the hypothesis `HausdorffSliceBound`), and
Case 1 for `g` and `B = A × B(1)` (`coarea_case1`), then `ε → 0`.

The Remark of p. 132, in the case `l = m` used here, is the challenge
`exists_measurable_slice_bound_hausdorff`. It is proved separately; here it is the hypothesis
`HausdorffSliceBound`, stated exactly as the challenge, so that this file does not depend on it.
-/

set_option linter.unusedSectionVars false

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set Module Metric Filter Topology
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- The Remark after Lemma 3.5 (Evans–Gariepy, p. 132), case `l = m`, for all dimensions: the
statement of the challenge `exists_measurable_slice_bound_hausdorff`, universally quantified. -/
def HausdorffSliceBound : Prop :=
  ∀ {N m k : ℕ} {K : ℝ≥0} {f : 𝔼 N → 𝔼 m}, LipschitzWith K f → ∀ A : Set 𝔼 N,
    ∃ G : 𝔼 m → ℝ≥0∞, Measurable G ∧
      (∀ y, (μHE[k] : Measure 𝔼 N) (A ∩ f ⁻¹' {y}) ≤ G y) ∧
      ∫⁻ y, G y ≤
        (volume (Metric.ball (0 : 𝔼 k) 1) * volume (Metric.ball (0 : 𝔼 m) 1) /
          volume (Metric.ball (0 : 𝔼(k + m)) 1)) * (K : ℝ≥0∞) ^ m *
          (μHE[k + m] : Measure 𝔼 N) A

section Case2

variable {m k : ℕ} {f : 𝔼(m + k) → 𝔼 m} {K : ℝ≥0}

theorem lipschitzWith_fstCoords (m n : ℕ) : LipschitzWith 1 (fstCoords m n) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  simpa using norm_fstCoords_le (z - z')

/-- Steps 7 and 8 (Evans–Gariepy, p. 138): for measurable `h ≤ H`, with `H y = H^k(A ∩ f⁻¹{y})`,
`α(m) ∫ h ≤ ∫ ∫ H^k(B ∩ g⁻¹{y} ∩ p⁻¹{w}) dw dy`. -/
theorem case2_swap {n : ℕ} (f : 𝔼 n → 𝔼 m) (ε : ℝ) (A : Set 𝔼 n) {h : 𝔼 m → ℝ≥0∞}
    (hh : Measurable h) (hle : ∀ y, h y ≤ μHE[k] (A ∩ f ⁻¹' {y})) :
    volume (ball (0 : 𝔼 m) 1) * ∫⁻ y, h y ≤
      ∫⁻ y, ∫⁻ w, (μHE[k] : Measure 𝔼(m + n))
        (slab m n A ∩ gmap f ε ⁻¹' {y} ∩ fstCoords m n ⁻¹' {w}) := by
  set F : 𝔼 m → 𝔼 m → ℝ≥0∞ := fun y w => (ball (0 : 𝔼 m) 1).indicator (fun w => h (y - ε • w)) w
    with hF
  have h1 : volume (ball (0 : 𝔼 m) 1) * ∫⁻ y, h y =
      ∫⁻ w, ∫⁻ y, F y w := by
    rw [mul_comm, ← lintegral_indicator_const measurableSet_ball]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ ball (0 : 𝔼 m) 1
    · simp only [hF, indicator_of_mem hw]
      exact (lintegral_sub_right_eq_self h (ε • w)).symm
    · simp [hF, indicator_of_notMem hw]
  have hmeas : Measurable (Function.uncurry fun w y => F y w) := by
    have : Function.uncurry (fun w y => F y w) = fun p : 𝔼 m × 𝔼 m =>
        (ball (0 : 𝔼 m) 1).indicator (fun w => h (p.2 - ε • w)) p.1 := rfl
    rw [this]
    have h2 : (fun p : 𝔼 m × 𝔼 m =>
        (ball (0 : 𝔼 m) 1).indicator (fun w => h (p.2 - ε • w)) p.1) =
        ({p : 𝔼 m × 𝔼 m | p.1 ∈ ball (0 : 𝔼 m) 1}).indicator
          (fun p => h (p.2 - ε • p.1)) := by
      funext p
      by_cases hp : p.1 ∈ ball (0 : 𝔼 m) 1
      · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ {p : 𝔼 m × 𝔼 m |
          p.1 ∈ ball (0 : 𝔼 m) 1} from hp)]
      · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ {p : 𝔼 m × 𝔼 m |
          p.1 ∈ ball (0 : 𝔼 m) 1} from hp)]
    rw [h2]
    exact Measurable.indicator (hh.comp (by fun_prop))
      (measurableSet_ball.preimage measurable_fst)
  rw [h1, lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_mono fun y => lintegral_mono fun w => ?_
  rw [measure_slab_slice f ε A k y w]
  by_cases hw : w ∈ ball (0 : 𝔼 m) 1
  · simp only [hF, indicator_of_mem hw]
    exact hle _
  · simp [hF, indicator_of_notMem hw]

/-- The estimate for a fixed `ε ∈ (0, 1]` (Evans–Gariepy, steps 6 to 9):
`α(m) ∫ H^k(A ∩ f⁻¹{y}) dy ≤ c (ε C) α(m) ℒⁿ(A)`. -/
theorem case2_key (hR : HausdorffSliceBound) (hf : LipschitzWith K f) {A : Set 𝔼(m + k)}
    (hA : MeasurableSet A)
    (hAd : ∀ x ∈ A, DifferentiableAt ℝ f x ∧
      jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m) = 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    volume (ball (0 : 𝔼 m) 1) * ∫⁻ y : 𝔼 m, μHE[k] (A ∩ f ⁻¹' {y}) ≤
      (volume (ball (0 : 𝔼 k) 1) * volume (ball (0 : 𝔼 m) 1) /
        volume (ball (0 : 𝔼(k + m)) 1)) *
        (ENNReal.ofReal (ε * (Real.sqrt ((K : ℝ) ^ 2 + 1)) ^ (m - 1)) *
          (volume (ball (0 : 𝔼 m) 1) * volume A)) := by
  obtain ⟨h, hhm, hhle, hheq⟩ := exists_measurable_le_lintegral_eq (μ := volume)
    (fun y : 𝔼 m => μHE[k] (A ∩ f ⁻¹' {y}))
  rw [hheq]
  refine (case2_swap f ε A hhm hhle).trans ?_
  set c : ℝ≥0∞ := volume (ball (0 : 𝔼 k) 1) * volume (ball (0 : 𝔼 m) 1) /
    volume (ball (0 : 𝔼(k + m)) 1) with hc
  have hc_top : c ≠ ∞ := by
    refine ENNReal.div_ne_top (ENNReal.mul_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne)
      (measure_ball_pos _ _ one_pos).ne'
  set g := gmap f ε with hg
  have hgL : LipschitzWith (K + ε.toNNReal) g := lipschitzWith_gmap hf hε.le
  have hB := measurableSet_slab (m := m) hA
  have hBd : ∀ z ∈ slab m (m + k) A, DifferentiableAt ℝ g z ∧
      0 < jacGE (fderiv ℝ g z : 𝔼(m + (m + k)) →ₗ[ℝ] 𝔼 m) := by
    intro z hz
    have hx := hAd _ hz.2
    refine ⟨(hasFDerivAt_gmap hx.1 ε).differentiableAt, ?_⟩
    rw [fderiv_gmap_eq hx.1 ε]
    exact lt_of_lt_of_le (pow_pos hε _) (pow_le_jacGE_dgMap _ hε)
  have hcase1 := coarea_case1 hgL hB hBd
  -- the Jacobian of `g` on `B`
  have hJ : ∀ z ∈ slab m (m + k) A, ENNReal.ofReal
      (jacGE (fderiv ℝ g z : 𝔼(m + (m + k)) →ₗ[ℝ] 𝔼 m)) ≤
      ENNReal.ofReal (ε * (Real.sqrt ((K : ℝ) ^ 2 + 1)) ^ (m - 1)) := by
    intro z hz
    have hx := hAd _ hz.2
    refine ENNReal.ofReal_le_ofReal ?_
    rw [fderiv_gmap_eq hx.1 ε]
    refine (jacGE_dgMap_le _ (K := K) (fun v => ?_) hx.2 hε).trans ?_
    · refine ((fderiv ℝ f _).le_opNorm v).trans ?_
      gcongr
      exact norm_fderiv_le_of_lipschitz ℝ hf
    · gcongr
      nlinarith
  have hrem : ∀ y : 𝔼 m, ∫⁻ w, (μHE[k] : Measure 𝔼(m + (m + k)))
      (slab m (m + k) A ∩ g ⁻¹' {y} ∩ fstCoords m (m + k) ⁻¹' {w}) ≤
      c * μHE[m + k] (slab m (m + k) A ∩ g ⁻¹' {y}) := by
    intro y
    obtain ⟨G, -, hG1, hG2⟩ := @hR (m + (m + k)) m k 1 (fstCoords m (m + k))
      (lipschitzWith_fstCoords m (m + k)) (slab m (m + k) A ∩ g ⁻¹' {y})
    refine (lintegral_mono fun w => hG1 w).trans (hG2.trans ?_)
    have e : ∀ S, (μHE[k + m] : Measure 𝔼(m + (m + k))) S = μHE[m + k] S := fun S => by
      rw [Nat.add_comm k m]
    rw [e]
    simp [hc]
  calc _ ≤ ∫⁻ y : 𝔼 m, c * μHE[m + k] (slab m (m + k) A ∩ g ⁻¹' {y}) :=
        lintegral_mono hrem
    _ = c * ∫⁻ y : 𝔼 m, μHE[m + k] (slab m (m + k) A ∩ g ⁻¹' {y}) :=
        lintegral_const_mul' c _ hc_top
    _ = c * ∫⁻ z in slab m (m + k) A, ENNReal.ofReal
          (jacGE (fderiv ℝ g z : 𝔼(m + (m + k)) →ₗ[ℝ] 𝔼 m)) := by rw [hcase1]
    _ ≤ c * ∫⁻ z in slab m (m + k) A,
          ENNReal.ofReal (ε * (Real.sqrt ((K : ℝ) ^ 2 + 1)) ^ (m - 1)) := by
        exact mul_le_mul' le_rfl (setLIntegral_mono measurable_const hJ)
    _ = c * (ENNReal.ofReal (ε * (Real.sqrt ((K : ℝ) ^ 2 + 1)) ^ (m - 1)) *
          volume (slab m (m + k) A)) := by rw [setLIntegral_const]
    _ = _ := by rw [volume_slab]

/-- **Case 2** for a set of finite measure (Evans–Gariepy, p. 139): letting `ε → 0`. -/
theorem coarea_case2_finite (hR : HausdorffSliceBound) (hf : LipschitzWith K f)
    {A : Set 𝔼(m + k)} (hA : MeasurableSet A) (hAfin : volume A ≠ ∞)
    (hAd : ∀ x ∈ A, DifferentiableAt ℝ f x ∧
      jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m) = 0) :
    ∫⁻ y : 𝔼 m, μHE[k] (A ∩ f ⁻¹' {y}) = 0 := by
  set I := ∫⁻ y : 𝔼 m, μHE[k] (A ∩ f ⁻¹' {y}) with hI
  set α := volume (ball (0 : 𝔼 m) 1) with hα
  set c : ℝ≥0∞ := volume (ball (0 : 𝔼 k) 1) * volume (ball (0 : 𝔼 m) 1) /
    volume (ball (0 : 𝔼(k + m)) 1) with hc
  have hα0 : α ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hαt : α ≠ ∞ := measure_ball_lt_top.ne
  have hc_top : c ≠ ∞ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne)
      (measure_ball_pos _ _ one_pos).ne'
  set C : ℝ := (Real.sqrt ((K : ℝ) ^ 2 + 1)) ^ (m - 1) with hC
  set M : ℝ≥0∞ := c * (ENNReal.ofReal C * (α * volume A)) with hM
  have hMt : M ≠ ∞ :=
    ENNReal.mul_ne_top hc_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hαt hAfin))
  have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → α * I ≤ ENNReal.ofReal ε * M := by
    intro ε hε hε1
    refine (case2_key hR hf hA hAd hε hε1).trans (le_of_eq ?_)
    rw [← hC, ENNReal.ofReal_mul hε.le, hM]
    ring
  have hlim : Filter.Tendsto (fun ε : ℝ => ENNReal.ofReal ε * M) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Filter.Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
    simpa using ENNReal.Tendsto.mul_const h0 (Or.inr hMt)
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, α * I ≤ ENNReal.ofReal ε * M := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    exact hbound ε hε.1 hε.2.le
  have h0 : α * I ≤ 0 := ge_of_tendsto hlim hev
  rw [nonpos_iff_eq_zero, mul_eq_zero] at h0
  exact h0.resolve_left hα0

/-- **Case 2** (Evans–Gariepy, p. 139) for a measurable set of arbitrary measure, by exhausting `A`
with the pieces `A ∩ B(0, j)` made disjoint. -/
theorem coarea_case2 (hR : HausdorffSliceBound) (hf : LipschitzWith K f)
    {A : Set 𝔼(m + k)} (hA : MeasurableSet A)
    (hAd : ∀ x ∈ A, DifferentiableAt ℝ f x ∧
      jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m) = 0) :
    ∫⁻ y : 𝔼 m, μHE[k] (A ∩ f ⁻¹' {y}) = 0 := by
  set D : ℕ → Set 𝔼(m + k) := disjointed fun j : ℕ => A ∩ ball (0 : 𝔼(m + k)) j with hD
  have hDm : ∀ j, MeasurableSet (D j) := fun j =>
    MeasurableSet.disjointed (fun j => hA.inter measurableSet_ball) j
  have hDsub : ∀ j, D j ⊆ A ∩ ball (0 : 𝔼(m + k)) j := fun j => disjointed_subset _ j
  have hU : (⋃ j, D j) = A := by
    rw [hD, iUnion_disjointed]
    ext x
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨j, hx, -⟩; exact hx
    · intro hx
      obtain ⟨j, hj⟩ := exists_nat_gt ‖x‖
      exact ⟨j, hx, by simpa using hj⟩
  have hsum := lintegral_slice_iUnion (m := m) (n := m + k) (Nat.le_add_right m k) hf hDm
    (disjoint_disjointed _)
  rw [hU, Nat.add_sub_cancel_left] at hsum
  rw [hsum]
  refine ENNReal.tsum_eq_zero.2 fun j => ?_
  refine coarea_case2_finite hR hf (hDm j) ?_ fun x hx => hAd x (hDsub j hx).1
  exact ((measure_mono (hDsub j)).trans_lt
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top)).ne

end Case2

end AnalysisBase.GeometricMeasure
