/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.IntegralFunctionalContinuousMap

/-!
# Finiteness of the conjugate excludes singular mass

Let `J(u) = ∫ j(x, u(x)) dμ` on `C(K, ℝⁿ)` with `j` jointly measurable, continuous in the second
variable, and dominated on every ball by an integrable function `b_R`. If `ℓ` is represented by
signed measures `ν i` and `J*(ℓ) < ∞`, then each `ν i` is absolutely continuous with respect to
`μ` (paper lines 1255–1262, "the singular part vanishes").

## The argument and the growth it uses

No superlinearity and no convexity of `j` is used. This matters because the conjugate integrand
of the action, `F*(-a + H(b))`, is flat in the direction `a ↦ a + H(b) = const`. What the argument
uses is the **local domination** `|j(x, z)| ≤ b_R(x)` for `‖z‖ ≤ R`, with `b_R` integrable
(`hbound`), the hypothesis `hjdom` of the plan. Suppose `ν i (N) = c ≠ 0` for some `μ`-null `N`.
Choose a compact `C ⊆ N` carrying most of the mass, and, for a given amplitude `λ`, an open
`U ⊇ C` with `μ(U)` so small that `∫_U b_λ dμ` and `|ν i|(U \ C)` are small, and a continuous
cutoff `φ`, equal to `1` on `C` and to `0` off `U`. Testing with `u = λ φ (±eᵢ)` gives
`ℓ(u) ≥ λ c / 2` while `J(u) ≤ J(0) + 2 ∫_U b_λ dμ`, so `J*(ℓ) ≥ λ c / 2 - J(0) - 1` for every
`λ`, which is `+∞`.

## Main results

* `AnalysisBase.Convex.abs_integral_cutoff_sub_le`: the cutoff estimate for a signed measure.
* `AnalysisBase.Convex.integral_cutoff_sub_le`: the cost estimate `J(w) - J(0) ≤ 2 ∫_U b`.
* `AnalysisBase.Convex.absolutelyContinuous_of_conjugate_lt_top`: the exclusion of singular
  parts.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace AnalysisBase.Convex

section Cutoff

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

omit [MetricSpace K] [CompactSpace K] [BorelSpace K] in
private theorem finite_variation' (σ : SignedMeasure K) : IsFiniteMeasure σ.variation := by
  rw [← σ.totalVariation_eq_variation]
  infer_instance

/-- **The cutoff estimate.** For a signed measure `σ`, a compact `C` inside an open `U` and a
continuous cutoff `φ` with values in `[0,1]`, equal to `1` on `C` and `0` off `U`,
`|∫ φ dσ - σ(C)| ≤ |σ|(U \ C)`. -/
theorem abs_integral_cutoff_sub_le (σ : SignedMeasure K) {C U : Set K} (hC : IsCompact C)
    (hU : IsOpen U) (_hCU : C ⊆ U) {φ : K → ℝ} (hφ : Continuous φ)
    (h01 : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (h1 : EqOn φ 1 C) (h0 : EqOn φ 0 Uᶜ) :
    |(∫ᵛ x, φ x ∂•σ) - σ C| ≤ σ.totalVariation.real (U \ C) := by
  have : IsFiniteMeasure σ.variation := finite_variation' σ
  have hCm : MeasurableSet C := hC.isClosed.measurableSet
  have hUm : MeasurableSet U := hU.measurableSet
  have hint : ∀ f : K → ℝ, Continuous f → σ.Integrable f := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hindint : σ.Integrable (C.indicator (fun _ : K => (1 : ℝ))) :=
    (integrable_const (1 : ℝ)).indicator hCm
  have hC1 : ∫ᵛ x, C.indicator (fun _ : K => (1 : ℝ)) x ∂•σ = σ C := by
    rw [VectorMeasure.integral_indicator_const _ hCm]
    simp
  have hdiff : (∫ᵛ x, φ x ∂•σ) - σ C = ∫ᵛ x, (φ x - C.indicator (fun _ : K => (1 : ℝ)) x) ∂•σ := by
    rw [← hC1]
    exact (VectorMeasure.integral_fun_sub (hint φ hφ) hindint).symm
  have hnorm : ‖∫ᵛ x, (φ x - C.indicator (fun _ : K => (1 : ℝ)) x) ∂•σ‖ ≤
      ∫ x, ‖φ x - C.indicator (fun _ : K => (1 : ℝ)) x‖ ∂σ.variation := by
    have hl : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ = 1 := by simp
    simpa only [hl, one_mul] using
      (VectorMeasure.norm_integral_le_integral_norm (μ := σ)
        (B := ContinuousLinearMap.lsmul ℝ ℝ) (f := fun x => φ x -
          C.indicator (fun _ : K => (1 : ℝ)) x))
  have hind : Integrable ((U \ C).indicator (fun _ : K => (1 : ℝ))) σ.variation :=
    (integrable_const (1 : ℝ)).indicator (hUm.diff hCm)
  have hle : ∫ x, ‖φ x - C.indicator (fun _ : K => (1 : ℝ)) x‖ ∂σ.variation ≤
      ∫ x, (U \ C).indicator (fun _ : K => (1 : ℝ)) x ∂σ.variation := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) hind
      (Eventually.of_forall fun x => ?_)
    by_cases hxC : x ∈ C
    · simp [hxC, h1 hxC]
    · by_cases hxU : x ∈ U
      · have : x ∈ U \ C := ⟨hxU, hxC⟩
        simp only [indicator_of_notMem hxC, sub_zero, indicator_of_mem this, Real.norm_eq_abs]
        rw [abs_of_nonneg (h01 x).1]
        exact (h01 x).2
      · have hx0 : φ x = 0 := h0 hxU
        have : x ∉ U \ C := fun h => hxU h.1
        simp [indicator_of_notMem hxC, indicator_of_notMem this, hx0]
  have hmeas : ∫ x, (U \ C).indicator (fun _ : K => (1 : ℝ)) x ∂σ.variation =
      σ.variation.real (U \ C) := by
    rw [integral_indicator_const (1 : ℝ) (hUm.diff hCm)]
    simp
  rw [hdiff, ← Real.norm_eq_abs, σ.totalVariation_eq_variation]
  exact hnorm.trans (hle.trans_eq hmeas)

end Cutoff

section Cost

variable {K E : Type*} [MeasurableSpace K] [NormedAddCommGroup E]

/-- **The cost of a localized test.** If `w` vanishes off a measurable `U`, `‖w‖ ≤ λ`, and `j` is
dominated by `b` on the ball of radius `λ`, then `J(w) - J(0) ≤ 2 ∫_U b dμ`. -/
theorem integral_cutoff_sub_le (μ : Measure K) (j : K → E → ℝ) (w : K → E) (lam : ℝ)
    (hlam : 0 ≤ lam) (b : K → ℝ) (hb : Integrable b μ)
    (hbd : ∀ᵐ x ∂μ, ∀ z, ‖z‖ ≤ lam → ‖j x z‖ ≤ b x)
    (hw : Integrable (fun x => j x (w x)) μ) (h0 : Integrable (fun x => j x 0) μ)
    {U : Set K} (hU : MeasurableSet U) (hwU : ∀ x, x ∉ U → w x = 0) (hwb : ∀ x, ‖w x‖ ≤ lam) :
    (∫ x, j x (w x) ∂μ) - ∫ x, j x 0 ∂μ ≤ 2 * ∫ x in U, b x ∂μ := by
  rw [← integral_sub hw h0]
  have hg : Integrable (U.indicator (fun x => 2 * b x)) μ := (hb.const_mul 2).indicator hU
  calc ∫ x, (j x (w x) - j x 0) ∂μ ≤ ∫ x, U.indicator (fun x => 2 * b x) x ∂μ := by
        refine integral_mono_ae (hw.sub h0) hg ?_
        filter_upwards [hbd] with x hx
        by_cases hxU : x ∈ U
        · rw [indicator_of_mem hxU]
          have h1 := hx (w x) (hwb x)
          have h2 := hx 0 (by simpa using hlam)
          rw [Real.norm_eq_abs] at h1 h2
          linarith [le_abs_self (j x (w x)), neg_abs_le (j x 0)]
        · rw [indicator_of_notMem hxU, hwU x hxU]
          simp
    _ = 2 * ∫ x in U, b x ∂μ := by
        rw [integral_indicator hU, integral_const_mul]

end Cost

section Main

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- **Finiteness of the conjugate excludes singular parts** (paper lines 1255–1262; plan
`finite_conjugate_excludes_singular_part`). Under joint measurability, continuity in the second
variable and the integrable domination `hbound` of `j` on every ball, if `J*(ℓ) < ∞` for a
functional `ℓ` represented by signed measures `ν i`, then every `ν i` is absolutely continuous
with respect to `μ`. -/
theorem absolutelyContinuous_of_conjugate_lt_top (n : ℕ) (μ : Measure K) [IsFiniteMeasure μ]
    (j : K → EuclideanSpace ℝ (Fin n) → ℝ) (hj : Measurable (Function.uncurry j))
    (hcont : ∀ᵐ x ∂μ, Continuous (j x))
    (hbound : ∀ R : ℝ, 0 < R → ∃ b : K → ℝ, Integrable b μ ∧
      ∀ᵐ x ∂μ, ∀ z, ‖z‖ ≤ R → ‖j x z‖ ≤ b x)
    (ℓ : StrongDual ℝ C(K, EuclideanSpace ℝ (Fin n))) (ν : Fin n → SignedMeasure K)
    (hν : ∀ u : C(K, EuclideanSpace ℝ (Fin n)), ℓ u = ∑ i, ∫ᵛ x, u x i ∂•(ν i))
    (hfinite : conjugate (fun u : C(K, EuclideanSpace ℝ (Fin n)) =>
      ((∫ x, j x (u x) ∂μ : ℝ) : EReal)) ℓ < ⊤) :
    ∀ i, ν i ≪ᵥ μ.toENNRealVectorMeasure := by
  intro i
  by_contra hnot
  set σ := ν i with hσ
  set Jstar := conjugate (fun u : C(K, EuclideanSpace ℝ (Fin n)) =>
      ((∫ x, j x (u x) ∂μ : ℝ) : EReal)) ℓ with hJ
  have hint := (continuous_integral_continuousMap μ j hj hcont hbound).1
  -- a real bound for `J*`
  have hbot : Jstar ≠ ⊥ := by
    have h0 := le_iSup (fun w : C(K, EuclideanSpace ℝ (Fin n)) => ((ℓ w : ℝ) : EReal) -
      ((∫ x, j x (w x) ∂μ : ℝ) : EReal)) 0
    rw [← EReal.coe_sub] at h0
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h0
  obtain ⟨y, hy⟩ : ∃ y : ℝ, Jstar = (y : EReal) :=
    ⟨Jstar.toReal, (EReal.coe_toReal hfinite.ne hbot).symm⟩
  -- a null set carrying mass
  obtain ⟨N, hN0, hNne⟩ : ∃ N, μ.toENNRealVectorMeasure N = 0 ∧ σ N ≠ 0 := by
    by_contra h
    push Not at h
    exact hnot fun s hs => h s hs
  have hNm : MeasurableSet N := by
    by_contra hm
    exact hNne (VectorMeasure.not_measurable _ hm)
  have hμN : μ N = 0 := by
    rwa [Measure.toENNRealVectorMeasure_apply_measurable hNm] at hN0
  set η := σ.totalVariation with hη
  have hηfin : IsFiniteMeasure η := by rw [hη]; infer_instance
  set c : ℝ := |σ N| with hc
  have hcpos : 0 < c := abs_pos.mpr hNne
  -- the sign
  obtain ⟨a, ha1, haN⟩ : ∃ a : ℝ, |a| = 1 ∧ a * σ N = c := by
    rcases lt_or_gt_of_ne hNne with h | h
    · exact ⟨-1, by simp, by rw [hc, abs_of_neg h]; ring⟩
    · exact ⟨1, by simp, by rw [hc, abs_of_pos h]; ring⟩
  -- a compact subset carrying most of the mass
  obtain ⟨C, hCN, hCc, hηC⟩ := hNm.exists_isCompact_lt_add (μ := η) (measure_ne_top η N)
    (ε := ENNReal.ofReal (c / 4)) (by simpa using div_pos hcpos (by norm_num : (0 : ℝ) < 4))
  have hCm : MeasurableSet C := hCc.isClosed.measurableSet
  have hμC : μ C = 0 := measure_mono_null hCN hμN
  have hσC : a * σ C ≥ 3 * c / 4 := by
    have hdiff : σ (N \ C) = σ N - σ C := VectorMeasure.of_sdiff hCm hNm hCN
    have h1 : |σ (N \ C)| ≤ η.real (N \ C) := by
      have := SignedMeasure.norm_le_totalVariation σ (N \ C)
      simpa [hη] using this
    have h2 : η.real (N \ C) < c / 4 := by
      rw [measureReal_sdiff hCN hCm (measure_ne_top η N)]
      have h3 : η.real N < η.real C + c / 4 := by
        have := (ENNReal.toReal_lt_toReal (measure_ne_top η N)
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top η C, ENNReal.ofReal_ne_top⟩)).mpr hηC
        rwa [ENNReal.toReal_add (measure_ne_top η C) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by positivity)] at this
      linarith
    have h4 : |a * σ (N \ C)| < c / 4 := by
      rw [abs_mul, ha1, one_mul]; exact lt_of_le_of_lt h1 h2
    rw [hdiff, mul_sub, haN] at h4
    have := (abs_lt.mp h4).2
    linarith [(abs_lt.mp h4).1]
  -- choose the amplitude
  set J0 : ℝ := ∫ x, j x 0 ∂μ with hJ0
  set lam : ℝ := 2 * (|y| + |J0| + 2) / c with hlam
  have hlampos : 0 < lam := by
    have : 0 < |y| + |J0| + 2 := by positivity
    positivity
  have hlamc : lam * c / 2 = |y| + |J0| + 2 := by
    rw [hlam]; field_simp
  obtain ⟨b, hb, hbd⟩ := hbound lam hlampos
  -- smallness of `∫_U b`
  obtain ⟨δ, hδ, hδb⟩ := exists_pos_setLIntegral_lt_of_measure_lt (μ := μ)
    (f := fun x => ‖b x‖ₑ) hb.2.ne (ε := ENNReal.ofReal (1 / 2)) (by simp)
  -- an open neighbourhood
  have hε2 : (min δ (ENNReal.ofReal (c / 4))) ≠ 0 := by
    refine (lt_min hδ ?_).ne'
    simpa using div_pos hcpos (by norm_num : (0 : ℝ) < 4)
  have hfinsum : (μ + η) C ≠ ⊤ := measure_ne_top _ _
  obtain ⟨U, hCU, hUo, hU⟩ := C.exists_isOpen_lt_add hfinsum hε2
  have hμCη : (μ + η) C = η C := by simp [hμC]
  have hUm : MeasurableSet U := hUo.measurableSet
  have hUμ : μ U < δ := by
    have h1 : μ U + η C < min δ (ENNReal.ofReal (c / 4)) + η C := by
      calc μ U + η C ≤ μ U + η U := by gcongr
        _ = (μ + η) U := by rw [Measure.add_apply]
        _ < (μ + η) C + min δ (ENNReal.ofReal (c / 4)) := hU
        _ = min δ (ENNReal.ofReal (c / 4)) + η C := by rw [hμCη, add_comm]
    have := (ENNReal.add_lt_add_iff_right (measure_ne_top η C)).mp h1
    exact lt_of_lt_of_le this (min_le_left _ _)
  have hηU : η.real (U \ C) < c / 4 := by
    rw [measureReal_sdiff hCU hCm (measure_ne_top η U)]
    have h1 : η U < η C + ENNReal.ofReal (c / 4) := by
      calc η U ≤ (μ + η) U := by rw [Measure.add_apply]; exact le_add_self
        _ < (μ + η) C + min δ (ENNReal.ofReal (c / 4)) := hU
        _ ≤ η C + ENNReal.ofReal (c / 4) := by
            rw [hμCη]; gcongr; exact min_le_right _ _
    have := (ENNReal.toReal_lt_toReal (measure_ne_top η U)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top η C, ENNReal.ofReal_ne_top⟩)).mpr h1
    rw [ENNReal.toReal_add (measure_ne_top η C) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at this
    have h5 : η.real U < η.real C + c / 4 := this
    linarith
  have hbU : ∫ x in U, b x ∂μ ≤ 1 / 2 := by
    have h1 := hδb U hUμ
    have h2 : ‖∫ x in U, b x ∂μ‖ ≤ (∫⁻ x in U, ‖b x‖ₑ ∂μ).toReal := by
      have := norm_integral_le_lintegral_norm (μ := μ.restrict U) b
      simpa only [ofReal_norm] using this
    have h3 : (∫⁻ x in U, ‖b x‖ₑ ∂μ).toReal ≤ 1 / 2 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1.le
      simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using this
    exact (le_abs_self _).trans (h2.trans h3)
  -- the cutoff
  obtain ⟨φ, hφ1, hφ0, -, hφ01⟩ := exists_continuous_one_zero_of_isCompact hCc
    hUo.isClosed_compl (disjoint_compl_right_iff_subset.mpr hCU)
  -- the test function
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  let w : C(K, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun x => (lam * a * φ x) • e, by fun_prop⟩
  have hwx : ∀ x, w x = (lam * a * φ x) • e := fun x => rfl
  have hwb : ∀ x, ‖w x‖ ≤ lam := by
    intro x
    have hen : ‖e‖ = 1 := by simp [e]
    rw [hwx, norm_smul, hen, mul_one, Real.norm_eq_abs,
      abs_mul, abs_mul, ha1, mul_one, abs_of_pos hlampos, abs_of_nonneg (hφ01 x).1]
    exact mul_le_of_le_one_right hlampos.le (hφ01 x).2
  have hwU : ∀ x, x ∉ U → w x = 0 := by
    intro x hx
    have : φ x = 0 := hφ0 (by simpa using hx)
    rw [hwx, this]; simp
  -- the pairing
  have hℓw : ℓ w = lam * a * ∫ᵛ x, φ x ∂•σ := by
    rw [hν, Finset.sum_eq_single i]
    · have : ∀ x, w x i = (lam * a) • φ x := by
        intro x; simp [hwx, e, mul_assoc]
      simp_rw [this]
      rw [VectorMeasure.integral_fun_smul σ _ (lam * a) φ]
      simp
    · intro k _ hk
      have : ∀ x, w x k = 0 := by
        intro x; simp [hwx, e, hk]
      simp_rw [this]
      exact VectorMeasure.integral_zero
    · intro h; exact absurd (Finset.mem_univ i) h
  have hφcut := abs_integral_cutoff_sub_le σ hCc hUo hCU φ.continuous hφ01
    (fun x hx => hφ1 hx) (fun x hx => hφ0 hx)
  have hcutlow : a * (∫ᵛ x, φ x ∂•σ) ≥ c / 2 := by
    have h1 : |a * ((∫ᵛ x, φ x ∂•σ) - σ C)| < c / 4 := by
      rw [abs_mul, ha1, one_mul]
      exact lt_of_le_of_lt hφcut hηU
    have h2 := (abs_lt.mp h1).1
    rw [mul_sub] at h2
    linarith
  have hℓlow : ℓ w ≥ lam * (c / 2) := by
    rw [hℓw, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcutlow hlampos.le
  -- the cost
  have hcost := integral_cutoff_sub_le μ j w lam hlampos.le b hb hbd (hint w) (hint 0) hUm hwU hwb
  -- conclusion
  have hle : ((ℓ w - ∫ x, j x (w x) ∂μ : ℝ) : EReal) ≤ (y : EReal) := by
    rw [← hy]
    have := le_iSup (fun w : C(K, EuclideanSpace ℝ (Fin n)) => ((ℓ w : ℝ) : EReal) -
      ((∫ x, j x (w x) ∂μ : ℝ) : EReal)) w
    rw [← EReal.coe_sub] at this
    exact this
  have hle' : ℓ w - ∫ x, j x (w x) ∂μ ≤ y := EReal.coe_le_coe_iff.mp hle
  have : lam * (c / 2) = |y| + |J0| + 2 := by rw [← hlamc]; ring
  have hcost' : (∫ x, j x (w x) ∂μ) ≤ J0 + 1 := by
    have : (∫ x, j x (w x) ∂μ) - J0 ≤ 2 * (1 / 2) :=
      hcost.trans (by linarith)
    linarith
  linarith [le_abs_self y, neg_abs_le J0, le_abs_self J0, abs_nonneg y]

end Main

end AnalysisBase.Convex
