/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The signed Riesz–Markov–Kakutani theorem on a compact Hausdorff space

Stage 4a of `docs/DUAL_PAIR_PLAN.md`. For a compact Hausdorff space `K` with its Borel
σ-algebra, every continuous real linear functional `ℓ` on `C(K, ℝ)` (uniform norm) is
integration against a unique finite signed Borel measure `ν` whose total variation `|ν|` is
regular, and `‖ℓ‖ = |ν|(K)`.

Mathlib proves the theorem only for positive functionals (`RealRMK.rieszMeasure`). The proof
here:

1. writes `ℓ` as a difference of two positive linear functionals, by Hahn–Banach on
   `C(K, ℝ) × C(K, ℝ)` with the sublinear functional `(u, v) ↦ ‖ℓ‖ ‖u ⊔ v ⊔ 0‖`;
2. applies `RealRMK.rieszMeasure` to each part and subtracts the two finite measures;
3. shows that a finite measure dominated by a sum of finite weakly regular measures is weakly
   regular, and that on a compact space weak regularity of a finite measure is regularity, so
   the total variation of the difference is regular;
4. proves the norm identity from the Hahn decomposition and the density of bounded continuous
   functions in `L¹(|ν|)`, which needs `|ν|` weakly regular;
5. derives uniqueness from the norm identity applied to the difference of two representing
   measures.

Regularity cannot be dropped from the uniqueness statement on a general compact Hausdorff space:
on the one-point compactification of the first uncountable ordinal, the Dieudonné measure and
the Dirac mass at the point at infinity are distinct finite Borel measures with the same
integrals on continuous functions. On a compact metric space every finite Borel measure is
regular, and `AnalysisBase.FunctionalAnalysis.SignedRiesz` derives the metric statements from
this file.

Sources: Rudin, *Real and Complex Analysis*, Theorem 6.19; Folland, *Real Analysis*,
Theorem 7.17. The proofs adapt the metric-space proofs that were in `SignedRiesz.lean`.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators CompactlySupported

namespace AnalysisBase.FunctionalAnalysis

section Regularity

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- A measure dominated by the sum of two finite weakly regular measures is weakly regular. -/
theorem weaklyRegular_of_le_add [BorelSpace X] {ρ μ η : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure η] [μ.WeaklyRegular] [η.WeaklyRegular]
    (h : ρ ≤ μ + η) : ρ.WeaklyRegular := by
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le (μ + η) h
  refine Measure.InnerRegularWRT.weaklyRegular_of_finite ρ ?_
  intro U hU r hr
  set ε : ℝ≥0∞ := ρ U - r with hε_def
  have hε : ε ≠ 0 := (tsub_pos_of_lt hr).ne'
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨F₁, hF₁U, hF₁c, hF₁⟩ :=
    hU.measurableSet.exists_isClosed_sdiff_lt (μ := μ) (measure_ne_top μ U) hε2
  obtain ⟨F₂, hF₂U, hF₂c, hF₂⟩ :=
    hU.measurableSet.exists_isClosed_sdiff_lt (μ := η) (measure_ne_top η U) hε2
  refine ⟨F₁ ∪ F₂, union_subset hF₁U hF₂U, hF₁c.union hF₂c, ?_⟩
  have hsmall : ρ (U \ (F₁ ∪ F₂)) < ε := by
    calc
      ρ (U \ (F₁ ∪ F₂)) ≤ (μ + η) (U \ (F₁ ∪ F₂)) := Measure.le_iff'.1 h _
      _ = μ (U \ (F₁ ∪ F₂)) + η (U \ (F₁ ∪ F₂)) := Measure.add_apply _ _ _
      _ ≤ μ (U \ F₁) + η (U \ F₂) := by
        gcongr
        · exact subset_union_left
        · exact subset_union_right
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hF₁ hF₂
      _ = ε := ENNReal.add_halves ε
  have hcover : ρ U < ρ (F₁ ∪ F₂) + ε := by
    calc
      ρ U ≤ ρ ((F₁ ∪ F₂) ∪ (U \ (F₁ ∪ F₂))) := by
        apply measure_mono
        intro x hx
        by_cases hx' : x ∈ F₁ ∪ F₂
        · exact Or.inl hx'
        · exact Or.inr ⟨hx, hx'⟩
      _ ≤ ρ (F₁ ∪ F₂) + ρ (U \ (F₁ ∪ F₂)) := measure_union_le _ _
      _ < ρ (F₁ ∪ F₂) + ε := ENNReal.add_lt_add_left (measure_ne_top _ _) hsmall
  by_contra hle
  push Not at hle
  have h' : ρ (F₁ ∪ F₂) + ε ≤ r + ε := by gcongr
  rw [hε_def, add_tsub_cancel_of_le hr.le] at h'
  exact absurd (hcover.trans_le h') (lt_irrefl _)

/-- On a compact space, a finite weakly regular measure is regular. -/
theorem regular_of_weaklyRegular_of_compactSpace [CompactSpace X] (ρ : Measure X)
    [IsFiniteMeasure ρ] [ρ.WeaklyRegular] : ρ.Regular where
  innerRegular := Measure.WeaklyRegular.innerRegular.mono (fun _ h => h)
    (fun _ h => h.isCompact)

/-- On a compact space, a measure dominated by the sum of two finite regular measures is
regular. -/
theorem regular_of_le_add [CompactSpace X] [R1Space X] [BorelSpace X]
    {ρ μ η : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure η] [μ.Regular] [η.Regular]
    (h : ρ ≤ μ + η) : ρ.Regular := by
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le (μ + η) h
  have : ρ.WeaklyRegular := weaklyRegular_of_le_add h
  exact regular_of_weaklyRegular_of_compactSpace ρ

end Regularity

private theorem norm_lsmul_real : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ = 1 := by
  simp

private theorem signed_integral_norm_le {K : Type*} [MeasurableSpace K]
    (ν : SignedMeasure K) {f : K → ℝ} :
    ‖∫ᵛ x, f x ∂•ν‖ ≤ ∫ x, ‖f x‖ ∂ν.variation := by
  simpa only [norm_lsmul_real, one_mul] using
    (VectorMeasure.norm_integral_le_integral_norm (μ := ν)
      (B := ContinuousLinearMap.lsmul ℝ ℝ) (f := f))

private theorem isFiniteMeasure_variation {K : Type*} [MeasurableSpace K]
    (ν : SignedMeasure K) : IsFiniteMeasure ν.variation := by
  rw [← ν.totalVariation_eq_variation]
  infer_instance

private theorem hahn_sign {K : Type*} [MeasurableSpace K] (ν : SignedMeasure K) :
    ∃ f : K → ℝ, ν.Integrable f ∧ (∀ x, f x = 1 ∨ f x = -1) ∧
      (∫ᵛ x, f x ∂•ν) = ν.totalVariation.real univ := by
  classical
  have : IsFiniteMeasure ν.variation := isFiniteMeasure_variation ν
  obtain ⟨s, hs, hpos, hneg, hp, hn⟩ := ν.toJordanDecomposition_spec
  let f : K → ℝ := fun x => s.indicator (fun _ => 1) x - sᶜ.indicator (fun _ => 1) x
  have hi : ν.Integrable f :=
    ((integrable_const (1 : ℝ)).indicator hs).sub
      ((integrable_const (1 : ℝ)).indicator hs.compl)
  refine ⟨f, hi, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ s <;> simp [f, hx]
  · change (∫ᵛ x, ((s.indicator (fun _ : K => (1 : ℝ))) -
        (sᶜ.indicator (fun _ : K => (1 : ℝ)))) x ∂•ν) = _
    rw [VectorMeasure.integral_sub (μ := ν) (B := ContinuousLinearMap.lsmul ℝ ℝ)
      ((integrable_const (1 : ℝ)).indicator hs)
      ((integrable_const (1 : ℝ)).indicator hs.compl)]
    rw [VectorMeasure.integral_indicator_const _ hs,
      VectorMeasure.integral_indicator_const _ hs.compl]
    simp only [ContinuousLinearMap.lsmul_apply, one_smul]
    rw [SignedMeasure.totalVariation, measureReal_add_apply, hp, hn,
      SignedMeasure.toMeasureOfZeroLE_real_apply _ hpos hs MeasurableSet.univ,
      SignedMeasure.toMeasureOfLEZero_real_apply _ hneg hs.compl MeasurableSet.univ]
    simp [sub_eq_add_neg]

private theorem clamp_error (a b : ℝ) (ha : a = 1 ∨ a = -1) :
    |a - max (-1) (min 1 b)| ≤ |a - b| := by
  rcases ha with rfl | rfl
  · by_cases hb : b ≤ 1
    · by_cases hb' : -1 ≤ b
      · simp [min_eq_right hb, max_eq_right hb']
      · rw [min_eq_right hb, max_eq_left (le_of_not_ge hb')]
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - -1),
          abs_of_nonneg (by linarith : 0 ≤ 1 - b)]
        linarith
    · simp [min_eq_left (le_of_not_ge hb)]
  · by_cases hb : b ≤ 1
    · by_cases hb' : -1 ≤ b
      · simp [min_eq_right hb, max_eq_right hb']
      · simp [min_eq_right hb, max_eq_left (le_of_not_ge hb')]
    · rw [min_eq_left (le_of_not_ge hb), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      rw [abs_of_nonpos (by norm_num : (-1 : ℝ) - 1 ≤ 0),
        abs_of_nonpos (by linarith : -1 - b ≤ 0)]
      linarith

/-- **Norm of a represented functional.** On a compact Hausdorff space, if a continuous linear
functional `ℓ` on `C(K, ℝ)` is integration against a finite signed Borel measure `ν` with regular
total variation, then `‖ℓ‖ = |ν|(K)`. -/
theorem signed_riesz_markov_kakutani_norm {K : Type*} [TopologicalSpace K] [T2Space K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (ℓ : StrongDual ℝ C(K, ℝ))
    (ν : SignedMeasure K) (hreg : ν.totalVariation.Regular)
    (hν : ∀ u : C(K, ℝ), ℓ u = ∫ᵛ x, u x ∂•ν) :
    ‖ℓ‖ = ν.totalVariation.real univ := by
  have : IsFiniteMeasure ν.variation := isFiniteMeasure_variation ν
  have : ν.variation.Regular := by
    rw [← ν.totalVariation_eq_variation]
    exact hreg
  apply le_antisymm
  · apply ℓ.opNorm_le_bound (measureReal_nonneg)
    intro u
    rw [hν u]
    simpa only [norm_lsmul_real, mul_one, ν.totalVariation_eq_variation, mul_comm] using
      (VectorMeasure.norm_integral_le_of_norm_le_const (μ := ν)
        (B := ContinuousLinearMap.lsmul ℝ ℝ)
        (Filter.Eventually.of_forall u.norm_coe_le_norm))
  · obtain ⟨f, hf, hf_sign, hf_int⟩ := hahn_sign ν
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨g, hg, hg_int⟩ := hf.exists_boundedContinuous_integral_sub_le hε
    let u : C(K, ℝ) := ⟨fun x => max (-1) (min 1 (g x)), by fun_prop⟩
    have hu_norm : ‖u‖ ≤ 1 := by
      apply (ContinuousMap.norm_le _ zero_le_one).mpr
      intro x
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hu_int : ν.Integrable u := by
      exact u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)
    have herr : (∫ x, ‖f x - u x‖ ∂ν.variation) ≤ ε := by
      apply le_trans _ hg
      apply integral_mono (hf.sub hu_int).norm (hf.sub hg_int).norm
      intro x
      exact clamp_error (f x) (g x) (hf_sign x)
    have hdiff : ‖(∫ᵛ x, f x ∂•ν) - (∫ᵛ x, u x ∂•ν)‖ ≤ ε := by
      calc
        _ = ‖∫ᵛ x, (f - u) x ∂•ν‖ := by
          rw [VectorMeasure.integral_sub hf hu_int]
        _ ≤ ∫ x, ‖f x - u x‖ ∂ν.variation := signed_integral_norm_le ν
        _ ≤ ε := herr
    have hop : ‖ℓ u‖ ≤ ‖ℓ‖ :=
      (ℓ.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu_norm)
    rw [hf_int, ← hν u] at hdiff
    have hm : ν.totalVariation.real univ - ℓ u ≤ ε :=
      (le_abs_self _).trans hdiff
    have hl : ℓ u ≤ ‖ℓ‖ := (le_abs_self _).trans hop
    linarith

/-- Two signed measures with regular total variation and the same integrals on `C(K, ℝ)` are
equal. -/
private theorem signed_measure_eq_of_integral_eq_of_regular {K : Type*} [TopologicalSpace K]
    [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (ν μ : SignedMeasure K)
    (hνr : ν.totalVariation.Regular) (hμr : μ.totalVariation.Regular)
    (h : ∀ u : C(K, ℝ), (∫ᵛ x, u x ∂•ν) = ∫ᵛ x, u x ∂•μ) : ν = μ := by
  have : IsFiniteMeasure ν.variation := isFiniteMeasure_variation ν
  have : IsFiniteMeasure μ.variation := isFiniteMeasure_variation μ
  have : ν.variation.Regular := by rw [← ν.totalVariation_eq_variation]; exact hνr
  have : μ.variation.Regular := by rw [← μ.totalVariation_eq_variation]; exact hμr
  have hreg : (ν - μ).totalVariation.Regular := by
    rw [SignedMeasure.totalVariation_eq_variation]
    exact regular_of_le_add VectorMeasure.variation_sub_le
  have hzero : ∀ u : C(K, ℝ), (0 : StrongDual ℝ C(K, ℝ)) u =
      ∫ᵛ x, u x ∂•(ν - μ) := by
    intro u
    rw [VectorMeasure.integral_sub_vectorMeasure (μ := ν) (ν := μ)
      (B := ContinuousLinearMap.lsmul ℝ ℝ)
      (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace u))
      (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace u))]
    simp [h u]
  have hn := signed_riesz_markov_kakutani_norm (0 : StrongDual ℝ C(K, ℝ)) (ν - μ) hreg hzero
  have hm : (ν - μ).totalVariation = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    simpa [ContinuousLinearMap.opNorm_zero] using hn.symm
  apply sub_eq_zero.mp
  apply VectorMeasure.variation_eq_zero.mp
  rwa [← SignedMeasure.totalVariation_eq_variation]

/-- Every continuous linear functional on `C(K, ℝ)`, for compact `K`, is a difference of two
positive linear functionals. -/
private theorem positive_decomposition {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (ℓ : StrongDual ℝ C(K, ℝ)) :
    ∃ p q : C(K, ℝ) →ₚ[ℝ] ℝ, ∀ f, ℓ f = p f - q f := by
  let E := C(K, ℝ) × C(K, ℝ)
  let S : Submodule ℝ E :=
    { carrier := {u | u.1 + u.2 = 0}
      zero_mem' := by simp
      add_mem' := by
        intro u v hu hv
        change u.1 + u.2 = 0 at hu
        change v.1 + v.2 = 0 at hv
        change (u.1 + v.1) + (u.2 + v.2) = 0
        rw [add_add_add_comm, hu, hv, add_zero]
      smul_mem' := by
        intro c u hu
        change c • u.1 + c • u.2 = 0
        rw [← smul_add, hu, smul_zero] }
  let f : E →ₗ.[ℝ] ℝ :=
    ⟨S, ℓ.toLinearMap.comp ((LinearMap.fst ℝ _ _).comp S.subtype)⟩
  let N : E → ℝ := fun u => ‖ℓ‖ * ‖u.1 ⊔ u.2 ⊔ 0‖
  have Nh : ∀ c : ℝ, 0 < c → ∀ u, N (c • u) = c * N u := by
    intro c hc u
    have heq : (c • u.1) ⊔ (c • u.2) ⊔ 0 = c • (u.1 ⊔ u.2 ⊔ 0) := by
      ext x
      simp only [ContinuousMap.sup_apply, ContinuousMap.smul_apply, ContinuousMap.zero_apply,
        smul_eq_mul]
      simp only [mul_max_of_nonneg _ _ hc.le, mul_zero]
    change ‖ℓ‖ * ‖(c • u.1) ⊔ (c • u.2) ⊔ 0‖ = _
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    ring
  have Na : ∀ u v, N (u + v) ≤ N u + N v := by
    intro u v
    have hnorm : ‖(u.1 + v.1) ⊔ (u.2 + v.2) ⊔ 0‖ ≤
        ‖u.1 ⊔ u.2 ⊔ 0‖ + ‖v.1 ⊔ v.2 ⊔ 0‖ := by
      apply (ContinuousMap.norm_le _ (by positivity)).2
      intro x
      simp only [ContinuousMap.sup_apply, ContinuousMap.add_apply, ContinuousMap.zero_apply,
        Real.norm_eq_abs]
      rw [abs_of_nonneg (le_max_right _ (0 : ℝ))]
      apply max_le
      · apply max_le
        · exact add_le_add ((le_max_left _ _).trans ((le_max_left _ _).trans
            ((u.1 ⊔ u.2 ⊔ 0).apply_le_norm x)))
            ((le_max_left _ _).trans ((le_max_left _ _).trans
            ((v.1 ⊔ v.2 ⊔ 0).apply_le_norm x)))
        · exact add_le_add ((le_max_right _ _).trans ((le_max_left _ _).trans
            ((u.1 ⊔ u.2 ⊔ 0).apply_le_norm x)))
            ((le_max_right _ _).trans ((le_max_left _ _).trans
            ((v.1 ⊔ v.2 ⊔ 0).apply_le_norm x)))
      · positivity
    dsimp [N]
    exact (mul_le_mul_of_nonneg_left hnorm (norm_nonneg ℓ)).trans_eq (mul_add _ _ _)
  have hf : ∀ u : f.domain, f u ≤ N u := by
    intro u
    have hu : u.val.2 = -u.val.1 := eq_neg_of_add_eq_zero_right u.property
    have hn : ‖u.val.1‖ ≤ ‖u.val.1 ⊔ u.val.2 ⊔ 0‖ := by
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
      intro x
      rw [hu]
      exact (abs_le.mpr ⟨by
          have := (u.val.1 ⊔ -u.val.1 ⊔ 0).apply_le_norm x
          simp only [ContinuousMap.sup_apply, ContinuousMap.neg_apply,
            ContinuousMap.zero_apply] at this
          linarith [le_max_left (max (u.val.1 x) (-u.val.1 x)) 0,
            le_max_right (u.val.1 x) (-u.val.1 x)], by
          exact (le_max_left _ _).trans ((le_max_left _ _).trans
            ((u.val.1 ⊔ -u.val.1 ⊔ 0).apply_le_norm x))⟩)
    exact (le_abs_self _).trans ((ℓ.le_opNorm u.val.1).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg ℓ)))
  obtain ⟨g, hg, hgN⟩ := exists_extension_of_le_sublinear f N Nh Na hf
  have hpos : ∀ u : E, 0 ≤ u → 0 ≤ g u := by
    intro u hu
    have heq : (-u).1 ⊔ (-u).2 ⊔ 0 = 0 := by
      ext x
      change max (max (-u.1 x) (-u.2 x)) 0 = 0
      exact max_eq_right (max_le (neg_nonpos.mpr (hu.1 x)) (neg_nonpos.mpr (hu.2 x)))
    have := hgN (-u)
    dsimp [N] at this
    rw [heq, norm_zero, mul_zero, map_neg] at this
    linarith
  let p : C(K, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ (g.comp (LinearMap.inl ℝ _ _))
    (fun u hu => hpos (u, 0) ⟨hu, le_rfl⟩)
  let q : C(K, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ (g.comp (LinearMap.inr ℝ _ _))
    (fun u hu => hpos (0, u) ⟨le_rfl, hu⟩)
  refine ⟨p, q, fun u => ?_⟩
  have heq := hg ⟨(u, -u), by simp [f, S]⟩
  change g (u, -u) = ℓ u at heq
  change ℓ u = g (u, 0) - g (0, u)
  rw [← heq, ← map_sub]
  congr 1
  change (u, -u) = (u - 0, 0 - u)
  simp

/-- A positive linear functional on `C(K, ℝ)`, for compact `K`, as one on `C_c(K, ℝ)`. -/
private def toCompactlySupported {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (p : C(K, ℝ) →ₚ[ℝ] ℝ) : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
  { toFun := fun u => p u.toContinuousMap
    map_add' := fun u v => by
      change p (u.toContinuousMap + v.toContinuousMap) = _
      simp
    map_smul' := fun c u => by change p (c • u.toContinuousMap) = _; simp
    monotone' := fun _ _ huv => p.monotone' huv }

private theorem signed_riesz_markov_kakutani_exists {K : Type*} [TopologicalSpace K]
    [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (ℓ : StrongDual ℝ C(K, ℝ)) :
    ∃ ν : SignedMeasure K, ν.totalVariation.Regular ∧ ∀ u : C(K, ℝ), ℓ u = ∫ᵛ x, u x ∂•ν := by
  obtain ⟨p, q, hpq⟩ := positive_decomposition ℓ
  let P := toCompactlySupported p
  let Q := toCompactlySupported q
  let μ := RealRMK.rieszMeasure P
  let η := RealRMK.rieszMeasure Q
  refine ⟨μ.toSignedMeasure - η.toSignedMeasure, ?_, fun u => ?_⟩
  · rw [SignedMeasure.totalVariation_eq_variation]
    refine regular_of_le_add (μ := μ) (η := η) ?_
    calc
      (μ.toSignedMeasure - η.toSignedMeasure).variation
          ≤ μ.toSignedMeasure.variation + η.toSignedMeasure.variation :=
        VectorMeasure.variation_sub_le
      _ = μ + η := by rw [Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure]
  have hμ : μ.toSignedMeasure.Integrable (fun x => u x) := by
    change Integrable _ _
    rw [Measure.variation_toSignedMeasure]
    exact u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hη : η.toSignedMeasure.Integrable (fun x => u x) := by
    change Integrable _ _
    rw [Measure.variation_toSignedMeasure]
    exact u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [VectorMeasure.integral_sub_vectorMeasure hμ hη, hpq u]
  have hflip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =
      (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
    ext
    simp
  rw [hflip, VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  let uc : C_c(K, ℝ) := CompactlySupportedContinuousMap.continuousMapEquiv u
  exact congrArg₂ (· - ·) (RealRMK.integral_rieszMeasure P uc).symm
    (RealRMK.integral_rieszMeasure Q uc).symm

/-- **The signed Riesz–Markov–Kakutani theorem.** On a compact Hausdorff space `K` with its
Borel σ-algebra, every continuous real linear functional `ℓ` on `C(K, ℝ)` is integration
against a unique finite signed Borel measure `ν` whose total variation is regular. -/
theorem signed_riesz_markov_kakutani {K : Type*} [TopologicalSpace K] [T2Space K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (ℓ : StrongDual ℝ C(K, ℝ)) :
    ∃! ν : SignedMeasure K, ν.totalVariation.Regular ∧
      ∀ u : C(K, ℝ), ℓ u = ∫ᵛ x, u x ∂•ν := by
  obtain ⟨ν, hνr, hν⟩ := signed_riesz_markov_kakutani_exists ℓ
  refine ⟨ν, ⟨hνr, hν⟩, ?_⟩
  rintro μ ⟨hμr, hμ⟩
  exact signed_measure_eq_of_integral_eq_of_regular μ ν hμr hνr
    (fun u => (hμ u).symm.trans (hν u))

end AnalysisBase.FunctionalAnalysis
