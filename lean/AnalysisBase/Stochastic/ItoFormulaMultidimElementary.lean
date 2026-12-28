/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoFormulaApprox
import AnalysisBase.Stochastic.ItoFormulaMultidimElementaryProcess
import AnalysisBase.Stochastic.ItoFormulaMultidimExactIncrements
import AnalysisBase.Stochastic.RefiningPartition

/-! # The general Itô formula for processes with elementary coefficients

Øksendal, *Stochastic Differential Equations*, proof of Theorem 4.2.1, for the `n`-dimensional Itô
process `X_i(s) = X₀_i + ∫_0^s u_i dr + ∑_l ∫_0^s v_il dB_l` whose drifts `u_i` and integrands
`v_il` are elementary processes (`elementaryItoProcessMultidim`). Along partitions of `[0, t]` that
contain the end points of the generators of every `v_il`, the `v_il` are constant on each cell and
the increments of `X` are exact:
`X_i(τ_{j+1}) - X_i(τ_j) = ∫_{τ_j}^{τ_{j+1}} u_i dr + ∑_l v_il(τ_j) (B_l(τ_{j+1}) - B_l(τ_j))`.
The formula then follows from `ae_eq_ito_formula_multidim_of_increments`. This is the
`n`-dimensional analogue of `AnalysisBase.Stochastic.ae_eq_ito_formula_of_elementary`.

## Main results

* `AnalysisBase.Stochastic.ae_eq_ito_formula_multidim_of_elementary`: the general Itô formula for
  an Itô process with elementary coefficients. -/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0}

/-- The indicator of `[a, b)` is constant on `[τ, τ')` when neither `a` nor `b` lies in
`(τ, τ')`. -/
private lemma indicator_Ico_eq_of_notMem_multidim {a b τ τ' s : ℝ≥0} (hs : s ∈ Set.Ico τ τ')
    (ha : a ∉ Set.Ioo τ τ') (hb : b ∉ Set.Ioo τ τ') :
    (Set.Ico a b).indicator (1 : ℝ≥0 → ℝ) s = (Set.Ico a b).indicator 1 τ := by
  simp only [Set.mem_Ioo, not_and_or, not_lt] at ha hb
  have hiff : s ∈ Set.Ico a b ↔ τ ∈ Set.Ico a b := by
    simp only [Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨ha.resolve_right fun h ↦ lt_irrefl _ ((h.trans h1).trans_lt hs.2),
        hs.1.trans_lt h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans hs.1, hb.elim (fun h ↦ absurd (h2.trans_le h) (lt_irrefl _))
        (fun h ↦ hs.2.trans_le h)⟩
  by_cases h : τ ∈ Set.Ico a b
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.2 h), Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.1 h)]

/-- An elementary process is bounded by `∑ |c| C`, with `C` a bound of `e`. -/
private lemma abs_sum_process_le_multidim (ψ : ElementaryGen ℱ S T →₀ ℝ) (s : ℝ≥0) (ω : Ω) :
    |ψ.sum fun γ c ↦ c * γ.process s ω| ≤ ∑ γ ∈ ψ.support, |ψ γ| * γ.bounded_e.choose := by
  unfold Finsupp.sum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  change |(Set.Ico γ.a γ.b).indicator (1 : ℝ≥0 → ℝ) s * γ.e ω| ≤ _
  rw [abs_mul]
  have h1 : |(Set.Ico γ.a γ.b).indicator (1 : ℝ≥0 → ℝ) s| ≤ 1 := by
    by_cases h : s ∈ Set.Ico γ.a γ.b
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  calc |(Set.Ico γ.a γ.b).indicator (1 : ℝ≥0 → ℝ) s| * |γ.e ω| ≤ 1 * γ.bounded_e.choose :=
        mul_le_mul h1 (γ.bounded_e.choose_spec ω) (abs_nonneg _) zero_le_one
    _ = γ.bounded_e.choose := one_mul _

/-- The path of an elementary process is integrable for a finite measure. -/
private lemma integrable_sum_process_multidim (φ : ElementaryGen ℱ S T →₀ ℝ) (ω : Ω)
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Integrable (fun r ↦ φ.sum fun γ c ↦ c * γ.process r ω) μ := by
  unfold Finsupp.sum
  refine integrable_finsetSum _ fun γ _ ↦ ?_
  change Integrable (fun r ↦ φ γ * ((Set.Ico γ.a γ.b).indicator 1 r * γ.e ω)) μ
  exact (((integrable_const (1 : ℝ)).indicator measurableSet_Ico).mul_const (γ.e ω)).const_mul _

/-- **The general Itô formula for elementary coefficients** (Øksendal, proof of Theorem 4.2.1): let
`B` be an `m`-dimensional Brownian motion for `ℱ`, jointly measurable and with almost every path
continuous, and let `X_i(s) = X₀_i + ∫_0^s u_i dr + ∑_l ∫_0^s v_il dB_l`, with `X₀` an
`ℱ 0`-measurable random vector in `ℝⁿ` and `u_i`, `v_il` the elementary processes of `φ i` and
`ψ i l` on `[0, t]`. If `g` is `C²` on `[0, ∞) × ℝⁿ` and vanishes for `‖x‖ ≥ R`, then almost surely
`g(t, X_t) = g(0, X₀) + ∫_0^t (∂ₜg + ∑ᵢ ∂ᵢg uᵢ + ½ ∑ᵢⱼ ∂ᵢⱼg ∑_l v_il v_jl)(s, X_s) ds
  + ∑_l ∫_0^t ∑ᵢ ∂ᵢg(s, X_s) v_il dB_l`. -/
theorem ae_eq_ito_formula_multidim_of_elementary {n m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {t : ℝ≥0} {X₀ : Ω → EuclideanSpace ℝ (Fin n)} (hX₀ : Measurable[ℱ 0] X₀)
    (φ : Fin n → (ElementaryGen ℱ 0 t →₀ ℝ)) (ψ : Fin n → Fin m → (ElementaryGen ℱ 0 t →₀ ℝ))
    {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))
    {R : ℝ} (hgR : ∀ s x, 0 ≤ s → R ≤ ‖x‖ → g s x = 0) :
    (fun ω ↦ g t (elementaryItoProcessMultidim B X₀ φ ψ t ω)) =ᵐ[P] fun ω ↦ g 0 (X₀ ω) +
      ∫ s, (derivWithin (fun r ↦ g r (elementaryItoProcessMultidim B X₀ φ ψ s ω)) (Set.Ici 0) s +
        ∑ i, fderiv ℝ (g s) (elementaryItoProcessMultidim B X₀ φ ψ s ω)
            (EuclideanSpace.single i 1) * ((φ i).sum fun γ c ↦ c * γ.process s ω) +
        (∑ i, ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ (g s) z (EuclideanSpace.single i 1))
            (elementaryItoProcessMultidim B X₀ φ ψ s ω) (EuclideanSpace.single j 1) *
          ∑ l, ((ψ i l).sum fun γ c ↦ c * γ.process s ω) *
            ((ψ j l).sum fun γ c ↦ c * γ.process s ω)) / 2) ∂(timeVolume 0 t) +
      ∑ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ ∑ i, fderiv ℝ (g s) (elementaryItoProcessMultidim B X₀ φ ψ s ω)
          (EuclideanSpace.single i 1) * ((ψ i l).sum fun γ c ↦ c * γ.process s ω)) ω := by
  classical
  obtain ⟨K, τ, hτ, hτ0, hτK, hmesh, hF⟩ := exists_partitions_refining t
    (Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun l ↦
      (ψ i l).support.image (·.a) ∪ (ψ i l).support.image (·.b))
  -- no end point of a generator of a `ψ i l` lies inside a cell of the partitions
  have hcell : ∀ N, ∀ j < K N, ∀ i l, ∀ γ ∈ (ψ i l).support,
      γ.a ∉ Set.Ioo (τ N j) (τ N (j + 1)) ∧ γ.b ∉ Set.Ioo (τ N j) (τ N (j + 1)) := by
    have key : ∀ N j x, x ∈ (Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun l ↦
        (ψ i l).support.image (·.a) ∪ (ψ i l).support.image (·.b)) → x ≤ t →
        x ∉ Set.Ioo (τ N j) (τ N (j + 1)) := by
      intro N j x hx hxt hmem
      obtain ⟨k, -, hk⟩ := hF N x hx hxt
      subst hk
      have h1 : j < k := by
        by_contra h
        exact absurd hmem.1 (not_lt.2 (hτ N (not_lt.1 h)))
      have h2 : k < j + 1 := by
        by_contra h
        exact absurd hmem.2 (not_lt.2 (hτ N (not_lt.1 h)))
      omega
    intro N j _ i l γ hγ
    have hmem : ∀ x, x ∈ (ψ i l).support.image (·.a) ∪ (ψ i l).support.image (·.b) →
        x ∈ (Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun l ↦
          (ψ i l).support.image (·.a) ∪ (ψ i l).support.image (·.b)) := fun x hx ↦
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hx⟩⟩
    exact ⟨key N j _ (hmem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hγ)))
        (γ.a_le_b.trans γ.b_le),
      key N j _ (hmem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hγ))) γ.b_le⟩
  -- the integrands are constant on each cell
  have hvτ : ∀ N, ∀ j < K N, ∀ s ∈ Set.Ico (τ N j) (τ N (j + 1)), ∀ i l,
      (fun s ω ↦ (ψ i l).sum fun γ c ↦ c * γ.process s ω) s =
        (fun s ω ↦ (ψ i l).sum fun γ c ↦ c * γ.process s ω) (τ N j) := by
    intro N j hj s hs i l
    funext ω
    simp only [Finsupp.sum, ElementaryGen.process]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [indicator_Ico_eq_of_notMem_multidim hs (hcell N j hj i l γ hγ).1
      (hcell N j hj i l γ hγ).2]
  -- a common bound of the integrands
  have hvM : ∀ i l s ω, |(ψ i l).sum fun γ c ↦ c * γ.process s ω| ≤
      ∑ i, ∑ l, |∑ γ ∈ (ψ i l).support, |ψ i l γ| * γ.bounded_e.choose| := by
    intro i l s ω
    refine (abs_sum_process_le_multidim (ψ i l) s ω).trans ((le_abs_self _).trans ?_)
    refine (Finset.single_le_sum
      (f := fun l ↦ |∑ γ ∈ (ψ i l).support, |ψ i l γ| * γ.bounded_e.choose|)
      (fun l _ ↦ abs_nonneg _) (Finset.mem_univ l)).trans ?_
    exact Finset.single_le_sum
      (f := fun i ↦ ∑ l, |∑ γ ∈ (ψ i l).support, |ψ i l γ| * γ.bounded_e.choose|)
      (fun i _ ↦ Finset.sum_nonneg fun l _ ↦ abs_nonneg _) (Finset.mem_univ i)
  -- the increments are exact along the partitions
  have hΔ : ∀ᵐ ω ∂P, ∀ N, ∀ j < K N, ∀ i,
      elementaryItoProcessMultidim B X₀ φ ψ (τ N (j + 1)) ω i -
        elementaryItoProcessMultidim B X₀ φ ψ (τ N j) ω i =
      ∫ s, ((φ i).sum fun γ c ↦ c * γ.process s ω) ∂(timeVolume (τ N j) (τ N (j + 1))) +
        ∑ l, ((ψ i l).sum fun γ c ↦ c * γ.process (τ N j) ω) *
          (B (τ N (j + 1)) ω l - B (τ N j) ω l) := by
    refine Eventually.of_forall fun ω N j hj i ↦ ?_
    rw [elementaryItoProcessMultidim_sub (hτ N (Nat.le_add_right j 1))]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact elementaryIntegralProcess_sub_of_notMem (fun s ω ↦ B s ω l) (ψ i l)
      (hτ N (Nat.le_add_right j 1)) (hcell N j hj i l) ω
  have hmain := ae_eq_ito_formula_multidim_of_increments hB hBc hτ hτ0 hτK hmesh
    (X := elementaryItoProcessMultidim B X₀ φ ψ)
    (u := fun i s ω ↦ (φ i).sum fun γ c ↦ c * γ.process s ω)
    (v := fun i l s ω ↦ (ψ i l).sum fun γ c ↦ c * γ.process s ω)
    (measurable_elementaryItoProcessMultidim (hX₀.mono (ℱ.le 0) le_rfl) hBm φ ψ)
    (adapted_elementaryItoProcessMultidim hX₀ hB.adapted φ ψ)
    (hBc.mono fun ω hω ↦ continuous_elementaryItoProcessMultidim X₀ φ ψ hω)
    (fun i ↦ measurable_uncurry_sum_process (φ i))
    (Eventually.of_forall fun ω i ↦ (integrable_sum_process_multidim (φ i) ω _).2)
    (fun i l ↦ measurable_uncurry_sum_process (ψ i l))
    (fun i l ↦ (sum_process_mem_itoClassW (P := P) (ψ i l) 0 t).2.1)
    hvM hvτ hΔ hg hgR
  filter_upwards [hmain] with ω hω
  rw [hω, elementaryItoProcessMultidim_zero]

end AnalysisBase.Stochastic
