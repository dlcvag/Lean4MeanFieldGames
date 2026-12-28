/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.CoareaPiece

/-!
# The coarea formula, Case 1: `A ⊆ {Jf > 0}`

Evans and Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
proof of Theorem 3.10, Case 1 (pp. 135 to 137), for all `(N, m)` with `N = m + k`.

The proof follows the book. Step 2 covers `A` by the sets `A_σ` where `P_σ` is injective on
`ker Df` (`exists_embedding_injOn_ker`; the book's `Λ(n, n-m)`, with embeddings instead of strictly
increasing maps), step 3 applies Lemma 3.6 to `h_σ = (f, P_σ)` for `t > 1`
(`exists_goodSelfPieces`), steps 4 and 5 are `CoareaPiece` (`piece_bounds`), and the pieces are
summed (`lintegral_slice_iUnion`, `lintegral_iUnion`) and `t → 1⁺`.

Departures from the book. (1) `A` is assumed measurable (Borel up to null sets is reduced to in
`Coarea`), and differentiable with `[[Df]] > 0` at every point of `A` (the book's Step 1).
(2) The rank-nullity argument for `A = ⋃ A_σ` is in `exists_embedding_injOn_ker`. (3) The density
point argument of Claim #1 is `CoareaDensity` (a gap in the printed proof).
-/

set_option linter.unusedSectionVars false

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set Filter Topology
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- If `a ≤ tⁿ b` and `b ≤ tⁿ a` for all `t > 1`, then `a = b`. -/
theorem ennreal_eq_of_forall_le_pow_mul {a b : ℝ≥0∞} (n : ℕ)
    (h : ∀ t : ℝ≥0, 1 < t → a ≤ (t : ℝ≥0∞) ^ n * b ∧ b ≤ (t : ℝ≥0∞) ^ n * a) : a = b := by
  have hlim : ∀ c : ℝ≥0∞, Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ n * c) (𝓝[>] 1) (𝓝 c) := by
    intro c
    have h1 : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ n) (𝓝 1) (𝓝 1) := by
      have := ((ENNReal.continuous_pow n).comp ENNReal.continuous_coe).tendsto (1 : ℝ≥0)
      convert this using 2 <;> simp
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero) (b := c)
    rw [one_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine le_antisymm ?_ ?_
  · exact ge_of_tendsto (hlim b) (by
      filter_upwards [eventually_mem_nhdsWithin (s := Ioi (1 : ℝ≥0)) (a := 1)] with t ht
      exact (h t ht).1)
  · exact ge_of_tendsto (hlim a) (by
      filter_upwards [eventually_mem_nhdsWithin (s := Ioi (1 : ℝ≥0)) (a := 1)] with t ht
      exact (h t ht).2)

section Case1

variable {m k : ℕ} {f : 𝔼(m + k) → 𝔼 m} {K : ℝ≥0}

/-- The set `B_σ` where `h_σ` is differentiable with positive Jacobian is covered up to a null set
by the pieces of Lemma 3.6, and for a measurable `B ⊆ B_σ` the two comparisons of one piece add up
(steps 3 to 5 of the book). -/
theorem piece_sigma (hf : LipschitzWith K f) (σ : Fin k ↪ Fin (m + k)) {t : ℝ≥0} (ht : 1 < t)
    {B : Set 𝔼(m + k)} (hB : MeasurableSet B)
    (hBσ : ∀ x ∈ B, DifferentiableAt ℝ (hmap σ f) x ∧
      0 < (fderiv ℝ (hmap σ f) x : 𝔼(m + k) →ₗ[ℝ] 𝔼(m + k)).normDet) :
    ∫⁻ y : 𝔼 m, μHE[k] (B ∩ f ⁻¹' {y}) ≤
        (t : ℝ≥0∞) ^ (2 * (m + k)) *
          ∫⁻ x in B, ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m)) ∧
      ∫⁻ x in B, ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m)) ≤
        (t : ℝ≥0∞) ^ (2 * (m + k)) * ∫⁻ y : 𝔼 m, μHE[k] (B ∩ f ⁻¹' {y}) := by
  obtain ⟨D, S, hDm, hDd, hnull, hgood⟩ :=
    exists_goodSelfPieces (lipschitzWith_hmap σ hf) ht
  set G : ℕ → Set 𝔼(m + k) := fun i => B ∩ D i with hG
  have hGm : ∀ i, MeasurableSet (G i) := fun i => hB.inter (hDm i)
  have hGd : Pairwise (Function.onFun Disjoint G) := fun i j hij =>
    (hDd hij).mono inter_subset_right inter_subset_right
  have hae : (⋃ i, G i) =ᵐ[volume] B := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have h0 : (⋃ i, G i) \ B = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => hx.2 ?_
        obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1
        exact hi.1
      rw [h0]
      exact measure_empty
    · refine measure_mono_null (fun x hx => ?_) hnull
      refine ⟨hBσ x hx.1, fun hmem => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
      exact hx.2 (mem_iUnion.2 ⟨i, hx.1, hi⟩)
  have hI : ∫⁻ y : 𝔼 m, μHE[k] (B ∩ f ⁻¹' {y}) = ∑' i, ∫⁻ y : 𝔼 m, μHE[k] (G i ∩ f ⁻¹' {y}) := by
    have := lintegral_slice_congr_ae (n := m + k) (m := m) (Nat.le_add_right m k) hf hae.symm
    rw [Nat.add_sub_cancel_left] at this
    have h2 := lintegral_slice_iUnion (Nat.le_add_right m k) hf hGm hGd
    rw [Nat.add_sub_cancel_left] at h2
    rw [this, h2]
  have hΨ : ∫⁻ x in B, ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m)) =
      ∑' i, ∫⁻ x in G i, ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m)) := by
    rw [← lintegral_iUnion hGm hGd, setLIntegral_congr hae.symm]
  have hpc : ∀ i, _ := fun i => piece_bounds hf (hgood i) ht.le inter_subset_right (hGm i)
  rw [hI, hΨ]
  constructor
  · rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun i => (hpc i).1
  · rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun i => (hpc i).2

/-- **The coarea formula, Case 1** (Evans–Gariepy, proof of Theorem 3.10, pp. 135 to 137): for
`f : ℝ^{m+k} → ℝ^m` Lipschitz and a measurable set `A` at each point of which `f` is differentiable
with `[[Df]] > 0`, `∫_A Jf = ∫ H^k(A ∩ f⁻¹{y}) dy`. -/
theorem coarea_case1 (hf : LipschitzWith K f) {A : Set 𝔼(m + k)} (hA : MeasurableSet A)
    (hAd : ∀ x ∈ A, DifferentiableAt ℝ f x ∧
      0 < jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m)) :
    ∫⁻ x in A, ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m)) =
      ∫⁻ y : 𝔼 m, μHE[k] (A ∩ f ⁻¹' {y}) := by
  classical
  let Bσ : (Fin k ↪ Fin (m + k)) → Set 𝔼(m + k) := fun σ =>
    A ∩ {x | DifferentiableAt ℝ (hmap σ f) x ∧
      0 < (fderiv ℝ (hmap σ f) x : 𝔼(m + k) →ₗ[ℝ] 𝔼(m + k)).normDet}
  have hBm : ∀ σ, MeasurableSet (Bσ σ) := fun σ =>
    hA.inter (measurableSet_differentiable_normDet_pos (hmap σ f))
  have hcover : A ⊆ ⋃ σ, Bσ σ := by
    intro x hx
    obtain ⟨hdiff, hpos⟩ := hAd x hx
    obtain ⟨σ, hσ⟩ := exists_embedding_injOn_ker (surjective_of_jacGE_pos hpos)
    have hinj : Function.Injective (fderiv ℝ (hmap σ f) x) :=
      (injective_fderiv_hmap_iff σ hdiff).2 fun v hv0 hv1 => hσ v (by simpa using hv0) hv1
    refine mem_iUnion.2 ⟨σ, hx, differentiableAt_hmap σ hdiff, ?_⟩
    have hne : (fderiv ℝ (hmap σ f) x : 𝔼(m + k) →ₗ[ℝ] 𝔼(m + k)).normDet ≠ 0 :=
      ((LinearMap.normDet_ne_zero_tfae
        (fderiv ℝ (hmap σ f) x : 𝔼(m + k) →ₗ[ℝ] 𝔼(m + k))).out 5 1).1 hinj
    exact lt_of_le_of_ne (LinearMap.normDet_nonneg _) hne.symm
  rcases isEmpty_or_nonempty (Fin k ↪ Fin (m + k)) with hι | hι
  · have : A = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨σ, _⟩ := mem_iUnion.1 (hcover hx)
      exact hι.false σ
    subst this
    simp
  · obtain ⟨e, he⟩ := exists_surjective_nat (Fin k ↪ Fin (m + k))
    set Dd : ℕ → Set 𝔼(m + k) := disjointed fun i => Bσ (e i) with hDd
    have hDm : ∀ i, MeasurableSet (Dd i) := MeasurableSet.disjointed fun i => hBm (e i)
    have hDdisj : Pairwise (Function.onFun Disjoint Dd) := disjoint_disjointed _
    have hDsub : ∀ i, Dd i ⊆ Bσ (e i) := fun i => disjointed_subset _ i
    have hDunion : ⋃ i, Dd i = A := by
      rw [hDd, iUnion_disjointed]
      refine subset_antisymm (iUnion_subset fun i => inter_subset_left) fun x hx => ?_
      obtain ⟨σ, hσ⟩ := mem_iUnion.1 (hcover hx)
      obtain ⟨i, rfl⟩ := he σ
      exact mem_iUnion.2 ⟨i, hσ⟩
    have hI : ∫⁻ y : 𝔼 m, μHE[k] (A ∩ f ⁻¹' {y}) =
        ∑' i, ∫⁻ y : 𝔼 m, μHE[k] (Dd i ∩ f ⁻¹' {y}) := by
      have h2 := lintegral_slice_iUnion (Nat.le_add_right m k) hf hDm hDdisj
      rw [Nat.add_sub_cancel_left, hDunion] at h2
      exact h2
    have hΨ : ∫⁻ x in A, ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m)) =
        ∑' i, ∫⁻ x in Dd i, ENNReal.ofReal (jacGE (fderiv ℝ f x : 𝔼(m + k) →ₗ[ℝ] 𝔼 m)) := by
      rw [← lintegral_iUnion hDm hDdisj, hDunion]
    refine ennreal_eq_of_forall_le_pow_mul (2 * (m + k)) fun t ht => ?_
    have hp := fun i => piece_sigma hf (e i) ht (hDm i) (fun x hx => (hDsub i hx).2)
    rw [hI, hΨ]
    constructor
    · rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun i => (hp i).2
    · rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun i => (hp i).1

end Case1

end AnalysisBase.GeometricMeasure
