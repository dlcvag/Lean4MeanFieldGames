/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Holder.ParabolicSmoothMul
import AnalysisBase.Sobolev.OpenWeakCalculus
import PDEBase.Elliptic.StaticViscousBernstein

/-!
# Testing the static adjoint equation on the whole space

For Tran's equation `eq: sig-ep convex` and Lemma 1.48, `chapter1-HJ.tex`, lines 2431–2464,
we transfer the derivatives to compactly supported tests. Multiplication by smooth cutoffs
then gives the same identity for bounded tests with bounded first and second derivatives.
Only the density itself needs to be integrable. The constant test recovers its mass.
-/

set_option autoImplicit false

open Filter Topology Metric MeasureTheory
open AnalysisBase.Sobolev.OpenWeak PDEBase.Parabolic PDEBase.Elliptic

noncomputable section

namespace PDEBase.HamiltonJacobi

variable {n : ℕ} {b : Eucl n → Eucl n} {σ q φ : Eucl n → ℝ} {ε : ℝ}

private theorem adjoint_dir_contDiff (hφ : ContDiff ℝ 2 φ) (v : Eucl n) :
    ContDiff ℝ 1 (fun x => fderiv ℝ φ x v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hφ.fderiv_right (by norm_num))

private theorem adjoint_dir_continuous (hφ : ContDiff ℝ 1 φ) (v : Eucl n) :
    Continuous (fun x => fderiv ℝ φ x v) :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Compactly supported testing of `eq: sig-ep convex` (Tran, lines 2431–2435, 2463–2464).
Two integrations by parts transfer the Laplacian, and one transfers the divergence. -/
theorem static_adjoint_pairing_compact (hb : ContDiff ℝ 1 b) (hσ : ContDiff ℝ 2 σ)
    (heq : ∀ x, σ x - ∑ i : Fin n, fderiv ℝ (fun z => σ z * b z i) x
      (EuclideanSpace.single i 1) - ε * sbLap σ x = q x)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ x, (φ x + fderiv ℝ φ x (b x) - ε * sbLap φ x) * σ x) = ∫ x, φ x * q x := by
  let e (i : Fin n) : Eucl n := EuclideanSpace.single i 1
  let F (i : Fin n) (x : Eucl n) := σ x * b x i
  have hσ₁ : ContDiff ℝ 1 σ := hσ.of_le (by norm_num)
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hF (i : Fin n) : ContDiff ℝ 1 (F i) :=
    hσ₁.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hb)
  let A (i : Fin n) (x : Eucl n) := F i x * fderiv ℝ φ x (e i)
  let B (i : Fin n) (x : Eucl n) := fderiv ℝ (F i) x (e i) * φ x
  let C (i : Fin n) (x : Eucl n) := σ x * fderiv ℝ (fun z => fderiv ℝ φ z (e i)) x (e i)
  let D (i : Fin n) (x : Eucl n) := fderiv ℝ (fun z => fderiv ℝ σ z (e i)) x (e i) * φ x
  have hA (i : Fin n) : Integrable (A i) :=
    ((hF i).continuous.mul (adjoint_dir_continuous hφ₁ (e i))).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (e i)).mul_left
  have hB (i : Fin n) : Integrable (B i) :=
    ((adjoint_dir_continuous (hF i) (e i)).mul hφ.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  have hC (i : Fin n) : Integrable (C i) :=
    (hσ.continuous.mul (adjoint_dir_continuous (adjoint_dir_contDiff hφ (e i))
      (e i))).integrable_of_hasCompactSupport
        ((hc.fderiv_apply ℝ (e i)).fderiv_apply ℝ (e i)).mul_left
  have hD (i : Fin n) : Integrable (D i) :=
    ((adjoint_dir_continuous (adjoint_dir_contDiff hσ (e i)) (e i)).mul
      hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hAB (i : Fin n) : (∫ x, A i x) = -∫ x, B i x :=
    integral_mul_fderiv_of_contDiff (hF i) hφ₁ hc (e i)
  have hCD (i : Fin n) : (∫ x, C i x) = ∫ x, D i x := by
    have h₁ := integral_mul_fderiv_of_contDiff (μ := volume) hσ₁
      (adjoint_dir_contDiff hφ (e i)) (hc.fderiv_apply ℝ (e i)) (e i)
    have h₂ := integral_mul_fderiv_of_contDiff (μ := volume)
      (adjoint_dir_contDiff hσ (e i)) hφ₁ hc (e i)
    rw [h₂, neg_neg] at h₁
    exact h₁
  have hl : (fun x => (φ x + fderiv ℝ φ x (b x) - ε * sbLap φ x) * σ x) =
      fun x => σ x * φ x + (∑ i, A i x) - ε * ∑ i, C i x := by
    funext x
    have hbx : b x = ∑ i, b x i • e i := by
      ext j
      simp [e, EuclideanSpace.single, Pi.single_apply]
    have hAx : ∑ i, A i x = σ x * fderiv ℝ φ x (b x) := by
      conv_rhs => rw [hbx, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [A, F, mul_assoc]
    have hCx : ∑ i, C i x = σ x * sbLap φ x := by
      simp only [C, e, fderiv_fderiv_apply hφ, sbLap, Finset.mul_sum]
    rw [hAx, hCx]
    ring
  have hr : (fun x => φ x * q x) =
      fun x => σ x * φ x - (∑ i, B i x) - ε * ∑ i, D i x := by
    funext x
    rw [← heq x]
    simp only [B, D, F, e, sbLap, fderiv_fderiv_apply hσ, ← Finset.sum_mul]
    ring
  have h0 : Integrable (fun x => σ x * φ x) :=
    (hσ.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hAs := integrable_finsetSum Finset.univ fun i _ => hA i
  have hBs := integrable_finsetSum Finset.univ fun i _ => hB i
  have hCs := integrable_finsetSum Finset.univ fun i _ => hC i
  have hDs := integrable_finsetSum Finset.univ fun i _ => hD i
  have hp : Integrable (fun x => σ x * φ x + ∑ i, A i x) := h0.add hAs
  have hm : Integrable (fun x => σ x * φ x - ∑ i, B i x) := h0.sub hBs
  rw [hl, hr, integral_sub hp (hCs.const_mul ε),
    integral_sub hm (hDs.const_mul ε), integral_add h0 hAs, integral_sub h0 hBs,
    integral_const_mul, integral_const_mul, integral_finsetSum _ (fun i _ => hA i),
    integral_finsetSum _ (fun i _ => hB i), integral_finsetSum _ (fun i _ => hC i),
    integral_finsetSum _ (fun i _ => hD i)]
  simp only [hAB, hCD, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem adjoint_cutoff_tests (hφ : ContDiff ℝ 2 φ)
    (hφB : ∃ B, ∀ x, |φ x| ≤ B) (hD : ∃ B, ∀ x, ‖fderiv ℝ φ x‖ ≤ B)
    (hDD : ∃ B, ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ B) :
    ∃ (ψ : ℕ → Eucl n → ℝ) (L : ℕ → ℝ),
      (∀ k, ContDiff ℝ 2 (ψ k)) ∧ (∀ k, HasCompactSupport (ψ k)) ∧
      (∀ x, ∀ᶠ k in atTop, ψ k =ᶠ[𝓝 x] φ) ∧
      ∀ (j : ℕ), j ≤ 2 → ∀ k x, ‖iteratedFDeriv ℝ j (ψ k) x‖ ≤ L j := by
  obtain ⟨P₀, h₀⟩ := hφB
  obtain ⟨P₁, h₁⟩ := hD
  obtain ⟨P₂, h₂⟩ := hDD
  let P := max P₀ (max P₁ P₂)
  have hP (j : ℕ) (hj : j ≤ 2) (x : Eucl n) : ‖iteratedFDeriv ℝ j φ x‖ ≤ P := by
    interval_cases j
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (h₀ x).trans (le_max_left _ _)
    · rw [norm_iteratedFDeriv_one]
      exact (h₁ x).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
      exact (h₂ x).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨M, hM, hcut⟩ := AnalysisBase.Holder.exists_contDiff_cutoff_bounds
    (Eucl n) (rIn := 1) (rOut := 2) zero_lt_one one_lt_two 2
  choose η hη _ hηin hηout hηbd using
    (fun k : ℕ => hcut 0 (r := k + 1) (by positivity))
  let L (j : ℕ) := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M * P
  have hη₂ (k : ℕ) : ContDiff ℝ 2 (η k) := (hη k).of_le (by simp)
  refine ⟨fun k x => η k x * φ x, L, fun k => (hη₂ k).mul hφ, ?_, ?_, ?_⟩
  · intro k
    have hc : HasCompactSupport (η k) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Eucl n) (2 * (k + 1))) ?_
      intro x hx
      rw [mem_closedBall, dist_eq_norm]
      exact le_of_not_gt fun h => hx (hηout k x h.le)
    exact hc.mul_right
  · intro x
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖] with k hk
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hk)] with z hz
    have he : η k z = 1 := hηin k z (by
      rw [sub_zero, one_mul]
      exact le_trans (le_of_lt hz) (le_add_of_nonneg_right zero_le_one))
    simp [he]
  · intro j hj k x
    refine (norm_iteratedFDeriv_mul_le (hη₂ k) hφ x (n := j) (by exact_mod_cast hj)).trans ?_
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hb : ‖iteratedFDeriv ℝ i (η k) x‖ ≤ M := by
      refine (hηbd k i (hi'.trans hj) x).trans (mul_le_of_le_one_right hM ?_)
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by simp))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity))
      (hP _ (Nat.sub_le _ _ |>.trans hj) x) (norm_nonneg _) (by positivity)

private theorem adjoint_tendsto_weighted {g f : Eucl n → ℝ} {F : ℕ → Eucl n → ℝ}
    {μ : Measure (Eucl n)} (hg : Integrable g μ) (hf : Continuous f) (hF : ∀ k, Continuous (F k))
    {M : ℝ} (hM : ∀ k x, ‖F k x‖ ≤ M) (he : ∀ x, ∀ᶠ k in atTop, F k x = f x) :
    Integrable (fun x => f x * g x) μ ∧
      Tendsto (fun k => ∫ x, F k x * g x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  have hdom (k : ℕ) (x : Eucl n) : ‖F k x * g x‖ ≤ M * ‖g x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM k x) (norm_nonneg _)
  refine ⟨(hg.norm.const_mul M).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_), ?_⟩
  · obtain ⟨k, hk⟩ := (he x).exists
    rw [← hk]
    exact hdom k x
  · refine tendsto_integral_of_dominated_convergence (fun x => M * ‖g x‖)
      (fun k => (hF k).aestronglyMeasurable.mul hg.aestronglyMeasurable) (hg.norm.const_mul M)
      (fun k => ae_of_all _ (hdom k)) (ae_of_all _ fun x => ?_)
    exact tendsto_const_nhds.congr' ((he x).mono fun _ h => congrArg (· * g x) h.symm)

/-- Extending compact testing to bounded tests for Tran's `eq: sig-ep convex`
(lines 2431–2464). Taking the weight to be one covers finite measure solutions as well. -/
theorem static_adjoint_pairing_of_compact {μ : Measure (Eucl n)}
    (hb : Continuous b) (hbB : ∃ B, ∀ x, ‖b x‖ ≤ B)
    (hσi : Integrable σ μ) (hq : Integrable q)
    (hweak : ∀ ψ : Eucl n → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      (∫ x, (ψ x + fderiv ℝ ψ x (b x) - ε * sbLap ψ x) * σ x ∂μ) = ∫ x, ψ x * q x)
    (hφ : ContDiff ℝ 2 φ) (hφB : ∃ B, ∀ x, |φ x| ≤ B)
    (hD : ∃ B, ∀ x, ‖fderiv ℝ φ x‖ ≤ B) (hDD : ∃ B, ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ B) :
    Integrable (fun x => (φ x + fderiv ℝ φ x (b x) - ε * sbLap φ x) * σ x) μ ∧
      (∫ x, (φ x + fderiv ℝ φ x (b x) - ε * sbLap φ x) * σ x ∂μ) = ∫ x, φ x * q x := by
  obtain ⟨B, hB⟩ := hbB
  obtain ⟨ψ, L, hψ, hc, hloc, hL⟩ := adjoint_cutoff_tests hφ hφB hD hDD
  let T (f : Eucl n → ℝ) (x : Eucl n) := f x + fderiv ℝ f x (b x) - ε * sbLap f x
  have hTc {f : Eucl n → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (T f) := by
    have hd := hf.continuous_fderiv (by norm_num)
    have hdd := (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
    have hl : Continuous (sbLap f) := by
      unfold sbLap
      exact continuous_finsetSum _ fun i _ =>
        (hdd.clm_apply continuous_const).clm_apply continuous_const
    exact (hf.continuous.add (hd.clm_apply hb)).sub (continuous_const.mul hl)
  have h0 (k : ℕ) (x : Eucl n) : ‖ψ k x‖ ≤ L 0 := by
    simpa only [norm_iteratedFDeriv_zero] using hL 0 (by decide) k x
  have hT (k : ℕ) (x : Eucl n) : ‖T (ψ k) x‖ ≤ L 0 + L 1 * B + ‖ε‖ * (n * L 2) := by
    have h1 : ‖fderiv ℝ (ψ k) x‖ ≤ L 1 := by
      simpa only [norm_iteratedFDeriv_one] using hL 1 (by decide) k x
    have h2 : ‖fderiv ℝ (fderiv ℝ (ψ k)) x‖ ≤ L 2 := by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
      exact hL 2 le_rfl k x
    have ht : ‖sbLap (ψ k) x‖ ≤ n * L 2 := by
      unfold sbLap
      refine (norm_sum_le _ _).trans ?_
      have hv (i : Fin n) : ‖fderiv ℝ (fderiv ℝ (ψ k)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ ≤ L 2 := by
        refine le_trans ?_ h2
        simpa using (fderiv ℝ (fderiv ℝ (ψ k)) x).le_opNorm₂
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
      exact (Finset.sum_le_sum fun i _ => hv i).trans (by simp)
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (h0 k x) ?_)) ?_)
    · exact ((fderiv ℝ (ψ k) x).le_opNorm (b x)).trans
        (mul_le_mul h1 (hB x) (norm_nonneg _) ((norm_nonneg _).trans h1))
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  have hTe (x : Eucl n) : ∀ᶠ k in atTop, T (ψ k) x = T φ x := by
    filter_upwards [hloc x] with k hk
    have hfd : fderiv ℝ (ψ k) =ᶠ[𝓝 x] fderiv ℝ φ := hk.fderiv
    simp only [T, sbLap, hk.eq_of_nhds, hfd.eq_of_nhds, hfd.fderiv_eq]
  obtain ⟨hi, hlim⟩ := adjoint_tendsto_weighted (F := fun k => T (ψ k)) hσi
    (hTc hφ) (fun k => hTc (hψ k)) hT hTe
  have hlim' := (adjoint_tendsto_weighted (F := ψ) hq hφ.continuous
    (fun k => (hψ k).continuous) h0 (fun x => (hloc x).mono fun _ h => h.eq_of_nhds)).2
  refine ⟨hi, tendsto_nhds_unique (hlim.congr ?_) hlim'⟩
  exact fun k => hweak (ψ k) (hψ k) (hc k)

/-- Testing `eq: sig-ep convex` on the whole space (Tran, Lemma 1.48, lines 2431–2464).
For a bounded drift and a bounded test with two bounded derivatives, an integrable classical
density suffices. No global bound on either derivative of the density is assumed. -/
theorem static_adjoint_pairing (hb : ContDiff ℝ 1 b) (hbB : ∃ B, ∀ x, ‖b x‖ ≤ B)
    (hσ : ContDiff ℝ 2 σ) (hσi : Integrable σ) (hq : Integrable q)
    (heq : ∀ x, σ x - ∑ i : Fin n, fderiv ℝ (fun z => σ z * b z i) x
      (EuclideanSpace.single i 1) - ε * sbLap σ x = q x)
    (hφ : ContDiff ℝ 2 φ) (hφB : ∃ B, ∀ x, |φ x| ≤ B)
    (hD : ∃ B, ∀ x, ‖fderiv ℝ φ x‖ ≤ B) (hDD : ∃ B, ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ B) :
    Integrable (fun x => (φ x + fderiv ℝ φ x (b x) - ε * sbLap φ x) * σ x) ∧
      (∫ x, (φ x + fderiv ℝ φ x (b x) - ε * sbLap φ x) * σ x) = ∫ x, φ x * q x := by
  exact static_adjoint_pairing_of_compact hb.continuous hbB hσi hq
    (fun _ => static_adjoint_pairing_compact hb hσ heq) hφ hφB hD hDD

/-- The mass assertion for Tran's `eq: sig-ep convex` (lines 2431–2440) follows by testing
against the constant one. Nonnegativity of the density is unnecessary for this identity. -/
theorem static_adjoint_mass (hb : ContDiff ℝ 1 b) (hbB : ∃ B, ∀ x, ‖b x‖ ≤ B)
    (hσ : ContDiff ℝ 2 σ) (hσi : Integrable σ) (hq : Integrable q)
    (heq : ∀ x, σ x - ∑ i : Fin n, fderiv ℝ (fun z => σ z * b z i) x
      (EuclideanSpace.single i 1) - ε * sbLap σ x = q x)
    (hm : ∫ x, q x = 1) : ∫ x, σ x = 1 := by
  have h := (static_adjoint_pairing (φ := fun _ => 1) hb hbB hσ hσi hq heq contDiff_const
    ⟨1, by simp⟩ ⟨0, by simp⟩ ⟨0, by simp⟩).2
  simpa [sbLap, hm] using h

end PDEBase.HamiltonJacobi

end
