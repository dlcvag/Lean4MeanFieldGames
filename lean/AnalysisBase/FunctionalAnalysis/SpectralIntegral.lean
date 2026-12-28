/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.SpectralRiemannStieltjesSums

/-!
# Spectral integrals of bounded self-adjoint operators

Following Friedman, *Foundations of Modern Analysis* (Dover 1982), Section 6.7 (pp. 226–231),
for bounded linear operators on a Hilbert space `H` over `𝕜` (`ℝ` or `ℂ`, expressed via
`RCLike 𝕜`):

* `TaggedPartition`, `riemannStieltjesSum`, `scalarRiemannStieltjesSum`: tagged partitions of a
  compact interval `[a, b]` and the corresponding operator and scalar Riemann–Stieltjes sums.
* `exists_tendsto_riemannStieltjesSum`, `spectralIntegral_indep_extension_and_eps`: Lemma 6.7.1
  (pp. 226–227), convergence in operator norm of `∑ f(μ_k) (E(λ_k) - E(λ_{k-1}))` as the mesh
  tends to `0`, independently of the tags `μ_k`, the endpoint extension `ε > 0`, and the continuous
  extension of `f` beyond `[m, M]`.
* `spectralIntegral`: the resulting operator Riemann–Stieltjes integral `∫_m^{M+ε} f(λ) dE_λ`.
* `selfAdjoint_eq_spectralIntegral_id`, `spectral_theorem_existence`: Theorem 6.7.2 (pp. 227–230),
  the representation `A = ∫_m^{M+ε} λ dE_λ` and full existence statement of the spectral theorem.
* `aeval_eq_spectralIntegral_poly`: Lemma 6.7.3 (p. 230), `p(A) = ∫_m^{M+ε} p(λ) dE_λ` for every
  polynomial `p`.
* `inner_aeval_eq_tendsto_scalarRiemannStieltjesSum`: Corollary 6.7.4 (p. 230),
  `⟪p(A) x, x⟫ = ∫_m^{M+ε} p(λ) d⟪E_λ x, x⟫` (and the sesquilinear `(x, y)` form
  `inner_aeval_pair_eq_tendsto_scalarRiemannStieltjesSum`).

The tagged partitions and Riemann–Stieltjes sums are in
`AnalysisBase.FunctionalAnalysis.SpectralRiemannStieltjesSums`, split from this file.
-/

open scoped InnerProductSpace Topology
open Filter Set Polynomial

namespace AnalysisBase.FunctionalAnalysis

/-! ## 2. Lemma 6.7.1 (Friedman, pp. 226–227) and `spectralIntegral` -/

/-- **Friedman, Lemma 6.7.1 (pp. 226–227), convergence**:
For any spectral family `E : SpectralFamily 𝕜 H m M` (`m ≤ M`), `ε > 0`, and function `f : ℝ → 𝕜`
continuous on `[m, M + ε]`, there exists a unique bounded linear operator `S : H →L[𝕜] H` such that
`riemannStieltjesSum E f P → S` in operator norm as `P.mesh → 0` (independently of the choice of
tags `μ_k`). -/
theorem exists_tendsto_riemannStieltjesSum {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {m M ε : ℝ}
    (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M) (hε : 0 < ε)
    {f : ℝ → 𝕜} (hf : ContinuousOn f (Set.Icc m (M + ε))) :
    ∃! S : H →L[𝕜] H, ∀ η > 0, ∃ δ > 0, ∀ P : TaggedPartition m (M + ε),
      P.mesh < δ → ‖riemannStieltjesSum E f P - S‖ < η := by
  have hlt : m < M + ε := by linarith
  -- Split `f = re f + I * im f` and use uniform continuity on `[m, M + ε]`.
  have huc_re : UniformContinuousOn (fun t => RCLike.re (f t)) (Set.Icc m (M + ε)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (RCLike.continuous_re.comp_continuousOn hf)
  have huc_im : UniformContinuousOn (fun t => RCLike.im (f t)) (Set.Icc m (M + ε)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (RCLike.continuous_im.comp_continuousOn hf)
  have hcauchy_part : ∀ η > 0, ∃ δ > 0, ∀ P₁ P₂ : TaggedPartition m (M + ε),
      P₁.mesh < δ → P₂.mesh < δ →
        ‖riemannStieltjesSum E f P₁ - riemannStieltjesSum E f P₂‖ < η := by
    intro η hη
    have hη8 : 0 < η / 8 := by positivity
    obtain ⟨δ₁, hδ₁, hre⟩ := Metric.uniformContinuousOn_iff.mp huc_re (η / 8) hη8
    obtain ⟨δ₂, hδ₂, him⟩ := Metric.uniformContinuousOn_iff.mp huc_im (η / 8) hη8
    let δ : ℝ := min δ₁ δ₂ / 2
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, fun P₁ P₂ h₁ h₂ => ?_⟩
    have hre_bound : ‖riemannStieltjesSum E (fun t => (RCLike.re (f t) : 𝕜)) P₁ -
        riemannStieltjesSum E (fun t => (RCLike.re (f t) : 𝕜)) P₂‖ ≤ 2 * (η / 8) := by
      refine riemannStieltjesSum_cauchy_real E hε hmM hη8.le (fun x hx y hy hxy => ?_) P₁ P₂ h₁.le h₂.le
      have hdist : dist x y < δ₁ := by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt hxy (lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _))
      exact (by simpa only [Real.dist_eq] using hre x hx y hy hdist : |RCLike.re (f x) - RCLike.re (f y)| < η / 8).le
    have him_bound : ‖riemannStieltjesSum E (fun t => (RCLike.im (f t) : 𝕜)) P₁ -
        riemannStieltjesSum E (fun t => (RCLike.im (f t) : 𝕜)) P₂‖ ≤ 2 * (η / 8) := by
      refine riemannStieltjesSum_cauchy_real E hε hmM hη8.le (fun x hx y hy hxy => ?_) P₁ P₂ h₁.le h₂.le
      have hdist : dist x y < δ₂ := by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt hxy (lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _))
      exact (by simpa only [Real.dist_eq] using him x hx y hy hdist : |RCLike.im (f x) - RCLike.im (f y)| < η / 8).le
    have hdecomp : ∀ P : TaggedPartition m (M + ε),
        riemannStieltjesSum E f P =
          riemannStieltjesSum E (fun t => (RCLike.re (f t) : 𝕜)) P +
            (RCLike.I : 𝕜) • riemannStieltjesSum E (fun t => (RCLike.im (f t) : 𝕜)) P := by
      intro P
      rw [← riemannStieltjesSum_smul, ← riemannStieltjesSum_add]
      congr 1
      ext t
      rw [mul_comm, RCLike.re_add_im]
    rw [hdecomp P₁, hdecomp P₂]
    have hsub : (riemannStieltjesSum E (fun t => (RCLike.re (f t) : 𝕜)) P₁ +
          (RCLike.I : 𝕜) • riemannStieltjesSum E (fun t => (RCLike.im (f t) : 𝕜)) P₁) -
        (riemannStieltjesSum E (fun t => (RCLike.re (f t) : 𝕜)) P₂ +
          (RCLike.I : 𝕜) • riemannStieltjesSum E (fun t => (RCLike.im (f t) : 𝕜)) P₂) =
        (riemannStieltjesSum E (fun t => (RCLike.re (f t) : 𝕜)) P₁ -
          riemannStieltjesSum E (fun t => (RCLike.re (f t) : 𝕜)) P₂) +
        (RCLike.I : 𝕜) • (riemannStieltjesSum E (fun t => (RCLike.im (f t) : 𝕜)) P₁ -
          riemannStieltjesSum E (fun t => (RCLike.im (f t) : 𝕜)) P₂) := by
      rw [smul_sub]; abel
    rw [hsub]
    have hI_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
      by_cases hI : (RCLike.I : 𝕜) = 0
      · simp [hI]
      · rw [RCLike.norm_I, if_neg hI]
    calc ‖(riemannStieltjesSum E (fun t => (RCLike.re (f t) : 𝕜)) P₁ -
            riemannStieltjesSum E (fun t => (RCLike.re (f t) : 𝕜)) P₂) +
          (RCLike.I : 𝕜) • (riemannStieltjesSum E (fun t => (RCLike.im (f t) : 𝕜)) P₁ -
            riemannStieltjesSum E (fun t => (RCLike.im (f t) : 𝕜)) P₂)‖
        ≤ ‖riemannStieltjesSum E (fun t => (RCLike.re (f t) : 𝕜)) P₁ -
            riemannStieltjesSum E (fun t => (RCLike.re (f t) : 𝕜)) P₂‖ +
          ‖(RCLike.I : 𝕜)‖ * ‖riemannStieltjesSum E (fun t => (RCLike.im (f t) : 𝕜)) P₁ -
            riemannStieltjesSum E (fun t => (RCLike.im (f t) : 𝕜)) P₂‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul])
      _ ≤ 2 * (η / 8) + 1 * (2 * (η / 8)) :=
          add_le_add hre_bound (mul_le_mul hI_le him_bound (norm_nonneg _) zero_le_one)
      _ < η := by linarith
  -- Take the sequence of uniform partitions `P_N`.
  let seq : ℕ → H →L[𝕜] H := fun N => riemannStieltjesSum E f (TaggedPartition.uniform hlt N)
  have hseq_cauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    obtain ⟨δ, hδ, hc⟩ := hcauchy_part η hη
    obtain ⟨N, hN⟩ := exists_nat_gt ((M + ε - m) / δ)
    refine ⟨N, fun k hk j hj => ?_⟩
    rw [dist_eq_norm]
    have hmesh_k : (TaggedPartition.uniform hlt k).mesh < δ := by
      rw [TaggedPartition.mesh_uniform, div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos k))]
      have h1 : (M + ε - m) / δ < ((k + 1 : ℕ) : ℝ) := by
        have hk1 : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        have : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        linarith
      rw [mul_comm]
      exact (div_lt_iff₀ hδ).mp h1
    have hmesh_j : (TaggedPartition.uniform hlt j).mesh < δ := by
      rw [TaggedPartition.mesh_uniform, div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos j))]
      have h1 : (M + ε - m) / δ < ((j + 1 : ℕ) : ℝ) := by
        have hj1 : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
        have : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
        linarith
      rw [mul_comm]
      exact (div_lt_iff₀ hδ).mp h1
    exact hc _ _ hmesh_k hmesh_j
  obtain ⟨S, hS_lim⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
  refine ⟨S, ?_, ?_⟩
  · intro η hη
    obtain ⟨δ, hδ, hc⟩ := hcauchy_part (η / 2) (half_pos hη)
    refine ⟨δ, hδ, fun P hP => ?_⟩
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hS_lim (η / 2) (half_pos hη)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((M + ε - m) / δ)
    let N := max N₁ N₂
    have hmesh_N : (TaggedPartition.uniform hlt N).mesh < δ := by
      rw [TaggedPartition.mesh_uniform, div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos N))]
      have h1 : (M + ε - m) / δ < ((N + 1 : ℕ) : ℝ) := by
        have hle : (N₂ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
        have : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
        linarith
      rw [mul_comm]
      exact (div_lt_iff₀ hδ).mp h1
    have h1 : ‖riemannStieltjesSum E f P - seq N‖ < η / 2 := hc P _ hP hmesh_N
    have h2 : ‖seq N - S‖ < η / 2 := by
      simpa [dist_eq_norm] using hN₁ N (le_max_left _ _)
    calc ‖riemannStieltjesSum E f P - S‖
        = ‖(riemannStieltjesSum E f P - seq N) + (seq N - S)‖ := by abel_nf
      _ ≤ ‖riemannStieltjesSum E f P - seq N‖ + ‖seq N - S‖ := norm_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add h1 h2
      _ = η := add_halves η
  · intro S' hS'
    by_contra hne
    have hpos : 0 < ‖S' - S‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨δ₁, hδ₁, h1⟩ := hS' (‖S' - S‖ / 2) (half_pos hpos)
    obtain ⟨δ₂, hδ₂, h2⟩ := hcauchy_part (‖S' - S‖ / 4) (by positivity)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hS_lim (‖S' - S‖ / 4) (by positivity)
    let δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((M + ε - m) / δ)
    let N := max N₁ N₂
    have hmesh_N : (TaggedPartition.uniform hlt N).mesh < δ := by
      rw [TaggedPartition.mesh_uniform, div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos N))]
      have hlt' : (M + ε - m) / δ < ((N + 1 : ℕ) : ℝ) := by
        have hle : (N₂ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
        have : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
        linarith
      rw [mul_comm]
      exact (div_lt_iff₀ hδ).mp hlt'
    have ha : ‖seq N - S'‖ < ‖S' - S‖ / 2 :=
      h1 (TaggedPartition.uniform hlt N) (lt_of_lt_of_le hmesh_N (min_le_left _ _))
    have hb : ‖seq N - S‖ < ‖S' - S‖ / 4 := by
      simpa [dist_eq_norm] using hN₁ N (le_max_left _ _)
    have htri : ‖S' - S‖ ≤ ‖seq N - S'‖ + ‖seq N - S‖ := by
      have : S' - S = -(seq N - S') + (seq N - S) := by abel
      rw [this]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith

/-- **Friedman, Lemma 6.7.1 (pp. 226–227), independence of `ε` and of the extension of `f`**:
If `ε₁, ε₂ > 0`, `f₁` is continuous on `[m, M + ε₁]`, `f₂` is continuous on `[m, M + ε₂]`, and
`f₁ t = f₂ t` for all `t ∈ [m, M]`, then their operator Riemann–Stieltjes limits coincide. -/
theorem spectralIntegral_indep_extension_and_eps {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {m M ε₁ ε₂ : ℝ}
    (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {f₁ f₂ : ℝ → 𝕜} (heq : ∀ t ∈ Set.Icc m M, f₁ t = f₂ t)
    {S₁ S₂ : H →L[𝕜] H}
    (hS₁ : ∀ η > 0, ∃ δ > 0, ∀ P : TaggedPartition m (M + ε₁),
      P.mesh < δ → ‖riemannStieltjesSum E f₁ P - S₁‖ < η)
    (hS₂ : ∀ η > 0, ∃ δ > 0, ∀ P : TaggedPartition m (M + ε₂),
      P.mesh < δ → ‖riemannStieltjesSum E f₂ P - S₂‖ < η) :
    S₁ = S₂ := by
  -- Helper: any partition of `[m, M + ε]` with left-endpoint tags can be restricted to `[m, M + ε₀]`
  -- when `0 < ε₀ ≤ ε` without changing the sum, because `E(λ) = 1` for `λ > M`.
  have hle_case : ∀ {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : a₁ ≤ a₂)
      {g₁ g₂ : ℝ → 𝕜} (hg : ∀ t ∈ Set.Icc m M, g₁ t = g₂ t)
      {T₁ T₂ : H →L[𝕜] H},
      (∀ η > 0, ∃ δ > 0, ∀ P : TaggedPartition m (M + a₁),
        P.mesh < δ → ‖riemannStieltjesSum E g₁ P - T₁‖ < η) →
      (∀ η > 0, ∃ δ > 0, ∀ P : TaggedPartition m (M + a₂),
        P.mesh < δ → ‖riemannStieltjesSum E g₂ P - T₂‖ < η) →
      T₁ = T₂ := by
    intro a₁ a₂ ha₁ ha₂ g₁ g₂ hg T₁ T₂ hT₁ hT₂
    by_contra hne
    have hpos : 0 < ‖T₁ - T₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨δ₁, hδ₁, h1⟩ := hT₁ (‖T₁ - T₂‖ / 2) (half_pos hpos)
    obtain ⟨δ₂, hδ₂, h2⟩ := hT₂ (‖T₁ - T₂‖ / 2) (half_pos hpos)
    let δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hlt₁ : m < M + a₁ := by linarith
    have hlt₂ : m < M + a₂ := by linarith
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((M + a₁ - m) / δ)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((M + a₂ - m) / δ)
    let P₁ := TaggedPartition.uniform hlt₁ N₁
    -- Extend `P₁` to `[m, M + a₂]` by taking the union of its grid points with `uniform hlt₂ N₂`.
    let S_pts : Finset ℝ :=
      Finset.univ.image P₁.pts ∪ Finset.univ.image (TaggedPartition.uniform hlt₂ N₂).pts
    have hm_in : m ∈ S_pts :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, P₁.first_eq⟩)
    have hM2_in : M + a₂ ∈ S_pts :=
      Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨Fin.last _, Finset.mem_univ _, (TaggedPartition.uniform hlt₂ N₂).last_eq⟩)
    have hS_sub : ∀ x ∈ S_pts, x ∈ Set.Icc m (M + a₂) := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        have hi := P₁.pts_mem_Icc i
        exact ⟨hi.1, hi.2.trans (by linarith)⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        exact (TaggedPartition.uniform hlt₂ N₂).pts_mem_Icc i
    -- Also build the restriction `P₁'` of `S_pts ∩ [m, M + a₁]` (which refines `P₁`).
    let S₁_pts : Finset ℝ := S_pts.filter (fun x => x ≤ M + a₁)
    have hm_in1 : m ∈ S₁_pts := Finset.mem_filter.mpr ⟨hm_in, hlt₁.le⟩
    have hM1_in1 : M + a₁ ∈ S₁_pts := Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last _, Finset.mem_univ _, P₁.last_eq⟩),
        le_rfl⟩
    have hS1_sub : ∀ x ∈ S₁_pts, x ∈ Set.Icc m (M + a₁) := by
      intro x hx
      have h := Finset.mem_filter.mp hx
      exact ⟨(hS_sub x h.1).1, h.2⟩
    let Q₁ : TaggedPartition m (M + a₁) :=
      TaggedPartition.ofFinset hlt₁ S₁_pts hm_in1 hM1_in1 hS1_sub
    let Q₂ : TaggedPartition m (M + a₂) :=
      TaggedPartition.ofFinset hlt₂ S_pts hm_in hM2_in hS_sub
    -- Both `Q₁` and `Q₂` have mesh `< δ`, because `Q₁` refines `P₁` and `Q₂` refines `uniform hlt₂ N₂`.
    have hmesh_Q1 : Q₁.mesh < δ := by
      have hmesh_P1 : P₁.mesh < δ := by
        rw [TaggedPartition.mesh_uniform, div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos N₁))]
        have : (M + a₁ - m) / δ < ((N₁ + 1 : ℕ) : ℝ) := by push_cast; linarith
        rw [mul_comm]
        exact (div_lt_iff₀ hδ).mp this
      have href : ∀ i : Fin (P₁.n + 1), ∃ r : Fin (Q₁.n + 1), Q₁.pts r = P₁.pts i := by
        intro i
        have hmem : P₁.pts i ∈ (S₁_pts : Set ℝ) :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩),
              (P₁.pts_mem_Icc i).2⟩
        rw [← TaggedPartition.range_ofFinset hlt₁ S₁_pts hm_in1 hM1_in1 hS1_sub] at hmem
        exact hmem
      obtain ⟨idx, hidx, _⟩ := riemannStieltjesSum_refinement E g₁ P₁ Q₁ href
      rw [TaggedPartition.mesh]
      refine (Finset.sup'_lt_iff _).mpr fun j _ => ?_
      have hsub : Q₁.pts j.succ - Q₁.pts j.castSucc ≤ P₁.pts (idx j).succ - P₁.pts (idx j).castSucc := by
        linarith [(hidx j).1, (hidx j).2]
      exact lt_of_le_of_lt (hsub.trans (P₁.sub_le_mesh (idx j))) hmesh_P1
    have hmesh_Q2 : Q₂.mesh < δ := by
      let U₂ := TaggedPartition.uniform hlt₂ N₂
      have hmesh_U2 : U₂.mesh < δ := by
        rw [TaggedPartition.mesh_uniform, div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos N₂))]
        have : (M + a₂ - m) / δ < ((N₂ + 1 : ℕ) : ℝ) := by push_cast; linarith
        rw [mul_comm]
        exact (div_lt_iff₀ hδ).mp this
      have href : ∀ i : Fin (U₂.n + 1), ∃ r : Fin (Q₂.n + 1), Q₂.pts r = U₂.pts i := by
        intro i
        have hmem : U₂.pts i ∈ (S_pts : Set ℝ) :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        rw [← TaggedPartition.range_ofFinset hlt₂ S_pts hm_in hM2_in hS_sub] at hmem
        exact hmem
      obtain ⟨idx, hidx, _⟩ := riemannStieltjesSum_refinement E g₂ U₂ Q₂ href
      rw [TaggedPartition.mesh]
      refine (Finset.sup'_lt_iff _).mpr fun j _ => ?_
      have hsub : Q₂.pts j.succ - Q₂.pts j.castSucc ≤ U₂.pts (idx j).succ - U₂.pts (idx j).castSucc := by
        linarith [(hidx j).1, (hidx j).2]
      exact lt_of_le_of_lt (hsub.trans (U₂.sub_le_mesh (idx j))) hmesh_U2
    -- Show `riemannStieltjesSum E g₁ Q₁ = riemannStieltjesSum E g₂ Q₂`!
    -- Since `S₁_pts` is an initial segment of `S_pts`, `Q₁.n ≤ Q₂.n` and `Q₁.pts i = Q₂.pts ⟨i, _⟩`
    -- for all `i ≤ Q₁.n`, while for `j ≥ Q₁.n`, `Q₂.pts j.castSucc ≥ M + a₁ > M`, so `E(Δ_j) = 0`.
    have hQ1_le_Q2 : Q₁.n ≤ Q₂.n := by
      have hcard_le : S₁_pts.card ≤ S_pts.card := Finset.card_le_card (Finset.filter_subset _ _)
      dsimp only [Q₁, Q₂, TaggedPartition.ofFinset]
      omega
    have hQ_pts_eq : ∀ (i : Fin (Q₁.n + 1)),
        Q₁.pts i = Q₂.pts ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hQ1_le_Q2)⟩ := by
      -- Prove by strong induction on `i.val` using the sortedness of `orderEmbOfFin`.
      intro i
      have hS1_init : ∀ x ∈ S_pts, x ≤ M + a₁ → x ∈ S₁_pts :=
        fun x hx hle => Finset.mem_filter.mpr ⟨hx, hle⟩
      have hcard_lt : ∀ x ∈ S₁_pts,
          (S₁_pts.filter (· < x)).card = (S_pts.filter (· < x)).card := by
        intro x hx
        congr 1
        ext y
        simp only [Finset.mem_filter]
        constructor
        · intro ⟨hy1, hyx⟩; exact ⟨(Finset.mem_filter.mp hy1).1, hyx⟩
        · intro ⟨hy2, hyx⟩
          exact ⟨hS1_init y hy2 (hyx.le.trans (Finset.mem_filter.mp hx).2), hyx⟩
      have hrank1 : ∀ k : Fin (Q₁.n + 1), (S₁_pts.filter (· < Q₁.pts k)).card = k.val := by
        intro k
        have hbij : S₁_pts.filter (· < Q₁.pts k) =
            (Finset.univ.filter (fun j : Fin (Q₁.n + 1) => j < k)).image Q₁.pts := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hy, hlt_y⟩
            have hy' : y ∈ Set.range Q₁.pts := by
              rw [TaggedPartition.range_ofFinset hlt₁ S₁_pts hm_in1 hM1_in1 hS1_sub]; exact hy
            obtain ⟨j, rfl⟩ := hy'
            exact ⟨j, Q₁.strictMono.lt_iff_lt.mp hlt_y, rfl⟩
          · rintro ⟨j, hjk, rfl⟩
            have hjmem : Q₁.pts j ∈ (S₁_pts : Set ℝ) := by
              rw [← TaggedPartition.range_ofFinset hlt₁ S₁_pts hm_in1 hM1_in1 hS1_sub]
              exact Set.mem_range_self j
            exact ⟨hjmem, Q₁.strictMono hjk⟩
        rw [hbij, Finset.card_image_of_injective _ Q₁.strictMono.injective]
        have hcard_fin : (Finset.univ.filter (fun j : Fin (Q₁.n + 1) => j < k)).card = k.val := by
          have : Finset.univ.filter (fun j : Fin (Q₁.n + 1) => j < k) =
              (Finset.range k.val).attach.image (fun m => ⟨m.1, lt_trans (Finset.mem_range.mp m.2) k.isLt⟩) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            exact ⟨fun h => ⟨j.val, h, Fin.ext rfl⟩, by rintro ⟨m, hm, rfl⟩; exact hm⟩
          rw [this, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
        exact hcard_fin
      have hrank2 : ∀ k : Fin (Q₂.n + 1), (S_pts.filter (· < Q₂.pts k)).card = k.val := by
        intro k
        have hbij : S_pts.filter (· < Q₂.pts k) =
            (Finset.univ.filter (fun j : Fin (Q₂.n + 1) => j < k)).image Q₂.pts := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hy, hlt_y⟩
            have hy' : y ∈ Set.range Q₂.pts := by
              rw [TaggedPartition.range_ofFinset hlt₂ S_pts hm_in hM2_in hS_sub]; exact hy
            obtain ⟨j, rfl⟩ := hy'
            exact ⟨j, Q₂.strictMono.lt_iff_lt.mp hlt_y, rfl⟩
          · rintro ⟨j, hjk, rfl⟩
            have hjmem : Q₂.pts j ∈ (S_pts : Set ℝ) := by
              rw [← TaggedPartition.range_ofFinset hlt₂ S_pts hm_in hM2_in hS_sub]
              exact Set.mem_range_self j
            exact ⟨hjmem, Q₂.strictMono hjk⟩
        rw [hbij, Finset.card_image_of_injective _ Q₂.strictMono.injective]
        have : Finset.univ.filter (fun j : Fin (Q₂.n + 1) => j < k) =
            (Finset.range k.val).attach.image (fun m => ⟨m.1, lt_trans (Finset.mem_range.mp m.2) k.isLt⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun h => ⟨j.val, h, Fin.ext rfl⟩, by rintro ⟨m, hm, rfl⟩; exact hm⟩
        rw [this, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      have hi_mem1 : Q₁.pts i ∈ S₁_pts := by
        have : Q₁.pts i ∈ (S₁_pts : Set ℝ) := by
          rw [← TaggedPartition.range_ofFinset hlt₁ S₁_pts hm_in1 hM1_in1 hS1_sub]
          exact Set.mem_range_self i
        exact this
      have hi_mem2 : Q₁.pts i ∈ Set.range Q₂.pts := by
        rw [TaggedPartition.range_ofFinset hlt₂ S_pts hm_in hM2_in hS_sub]
        exact (Finset.mem_filter.mp hi_mem1).1
      obtain ⟨k, hk⟩ := hi_mem2
      have hk_val : k.val = i.val := by
        rw [← hrank2 k, hk, ← hcard_lt (Q₁.pts i) hi_mem1, hrank1 i]
      have hk_eq : k = ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hQ1_le_Q2)⟩ :=
        Fin.ext hk_val
      rw [← hk, hk_eq]
    have hsum_eq : riemannStieltjesSum E g₁ Q₁ = riemannStieltjesSum E g₂ Q₂ := by
      dsimp only [riemannStieltjesSum]
      have hsplit : ∑ k : Fin Q₂.n, g₂ (Q₂.tags k) • (E (Q₂.pts k.succ) - E (Q₂.pts k.castSucc)) =
          ∑ k : Fin Q₁.n,
            g₂ (Q₂.tags ⟨k.val, lt_of_lt_of_le k.isLt hQ1_le_Q2⟩) •
              (E (Q₂.pts (⟨k.val, lt_of_lt_of_le k.isLt hQ1_le_Q2⟩ : Fin Q₂.n).succ) -
                E (Q₂.pts (⟨k.val, lt_of_lt_of_le k.isLt hQ1_le_Q2⟩ : Fin Q₂.n).castSucc)) := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun k : Fin Q₁.n =>
            (⟨k.val, lt_of_lt_of_le k.isLt hQ1_le_Q2⟩ : Fin Q₂.n))) (Finset.subset_univ _)]
        · rw [Finset.sum_image (g := fun k : Fin Q₁.n =>
            (⟨k.val, lt_of_lt_of_le k.isLt hQ1_le_Q2⟩ : Fin Q₂.n))
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
        · intro k _ hk_not
          have hk_ge : Q₁.n ≤ k.val := by
            by_contra hlt_k
            push Not at hlt_k
            exact hk_not (Finset.mem_image.mpr ⟨⟨k.val, hlt_k⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          have hpt_ge : M + a₁ ≤ Q₂.pts k.castSucc := by
            have hlast1 : Q₁.pts (Fin.last Q₁.n) = M + a₁ := Q₁.last_eq
            rw [← hlast1, hQ_pts_eq (Fin.last Q₁.n)]
            exact Q₂.strictMono.monotone (show (⟨Q₁.n, _⟩ : Fin (Q₂.n + 1)) ≤ k.castSucc from hk_ge)
          have hgt1 : M < Q₂.pts k.castSucc := by linarith
          have hgt2 : M < Q₂.pts k.succ := lt_trans hgt1 (Q₂.strictMono Fin.castSucc_lt_succ)
          rw [E.eq_one_of_gt _ hgt2, E.eq_one_of_gt _ hgt1, sub_self, smul_zero]
      rw [hsplit]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpt1 : Q₁.pts k.castSucc =
          Q₂.pts (⟨k.val, lt_of_lt_of_le k.isLt hQ1_le_Q2⟩ : Fin Q₂.n).castSucc :=
        hQ_pts_eq k.castSucc
      have hpt2 : Q₁.pts k.succ =
          Q₂.pts (⟨k.val, lt_of_lt_of_le k.isLt hQ1_le_Q2⟩ : Fin Q₂.n).succ :=
        hQ_pts_eq k.succ
      rw [← hpt1, ← hpt2]
      by_cases hleM : Q₁.pts k.castSucc ≤ M
      · have htag1 : Q₁.tags k = Q₁.pts k.castSucc := rfl
        have htag2 : Q₂.tags ⟨k.val, lt_of_lt_of_le k.isLt hQ1_le_Q2⟩ = Q₁.pts k.castSucc :=
          hpt1.symm
        rw [htag1, htag2, hg _ ⟨(Q₁.pts_mem_Icc k.castSucc).1, hleM⟩]
      · push Not at hleM
        have hgt2 : M < Q₁.pts k.succ := lt_trans hleM (Q₁.strictMono Fin.castSucc_lt_succ)
        rw [E.eq_one_of_gt _ hgt2, E.eq_one_of_gt _ hleM, sub_self, smul_zero, smul_zero]
    have ha : ‖riemannStieltjesSum E g₁ Q₁ - T₁‖ < ‖T₁ - T₂‖ / 2 :=
      h1 Q₁ (lt_of_lt_of_le hmesh_Q1 (min_le_left _ _))
    have hb : ‖riemannStieltjesSum E g₂ Q₂ - T₂‖ < ‖T₁ - T₂‖ / 2 :=
      h2 Q₂ (lt_of_lt_of_le hmesh_Q2 (min_le_right _ _))
    rw [hsum_eq] at ha
    have htri : ‖T₁ - T₂‖ ≤ ‖riemannStieltjesSum E g₂ Q₂ - T₁‖ + ‖riemannStieltjesSum E g₂ Q₂ - T₂‖ := by
      have : T₁ - T₂ = -(riemannStieltjesSum E g₂ Q₂ - T₁) + (riemannStieltjesSum E g₂ Q₂ - T₂) := by abel
      rw [this]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith
  rcases le_total ε₁ ε₂ with h | h
  · exact hle_case hε₁ h heq hS₁ hS₂
  · exact (hle_case hε₂ h (fun t ht => (heq t ht).symm) hS₂ hS₁).symm

/-- The operator Riemann–Stieltjes integral `∫_m^{M+ε} f(λ) dE_λ` of a function `f : ℝ → 𝕜`
continuous on `[m, M]` with respect to a spectral family `E : SpectralFamily 𝕜 H m M` (`m ≤ M`).
Defined by extending `f` constantly to `[m, M + 1]` via `t ↦ f (min t M)` and taking the unique
norm limit of `riemannStieltjesSum` from Lemma 6.7.1. -/
noncomputable def spectralIntegral {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {m M : ℝ}
    (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M)
    (f : ℝ → 𝕜) (hf : ContinuousOn f (Set.Icc m M)) : H →L[𝕜] H :=
  have hf_ext : ContinuousOn (fun t : ℝ => f (min t M)) (Set.Icc m (M + 1)) := by
    refine hf.comp (continuous_id.min continuous_const).continuousOn fun t ht => ?_
    exact ⟨le_min ht.1 hmM, min_le_right t M⟩
  (exists_tendsto_riemannStieltjesSum E hmM zero_lt_one hf_ext).choose

/-- For any `ε > 0` and any `g : ℝ → 𝕜` continuous on `[m, M + ε]` agreeing with `f` on `[m, M]`,
the operator Riemann–Stieltjes sums `riemannStieltjesSum E g P` converge in operator norm to
`spectralIntegral E hmM f hf` as `P.mesh → 0`. -/
theorem tendsto_riemannStieltjesSum_spectralIntegral {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {m M ε : ℝ}
    (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M) (hε : 0 < ε)
    {f g : ℝ → 𝕜} (hf : ContinuousOn f (Set.Icc m M))
    (hg : ContinuousOn g (Set.Icc m (M + ε))) (heq : ∀ t ∈ Set.Icc m M, g t = f t) :
    ∀ η > 0, ∃ δ > 0, ∀ P : TaggedPartition m (M + ε),
      P.mesh < δ → ‖riemannStieltjesSum E g P - spectralIntegral E hmM f hf‖ < η := by
  have hf_ext : ContinuousOn (fun t : ℝ => f (min t M)) (Set.Icc m (M + 1)) := by
    refine hf.comp (continuous_id.min continuous_const).continuousOn fun t ht => ?_
    exact ⟨le_min ht.1 hmM, min_le_right t M⟩
  have hspec := (exists_tendsto_riemannStieltjesSum E hmM zero_lt_one hf_ext).choose_spec.1
  obtain ⟨S, hS, _⟩ := exists_tendsto_riemannStieltjesSum E hmM hε hg
  have hSeq : S = spectralIntegral E hmM f hf := by
    refine spectralIntegral_indep_extension_and_eps E hmM hε zero_lt_one (fun t ht => ?_) hS hspec
    rw [heq t ht, min_eq_left ht.2]
  rwa [← hSeq]

section SpectralIntegralAlgebra

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {m M : ℝ}

/-- Uniqueness helper: if `riemannStieltjesSum E f P → S` on `[m, M + 1]`, then
`S = spectralIntegral E hmM f hf`. -/
lemma eq_spectralIntegral_of_tendsto (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M)
    {f : ℝ → 𝕜} (hf : ContinuousOn f (Set.Icc m (M + 1))) {S : H →L[𝕜] H}
    (hS : ∀ η > 0, ∃ δ > 0, ∀ P : TaggedPartition m (M + 1),
      P.mesh < δ → ‖riemannStieltjesSum E f P - S‖ < η) :
    S = spectralIntegral E hmM f (hf.mono (Set.Icc_subset_Icc_right (by linarith))) := by
  refine spectralIntegral_indep_extension_and_eps E hmM zero_lt_one zero_lt_one
    (fun _ _ => rfl) hS ?_
  exact tendsto_riemannStieltjesSum_spectralIntegral E hmM zero_lt_one
    (hf.mono (Set.Icc_subset_Icc_right (by linarith))) hf (fun _ _ => rfl)

lemma spectralIntegral_one (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M) :
    spectralIntegral E hmM (fun _ => (1 : 𝕜)) continuousOn_const = 1 := by
  symm
  refine eq_spectralIntegral_of_tendsto E hmM continuousOn_const fun η hη => ⟨1, zero_lt_one, ?_⟩
  intro P _
  rw [riemannStieltjesSum_one E zero_lt_one P, sub_self, norm_zero]
  exact hη

lemma spectralIntegral_add (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M)
    {f g : ℝ → 𝕜} (hf : ContinuousOn f (Set.Icc m M)) (hg : ContinuousOn g (Set.Icc m M)) :
    spectralIntegral E hmM (fun t => f t + g t) (hf.add hg) =
      spectralIntegral E hmM f hf + spectralIntegral E hmM g hg := by
  let f' : ℝ → 𝕜 := fun t => f (min t M)
  let g' : ℝ → 𝕜 := fun t => g (min t M)
  have hf' : ContinuousOn f' (Set.Icc m (M + 1)) :=
    hf.comp (continuous_id.min continuous_const).continuousOn fun t ht => ⟨le_min ht.1 hmM, min_le_right t M⟩
  have hg' : ContinuousOn g' (Set.Icc m (M + 1)) :=
    hg.comp (continuous_id.min continuous_const).continuousOn fun t ht => ⟨le_min ht.1 hmM, min_le_right t M⟩
  have h1 := tendsto_riemannStieltjesSum_spectralIntegral E hmM zero_lt_one hf hf'
    (fun t ht => by simp [f', min_eq_left ht.2])
  have h2 := tendsto_riemannStieltjesSum_spectralIntegral E hmM zero_lt_one hg hg'
    (fun t ht => by simp [g', min_eq_left ht.2])
  have hsum : ∀ η > 0, ∃ δ > 0, ∀ P : TaggedPartition m (M + 1),
      P.mesh < δ → ‖riemannStieltjesSum E (fun t => f' t + g' t) P -
        (spectralIntegral E hmM f hf + spectralIntegral E hmM g hg)‖ < η := by
    intro η hη
    obtain ⟨δ₁, hδ₁, h1'⟩ := h1 (η / 2) (half_pos hη)
    obtain ⟨δ₂, hδ₂, h2'⟩ := h2 (η / 2) (half_pos hη)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hP => ?_⟩
    rw [riemannStieltjesSum_add]
    have heq : (riemannStieltjesSum E f' P + riemannStieltjesSum E g' P) -
        (spectralIntegral E hmM f hf + spectralIntegral E hmM g hg) =
        (riemannStieltjesSum E f' P - spectralIntegral E hmM f hf) +
        (riemannStieltjesSum E g' P - spectralIntegral E hmM g hg) := by abel
    rw [heq]
    calc ‖(riemannStieltjesSum E f' P - spectralIntegral E hmM f hf) +
          (riemannStieltjesSum E g' P - spectralIntegral E hmM g hg)‖
        ≤ ‖riemannStieltjesSum E f' P - spectralIntegral E hmM f hf‖ +
          ‖riemannStieltjesSum E g' P - spectralIntegral E hmM g hg‖ := norm_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add (h1' P (lt_of_lt_of_le hP (min_le_left _ _)))
          (h2' P (lt_of_lt_of_le hP (min_le_right _ _)))
      _ = η := add_halves η
  exact (spectralIntegral_indep_extension_and_eps E hmM zero_lt_one zero_lt_one
    (fun t ht => by simp [f', g', min_eq_left ht.2])
    (tendsto_riemannStieltjesSum_spectralIntegral E hmM zero_lt_one (hf.add hg) (hf'.add hg')
      (fun t ht => by simp [f', g', min_eq_left ht.2]))
    hsum)

lemma spectralIntegral_smul (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M)
    (c : 𝕜) {f : ℝ → 𝕜} (hf : ContinuousOn f (Set.Icc m M)) :
    spectralIntegral E hmM (fun t => c * f t) (continuousOn_const.mul hf) =
      c • spectralIntegral E hmM f hf := by
  let f' : ℝ → 𝕜 := fun t => f (min t M)
  have hf' : ContinuousOn f' (Set.Icc m (M + 1)) :=
    hf.comp (continuous_id.min continuous_const).continuousOn fun t ht => ⟨le_min ht.1 hmM, min_le_right t M⟩
  have h1 := tendsto_riemannStieltjesSum_spectralIntegral E hmM zero_lt_one hf hf'
    (fun t ht => by simp [f', min_eq_left ht.2])
  have hsmul : ∀ η > 0, ∃ δ > 0, ∀ P : TaggedPartition m (M + 1),
      P.mesh < δ → ‖riemannStieltjesSum E (fun t => c * f' t) P -
        c • spectralIntegral E hmM f hf‖ < η := by
    intro η hη
    by_cases hc : c = 0
    · refine ⟨1, zero_lt_one, fun P _ => ?_⟩
      subst hc
      rw [riemannStieltjesSum_smul, zero_smul, zero_smul, sub_self, norm_zero]
      exact hη
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      obtain ⟨δ, hδ, h1'⟩ := h1 (η / ‖c‖) (div_pos hη hcpos)
      refine ⟨δ, hδ, fun P hP => ?_⟩
      rw [riemannStieltjesSum_smul, ← smul_sub, norm_smul]
      have h := h1' P hP
      rwa [lt_div_iff₀ hcpos, mul_comm] at h
  exact spectralIntegral_indep_extension_and_eps E hmM zero_lt_one zero_lt_one
    (fun _ _ => rfl)
    (tendsto_riemannStieltjesSum_spectralIntegral E hmM zero_lt_one (continuousOn_const.mul hf)
      (continuousOn_const.mul hf') (fun t ht => by simp only [Pi.mul_apply, f', min_eq_left ht.2]))
    hsmul

lemma spectralIntegral_mul (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M)
    {f g : ℝ → 𝕜} (hf : ContinuousOn f (Set.Icc m M)) (hg : ContinuousOn g (Set.Icc m M)) :
    spectralIntegral E hmM (fun t => f t * g t) (hf.mul hg) =
      spectralIntegral E hmM f hf * spectralIntegral E hmM g hg := by
  let f' : ℝ → 𝕜 := fun t => f (min t M)
  let g' : ℝ → 𝕜 := fun t => g (min t M)
  have hf' : ContinuousOn f' (Set.Icc m (M + 1)) :=
    hf.comp (continuous_id.min continuous_const).continuousOn fun t ht => ⟨le_min ht.1 hmM, min_le_right t M⟩
  have hg' : ContinuousOn g' (Set.Icc m (M + 1)) :=
    hg.comp (continuous_id.min continuous_const).continuousOn fun t ht => ⟨le_min ht.1 hmM, min_le_right t M⟩
  let Sf := spectralIntegral E hmM f hf
  let Sg := spectralIntegral E hmM g hg
  have h1 := tendsto_riemannStieltjesSum_spectralIntegral E hmM zero_lt_one hf hf'
    (fun t ht => by simp [f', min_eq_left ht.2])
  have h2 := tendsto_riemannStieltjesSum_spectralIntegral E hmM zero_lt_one hg hg'
    (fun t ht => by simp [g', min_eq_left ht.2])
  have hmul : ∀ η > 0, ∃ δ > 0, ∀ P : TaggedPartition m (M + 1),
      P.mesh < δ → ‖riemannStieltjesSum E (fun t => f' t * g' t) P - Sf * Sg‖ < η := by
    intro η hη
    let C : ℝ := max (‖Sf‖ + 1) (‖Sg‖ + 1)
    have hC : 0 < C := lt_of_lt_of_le (by positivity : (0 : ℝ) < ‖Sf‖ + 1) (le_max_left _ _)
    let ε₀ : ℝ := min 1 (η / (2 * C))
    have hε₀ : 0 < ε₀ := lt_min zero_lt_one (div_pos hη (by positivity))
    obtain ⟨δ₁, hδ₁, h1'⟩ := h1 ε₀ hε₀
    obtain ⟨δ₂, hδ₂, h2'⟩ := h2 ε₀ hε₀
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hP => ?_⟩
    rw [riemannStieltjesSum_mul]
    have ha : ‖riemannStieltjesSum E f' P - Sf‖ < ε₀ :=
      h1' P (lt_of_lt_of_le hP (min_le_left _ _))
    have hb : ‖riemannStieltjesSum E g' P - Sg‖ < ε₀ :=
      h2' P (lt_of_lt_of_le hP (min_le_right _ _))
    have hnorm_f : ‖riemannStieltjesSum E f' P‖ ≤ C := by
      have htri : ‖riemannStieltjesSum E f' P‖ ≤ ‖Sf‖ + ‖riemannStieltjesSum E f' P - Sf‖ :=
        calc ‖riemannStieltjesSum E f' P‖
            = ‖Sf + (riemannStieltjesSum E f' P - Sf)‖ := by abel_nf
          _ ≤ ‖Sf‖ + ‖riemannStieltjesSum E f' P - Sf‖ := norm_add_le _ _
      have hε1 : ε₀ ≤ 1 := min_le_left _ _
      have hSfC : ‖Sf‖ + 1 ≤ C := le_max_left _ _
      linarith
    have hSgC : ‖Sg‖ < C := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hsplit : riemannStieltjesSum E f' P * riemannStieltjesSum E g' P - Sf * Sg =
        riemannStieltjesSum E f' P * (riemannStieltjesSum E g' P - Sg) +
          (riemannStieltjesSum E f' P - Sf) * Sg := by
      rw [mul_sub, sub_mul]; abel
    rw [hsplit]
    have h1_est : ‖riemannStieltjesSum E f' P * (riemannStieltjesSum E g' P - Sg)‖ < η / 2 := by
      calc ‖riemannStieltjesSum E f' P * (riemannStieltjesSum E g' P - Sg)‖
          ≤ ‖riemannStieltjesSum E f' P‖ * ‖riemannStieltjesSum E g' P - Sg‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ C * ‖riemannStieltjesSum E g' P - Sg‖ :=
            mul_le_mul_of_nonneg_right hnorm_f (norm_nonneg _)
        _ < C * ε₀ := mul_lt_mul_of_pos_left hb hC
        _ ≤ C * (η / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
        _ = η / 2 := by field_simp [hC.ne']
    have h2_est : ‖(riemannStieltjesSum E f' P - Sf) * Sg‖ < η / 2 := by
      calc ‖(riemannStieltjesSum E f' P - Sf) * Sg‖
          ≤ ‖riemannStieltjesSum E f' P - Sf‖ * ‖Sg‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖riemannStieltjesSum E f' P - Sf‖ * C :=
            mul_le_mul_of_nonneg_left hSgC.le (norm_nonneg (riemannStieltjesSum E f' P - Sf))
        _ < ε₀ * C := mul_lt_mul_of_pos_right ha hC
        _ ≤ (η / (2 * C)) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le
        _ = η / 2 := by field_simp [hC.ne']
    calc ‖riemannStieltjesSum E f' P * (riemannStieltjesSum E g' P - Sg) +
          (riemannStieltjesSum E f' P - Sf) * Sg‖
        ≤ ‖riemannStieltjesSum E f' P * (riemannStieltjesSum E g' P - Sg)‖ +
          ‖(riemannStieltjesSum E f' P - Sf) * Sg‖ := norm_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add h1_est h2_est
      _ = η := add_halves η
  exact spectralIntegral_indep_extension_and_eps E hmM zero_lt_one zero_lt_one
    (fun t ht => by simp [f', g', min_eq_left ht.2])
    (tendsto_riemannStieltjesSum_spectralIntegral E hmM zero_lt_one (hf.mul hg) (hf'.mul hg')
      (fun t ht => by simp [f', g', min_eq_left ht.2]))
    hmul

end SpectralIntegralAlgebra

/-! ## 3. Theorem 6.7.2(v) (`A = ∫ λ dE_λ`), Lemma 6.7.3, and Corollary 6.7.4 -/

/-- **Friedman, Theorem 6.7.2(v) (pp. 228–230)**:
If `E : SpectralFamily 𝕜 H m M` (`m ≤ M`) satisfies the sandwich estimate
`λ • (E μ - E λ) ≤ A * (E μ - E λ) ≤ μ • (E μ - E λ)` for all `λ ≤ μ`, then
`A = ∫_m^{M+ε} λ dE_λ`. -/
theorem selfAdjoint_eq_spectralIntegral_id {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {A : H →L[𝕜] H} (hA : IsSelfAdjoint A)
    {m M : ℝ} (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M)
    (hsandwich : ∀ {lam μ : ℝ}, lam ≤ μ →
      (lam : 𝕜) • (E μ - E lam) ≤ A * (E μ - E lam) ∧
        A * (E μ - E lam) ≤ (μ : 𝕜) • (E μ - E lam)) :
    A = spectralIntegral E hmM (fun t : ℝ => (t : 𝕜)) RCLike.continuous_ofReal.continuousOn := by
  refine eq_spectralIntegral_of_tendsto E hmM RCLike.continuous_ofReal.continuousOn ?_
  intro η hη
  refine ⟨η, hη, fun P hP => ?_⟩
  let S := riemannStieltjesSum E (fun t : ℝ => (t : 𝕜)) P
  have hS_sa : IsSelfAdjoint S := isSelfAdjoint_riemannStieltjesSum_ofReal E id P
  have hSA_sa : IsSelfAdjoint (S - A) := hS_sa.sub hA
  have h1_sum : ∑ k : Fin P.n, (E (P.pts k.succ) - E (P.pts k.castSucc)) = 1 :=
    sum_proj_diff_eq_one E zero_lt_one P
  have hA_sum : A = ∑ k : Fin P.n, A * (E (P.pts k.succ) - E (P.pts k.castSucc)) := by
    rw [← Finset.mul_sum, h1_sum, mul_one]
  -- Show `-P.mesh • 1 ≤ S - A ≤ P.mesh • 1`.
  have hnorm_le : ‖S - A‖ ≤ P.mesh := by
    refine norm_le_of_selfAdjoint_bounds hSA_sa P.mesh_pos.le ?_ ?_
    · rw [le_iff_re_inner_le (isSelfAdjoint_ofReal_smul_one P.mesh).neg hSA_sa]
      intro x
      rw [ContinuousLinearMap.neg_apply, inner_neg_left, map_neg, re_inner_ofReal_smul_one]
      have h1x : ‖x‖ ^ 2 = ∑ k : Fin P.n,
          RCLike.re ⟪(E (P.pts k.succ) - E (P.pts k.castSucc)) x, x⟫_𝕜 := by
        have := congrArg (fun T : H →L[𝕜] H => RCLike.re ⟪T x, x⟫_𝕜) h1_sum
        simpa only [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq,
          ContinuousLinearMap.coe_sum', Finset.sum_apply, sum_inner, map_sum] using this.symm
      have hdiff_sum : S - A = ∑ k : Fin P.n,
          ((P.tags k : 𝕜) • (E (P.pts k.succ) - E (P.pts k.castSucc)) -
            A * (E (P.pts k.succ) - E (P.pts k.castSucc))) := by
        conv_lhs => rw [hA_sum]
        dsimp only [S, riemannStieltjesSum]
        rw [← Finset.sum_sub_distrib]
      rw [h1x, Finset.mul_sum, ← Finset.sum_neg_distrib, hdiff_sum,
        ContinuousLinearMap.coe_sum', Finset.sum_apply, sum_inner, map_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hle_k : P.pts k.castSucc ≤ P.pts k.succ := (P.strictMono Fin.castSucc_lt_succ).le
      have hhi := re_inner_le_of_le (hsandwich hle_k).2 x
      rw [ContinuousLinearMap.sub_apply ((P.tags k : 𝕜) • _), inner_sub_left, map_sub,
        ContinuousLinearMap.smul_apply, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
      rw [ContinuousLinearMap.smul_apply, inner_smul_left, RCLike.conj_ofReal,
        RCLike.re_ofReal_mul] at hhi
      have hnn : 0 ≤ RCLike.re ⟪(E (P.pts k.succ) - E (P.pts k.castSucc)) x, x⟫_𝕜 :=
        (isPositive_of_isStarProjection (E.isStarProjection_sub hle_k)).re_inner_nonneg_left x
      have hgap : P.pts k.succ - P.tags k ≤ P.mesh := by
        linarith [(P.tag_mem k).1, P.sub_le_mesh k]
      nlinarith
    · rw [le_iff_re_inner_le hSA_sa (isSelfAdjoint_ofReal_smul_one P.mesh)]
      intro x
      rw [re_inner_ofReal_smul_one]
      have h1x : ‖x‖ ^ 2 = ∑ k : Fin P.n,
          RCLike.re ⟪(E (P.pts k.succ) - E (P.pts k.castSucc)) x, x⟫_𝕜 := by
        have := congrArg (fun T : H →L[𝕜] H => RCLike.re ⟪T x, x⟫_𝕜) h1_sum
        simpa only [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq,
          ContinuousLinearMap.coe_sum', Finset.sum_apply, sum_inner, map_sum] using this.symm
      have hdiff_sum : S - A = ∑ k : Fin P.n,
          ((P.tags k : 𝕜) • (E (P.pts k.succ) - E (P.pts k.castSucc)) -
            A * (E (P.pts k.succ) - E (P.pts k.castSucc))) := by
        conv_lhs => rw [hA_sum]
        dsimp only [S, riemannStieltjesSum]
        rw [← Finset.sum_sub_distrib]
      rw [h1x, Finset.mul_sum, hdiff_sum,
        ContinuousLinearMap.coe_sum', Finset.sum_apply, sum_inner, map_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hle_k : P.pts k.castSucc ≤ P.pts k.succ := (P.strictMono Fin.castSucc_lt_succ).le
      have hlo := re_inner_le_of_le (hsandwich hle_k).1 x
      rw [ContinuousLinearMap.sub_apply ((P.tags k : 𝕜) • _), inner_sub_left, map_sub,
        ContinuousLinearMap.smul_apply, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
      rw [ContinuousLinearMap.smul_apply, inner_smul_left, RCLike.conj_ofReal,
        RCLike.re_ofReal_mul] at hlo
      have hnn : 0 ≤ RCLike.re ⟪(E (P.pts k.succ) - E (P.pts k.castSucc)) x, x⟫_𝕜 :=
        (isPositive_of_isStarProjection (E.isStarProjection_sub hle_k)).re_inner_nonneg_left x
      have hgap : P.tags k - P.pts k.castSucc ≤ P.mesh := by
        linarith [(P.tag_mem k).2, P.sub_le_mesh k]
      nlinarith
  exact lt_of_le_of_lt hnorm_le hP

/-- **Friedman, Theorem 6.7.2, existence (pp. 227–230)**:
Every bounded self-adjoint operator `A` on a Hilbert space `H` over `𝕜` (`ℝ` or `ℂ`) with lower
and upper bounds `m ≤ M` (`m * ‖x‖² ≤ re ⟪A x, x⟫ ≤ M * ‖x‖²` for all `x ∈ H`) admits a spectral
family `E : SpectralFamily 𝕜 H m M` such that:
1. every bounded operator commuting with `A` commutes with every `E λ`;
2. strong right limits `lim_{λ ↘ μ} E λ x` exist for all `μ ∈ ℝ` and `x ∈ H`;
3. `A = ∫_m^{M+ε} λ dE_λ`. -/
theorem spectral_theorem_existence {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {A : H →L[𝕜] H} (hA : IsSelfAdjoint A)
    {m M : ℝ} (hmM : m ≤ M)
    (hm : ∀ x : H, m * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜)
    (hM : ∀ x : H, RCLike.re ⟪A x, x⟫_𝕜 ≤ M * ‖x‖ ^ 2) :
    ∃ E : SpectralFamily 𝕜 H m M,
      (∀ D : H →L[𝕜] H, Commute D A → ∀ lam : ℝ, Commute D (E lam)) ∧
      (∀ (μ : ℝ) (x : H), ∃ y : H, Tendsto (fun lam => E lam x) (𝓝[>] μ) (𝓝 y)) ∧
      A = spectralIntegral E hmM (fun t : ℝ => (t : 𝕜)) RCLike.continuous_ofReal.continuousOn := by
  obtain ⟨E, hcomm, hright, hsandwich⟩ := exists_spectralFamily_of_isSelfAdjoint hA hm hM
  exact ⟨E, hcomm, hright, selfAdjoint_eq_spectralIntegral_id hA E hmM hsandwich⟩

/-- **Friedman, Lemma 6.7.3 (p. 230)**:
If `E : SpectralFamily 𝕜 H m M` (`m ≤ M`) represents `A` (i.e., `A = ∫_m^{M+ε} λ dE_λ`), then for
every polynomial `p : 𝕜[X]`, `p(A) = ∫_m^{M+ε} p(λ) dE_λ`. -/
theorem aeval_eq_spectralIntegral_poly {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {A : H →L[𝕜] H}
    {m M : ℝ} (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M)
    (hA_eq : A = spectralIntegral E hmM (fun t : ℝ => (t : 𝕜))
      RCLike.continuous_ofReal.continuousOn) (p : 𝕜[X]) :
    Polynomial.aeval A p =
      spectralIntegral E hmM (fun t : ℝ => p.eval (t : 𝕜))
        (p.continuous.comp RCLike.continuous_ofReal).continuousOn := by
  refine p.induction_on (fun c => ?_) (fun q₁ q₂ h₁ h₂ => ?_) (fun n c ih => ?_)
  · simp only [aeval_C, eval_C, Algebra.algebraMap_eq_smul_one]
    have hfun : (fun _ : ℝ => c) = fun t : ℝ => c * (1 : 𝕜) := by ext t; rw [mul_one]
    have h1 := spectralIntegral_smul E hmM c (continuousOn_const (c := (1 : 𝕜)))
    rw [spectralIntegral_one E hmM] at h1
    simpa only [mul_one] using h1.symm
  · rw [map_add, h₁, h₂, ← spectralIntegral_add E hmM]
    congr 1; ext t; simp
  · rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul]
    have hpow : ∀ k : ℕ, A ^ k =
        spectralIntegral E hmM (fun t : ℝ => (t : 𝕜) ^ k)
          ((continuous_pow k).comp RCLike.continuous_ofReal).continuousOn := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero]
        exact (spectralIntegral_one E hmM).symm
      | succ k ihk =>
        rw [pow_succ, ihk, hA_eq, ← spectralIntegral_mul E hmM]
        congr 1; ext t; rw [pow_succ]
    rw [hpow (n + 1), ← spectralIntegral_smul E hmM c]
    congr 1; ext t; simp [eval_mul, eval_C, eval_pow, eval_X]

/-- **Friedman, Corollary 6.7.4 (p. 230, eq. (6.7.6))**:
If `E : SpectralFamily 𝕜 H m M` (`m ≤ M`) represents `A`, then for any `x ∈ H`, any polynomial
`p : 𝕜[X]`, and any `ε > 0`, the scalar Riemann–Stieltjes sums
`∑_k p(μ_k) ⟪E(Δ_k) x, x⟫_𝕜` converge to `⟪p(A) x, x⟫_𝕜` as the mesh tends to `0`.

(Note on inner product convention: in Mathlib `⟪·, ·⟫` is linear in the second slot and
conjugate-linear in the first; for `⟪x, p(A) x⟫_𝕜` this equals `∑ p(μ_k) ⟪x, E(Δ_k) x⟫_𝕜`
without conjugation, matching Friedman's `(p(A) x, x) = ∫_m^{M+ε} p(λ) d(E_λ x, x)`.) -/
theorem inner_aeval_eq_tendsto_scalarRiemannStieltjesSum {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {A : H →L[𝕜] H}
    {m M ε : ℝ} (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M) (hε : 0 < ε)
    (hA_eq : A = spectralIntegral E hmM (fun t : ℝ => (t : 𝕜))
      RCLike.continuous_ofReal.continuousOn) (p : 𝕜[X]) (x : H) :
    ∀ η > 0, ∃ δ > 0, ∀ P : TaggedPartition m (M + ε), P.mesh < δ →
      ‖scalarRiemannStieltjesSum (fun lam => ⟪x, E lam x⟫_𝕜) (fun t => p.eval (t : 𝕜)) P -
        ⟪x, Polynomial.aeval A p x⟫_𝕜‖ < η := by
  intro η hη
  by_cases hx : x = 0
  · refine ⟨1, zero_lt_one, fun P _ => ?_⟩
    subst hx
    simp only [scalarRiemannStieltjesSum, map_zero, inner_zero_left, sub_self, mul_zero,
      Finset.sum_const_zero, norm_zero]
    exact hη
  have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hp_cont : Continuous (fun t : ℝ => p.eval (t : 𝕜)) :=
    p.continuous.comp RCLike.continuous_ofReal
  have htend := tendsto_riemannStieltjesSum_spectralIntegral E hmM hε hp_cont.continuousOn
    hp_cont.continuousOn (fun _ _ => rfl)
  obtain ⟨δ, hδ, hP⟩ := htend (η / ‖x‖ ^ 2) (div_pos hη hx2)
  refine ⟨δ, hδ, fun P hmesh => ?_⟩
  rw [← inner_riemannStieltjesSum_right E (fun t => p.eval (t : 𝕜)) P x x,
    aeval_eq_spectralIntegral_poly E hmM hA_eq p, ← inner_sub_right,
    ← ContinuousLinearMap.sub_apply]
  calc ‖⟪x, (riemannStieltjesSum E (fun t => p.eval (t : 𝕜)) P -
          spectralIntegral E hmM (fun t => p.eval (t : 𝕜)) hp_cont.continuousOn) x⟫_𝕜‖
      ≤ ‖x‖ * ‖(riemannStieltjesSum E (fun t => p.eval (t : 𝕜)) P -
          spectralIntegral E hmM (fun t => p.eval (t : 𝕜)) hp_cont.continuousOn) x‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖riemannStieltjesSum E (fun t => p.eval (t : 𝕜)) P -
          spectralIntegral E hmM (fun t => p.eval (t : 𝕜)) hp_cont.continuousOn‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ x) (norm_nonneg x)
    _ = ‖riemannStieltjesSum E (fun t => p.eval (t : 𝕜)) P -
          spectralIntegral E hmM (fun t => p.eval (t : 𝕜)) hp_cont.continuousOn‖ * ‖x‖ ^ 2 := by
        ring
    _ < (η / ‖x‖ ^ 2) * ‖x‖ ^ 2 := mul_lt_mul_of_pos_right (hP P hmesh) hx2
    _ = η := div_mul_cancel₀ η hx2.ne'

/-- Sesquilinear form of Corollary 6.7.4: for any `x, y ∈ H`, any polynomial `p : 𝕜[X]`, and any
`ε > 0`, `∑_k p(μ_k) ⟪y, E(Δ_k) x⟫_𝕜 → ⟪y, p(A) x⟫_𝕜` as the mesh tends to `0`. -/
theorem inner_aeval_pair_eq_tendsto_scalarRiemannStieltjesSum {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {A : H →L[𝕜] H}
    {m M ε : ℝ} (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M) (hε : 0 < ε)
    (hA_eq : A = spectralIntegral E hmM (fun t : ℝ => (t : 𝕜))
      RCLike.continuous_ofReal.continuousOn) (p : 𝕜[X]) (x y : H) :
    ∀ η > 0, ∃ δ > 0, ∀ P : TaggedPartition m (M + ε), P.mesh < δ →
      ‖scalarRiemannStieltjesSum (fun lam => ⟪y, E lam x⟫_𝕜) (fun t => p.eval (t : 𝕜)) P -
        ⟪y, Polynomial.aeval A p x⟫_𝕜‖ < η := by
  intro η hη
  by_cases hxy : ‖y‖ * ‖x‖ = 0
  · refine ⟨1, zero_lt_one, fun P _ => ?_⟩
    rcases mul_eq_zero.mp hxy with hy | hx
    · have hy0 : y = 0 := norm_eq_zero.mp hy
      subst hy0
      simp only [scalarRiemannStieltjesSum, inner_zero_left, sub_self, mul_zero,
        Finset.sum_const_zero, norm_zero]
      exact hη
    · have hx0 : x = 0 := norm_eq_zero.mp hx
      subst hx0
      simp only [scalarRiemannStieltjesSum, map_zero, inner_zero_right, sub_self, mul_zero,
        Finset.sum_const_zero, norm_zero]
      exact hη
  have hxy_pos : 0 < ‖y‖ * ‖x‖ :=
    lt_of_le_of_ne (mul_nonneg (norm_nonneg y) (norm_nonneg x)) (Ne.symm hxy)
  have hp_cont : Continuous (fun t : ℝ => p.eval (t : 𝕜)) :=
    p.continuous.comp RCLike.continuous_ofReal
  have htend := tendsto_riemannStieltjesSum_spectralIntegral E hmM hε hp_cont.continuousOn
    hp_cont.continuousOn (fun _ _ => rfl)
  obtain ⟨δ, hδ, hP⟩ := htend (η / (‖y‖ * ‖x‖)) (div_pos hη hxy_pos)
  refine ⟨δ, hδ, fun P hmesh => ?_⟩
  rw [← inner_riemannStieltjesSum_right E (fun t => p.eval (t : 𝕜)) P x y,
    aeval_eq_spectralIntegral_poly E hmM hA_eq p, ← inner_sub_right,
    ← ContinuousLinearMap.sub_apply]
  calc ‖⟪y, (riemannStieltjesSum E (fun t => p.eval (t : 𝕜)) P -
          spectralIntegral E hmM (fun t => p.eval (t : 𝕜)) hp_cont.continuousOn) x⟫_𝕜‖
      ≤ ‖y‖ * ‖(riemannStieltjesSum E (fun t => p.eval (t : 𝕜)) P -
          spectralIntegral E hmM (fun t => p.eval (t : 𝕜)) hp_cont.continuousOn) x‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖riemannStieltjesSum E (fun t => p.eval (t : 𝕜)) P -
          spectralIntegral E hmM (fun t => p.eval (t : 𝕜)) hp_cont.continuousOn‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ x) (norm_nonneg y)
    _ = ‖riemannStieltjesSum E (fun t => p.eval (t : 𝕜)) P -
          spectralIntegral E hmM (fun t => p.eval (t : 𝕜)) hp_cont.continuousOn‖ * (‖y‖ * ‖x‖) := by
        ring
    _ < (η / (‖y‖ * ‖x‖)) * (‖y‖ * ‖x‖) := mul_lt_mul_of_pos_right (hP P hmesh) hxy_pos
    _ = η := div_mul_cancel₀ η hxy_pos.ne'

end AnalysisBase.FunctionalAnalysis
