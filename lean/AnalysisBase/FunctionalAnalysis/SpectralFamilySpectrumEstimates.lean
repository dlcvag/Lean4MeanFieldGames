/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.SpectralFamilyRightLimit

/-! # Spectral integral estimates behind the spectrum characterization

Auxiliary results on spectral integrals `∫ f dE`: commutation with every `E λ`, congruence,
vanishing of integrands supported off an interval where `E` is constant, the representation of
`A - lam₀ • 1` as a spectral integral, and the norm estimates on increments `(E β - E α) x` used in
Friedman §6.8 to read the spectrum and the eigenvalues of `A` from the spectral family. -/

open scoped InnerProductSpace Topology

open Filter Set

namespace AnalysisBase.FunctionalAnalysis
open AnalysisBase.FunctionalAnalysis.SpectralFamilySpectrum

section Helpers

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {m M : ℝ}

/-- Pythagorean identity for operator Riemann–Stieltjes sums:
`‖riemannStieltjesSum E f P x‖ ^ 2 = ∑ k, ‖f (P.tags k)‖ ^ 2 * ‖(E Δ_k) x‖ ^ 2`. -/
private lemma norm_riemannStieltjesSum_apply_sq {a b : ℝ} (E : SpectralFamily 𝕜 H m M)
    (f : ℝ → 𝕜) (P : TaggedPartition a b) (x : H) :
    ‖riemannStieltjesSum E f P x‖ ^ 2 =
      ∑ k : Fin P.n, ‖f (P.tags k)‖ ^ 2 *
        ‖(E (P.pts k.succ) - E (P.pts k.castSucc)) x‖ ^ 2 := by
  let Δ : Fin P.n → H →L[𝕜] H := fun k => E (P.pts k.succ) - E (P.pts k.castSucc)
  let T : Fin P.n → H := fun k => f (P.tags k) • Δ k x
  have hΔ_le : ∀ k : Fin P.n, P.pts k.castSucc ≤ P.pts k.succ :=
    fun k => (P.strictMono Fin.castSucc_lt_succ).le
  have horth : ∀ j k : Fin P.n, j ≠ k → ⟪T j, T k⟫_𝕜 = 0 := by
    intro j k hjk
    have hj := (E.isStarProjection_sub (hΔ_le j)).isSelfAdjoint
    have hmul0 : Δ j * Δ k = 0 := by
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · exact E.sub_mul_sub_eq_zero (hΔ_le j)
          (P.strictMono.monotone (by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega))
          (hΔ_le k)
      · have h0 := E.sub_mul_sub_eq_zero (hΔ_le k)
          (P.strictMono.monotone (by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega))
          (hΔ_le j)
        have hcomm : Commute (Δ k) (Δ j) :=
          ((E.commute _ _).sub_left (E.commute _ _)).sub_right
            ((E.commute _ _).sub_left (E.commute _ _))
        rwa [hcomm.eq] at h0
    have hsym : ∀ u v : H, ⟪Δ j u, v⟫_𝕜 = ⟪u, Δ j v⟫_𝕜 :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hj
    have h0' : ⟪Δ j x, Δ k x⟫_𝕜 = 0 := by
      calc ⟪Δ j x, Δ k x⟫_𝕜 = ⟪x, Δ j (Δ k x)⟫_𝕜 := hsym x (Δ k x)
        _ = ⟪x, (Δ j * Δ k) x⟫_𝕜 := rfl
        _ = 0 := by rw [hmul0, zero_apply, inner_zero_right]
    dsimp only [T]
    rw [inner_smul_left, inner_smul_right, h0', mul_zero, mul_zero]
  have hsum_apply : riemannStieltjesSum E f P x = ∑ k : Fin P.n, T k := by
    dsimp only [riemannStieltjesSum, T, Δ]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]
  have hre : RCLike.re ⟪riemannStieltjesSum E f P x, riemannStieltjesSum E f P x⟫_𝕜 =
      ∑ k : Fin P.n, RCLike.re ⟪T k, T k⟫_𝕜 := by
    rw [hsum_apply, sum_inner, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum, Finset.sum_eq_single j (fun k _ hkj => horth j k hkj.symm)
      (fun hj => absurd (Finset.mem_univ j) hj)]
  simpa only [inner_self_eq_norm_sq, RCLike.ofReal_pow, RCLike.ofReal_re, T, Δ, norm_smul,
    mul_pow] using hre

/-- Summing `‖(E Δ_k) y‖ ^ 2` over any partition of `[m, M + 1]` equals `‖y‖ ^ 2`. -/
private lemma sum_norm_proj_diff_sq (E : SpectralFamily 𝕜 H m M) (P : TaggedPartition m (M + 1))
    (y : H) : ∑ k : Fin P.n, ‖(E (P.pts k.succ) - E (P.pts k.castSucc)) y‖ ^ 2 = ‖y‖ ^ 2 := by
  have hpyth := norm_riemannStieltjesSum_apply_sq E (fun _ => (1 : 𝕜)) P y
  rw [riemannStieltjesSum_one E zero_lt_one P, one_apply_eq_self] at hpyth
  simpa using hpyth.symm

/-- Every finite subset `S₀ ⊆ [a, b]` (`a < b`) is contained in the grid points of a partition
`P : TaggedPartition a b` of arbitrarily small mesh `P.mesh < δ`. -/
private lemma exists_partition_mem_pts_mesh_lt {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (S₀ : Finset ℝ) (hS₀ : ∀ x ∈ S₀, x ∈ Set.Icc a b) :
    ∃ P : TaggedPartition a b, P.mesh < δ ∧ ∀ x ∈ S₀, x ∈ Set.range P.pts := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / (b - a) by positivity)
  let P₀ := TaggedPartition.uniform hab N
  have hP₀_mesh : P₀.mesh < δ := by
    rw [TaggedPartition.mesh_uniform]
    have hba : 0 < b - a := sub_pos.mpr hab
    rw [one_div, lt_div_iff₀ hba] at hN
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))]
    calc b - a < (δ * ((N : ℝ) + 1)) := by
          nlinarith [mul_inv_cancel₀ (by positivity : ((N : ℝ) + 1) ≠ 0)]
      _ = δ * ((N + 1 : ℕ) : ℝ) := by push_cast; ring
  let S : Finset ℝ := Finset.univ.image P₀.pts ∪ S₀
  have haS : a ∈ S := Finset.mem_union_left S₀
    (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, P₀.first_eq⟩)
  have hbS : b ∈ S := Finset.mem_union_left S₀
    (Finset.mem_image.mpr ⟨Fin.last P₀.n, Finset.mem_univ _, P₀.last_eq⟩)
  have hSsub : ∀ x ∈ S, x ∈ Set.Icc a b := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx0 | hxS₀
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx0
      exact P₀.pts_mem_Icc i
    · exact hS₀ x hxS₀
  let P := TaggedPartition.ofFinset hab S haS hbS hSsub
  have hrange : Set.range P.pts = (S : Set ℝ) := TaggedPartition.range_ofFinset hab S haS hbS hSsub
  refine ⟨P, ?_, fun x hx => ?_⟩
  · refine lt_of_le_of_lt ?_ hP₀_mesh
    dsimp only [TaggedPartition.mesh]
    apply Finset.sup'_le
    intro k _
    classical
    let sIdx : Finset (Fin (P₀.n + 1)) :=
      Finset.univ.filter (fun j => P.pts k.castSucc < P₀.pts j)
    have hsIdx_ne : sIdx.Nonempty := ⟨Fin.last P₀.n, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by
        rw [P₀.last_eq]
        exact (P.strictMono Fin.castSucc_lt_succ).trans_le (P.pts_mem_Icc k.succ).2⟩⟩
    let j := sIdx.min' hsIdx_ne
    have hj_gt : P.pts k.castSucc < P₀.pts j := (Finset.mem_filter.mp (sIdx.min'_mem hsIdx_ne)).2
    have hj0 : j ≠ 0 := by
      intro h0
      have := hj_gt
      rw [h0, P₀.first_eq] at this
      exact (P.pts_mem_Icc k.castSucc).1.not_gt this
    obtain ⟨i, hi⟩ : ∃ i : Fin P₀.n, j = i.succ := by
      cases hjv : j.val with
      | zero => exact absurd (Fin.ext hjv) hj0
      | succ m =>
        refine ⟨⟨m, by have := j.isLt; omega⟩, Fin.ext ?_⟩
        simp only [Fin.val_succ, hjv]
    have hi_le : P₀.pts i.castSucc ≤ P.pts k.castSucc := by
      by_contra hlt
      push Not at hlt
      have hmem : i.castSucc ∈ sIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hle : j ≤ i.castSucc := Finset.min'_le sIdx i.castSucc hmem
      rw [hi] at hle
      exact (Fin.castSucc_lt_succ (i := i)).not_ge hle
    have hi_ge : P.pts k.succ ≤ P₀.pts i.succ := by
      by_contra hlt
      push Not at hlt
      have hinS : P₀.pts i.succ ∈ S := Finset.mem_union_left S₀
        (Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩)
      have hinRange : P₀.pts i.succ ∈ Set.range P.pts := by
        rw [hrange]; exact Finset.mem_coe.mpr hinS
      obtain ⟨r, hr⟩ := hinRange
      rw [hi, ← hr] at hj_gt
      rw [← hr] at hlt
      have hr1 : k.castSucc < r := P.strictMono.lt_iff_lt.mp hj_gt
      have hr2 : r < k.succ := P.strictMono.lt_iff_lt.mp hlt
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hr1 hr2
      omega
    calc P.pts k.succ - P.pts k.castSucc
        ≤ P₀.pts i.succ - P₀.pts i.castSucc := by linarith
      _ ≤ P₀.mesh := P₀.sub_le_mesh i
  · rw [hrange]
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ hx)

/-- A grid point of `P` cannot lie strictly inside `(P.pts k.castSucc, P.pts k.succ)`. -/
private lemma not_mem_Ioo_pts {a b : ℝ} (P : TaggedPartition a b) (k : Fin P.n) {z : ℝ}
    (hz : z ∈ Set.range P.pts) : ¬ (P.pts k.castSucc < z ∧ z < P.pts k.succ) := by
  rintro ⟨h1, h2⟩
  obtain ⟨r, rfl⟩ := hz
  have hr1 : k.castSucc < r := P.strictMono.lt_iff_lt.mp h1
  have hr2 : r < k.succ := P.strictMono.lt_iff_lt.mp h2
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hr1 hr2
  omega

namespace SpectralFamilySpectrum

/-- Every projection `E lam` commutes with `spectralIntegral E hmM f hf`. -/
lemma spectralIntegral_commute_proj (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M)
    (f : ℝ → 𝕜) (hf : ContinuousOn f (Set.Icc m M)) (lam : ℝ) :
    Commute (E lam) (spectralIntegral E hmM f hf) := by
  let S := spectralIntegral E hmM f hf
  have htend := tendsto_riemannStieltjesSum_spectralIntegral E hmM zero_lt_one hf
    (hf.comp (continuous_id.min continuous_const).continuousOn fun t ht =>
      ⟨le_min ht.1 hmM, min_le_right t M⟩)
    (fun t ht => by simp [min_eq_left ht.2])
  have hcomm_norm : ∀ η > 0, ‖E lam * S - S * E lam‖ < η := by
    intro η hη
    obtain ⟨δ, hδ, hP_bound⟩ := htend (η / 2) (half_pos hη)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / (M + 1 - m) by
      have : 0 < M + 1 - m := by linarith
      positivity)
    let P := TaggedPartition.uniform (show m < M + 1 by linarith) N
    have hP_mesh : P.mesh < δ := by
      rw [TaggedPartition.mesh_uniform]
      have hpos : 0 < M + 1 - m := by linarith
      rw [one_div, lt_div_iff₀ hpos] at hN
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))]
      calc M + 1 - m < δ * ((N : ℝ) + 1) := by
            nlinarith [mul_inv_cancel₀ (by positivity : ((N : ℝ) + 1) ≠ 0)]
        _ = δ * ((N + 1 : ℕ) : ℝ) := by push_cast; ring
    let f' : ℝ → 𝕜 := fun t => f (min t M)
    have hcommP : Commute (E lam) (riemannStieltjesSum E f' P) := by
      ext x
      simp only [mul_apply_eq_comp, riemannStieltjesSum, FunLike.coe_sum,
        Finset.sum_apply, smul_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      have h1 : E lam * (E (P.pts k.succ) - E (P.pts k.castSucc)) =
          (E (P.pts k.succ) - E (P.pts k.castSucc)) * E lam :=
        ((E.commute lam (P.pts k.succ)).sub_right (E.commute lam (P.pts k.castSucc))).eq
      exact congrArg (fun U => U x) h1
    have heq : E lam * S - S * E lam =
        E lam * (S - riemannStieltjesSum E f' P) + (riemannStieltjesSum E f' P - S) * E lam := by
      rw [mul_sub, sub_mul, hcommP.eq]
      abel
    have hE_norm : ‖E lam‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound (E lam) zero_le_one fun x =>
      by rw [one_mul]; exact norm_isStarProjection_apply_le (E.isStarProjection lam) x
    have hSP : ‖riemannStieltjesSum E f' P - S‖ < η / 2 := hP_bound P hP_mesh
    calc ‖E lam * S - S * E lam‖
        ≤ ‖E lam * (S - riemannStieltjesSum E f' P)‖ +
            ‖(riemannStieltjesSum E f' P - S) * E lam‖ := by
              rw [heq]; exact norm_add_le _ _
      _ ≤ ‖E lam‖ * ‖S - riemannStieltjesSum E f' P‖ +
            ‖riemannStieltjesSum E f' P - S‖ * ‖E lam‖ :=
              add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
                (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ 1 * ‖riemannStieltjesSum E f' P - S‖ + ‖riemannStieltjesSum E f' P - S‖ * 1 := by
            rw [norm_sub_rev S]
            gcongr
      _ < 1 * (η / 2) + (η / 2) * 1 := by gcongr
      _ = η := by ring
  have hzero : ‖E lam * S - S * E lam‖ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    exact (hcomm_norm _ hpos).false
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

end SpectralFamilySpectrum

namespace SpectralFamilySpectrum

/-- Congruence for `spectralIntegral`: integrands agreeing on `[m, M]` give the same integral. -/
lemma spectralIntegral_congr (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M)
    {f₁ f₂ : ℝ → 𝕜} (hf₁ : ContinuousOn f₁ (Set.Icc m M)) (hf₂ : ContinuousOn f₂ (Set.Icc m M))
    (heq : ∀ t ∈ Set.Icc m M, f₁ t = f₂ t) :
    spectralIntegral E hmM f₁ hf₁ = spectralIntegral E hmM f₂ hf₂ := by
  have ht₁ := tendsto_riemannStieltjesSum_spectralIntegral E hmM zero_lt_one hf₁
    (hf₁.comp (continuous_id.min continuous_const).continuousOn fun t ht =>
      ⟨le_min ht.1 hmM, min_le_right t M⟩)
    (fun t ht => by simp [min_eq_left ht.2])
  have ht₂ := tendsto_riemannStieltjesSum_spectralIntegral E hmM zero_lt_one hf₂
    (hf₂.comp (continuous_id.min continuous_const).continuousOn fun t ht =>
      ⟨le_min ht.1 hmM, min_le_right t M⟩)
    (fun t ht => by simp [min_eq_left ht.2])
  refine spectralIntegral_indep_extension_and_eps E hmM zero_lt_one zero_lt_one
    (fun t ht => ?_) ht₁ ht₂
  simp only [Function.comp_apply, id_eq, min_eq_left ht.2]
  exact heq t ht

end SpectralFamilySpectrum

/-- Linearity helper: `∫ (f - g) dE = ∫ f dE - ∫ g dE`. -/
private lemma spectralIntegral_sub (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M)
    {f g : ℝ → 𝕜} (hf : ContinuousOn f (Set.Icc m M)) (hg : ContinuousOn g (Set.Icc m M)) :
    spectralIntegral E hmM (fun t => f t - g t) (hf.sub hg) =
      spectralIntegral E hmM f hf - spectralIntegral E hmM g hg := by
  have hgneg : ContinuousOn (fun t => -g t) (Set.Icc m M) := hg.neg
  have hneg_eq : spectralIntegral E hmM (fun t => -g t) hgneg =
      -spectralIntegral E hmM g hg := by
    rw [← neg_one_smul 𝕜, ← spectralIntegral_smul E hmM (-1 : 𝕜) hg]
    exact spectralIntegral_congr E hmM _ _ fun t _ => by simp
  have hsub_eq : spectralIntegral E hmM (fun t => f t - g t) (hf.sub hg) =
      spectralIntegral E hmM (fun t => f t + (-g t)) (hf.add hgneg) :=
    spectralIntegral_congr E hmM _ _ fun t _ => sub_eq_add_neg _ _
  rw [hsub_eq, spectralIntegral_add E hmM hf hgneg, hneg_eq, sub_eq_add_neg]

namespace SpectralFamilySpectrum

/-- The operator `A - lam₀ • 1` is the spectral integral `∫ (λ - lam₀) dE_λ` of the shifted identity
function, when `A = ∫ λ dE_λ`. -/
lemma sub_ofReal_smul_one_eq_spectralIntegral
    {A : H →L[𝕜] H} (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M)
    (hA_eq : A = spectralIntegral E hmM (fun t : ℝ => (t : 𝕜))
      RCLike.continuous_ofReal.continuousOn)
    (lam₀ : ℝ) :
    A - (lam₀ : 𝕜) • (1 : H →L[𝕜] H) =
      spectralIntegral E hmM (fun t : ℝ => (t : 𝕜) - (lam₀ : 𝕜))
        (RCLike.continuous_ofReal.sub continuous_const).continuousOn := by
  have hc : ContinuousOn (fun _ : ℝ => (lam₀ : 𝕜)) (Set.Icc m M) := continuousOn_const
  have h1 := spectralIntegral_smul E hmM (lam₀ : 𝕜) (continuousOn_const (c := (1 : 𝕜)))
  rw [spectralIntegral_one] at h1
  have hconst_eq : spectralIntegral E hmM (fun _ : ℝ => (lam₀ : 𝕜)) hc =
      (lam₀ : 𝕜) • (1 : H →L[𝕜] H) :=
    (spectralIntegral_congr E hmM hc _ fun _ _ => (mul_one _).symm).trans h1
  rw [hA_eq, ← hconst_eq, ← spectralIntegral_sub]

end SpectralFamilySpectrum

namespace SpectralFamilySpectrum

/-- **Friedman, eq. (6.8.2) (p. 234)**: if `α < β`, `E` is constant on `(α, β)`, and `f, g` are
continuous on `[m, M]` with `f t = g t` on `[m, M]` outside `(α, β)`, then
`∫_m^{M+ε} f dE = ∫_m^{M+ε} g dE`. -/
lemma spectralIntegral_eq_of_eqOn_compl_Ioo (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M)
    {α β : ℝ} (hαβ : α < β) (hconst : ∀ s ∈ Set.Ioo α β, ∀ t ∈ Set.Ioo α β, E s = E t)
    {f g : ℝ → 𝕜} (hf : ContinuousOn f (Set.Icc m M)) (hg : ContinuousOn g (Set.Icc m M))
    (heq : ∀ t ∈ Set.Icc m M, t ≤ α ∨ β ≤ t → f t = g t) :
    spectralIntegral E hmM f hf = spectralIntegral E hmM g hg := by
  let h : ℝ → 𝕜 := fun t => f t - g t
  have hh : ContinuousOn h (Set.Icc m M) := hf.sub hg
  have hh_zero : ∀ t ∈ Set.Icc m M, t ≤ α ∨ β ≤ t → h t = 0 := fun t ht hside =>
    sub_eq_zero.mpr (heq t ht hside)
  rw [← sub_eq_zero, ← spectralIntegral_sub E hmM hf hg]
  let S := spectralIntegral E hmM h hh
  let h' : ℝ → 𝕜 := fun t => h (min t M)
  have hh' : ContinuousOn h' (Set.Icc m (M + 1)) :=
    hh.comp (continuous_id.min continuous_const).continuousOn fun t ht =>
      ⟨le_min ht.1 hmM, min_le_right t M⟩
  have htend := tendsto_riemannStieltjesSum_spectralIntegral E hmM zero_lt_one hh hh'
    (fun t ht => by simp [h', min_eq_left ht.2])
  have huc : UniformContinuousOn h' (Set.Icc m (M + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hh'
  have hS_bound : ∀ η > 0, ‖S‖ ≤ 2 * η := by
    intro η hη
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ₁, hδ₁, huc₁⟩ := huc η hη
    obtain ⟨δ₂, hδ₂, hP₂⟩ := htend η hη
    let S₀ : Finset ℝ := ({α, β} : Finset ℝ).filter (fun x => x ∈ Set.Icc m (M + 1))
    let δ := min δ₁ (min δ₂ ((β - α) / 2))
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (half_pos (sub_pos.mpr hαβ)))
    obtain ⟨P, hP_mesh, hP_pts⟩ :=
      exists_partition_mem_pts_mesh_lt (show m < M + 1 by linarith) hδ S₀
        (fun x hx => (Finset.mem_filter.mp hx).2)
    have hSP_norm : ‖riemannStieltjesSum E h' P - S‖ < η :=
      hP₂ P (hP_mesh.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    refine ContinuousLinearMap.opNorm_le_bound S (by positivity) fun x => ?_
    have hterm_le : ∀ k : Fin P.n,
        ‖h' (P.tags k)‖ ^ 2 * ‖(E (P.pts k.succ) - E (P.pts k.castSucc)) x‖ ^ 2 ≤
          η ^ 2 * ‖(E (P.pts k.succ) - E (P.pts k.castSucc)) x‖ ^ 2 := by
      intro k
      have hk_lt : P.pts k.castSucc < P.pts k.succ := P.strictMono Fin.castSucc_lt_succ
      have hk_c := P.pts_mem_Icc k.castSucc
      have hk_s := P.pts_mem_Icc k.succ
      have hk_tag := P.tag_mem k
      have hno_α : ¬ (P.pts k.castSucc < α ∧ α < P.pts k.succ) := fun hmem =>
        not_mem_Ioo_pts P k (hP_pts α (Finset.mem_filter.mpr
          ⟨by simp, ⟨hk_c.1.trans hmem.1.le, hmem.2.le.trans hk_s.2⟩⟩)) hmem
      have hno_β : ¬ (P.pts k.castSucc < β ∧ β < P.pts k.succ) := fun hmem =>
        not_mem_Ioo_pts P k (hP_pts β (Finset.mem_filter.mpr
          ⟨by simp, ⟨hk_c.1.trans hmem.1.le, hmem.2.le.trans hk_s.2⟩⟩)) hmem
      by_cases hk_le_α : P.pts k.succ ≤ α
      · have ht0 : h' (P.tags k) = 0 := hh_zero (min (P.tags k) M)
          ⟨le_min (hk_c.1.trans hk_tag.1) hmM, min_le_right _ _⟩
          (Or.inl ((min_le_left _ _).trans (hk_tag.2.trans hk_le_α)))
        rw [ht0, norm_zero, sq, zero_mul, zero_mul]
        exact mul_nonneg (sq_nonneg η) (sq_nonneg _)
      push Not at hk_le_α
      have hα_le_c : α ≤ P.pts k.castSucc := by
        by_contra hgt; push Not at hgt; exact hno_α ⟨hgt, hk_le_α⟩
      by_cases hβ_le_c : β ≤ P.pts k.castSucc
      · by_cases hMc : M < P.pts k.castSucc
        · have hdiff : E (P.pts k.succ) - E (P.pts k.castSucc) = 0 := by
            rw [E.eq_one_of_gt _ (hMc.trans hk_lt), E.eq_one_of_gt _ hMc, sub_self]
          simp [hdiff]
        · push Not at hMc
          have htag_ge : β ≤ min (P.tags k) M := le_min (hβ_le_c.trans hk_tag.1) (hβ_le_c.trans hMc)
          have ht0 : h' (P.tags k) = 0 := hh_zero (min (P.tags k) M)
            ⟨le_min (hk_c.1.trans hk_tag.1) hmM, min_le_right _ _⟩ (Or.inr htag_ge)
          rw [ht0, norm_zero, sq, zero_mul, zero_mul]
          exact mul_nonneg (sq_nonneg η) (sq_nonneg _)
      push Not at hβ_le_c
      have hs_le_β : P.pts k.succ ≤ β := by
        by_contra hgt; push Not at hgt; exact hno_β ⟨hβ_le_c, hgt⟩
      have hnot_both : ¬ (P.pts k.castSucc = α ∧ P.pts k.succ = β) := by
        rintro ⟨h1, h2⟩
        have hsub' := P.sub_le_mesh k
        have hhalf : P.mesh < (β - α) / 2 :=
          hP_mesh.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        rw [h1, h2] at hsub'
        linarith
      rcases eq_or_lt_of_le hα_le_c with hc_eq | hc_gt
      · by_cases hMα : M < α
        · have hdiff : E (P.pts k.succ) - E (P.pts k.castSucc) = 0 := by
            rw [E.eq_one_of_gt _ (hMα.trans (hc_eq.symm ▸ hk_lt)),
              E.eq_one_of_gt _ (hMα.trans_eq hc_eq), sub_self]
          simp [hdiff]
        · push Not at hMα
          have hα_in : α ∈ Set.Icc m (M + 1) := ⟨hc_eq ▸ hk_c.1, hMα.trans (by linarith)⟩
          have htag_in : P.tags k ∈ Set.Icc m (M + 1) :=
            ⟨hk_c.1.trans hk_tag.1, hk_tag.2.trans hk_s.2⟩
          have hdist : dist (P.tags k) α < δ₁ := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hk_tag.1, hc_eq])]
            have hlt1 : P.mesh < δ₁ := hP_mesh.trans_le (min_le_left _ _)
            linarith [hk_tag.2, P.sub_le_mesh k]
          have huc' := huc₁ (P.tags k) htag_in α hα_in hdist
          have hα0 : h' α = 0 := hh_zero (min α M)
            ⟨le_min hα_in.1 hmM, min_le_right _ _⟩ (Or.inl (min_le_left _ _))
          rw [dist_eq_norm, hα0, sub_zero] at huc'
          gcongr
      · rcases eq_or_lt_of_le hs_le_β with hs_eq | hs_lt
        · by_cases hMβ : M < β
          · let r : ℝ := max α M + (β - max α M) / 2
            have hmax_lt : max α M < β := max_lt hαβ hMβ
            have hr_in : r ∈ Set.Ioo α β :=
              ⟨lt_of_le_of_lt (le_max_left α M) (by dsimp [r]; linarith),
               by dsimp [r]; linarith⟩
            have hr_gtM : M < r := lt_of_le_of_lt (le_max_right α M) (by dsimp [r]; linarith)
            have hc_in : P.pts k.castSucc ∈ Set.Ioo α β := ⟨hc_gt, hk_lt.trans_le hs_le_β⟩
            have hEc : E (P.pts k.castSucc) = 1 :=
              (hconst _ hc_in _ hr_in).trans (E.eq_one_of_gt r hr_gtM)
            have hdiff : E (P.pts k.succ) - E (P.pts k.castSucc) = 0 := by
              rw [hs_eq, E.eq_one_of_gt β hMβ, hEc, sub_self]
            simp [hdiff]
          · push Not at hMβ
            have hβ_in : β ∈ Set.Icc m (M + 1) :=
              ⟨hk_c.1.trans (hk_lt.le.trans hs_eq.le), hMβ.trans (by linarith)⟩
            have htag_in : P.tags k ∈ Set.Icc m (M + 1) :=
              ⟨hk_c.1.trans hk_tag.1, hk_tag.2.trans hk_s.2⟩
            have hdist : dist (P.tags k) β < δ₁ := by
              rw [Real.dist_eq, abs_of_nonpos (by linarith [hk_tag.2, hs_eq]), neg_sub]
              have hlt1 : P.mesh < δ₁ := hP_mesh.trans_le (min_le_left _ _)
              linarith [hk_tag.1, P.sub_le_mesh k]
            have huc' := huc₁ (P.tags k) htag_in β hβ_in hdist
            have hβ0 : h' β = 0 := by
              change h (min β M) = 0
              rw [min_eq_left hMβ]
              exact hh_zero β ⟨hβ_in.1, hMβ⟩ (Or.inr le_rfl)
            rw [dist_eq_norm, hβ0, sub_zero] at huc'
            gcongr
        · have hdiff : E (P.pts k.succ) - E (P.pts k.castSucc) = 0 := by
            rw [hconst _ ⟨hc_gt.trans hk_lt, hs_lt⟩ _ ⟨hc_gt, hk_lt.trans hs_lt⟩, sub_self]
          simp [hdiff]
    have hSP_x_sq : ‖riemannStieltjesSum E h' P x‖ ^ 2 ≤ (η * ‖x‖) ^ 2 := by
      rw [norm_riemannStieltjesSum_apply_sq]
      calc ∑ k : Fin P.n, ‖h' (P.tags k)‖ ^ 2 *
              ‖(E (P.pts k.succ) - E (P.pts k.castSucc)) x‖ ^ 2
          ≤ ∑ k : Fin P.n, η ^ 2 * ‖(E (P.pts k.succ) - E (P.pts k.castSucc)) x‖ ^ 2 :=
            Finset.sum_le_sum fun k _ => hterm_le k
        _ = η ^ 2 * ∑ k : Fin P.n, ‖(E (P.pts k.succ) - E (P.pts k.castSucc)) x‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = (η * ‖x‖) ^ 2 := by rw [sum_norm_proj_diff_sq]; ring
    have hSP_x : ‖riemannStieltjesSum E h' P x‖ ≤ η * ‖x‖ := by
      nlinarith [norm_nonneg (riemannStieltjesSum E h' P x), mul_nonneg hη.le (norm_nonneg x)]
    calc ‖S x‖ = ‖(S x - riemannStieltjesSum E h' P x) + riemannStieltjesSum E h' P x‖ := by
            rw [sub_add_cancel]
      _ ≤ ‖S x - riemannStieltjesSum E h' P x‖ + ‖riemannStieltjesSum E h' P x‖ := norm_add_le _ _
      _ = ‖(riemannStieltjesSum E h' P - S) x‖ + ‖riemannStieltjesSum E h' P x‖ := by
            rw [sub_apply, norm_sub_rev]
      _ ≤ ‖riemannStieltjesSum E h' P - S‖ * ‖x‖ + η * ‖x‖ :=
            add_le_add (ContinuousLinearMap.le_opNorm _ x) hSP_x
      _ ≤ η * ‖x‖ + η * ‖x‖ := by gcongr
      _ = 2 * η * ‖x‖ := by ring
  have hS0 : ‖S‖ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have := hS_bound (‖S‖ / 3) (by positivity)
    linarith
  exact norm_le_zero_iff.mp hS0

end SpectralFamilySpectrum

namespace SpectralFamilySpectrum

/-- Master upper and lower norm estimates on an increment `(E β - E α) x` (Friedman §6.8). -/
lemma norm_spectralIntegral_apply_sub_bounds (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M)
    {f : ℝ → 𝕜} (hf : ContinuousOn f (Set.Icc m M)) {α β : ℝ} (hαβ : α ≤ β) (x : H) :
    (∀ C : ℝ, 0 ≤ C → (∀ t ∈ Set.Icc α β, t ∈ Set.Icc m M → ‖f t‖ ≤ C) →
      ‖spectralIntegral E hmM f hf ((E β - E α) x)‖ ≤ C * ‖(E β - E α) x‖) ∧
    (∀ c : ℝ, 0 ≤ c → (∀ t ∈ Set.Icc α β, t ∈ Set.Icc m M → c ≤ ‖f t‖) →
      c * ‖(E β - E α) x‖ ≤ ‖spectralIntegral E hmM f hf ((E β - E α) x)‖) := by
  let S := spectralIntegral E hmM f hf
  let y := (E β - E α) x
  by_cases hm_ge : β ≤ m
  · have hy : y = 0 := by
      have hαm : α ≤ m := hαβ.trans hm_ge
      have h1 : E β = 0 := by
        rcases eq_or_lt_of_le hm_ge with rfl | hlt
        · exact E.apply_left_eq_zero
        · exact E.eq_zero_of_lt _ hlt
      have h2 : E α = 0 := by
        rcases eq_or_lt_of_le hαm with rfl | hlt
        · exact E.apply_left_eq_zero
        · exact E.eq_zero_of_lt _ hlt
      simp [y, h1, h2]
    refine ⟨fun C _ _ => ?_, fun c _ _ => ?_⟩
    · change ‖S y‖ ≤ C * ‖y‖
      rw [hy, map_zero, norm_zero, mul_zero]
    · change c * ‖y‖ ≤ ‖S y‖
      rw [hy, map_zero, norm_zero, mul_zero]
  push Not at hm_ge
  by_cases hM_lt : M < α
  · have hy : y = 0 := by
      simp [y, E.eq_one_of_gt β (hM_lt.trans_le hαβ), E.eq_one_of_gt α hM_lt]
    refine ⟨fun C _ _ => ?_, fun c _ _ => ?_⟩
    · change ‖S y‖ ≤ C * ‖y‖
      rw [hy, map_zero, norm_zero, mul_zero]
    · change c * ‖y‖ ≤ ‖S y‖
      rw [hy, map_zero, norm_zero, mul_zero]
  push Not at hM_lt
  let α' : ℝ := max m α
  let β' : ℝ := min (M + 1) β
  have hα'm : m ≤ α' := le_max_left m α
  have hβ'M : β' ≤ M + 1 := min_le_left (M + 1) β
  have hmβ' : m < β' := lt_min (by linarith) hm_ge
  have hα'M : α' ≤ M := max_le hmM hM_lt
  have hα'β' : α' ≤ β' := max_le (lt_min (by linarith) hm_ge).le (le_min (by linarith) hαβ)
  have hy_eq : (E β' - E α') x = y := by
    have hEα : E α' = E α := by
      dsimp only [α']
      rcases le_total m α with hma | ham
      · rw [max_eq_right hma]
      · rw [max_eq_left ham, E.apply_left_eq_zero]
        rcases eq_or_lt_of_le ham with rfl | hlt
        · exact E.apply_left_eq_zero.symm
        · exact (E.eq_zero_of_lt α hlt).symm
    have hEβ : E β' = E β := by
      dsimp only [β']
      rcases le_total β (M + 1) with hbM | hMb
      · rw [min_eq_right hbM]
      · rw [min_eq_left hMb, E.eq_one_of_gt (M + 1) (by linarith),
          E.eq_one_of_gt β (by linarith)]
    dsimp only [y]
    rw [hEα, hEβ]
  let f' : ℝ → 𝕜 := fun t => f (min t M)
  have hf' : ContinuousOn f' (Set.Icc m (M + 1)) :=
    hf.comp (continuous_id.min continuous_const).continuousOn fun t ht =>
      ⟨le_min ht.1 hmM, min_le_right t M⟩
  have htend := tendsto_riemannStieltjesSum_spectralIntegral E hmM zero_lt_one hf hf'
    (fun t ht => by simp [f', min_eq_left ht.2])
  have hP_est : ∀ η > 0, ∃ P : TaggedPartition m (M + 1),
      ‖riemannStieltjesSum E f' P y - S y‖ < η ∧
      ∀ k : Fin P.n, (∀ C : ℝ, (∀ t ∈ Set.Icc α β, t ∈ Set.Icc m M → ‖f t‖ ≤ C) →
        0 ≤ C → ‖f' (P.tags k)‖ ^ 2 * ‖(E (P.pts k.succ) - E (P.pts k.castSucc)) y‖ ^ 2 ≤
          C ^ 2 * ‖(E (P.pts k.succ) - E (P.pts k.castSucc)) y‖ ^ 2) ∧
      (∀ c : ℝ, (∀ t ∈ Set.Icc α β, t ∈ Set.Icc m M → c ≤ ‖f t‖) →
        0 ≤ c → c ^ 2 * ‖(E (P.pts k.succ) - E (P.pts k.castSucc)) y‖ ^ 2 ≤
          ‖f' (P.tags k)‖ ^ 2 * ‖(E (P.pts k.succ) - E (P.pts k.castSucc)) y‖ ^ 2) := by
    intro η hη
    obtain ⟨δ, hδ, hP⟩ := htend (η / (‖y‖ + 1)) (by positivity)
    let S₀ : Finset ℝ := {α', β'}
    have hS₀ : ∀ z ∈ S₀, z ∈ Set.Icc m (M + 1) := by
      intro z hz
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨hα'm, hα'M.trans (by linarith)⟩
      · exact ⟨hmβ'.le, hβ'M⟩
    obtain ⟨P, hP_mesh, hP_pts⟩ :=
      exists_partition_mem_pts_mesh_lt (show m < M + 1 by linarith) hδ S₀ hS₀
    refine ⟨P, ?_, fun k => ?_⟩
    · refine lt_of_le_of_lt ?_ (lt_of_lt_of_le (mul_lt_mul_of_pos_right (hP P hP_mesh)
        (by positivity : 0 < ‖y‖ + 1)) (by rw [div_mul_cancel₀ _ (by positivity)]))
      rw [← sub_apply]
      calc ‖(riemannStieltjesSum E f' P - S) y‖
          ≤ ‖riemannStieltjesSum E f' P - S‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ y
        _ ≤ ‖riemannStieltjesSum E f' P - S‖ * (‖y‖ + 1) := by gcongr; linarith
    · have hk_lt : P.pts k.castSucc < P.pts k.succ := P.strictMono Fin.castSucc_lt_succ
      have hno_α' := not_mem_Ioo_pts P k (hP_pts α' (by simp [S₀]))
      have hno_β' := not_mem_Ioo_pts P k (hP_pts β' (by simp [S₀]))
      have hout : ∀ (hdisj : P.pts k.succ ≤ α' ∨ β' ≤ P.pts k.castSucc),
          (E (P.pts k.succ) - E (P.pts k.castSucc)) y = 0 := by
        intro hdisj
        rw [← hy_eq, ← mul_apply_eq_comp]
        rcases hdisj with hle1 | hle2
        · rw [E.sub_mul_sub_eq_zero hk_lt.le hle1 hα'β', zero_apply]
        · have h0 := E.sub_mul_sub_eq_zero hα'β' hle2 hk_lt.le
          have hcomm : Commute (E (P.pts k.succ) - E (P.pts k.castSucc)) (E β' - E α') :=
            ((E.commute _ _).sub_left (E.commute _ _)).sub_right
              ((E.commute _ _).sub_left (E.commute _ _))
          rw [← hcomm.eq] at h0
          rw [h0, zero_apply]
      by_cases hk1 : P.pts k.succ ≤ α'
      · have h0 := hout (Or.inl hk1)
        exact ⟨fun C _ _ => by simp [h0], fun c _ _ => by simp [h0]⟩
      push Not at hk1
      have hα'_le : α' ≤ P.pts k.castSucc := by
        by_contra hlt; push Not at hlt; exact hno_α' ⟨hlt, hk1⟩
      by_cases hk2 : β' ≤ P.pts k.castSucc
      · have h0 := hout (Or.inr hk2)
        exact ⟨fun C _ _ => by simp [h0], fun c _ _ => by simp [h0]⟩
      push Not at hk2
      have hβ'_ge : P.pts k.succ ≤ β' := by
        by_contra hgt; push Not at hgt; exact hno_β' ⟨hk2, hgt⟩
      have htag := P.tag_mem k
      have hmin_mem_αβ : min (P.tags k) M ∈ Set.Icc α β := by
        have hα_tag : α ≤ P.tags k := (le_max_right m α).trans (hα'_le.trans htag.1)
        have htag_β : P.tags k ≤ β := htag.2.trans (hβ'_ge.trans (min_le_right _ _))
        exact ⟨le_min hα_tag hM_lt, (min_le_left _ _).trans htag_β⟩
      have hmin_mem_mM : min (P.tags k) M ∈ Set.Icc m M :=
        ⟨le_min (hα'm.trans (hα'_le.trans htag.1)) hmM, min_le_right _ _⟩
      refine ⟨fun C hC hC0 => ?_, fun c hc hc0 => ?_⟩
      · have hnorm_le := hC (min (P.tags k) M) hmin_mem_αβ hmin_mem_mM
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) (sq_nonneg _)
      · have hnorm_ge := hc (min (P.tags k) M) hmin_mem_αβ hmin_mem_mM
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 hnorm_ge 2) (sq_nonneg _)
  constructor
  · intro C hC0 hC
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨P, hP_close, hP_terms⟩ := hP_est η hη
    have hP_sq : ‖riemannStieltjesSum E f' P y‖ ^ 2 ≤ (C * ‖y‖) ^ 2 := by
      rw [norm_riemannStieltjesSum_apply_sq]
      calc ∑ k : Fin P.n, ‖f' (P.tags k)‖ ^ 2 *
              ‖(E (P.pts k.succ) - E (P.pts k.castSucc)) y‖ ^ 2
          ≤ ∑ k : Fin P.n, C ^ 2 * ‖(E (P.pts k.succ) - E (P.pts k.castSucc)) y‖ ^ 2 :=
            Finset.sum_le_sum fun k _ => (hP_terms k).1 C hC hC0
        _ = C ^ 2 * ∑ k : Fin P.n, ‖(E (P.pts k.succ) - E (P.pts k.castSucc)) y‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = (C * ‖y‖) ^ 2 := by rw [sum_norm_proj_diff_sq]; ring
    have hP_y : ‖riemannStieltjesSum E f' P y‖ ≤ C * ‖y‖ := by
      nlinarith [norm_nonneg (riemannStieltjesSum E f' P y), mul_nonneg hC0 (norm_nonneg y)]
    calc ‖S y‖ = ‖(S y - riemannStieltjesSum E f' P y) + riemannStieltjesSum E f' P y‖ := by
            rw [sub_add_cancel]
      _ ≤ ‖S y - riemannStieltjesSum E f' P y‖ + ‖riemannStieltjesSum E f' P y‖ := norm_add_le _ _
      _ = ‖riemannStieltjesSum E f' P y - S y‖ + ‖riemannStieltjesSum E f' P y‖ := by
            rw [norm_sub_rev (S y)]
      _ ≤ η + C * ‖y‖ := add_le_add hP_close.le hP_y
      _ = C * ‖y‖ + η := add_comm _ _
  · intro c hc0 hc
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨P, hP_close, hP_terms⟩ := hP_est η hη
    have hP_sq : (c * ‖y‖) ^ 2 ≤ ‖riemannStieltjesSum E f' P y‖ ^ 2 := by
      rw [norm_riemannStieltjesSum_apply_sq]
      calc (c * ‖y‖) ^ 2 = c ^ 2 * ∑ k : Fin P.n,
            ‖(E (P.pts k.succ) - E (P.pts k.castSucc)) y‖ ^ 2 := by
              rw [sum_norm_proj_diff_sq]; ring
        _ = ∑ k : Fin P.n, c ^ 2 * ‖(E (P.pts k.succ) - E (P.pts k.castSucc)) y‖ ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ ∑ k : Fin P.n, ‖f' (P.tags k)‖ ^ 2 *
              ‖(E (P.pts k.succ) - E (P.pts k.castSucc)) y‖ ^ 2 :=
            Finset.sum_le_sum fun k _ => (hP_terms k).2 c hc hc0
    have hc_y : c * ‖y‖ ≤ ‖riemannStieltjesSum E f' P y‖ := by
      nlinarith [norm_nonneg (riemannStieltjesSum E f' P y), mul_nonneg hc0 (norm_nonneg y)]
    calc c * ‖y‖ ≤ ‖riemannStieltjesSum E f' P y‖ := hc_y
      _ = ‖(riemannStieltjesSum E f' P y - S y) + S y‖ := by rw [sub_add_cancel]
      _ ≤ ‖riemannStieltjesSum E f' P y - S y‖ + ‖S y‖ := norm_add_le _ _
      _ ≤ η + ‖S y‖ := add_le_add hP_close.le le_rfl
      _ = ‖S y‖ + η := add_comm _ _

end SpectralFamilySpectrum

end Helpers

end AnalysisBase.FunctionalAnalysis
