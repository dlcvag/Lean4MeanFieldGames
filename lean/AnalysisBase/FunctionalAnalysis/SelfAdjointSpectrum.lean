/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.NumericalRange
import AnalysisBase.FunctionalAnalysis.SpectrumBasics

/-!
# The spectrum of a bounded self-adjoint operator

Following Friedman, *Foundations of Modern Analysis* (Dover 1982), Section 6.5 (pp. 218-220), for a
bounded self-adjoint operator `A` on a complex Hilbert space `H` (Friedman's Hilbert spaces are
complex in Chapter 6, and `σ(A)` is Mathlib's `spectrum ℂ A`, with resolvent set
`resolventSet ℂ A`):

* `mem_resolventSet_of_le_norm_sub_smul`: if `‖A x - λ x‖ ≥ c ‖x‖` for all `x`, with `c > 0`, then
  `λ` is in the resolvent set (Lemma 6.5.5).
* `mem_spectrum_iff_forall_exists_unit_norm_sub_lt`: `λ ∈ σ(A)` iff for every `ε > 0` there is a
  unit vector `x` with `‖A x - λ x‖ < ε` (Corollary 6.5.6, equivalent to the book's
  `inf_{‖x‖=1} ‖A x - λ x‖ = 0`, and to the existence of a sequence of unit vectors with
  `‖A x_n - λ x_n‖ → 0`; stating it with `ε` avoids an infimum over a possibly empty set).
* `spectrum_subset_Icc`, `spectrum_subset_Icc_iInf_iSup`: `σ(A) ⊆ [m, M]` where `m` and `M` are the
  lower and upper bounds of `A` (Theorem 6.5.8), first for any `m ≤ (A x, x) ≤ M` on unit vectors,
  then for the infimum and supremum themselves.
* `ofReal_iSup_mem_spectrum`, `ofReal_iInf_mem_spectrum`: if `H ≠ 0`, then `M` and `m` belong to
  `σ(A)` (Theorem 6.5.9).

Mathlib's inner product is conjugate linear in the first variable, Friedman's is linear in the
first. Friedman's `(A x, x)` is therefore `⟪x, A x⟫_ℂ` below; for self-adjoint `A` this number is
real, so its real part is used. For `H = 0` there are no unit vectors, the spectrum is empty
(the zero ring has no non-units), and Lemma 6.5.5, Corollary 6.5.6 and Theorem 6.5.8 remain true
without `Nontrivial H`; Theorem 6.5.9 needs it.
-/

open scoped InnerProductSpace Pointwise

namespace AnalysisBase.FunctionalAnalysis

section SelfAdjointSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →L[ℂ] H}

/-- Friedman, Lemma 6.5.5 (p. 219): if `A` is self-adjoint and `‖A x - λ x‖ ≥ c ‖x‖` for all `x`
with `c > 0`, then `λ` belongs to the resolvent set of `A`. -/
theorem mem_resolventSet_of_le_norm_sub_smul (hA : IsSelfAdjoint A) {l : ℂ} {c : ℝ} (hc : 0 < c)
    (h : ∀ x : H, c * ‖x‖ ≤ ‖A x - l • x‖) : l ∈ resolventSet ℂ A := by
  set T : H →L[ℂ] H := A - l • (1 : H →L[ℂ] H) with hT
  have hTx : ∀ x, c * ‖x‖ ≤ ‖T x‖ := fun x => by simpa [hT] using h x
  have hN : IsStarNormal T := by
    refine ⟨?_⟩
    have hstar : star T = A - (starRingEnd ℂ l) • (1 : H →L[ℂ] H) := by
      simp [hT, star_sub, hA.star_eq, star_smul]
    rw [hstar, hT]
    simp only [Commute, SemiconjBy, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, smul_sub, smul_smul]
    rw [mul_comm l]
    abel
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun x h0 => ?_
    have := hTx x
    rw [h0, norm_zero] at this
    have : ‖x‖ ≤ 0 := by nlinarith
    exact norm_le_zero_iff.1 this
  have hclosed : IsClosed (Set.range T) := by
    refine (T.isClosed_range_iff_antilipschitz_of_injective hinj).2 ⟨(c⁻¹).toNNReal, ?_⟩
    refine T.antilipschitz_of_bound fun x => ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hc.le), ← div_eq_inv_mul, le_div_iff₀ hc]
    linarith [hTx x]
  have hrange : T.range = ⊤ := by
    have hbot : T.rangeᗮ = ⊥ := by
      rw [ContinuousLinearMap.IsStarNormal.orthogonal_range hN]
      exact LinearMap.ker_eq_bot.2 hinj
    have := Submodule.topologicalClosure_eq_top_iff.2 hbot
    rwa [(hclosed : IsClosed (T.range : Set H)).submodule_topologicalClosure_eq] at this
  have hsurj : Function.Surjective T := by
    intro y
    have : y ∈ T.range := by rw [hrange]; trivial
    exact this
  have hns : l ∉ spectrum ℂ A := by
    rw [mem_spectrum_iff_not_bijective]
    exact not_not.2 ⟨hinj, hsurj⟩
  exact spectrum.mem_resolventSet_iff.2 (spectrum.notMem_iff.1 hns)

/-- Friedman, Corollary 6.5.6 (p. 219): a point `λ` belongs to the spectrum of a self-adjoint
operator `A` if and only if `inf_{‖x‖=1} ‖A x - λ x‖ = 0`. The infimum is stated as: for every
`ε > 0` there is a unit vector `x` with `‖A x - λ x‖ < ε` (this also covers `H = 0`, where both
sides are false). -/
theorem mem_spectrum_iff_forall_exists_unit_norm_sub_lt (hA : IsSelfAdjoint A) (l : ℂ) :
    l ∈ spectrum ℂ A ↔ ∀ ε > 0, ∃ x : H, ‖x‖ = 1 ∧ ‖A x - l • x‖ < ε := by
  constructor
  · intro hl ε hε
    by_contra hcon
    push Not at hcon
    refine hl (mem_resolventSet_of_le_norm_sub_smul hA hε fun x => ?_)
    by_cases hx : x = 0
    · simp [hx]
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hu : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hn.le),
        inv_mul_cancel₀ hn.ne']
    have h1 := hcon _ hu
    have e : A (((‖x‖⁻¹ : ℝ) : ℂ) • x) - l • (((‖x‖⁻¹ : ℝ) : ℂ) • x) =
        ((‖x‖⁻¹ : ℝ) : ℂ) • (A x - l • x) := by
      rw [map_smul, smul_sub, smul_comm l]
    rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hn.le),
      ← div_eq_inv_mul, le_div_iff₀ hn] at h1
    exact h1
  · intro h hl
    obtain ⟨U, hU⟩ := spectrum.mem_resolventSet_iff.1 hl
    set N : ℝ := ‖(↑U⁻¹ : H →L[ℂ] H)‖ with hNdef
    have hN : 0 ≤ N := norm_nonneg _
    have hbound : ∀ x : H, ‖x‖ ≤ N * ‖A x - l • x‖ := fun x => by
      have hUx : (U : H →L[ℂ] H) x = l • x - A x := by
        rw [hU]; simp [Algebra.algebraMap_eq_smul_one]
      calc ‖x‖ = ‖(↑U⁻¹ : H →L[ℂ] H) ((U : H →L[ℂ] H) x)‖ := by
            rw [← ContinuousLinearMap.mul_apply, U.inv_mul]; simp
        _ ≤ N * ‖(U : H →L[ℂ] H) x‖ := (↑U⁻¹ : H →L[ℂ] H).le_opNorm _
        _ = N * ‖A x - l • x‖ := by rw [hUx, norm_sub_rev]
    obtain ⟨x, hx1, hx2⟩ := h ((N + 1)⁻¹) (by positivity)
    have h2 := hbound x
    rw [hx1] at h2
    have h3 : N * ‖A x - l • x‖ ≤ N * (N + 1)⁻¹ := mul_le_mul_of_nonneg_left hx2.le hN
    have h4 : N * (N + 1)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
    linarith

/-- For self-adjoint `A`, `(A x, x)` is real. -/
private lemma inner_apply_im_eq_zero (hA : IsSelfAdjoint A) (x : H) : (⟪x, A x⟫_ℂ).im = 0 := by
  have hs : ⟪A x, x⟫_ℂ = ⟪x, A x⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA) x x
  have h2 : starRingEnd ℂ (⟪x, A x⟫_ℂ) = ⟪x, A x⟫_ℂ := by
    rw [inner_conj_symm]; exact hs
  exact Complex.conj_eq_iff_im.1 h2

/-- Friedman, Theorem 6.5.8 (p. 220), with bounds as hypotheses: if `m ≤ (A x, x) ≤ M` for all unit
vectors `x`, then `σ(A) ⊆ [m, M]` (as a subset of `ℂ`). With `m` and `M` the lower and upper bounds
of `A` this is the book's statement; see `spectrum_subset_Icc_iInf_iSup`. -/
theorem spectrum_subset_Icc (hA : IsSelfAdjoint A) {m M : ℝ}
    (hm : ∀ x : H, ‖x‖ = 1 → m ≤ (⟪x, A x⟫_ℂ).re)
    (hM : ∀ x : H, ‖x‖ = 1 → (⟪x, A x⟫_ℂ).re ≤ M) :
    spectrum ℂ A ⊆ Complex.ofReal '' Set.Icc m M := by
  refine (spectrum_subset_closure_numericalRange A).trans ?_
  refine closure_minimal ?_ (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Icc)
  rintro z ⟨x, hx, rfl⟩
  exact ⟨(⟪x, A x⟫_ℂ).re, ⟨hm x hx, hM x hx⟩,
    Complex.ext (by simp) (by simp [inner_apply_im_eq_zero hA x])⟩

private lemma abs_re_inner_le (x : H) (hx : ‖x‖ = 1) : |(⟪x, A x⟫_ℂ).re| ≤ ‖A‖ := by
  calc |(⟪x, A x⟫_ℂ).re| ≤ ‖⟪x, A x⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := by gcongr; exact A.le_opNorm x
    _ = ‖A‖ := by rw [hx]; ring

private lemma bddAbove_re_inner :
    BddAbove (Set.range fun x : Metric.sphere (0 : H) 1 => (⟪(x : H), A x⟫_ℂ).re) :=
  ⟨‖A‖, by
    rintro _ ⟨x, rfl⟩
    exact (abs_le.1 (abs_re_inner_le (x : H) (by simpa using x.2))).2⟩

private lemma bddBelow_re_inner :
    BddBelow (Set.range fun x : Metric.sphere (0 : H) 1 => (⟪(x : H), A x⟫_ℂ).re) :=
  ⟨-‖A‖, by
    rintro _ ⟨x, rfl⟩
    exact (abs_le.1 (abs_re_inner_le (x : H) (by simpa using x.2))).1⟩

/-- Friedman, Theorem 6.5.8 (p. 220): `σ(A) ⊆ [m, M]` with
`m = inf_{‖x‖=1} (A x, x)` and `M = sup_{‖x‖=1} (A x, x)`. Both are bounded by `‖A‖`, so the
`⨅` and `⨆` are genuine (for `H = 0` both are `0`, but `σ(A)` is then empty). -/
theorem spectrum_subset_Icc_iInf_iSup (hA : IsSelfAdjoint A) :
    spectrum ℂ A ⊆ Complex.ofReal '' Set.Icc
      (⨅ x : Metric.sphere (0 : H) 1, (⟪(x : H), A x⟫_ℂ).re)
      (⨆ x : Metric.sphere (0 : H) 1, (⟪(x : H), A x⟫_ℂ).re) :=
  spectrum_subset_Icc hA
    (fun x hx => ciInf_le bddBelow_re_inner (⟨x, by simpa using hx⟩ : Metric.sphere (0 : H) 1))
    (fun x hx => le_ciSup bddAbove_re_inner (⟨x, by simpa using hx⟩ : Metric.sphere (0 : H) 1))

/-- Scaling: bounds on the unit sphere give bounds for all vectors. -/
private lemma re_inner_scale_bounds {m M : ℝ}
    (hm : ∀ x : H, ‖x‖ = 1 → m ≤ (⟪x, A x⟫_ℂ).re)
    (hM : ∀ x : H, ‖x‖ = 1 → (⟪x, A x⟫_ℂ).re ≤ M) (x : H) :
    m * ‖x‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re ∧ (⟪x, A x⟫_ℂ).re ≤ M * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hu : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hn.le),
      inv_mul_cancel₀ hn.ne']
  have e : ⟪((‖x‖⁻¹ : ℝ) : ℂ) • x, A (((‖x‖⁻¹ : ℝ) : ℂ) • x)⟫_ℂ =
      ((‖x‖⁻¹ ^ 2 : ℝ) : ℂ) * ⟪x, A x⟫_ℂ := by
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    push_cast; ring
  have h1 := hm _ hu
  have h2 := hM _ hu
  rw [e, Complex.re_ofReal_mul] at h1 h2
  have hk : ‖x‖⁻¹ ^ 2 * ‖x‖ ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hn.ne']; simp
  have hk0 : 0 ≤ ‖x‖ ^ 2 := by positivity
  constructor
  · have := mul_le_mul_of_nonneg_right h1 hk0
    calc m * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ ^ 2 * (⟪x, A x⟫_ℂ).re * ‖x‖ ^ 2 := this
      _ = (‖x‖⁻¹ ^ 2 * ‖x‖ ^ 2) * (⟪x, A x⟫_ℂ).re := by ring
      _ = (⟪x, A x⟫_ℂ).re := by rw [hk, one_mul]
  · have := mul_le_mul_of_nonneg_right h2 hk0
    calc (⟪x, A x⟫_ℂ).re = (‖x‖⁻¹ ^ 2 * ‖x‖ ^ 2) * (⟪x, A x⟫_ℂ).re := by rw [hk, one_mul]
      _ = ‖x‖⁻¹ ^ 2 * (⟪x, A x⟫_ℂ).re * ‖x‖ ^ 2 := by ring
      _ ≤ M * ‖x‖ ^ 2 := this

/-- The key step of Friedman's proof of Theorem 6.5.9: if `M` is the least upper bound of
`(A x, x)` over unit vectors (and there are unit vectors), then `M ∈ σ(A)`. -/
private lemma ofReal_mem_spectrum_of_isLUB [Nontrivial H] (hA : IsSelfAdjoint A) {M : ℝ}
    (hM : IsLUB (Set.range fun x : Metric.sphere (0 : H) 1 => (⟪(x : H), A x⟫_ℂ).re) M) :
    (M : ℂ) ∈ spectrum ℂ A := by
  rw [mem_spectrum_iff_forall_exists_unit_norm_sub_lt hA]
  intro ε hε
  set γ : ℝ := ‖A‖ with hγ
  have hup : ∀ x : H, ‖x‖ = 1 → (⟪x, A x⟫_ℂ).re ≤ M := fun x hx =>
    hM.1 ⟨⟨x, by simpa using hx⟩, rfl⟩
  have hlow : ∀ x : H, ‖x‖ = 1 → -γ ≤ (⟪x, A x⟫_ℂ).re := fun x hx =>
    (abs_le.1 (abs_re_inner_le x hx)).1
  obtain ⟨u0, hu0⟩ := NormedSpace.sphere_nonempty (E := H) (x := 0) (r := 1) |>.2 zero_le_one
  have hMγ : 0 ≤ M + γ := by
    have h1 := hup u0 (by simpa using hu0)
    have h2 := hlow u0 (by simpa using hu0)
    linarith
  set c : ℝ := M + γ with hc
  -- the shifted operator `B = A + γ`
  set B : H →L[ℂ] H := A + (γ : ℂ) • (1 : H →L[ℂ] H) with hB
  have hBx : ∀ x, B x = A x + (γ : ℂ) • x := fun x => by simp [hB]
  have hBsym : (B : H →ₗ[ℂ] H).IsSymmetric := by
    intro x y
    have hs := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA) x y
    simp only [ContinuousLinearMap.coe_coe] at hs ⊢
    rw [hBx, hBx, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hs]
  have hsA : ∀ x y : H, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := fun x y =>
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA) x y
  have hreB : ∀ x, (⟪B x, x⟫_ℂ).re = (⟪x, A x⟫_ℂ).re + γ * ‖x‖ ^ 2 := fun x => by
    rw [hBx, inner_add_left, inner_smul_left, Complex.conj_ofReal, hsA x x,
      inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hBnorm : ‖B‖ ≤ c := by
    rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient B hBsym]
    refine ciSup_le fun x => ?_
    by_cases hx : x = 0
    · simp [hx, hMγ]
    have hn : 0 < ‖x‖ ^ 2 := by positivity
    obtain ⟨h1, h2⟩ := re_inner_scale_bounds hlow hup x
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      RCLike.re_to_complex, hreB, abs_div, abs_of_pos hn, div_le_iff₀ hn, abs_le]
    constructor <;> nlinarith
  set δ : ℝ := ε ^ 2 / (2 * (c + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨_, ⟨u, rfl⟩, hu1, hu2⟩ := hM.exists_between (show M - δ < M by linarith)
  refine ⟨(u : H), mem_sphere_zero_iff_norm.1 u.2, ?_⟩
  set x : H := (u : H) with hxdef
  have hx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  have hr1 : M - δ < (⟪x, A x⟫_ℂ).re := hu1
  have e1 : A x - (M : ℂ) • x = B x - (c : ℂ) • x := by
    rw [hBx, hc]; push_cast; rw [add_smul]; abel
  have e2 : ‖B x - (c : ℂ) • x‖ ^ 2 = ‖B x‖ ^ 2 - 2 * (c * (⟪B x, x⟫_ℂ).re) + c ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul,
      norm_smul, Complex.norm_real, hx, Real.norm_of_nonneg hMγ]
    ring
  have hBxn : ‖B x‖ ≤ c := by
    calc ‖B x‖ ≤ ‖B‖ * ‖x‖ := B.le_opNorm x
      _ ≤ c := by rw [hx, mul_one]; exact hBnorm
  have h3 : ‖B x‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hBxn 2
  have h4 : 2 * c * δ < ε ^ 2 := by
    rw [hδ, show 2 * c * (ε ^ 2 / (2 * (c + 1))) = ε ^ 2 * (c / (c + 1)) by field_simp]
    exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).2 (by linarith))
  have h5 : c * (M - δ) ≤ c * (⟪x, A x⟫_ℂ).re := mul_le_mul_of_nonneg_left hr1.le hMγ
  have hγ' : γ = c - M := by rw [hc]; ring
  have hsq : ‖A x - (M : ℂ) • x‖ ^ 2 < ε ^ 2 := by
    rw [e1, e2, hreB x, hx]
    have : -2 * (c * ((⟪x, A x⟫_ℂ).re + γ * 1 ^ 2)) + c ^ 2 + c ^ 2 =
        2 * c * (M - (⟪x, A x⟫_ℂ).re) := by rw [hγ']; ring
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

/-- Friedman, Theorem 6.5.9 (p. 220), upper bound: if `H ≠ 0`, then
`M = sup_{‖x‖=1} (A x, x)` belongs to `σ(A)`. -/
theorem ofReal_iSup_mem_spectrum [Nontrivial H] (hA : IsSelfAdjoint A) :
    ((⨆ x : Metric.sphere (0 : H) 1, (⟪(x : H), A x⟫_ℂ).re : ℝ) : ℂ) ∈ spectrum ℂ A := by
  have : Nonempty (Metric.sphere (0 : H) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).coe_sort
  exact ofReal_mem_spectrum_of_isLUB hA (isLUB_ciSup bddAbove_re_inner)

/-- Friedman, Theorem 6.5.9 (p. 220), lower bound: if `H ≠ 0`, then
`m = inf_{‖x‖=1} (A x, x)` belongs to `σ(A)`. -/
theorem ofReal_iInf_mem_spectrum [Nontrivial H] (hA : IsSelfAdjoint A) :
    ((⨅ x : Metric.sphere (0 : H) 1, (⟪(x : H), A x⟫_ℂ).re : ℝ) : ℂ) ∈ spectrum ℂ A := by
  have : Nonempty (Metric.sphere (0 : H) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).coe_sort
  set m : ℝ := ⨅ x : Metric.sphere (0 : H) 1, (⟪(x : H), A x⟫_ℂ).re with hm
  have hglb : IsGLB (Set.range fun x : Metric.sphere (0 : H) 1 => (⟪(x : H), A x⟫_ℂ).re) m :=
    isGLB_ciInf bddBelow_re_inner
  have hneg : IsLUB (Set.range fun x : Metric.sphere (0 : H) 1 =>
      (⟪(x : H), (-A) x⟫_ℂ).re) (-m) := by
    have := isLUB_neg'.2 hglb
    convert this using 1
    ext t
    simp only [Set.mem_range, Set.mem_neg, neg_apply, inner_neg_right,
      Complex.neg_re]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨y, by linarith⟩
    · rintro ⟨y, hy⟩; exact ⟨y, by linarith⟩
  have h := ofReal_mem_spectrum_of_isLUB hA.neg hneg
  rw [← spectrum.neg_eq, Set.mem_neg] at h
  simpa using h

end SelfAdjointSpectrum

end AnalysisBase.FunctionalAnalysis
