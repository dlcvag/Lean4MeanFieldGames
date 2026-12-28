/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.BoxFold
import AnalysisBase.Sobolev.BoxSobolev

/-!
# Weak derivatives of a function composed with the box fold

For `v ∈ W^{1,p}(Ω)` on the open box `Ω = ∏ (aᵢ, bᵢ)` (`HasBoxWeakDeriv`), the function
`v ∘ boxFold` on the expanded box `U` of three copies of `Ω` in each coordinate has weak partial
derivatives `σᵢ(x) · (∂ᵢ v)(boxFold x)`, `σᵢ = ±1` the slope of the fold, **with no interface term**
(`hasBoxWeakDeriv_comp_boxFold`). This is the statement "the space reflection preserves weak
differentiability" of `lem:regularization2` (`u:rect-extension`), across all faces, edges and
corners of the `3^N` cells, for every `v` with a weak gradient, so no density hypothesis is needed.

The proof has two parts.

1. **Test functions vanishing on the two faces perpendicular to the derivative**
   (`weak_deriv_of_vanishing_faces`): if `∂ᵢ f = g` weakly on `Ω`, the weak identity
   `∫_Ω g ψ = -∫_Ω f ∂ᵢψ` holds for every smooth `ψ` on `ℝ^N` that vanishes on `{xᵢ = aᵢ}` and
   `{xᵢ = bᵢ}`, though `ψ` need not have compact support in `Ω`. One cuts `ψ` off by a product of
   smooth one-dimensional cutoffs at distance `ε` from the faces; the cutoff in the coordinate `i`
   contributes an error `∫ f ψ ∂ᵢχ_ε`, bounded by a constant times `∫_{ε-strip} |f|`, since
   `|ψ| ≲ ε` there.
2. **Folding the test function** (`hasBoxWeakDeriv_comp_boxFold`): for `φ ∈ C_c^∞(U)`, the change
   of variables over the `3^N` cells turns both sides of the weak identity on `U` into the weak
   identity on `Ω` with the test function `ψᵢ = ∑ₛ σᵢˢ φ ∘ Φₛ`, which is odd under the reflection
   in each face perpendicular to `eᵢ`, hence vanishes on those faces.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.BoxSobolev

namespace AnalysisBase.Sobolev.BoxFoldSobolev

noncomputable section

/-! ### Line derivatives -/

section Line

variable {N : ℕ}

/-- The derivative of `t ↦ φ (x + t v)` at `0` is `Dφ(x) v`. -/
theorem hasDerivAt_line {φ : (Fin N → ℝ) → ℝ} {x : Fin N → ℝ} (hφ : DifferentiableAt ℝ φ x)
    (v : Fin N → ℝ) : HasDerivAt (fun t : ℝ => φ (x + t • v)) (fderiv ℝ φ x v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h2 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • v) := by
    simpa using hφ.hasFDerivAt
  exact h2.comp_hasDerivAt 0 h1

end Line

/-! ### One-dimensional cutoffs -/

theorem deriv_smoothTransition_eq_zero {s : ℝ} (hs : s ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition s = 0 := by
  rcases not_and_or.1 hs with h | h
  · exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds (not_le.1 h)).mono fun y hy =>
        Real.smoothTransition.zero_of_nonpos hy.le)).deriv
  · exact ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
      ((lt_mem_nhds (not_le.1 h)).mono fun y hy =>
        Real.smoothTransition.one_of_one_le hy.le)).deriv

/-- `Real.smoothTransition` has bounded derivative. -/
theorem exists_bound_deriv_smoothTransition :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (show ContDiff ℝ ∞ Real.smoothTransition from
      Real.smoothTransition.contDiff).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := deriv Real.smoothTransition)
    (s := Icc (0 : ℝ) 1) hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact (by simpa using hC s hs : |deriv Real.smoothTransition s| ≤ C).trans (le_max_left _ _)
  · rw [deriv_smoothTransition_eq_zero hs]; simp

/-- The smooth cutoff on `ℝ` of the interval `(α, β)` at distance `ε`: zero for `t ≤ α + ε` and
`t ≥ β - ε`, one on `[α + 2ε, β - 2ε]`, with values in `[0, 1]`. -/
def cutoff1D (α β ε t : ℝ) : ℝ :=
  Real.smoothTransition ((t - α) / ε - 1) * Real.smoothTransition ((β - t) / ε - 1)

/-- The derivative of `cutoff1D α β ε`. -/
def dcutoff1D (α β ε t : ℝ) : ℝ :=
  deriv Real.smoothTransition ((t - α) / ε - 1) * (1 / ε) *
      Real.smoothTransition ((β - t) / ε - 1) +
    Real.smoothTransition ((t - α) / ε - 1) *
      (deriv Real.smoothTransition ((β - t) / ε - 1) * (-1 / ε))

theorem contDiff_cutoff1D (α β ε : ℝ) : ContDiff ℝ ∞ (cutoff1D α β ε) := by
  have h := (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition)
  unfold cutoff1D
  exact (h.comp ((contDiff_id.sub contDiff_const).div_const ε |>.sub contDiff_const)).mul
    (h.comp ((contDiff_const.sub contDiff_id).div_const ε |>.sub contDiff_const))

theorem hasDerivAt_cutoff1D (α β ε t : ℝ) :
    HasDerivAt (cutoff1D α β ε) (dcutoff1D α β ε t) t := by
  have hθ : ∀ s, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition s) s := fun s =>
    ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable
      (by simp) s).hasDerivAt
  have h1 : HasDerivAt (fun t : ℝ => (t - α) / ε - 1) (1 / ε) t :=
    (((hasDerivAt_id t).sub_const α).div_const ε).sub_const 1
  have h2 : HasDerivAt (fun t : ℝ => (β - t) / ε - 1) (-1 / ε) t :=
    (((hasDerivAt_id t).const_sub β).div_const ε).sub_const 1
  exact ((hθ _).comp t h1).mul ((hθ _).comp t h2)

theorem cutoff1D_nonneg (α β ε t : ℝ) : 0 ≤ cutoff1D α β ε t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem cutoff1D_le_one (α β ε t : ℝ) : cutoff1D α β ε t ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

theorem cutoff1D_eq_zero {α β ε t : ℝ} (hε : 0 < ε) (h : t ≤ α + ε ∨ β - ε ≤ t) :
    cutoff1D α β ε t = 0 := by
  unfold cutoff1D
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
    rw [sub_nonpos, div_le_one hε]; linarith
  · rw [Real.smoothTransition.zero_of_nonpos (x := (β - t) / ε - 1), mul_zero]
    rw [sub_nonpos, div_le_one hε]; linarith

theorem cutoff1D_eq_one {α β ε t : ℝ} (hε : 0 < ε) (h1 : α + 2 * ε ≤ t) (h2 : t ≤ β - 2 * ε) :
    cutoff1D α β ε t = 1 := by
  unfold cutoff1D
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
  · rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith
  · rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith

theorem dcutoff1D_eq_zero {α β ε t : ℝ} (hε : 0 < ε) (h1 : α + 2 * ε < t) (h2 : t < β - 2 * ε) :
    dcutoff1D α β ε t = 0 := by
  have e1 : deriv Real.smoothTransition ((t - α) / ε - 1) = 0 := by
    refine deriv_smoothTransition_eq_zero fun hs => ?_
    have := hs.2
    rw [sub_le_iff_le_add, div_le_iff₀ hε] at this; linarith
  have e2 : deriv Real.smoothTransition ((β - t) / ε - 1) = 0 := by
    refine deriv_smoothTransition_eq_zero fun hs => ?_
    have := hs.2
    rw [sub_le_iff_le_add, div_le_iff₀ hε] at this; linarith
  simp [dcutoff1D, e1, e2]

/-- The derivative of the cutoff is `O(1/ε)`, with a constant depending on nothing. -/
theorem abs_dcutoff1D_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ α β ε t : ℝ, 0 < ε →
    |dcutoff1D α β ε t| ≤ K / ε := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_smoothTransition
  refine ⟨2 * C, by positivity, fun α β ε t hε => ?_⟩
  have t1 := hC ((t - α) / ε - 1)
  have t2 := hC ((β - t) / ε - 1)
  have a1 := Real.smoothTransition.nonneg ((t - α) / ε - 1)
  have a2 := Real.smoothTransition.nonneg ((β - t) / ε - 1)
  have b1 := Real.smoothTransition.le_one ((t - α) / ε - 1)
  have b2 := Real.smoothTransition.le_one ((β - t) / ε - 1)
  unfold dcutoff1D
  have e : 2 * C / ε = C * (1 / ε) + C * (1 / ε) := by ring
  rw [e]
  have hε' : 0 < 1 / ε := by positivity
  have hm : ∀ (d θ : ℝ), |d| ≤ C → 0 ≤ θ → θ ≤ 1 → |d * (1 / ε) * θ| ≤ C * (1 / ε) := by
    intro d θ hd h0 h1
    rw [abs_mul, abs_mul, abs_of_pos hε', abs_of_nonneg h0]
    calc |d| * (1 / ε) * θ ≤ C * (1 / ε) * 1 := by gcongr
      _ = _ := mul_one _
  have hm' : ∀ (d θ : ℝ), |d| ≤ C → 0 ≤ θ → θ ≤ 1 → |θ * (d * (-1 / ε))| ≤ C * (1 / ε) := by
    intro d θ hd h0 h1
    rw [abs_mul, abs_mul, abs_div, abs_neg, abs_one, abs_of_nonneg h0, abs_of_pos hε]
    calc θ * (|d| * (1 / ε)) ≤ 1 * (C * (1 / ε)) := by gcongr
      _ = _ := one_mul _
  exact (abs_add_le _ _).trans (add_le_add (hm _ _ t1 a2 b2) (hm' _ _ t2 a1 b1))

/-! ### Cutoffs on the box -/

section BoxCutoff

variable {N : ℕ} (a b : Fin N → ℝ)

/-- The product cutoff on `ℝ^N` of the box `∏ (aₖ, bₖ)` at distance `ε` from its faces. -/
def boxCutoff (ε : ℝ) (x : Fin N → ℝ) : ℝ := ∏ k, cutoff1D (a k) (b k) ε (x k)

variable {a b}

theorem contDiff_boxCutoff (ε : ℝ) : ContDiff ℝ ∞ (boxCutoff a b ε) :=
  contDiff_prod fun k _ => (contDiff_cutoff1D (a k) (b k) ε).comp
    (contDiff_apply ℝ (fun _ : Fin N => ℝ) k)

theorem boxCutoff_nonneg (ε : ℝ) (x : Fin N → ℝ) : 0 ≤ boxCutoff a b ε x :=
  Finset.prod_nonneg fun k _ => cutoff1D_nonneg _ _ _ _

theorem boxCutoff_le_one (ε : ℝ) (x : Fin N → ℝ) : boxCutoff a b ε x ≤ 1 :=
  Finset.prod_le_one₀ (fun k _ => cutoff1D_nonneg _ _ _ _) fun k _ => cutoff1D_le_one _ _ _ _

theorem tsupport_boxCutoff_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (boxCutoff a b ε) ⊆ Icc (fun k => a k + ε) (fun k => b k - ε) := by
  refine closure_minimal (fun x hx => ?_) isClosed_Icc
  rw [Function.mem_support] at hx
  have hk : ∀ k, a k + ε < x k ∧ x k < b k - ε := fun k => by
    by_contra hk
    refine hx (Finset.prod_eq_zero (Finset.mem_univ k) (cutoff1D_eq_zero hε ?_))
    rcases not_and_or.1 hk with h | h
    · exact Or.inl (not_lt.1 h)
    · exact Or.inr (not_lt.1 h)
  exact ⟨fun k => (hk k).1.le, fun k => (hk k).2.le⟩

theorem hasCompactSupport_boxCutoff {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (boxCutoff a b ε) :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) (tsupport_boxCutoff_subset hε)

theorem tsupport_boxCutoff_subset_boxOpen {ε : ℝ} (hε : 0 < ε) :
    tsupport (boxCutoff a b ε) ⊆ boxOpen a b := fun x hx => by
  have := tsupport_boxCutoff_subset hε hx
  exact (mem_boxOpen a b).2 fun k => ⟨by linarith [this.1 k], by linarith [this.2 k]⟩

theorem eventually_boxCutoff_eq_one {x : Fin N → ℝ} (hx : x ∈ boxOpen a b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), boxCutoff a b ε x = 1 := by
  have h2 : ∀ c : ℝ, 0 < c → ∀ᶠ ε in 𝓝 (0 : ℝ), 2 * ε < c := fun c hc =>
    (Continuous.tendsto (f := fun ε : ℝ => 2 * ε) (by fun_prop) 0).eventually
      (gt_mem_nhds (show (2 : ℝ) * 0 < c by linarith))
  have hall : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ k, 2 * ε < x k - a k ∧ 2 * ε < b k - x k :=
    eventually_all.2 fun k => (h2 _ (sub_pos.2 ((mem_boxOpen a b).1 hx k).1)).and
      (h2 _ (sub_pos.2 ((mem_boxOpen a b).1 hx k).2))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hall, self_mem_nhdsWithin] with ε hε hpos
  exact Finset.prod_eq_one fun k _ => cutoff1D_eq_one hpos (by linarith [(hε k).1])
    (by linarith [(hε k).2])

/-- The derivative of the product cutoff along `eᵢ`: only the factor of the coordinate `i`
depends on `xᵢ`. -/
theorem fderiv_boxCutoff_apply (ε : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    fderiv ℝ (boxCutoff a b ε) x (Pi.single i 1) = dcutoff1D (a i) (b i) ε (x i) *
      ∏ k ∈ Finset.univ.erase i, cutoff1D (a k) (b k) ε (x k) := by
  have hd : DifferentiableAt ℝ (boxCutoff a b ε) x :=
    (contDiff_boxCutoff ε).differentiable (by simp) x
  have h1 := hasDerivAt_line hd (Pi.single i 1)
  have heq : (fun t : ℝ => boxCutoff a b ε (x + t • Pi.single i 1)) = fun t =>
      cutoff1D (a i) (b i) ε (x i + t) *
        ∏ k ∈ Finset.univ.erase i, cutoff1D (a k) (b k) ε (x k) := by
    funext t
    unfold boxCutoff
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun k hk => ?_
      rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk), smul_zero,
        add_zero]
  rw [heq] at h1
  have h2 : HasDerivAt (fun t : ℝ => cutoff1D (a i) (b i) ε (x i + t) *
      ∏ k ∈ Finset.univ.erase i, cutoff1D (a k) (b k) ε (x k))
      (dcutoff1D (a i) (b i) ε (x i + 0) * 1 *
        ∏ k ∈ Finset.univ.erase i, cutoff1D (a k) (b k) ε (x k)) 0 :=
    ((hasDerivAt_cutoff1D (a i) (b i) ε (x i + 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add (x i))).mul_const _
  have := h1.unique h2
  simpa using this

theorem abs_fderiv_boxCutoff_apply_le {K ε : ℝ} (hε : 0 < ε) (hK : ∀ α β t, |dcutoff1D α β ε t| ≤ K)
    (x : Fin N → ℝ) (i : Fin N) : |fderiv ℝ (boxCutoff a b ε) x (Pi.single i 1)| ≤ K := by
  rw [fderiv_boxCutoff_apply, abs_mul]
  have hG0 : 0 ≤ ∏ k ∈ Finset.univ.erase i, cutoff1D (a k) (b k) ε (x k) :=
    Finset.prod_nonneg fun k _ => cutoff1D_nonneg _ _ _ _
  have hG1 : ∏ k ∈ Finset.univ.erase i, cutoff1D (a k) (b k) ε (x k) ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ => cutoff1D_nonneg _ _ _ _) fun k _ => cutoff1D_le_one _ _ _ _
  rw [abs_of_nonneg hG0]
  have hKi := hK (a i) (b i) (x i)
  calc |dcutoff1D (a i) (b i) ε (x i)| * _ ≤ K * 1 :=
        mul_le_mul hKi hG1 hG0 ((abs_nonneg _).trans hKi)
    _ = K := mul_one K

end BoxCutoff

/-! ### Test functions that vanish on the faces perpendicular to the derivative -/

section Key

variable {N : ℕ} {a b : Fin N → ℝ}

theorem norm_sub_update_le (x : Fin N → ℝ) (i : Fin N) (c : ℝ) :
    ‖x - Function.update x i c‖ ≤ |x i - c| := by
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun k => ?_
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

theorem update_mem_Icc {x : Fin N → ℝ} (hx : x ∈ boxOpen a b) {i : Fin N} {c : ℝ}
    (hc : c ∈ Icc (a i) (b i)) : Function.update x i c ∈ Icc a b := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · by_cases hk : k = i
    · subst hk; simpa using hc.1
    · simp [hk, ((mem_boxOpen a b).1 hx k).1.le]
  · by_cases hk : k = i
    · subst hk; simpa using hc.2
    · simp [hk, ((mem_boxOpen a b).1 hx k).2.le]

/-- **The weak identity extends to test functions vanishing on the two faces `xᵢ = aᵢ`,
`xᵢ = bᵢ`.** If `∂ᵢ f = g` weakly on the open box and `ψ` is smooth on `ℝ^N` and vanishes
whenever `xᵢ = aᵢ` or `xᵢ = bᵢ`, then `∫_Ω g ψ = -∫_Ω f ∂ᵢψ`, although `ψ` need not have compact
support in `Ω`. The proof cuts `ψ` off by `boxCutoff a b ε` and lets `ε → 0`; the error term
`∫ f ψ ∂ᵢχ_ε` is dominated by `2 L K ∫ |f|` and vanishes pointwise, since `|ψ| ≤ L ε`
on the strip where `∂ᵢχ_ε` is supported, and `|∂ᵢχ_ε| ≤ K/ε`. -/
theorem weak_deriv_of_vanishing_faces {i : Fin N} {f g : (Fin N → ℝ) → ℝ}
    (h : HasBoxWeakDeriv a b i f g) {ψ : (Fin N → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (h0 : ∀ x, x i = a i ∨ x i = b i → ψ x = 0) :
    ∫ x, g x * ψ x ∂boxMeasure a b = -∫ x, f x * fderiv ℝ ψ x (Pi.single i 1) ∂boxMeasure a b := by
  classical
  obtain ⟨K, hK0, hK⟩ := abs_dcutoff1D_le
  have hψc : Continuous ψ := hψ.continuous
  have hdc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  have hDc : Continuous (fun x => fderiv ℝ ψ x (Pi.single i 1)) := hdc.clm_apply continuous_const
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hψc.continuousOn
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hdc.continuousOn
  have hM' : ∀ x ∈ boxOpen a b, |ψ x| ≤ max M 0 := fun x hx => by
    have := hM x (boxOpen_subset_Icc a b hx)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hL' : ∀ x ∈ boxOpen a b, ‖fderiv ℝ ψ x‖ ≤ max L 0 := fun x hx =>
    (hL x (boxOpen_subset_Icc a b hx)).trans (le_max_left _ _)
  have hD' : ∀ x ∈ boxOpen a b, |fderiv ℝ ψ x (Pi.single i 1)| ≤ max L 0 := fun x hx => by
    have := (fderiv ℝ ψ x).le_opNorm (Pi.single i (1 : ℝ))
    rw [Real.norm_eq_abs] at this
    refine this.trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hL' x hx))
    rw [Pi.norm_single, norm_one]
  have hface : ∀ x ∈ boxOpen a b, |ψ x| ≤ max L 0 * (x i - a i) ∧
      |ψ x| ≤ max L 0 * (b i - x i) := by
    intro x hx
    have hxi := (mem_boxOpen a b).1 hx i
    have hbound : ∀ y ∈ Icc a b, ‖fderiv ℝ ψ y‖ ≤ max L 0 := fun y hy =>
      (hL y hy).trans (le_max_left _ _)
    have hmv := fun c (hc : c ∈ Icc (a i) (b i)) =>
      (convex_Icc a b).norm_image_sub_le_of_norm_fderiv_le (f := ψ)
        (fun y _ => hψ.differentiable (by simp) y) hbound (update_mem_Icc hx hc)
        (boxOpen_subset_Icc a b hx)
    have hnn : (0 : ℝ) ≤ max L 0 := le_max_right _ _
    constructor
    · have := hmv (a i) ⟨le_rfl, (hxi.1.trans hxi.2).le⟩
      rw [h0 (Function.update x i (a i)) (Or.inl (by simp)), sub_zero, Real.norm_eq_abs] at this
      refine this.trans (mul_le_mul_of_nonneg_left ((norm_sub_update_le x i (a i)).trans ?_) hnn)
      rw [abs_of_pos (sub_pos.2 hxi.1)]
    · have := hmv (b i) ⟨(hxi.1.trans hxi.2).le, le_rfl⟩
      rw [h0 (Function.update x i (b i)) (Or.inr (by simp)), sub_zero, Real.norm_eq_abs] at this
      refine this.trans (mul_le_mul_of_nonneg_left ((norm_sub_update_le x i (b i)).trans ?_) hnn)
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 hxi.2)]
  -- the cutoff identity
  have hid : ∀ ε : ℝ, 0 < ε → ∫ x, g x * (ψ x * boxCutoff a b ε x) ∂boxMeasure a b =
      -∫ x, f x * (ψ x * fderiv ℝ (boxCutoff a b ε) x (Pi.single i 1) +
        boxCutoff a b ε x * fderiv ℝ ψ x (Pi.single i 1)) ∂boxMeasure a b := by
    intro ε hε
    let φ : BoxTest a b :=
      ⟨fun x => ψ x * boxCutoff a b ε x, hψ.mul (contDiff_boxCutoff ε),
        (hasCompactSupport_boxCutoff hε).mul_left,
        (tsupport_mul_subset_right (f := ψ) (g := boxCutoff a b ε)).trans
          (tsupport_boxCutoff_subset_boxOpen hε)⟩
    have hp : ∀ x, φ.pderiv i x = ψ x * fderiv ℝ (boxCutoff a b ε) x (Pi.single i 1) +
        boxCutoff a b ε x * fderiv ℝ ψ x (Pi.single i 1) := fun x => by
      have := ((hψ.differentiable (by simp) x).hasFDerivAt.mul
        ((contDiff_boxCutoff (a := a) (b := b) ε).differentiable (by simp) x).hasFDerivAt).fderiv
      have e : (fun x => ψ x * boxCutoff a b ε x) = ψ * boxCutoff a b ε := rfl
      simp only [BoxTest.pderiv, φ]
      rw [e, this]
      simp
    have := h.2.2 φ
    simp only [hp] at this
    exact this
  -- limits along ε → 0⁺
  let l : Filter ℝ := 𝓝[>] (0 : ℝ)
  have hae : ∀ᵐ x ∂boxMeasure a b, x ∈ boxOpen a b := ae_restrict_mem (measurableSet_boxOpen a b)
  have hmeasψ : AEStronglyMeasurable ψ (boxMeasure a b) := hψc.aestronglyMeasurable
  have hmeasD : AEStronglyMeasurable (fun x => fderiv ℝ ψ x (Pi.single i 1)) (boxMeasure a b) :=
    hDc.aestronglyMeasurable
  have hmeasχ : ∀ ε, AEStronglyMeasurable (boxCutoff a b ε) (boxMeasure a b) := fun ε =>
    (contDiff_boxCutoff ε).continuous.aestronglyMeasurable
  have hmeasDχ : ∀ ε, AEStronglyMeasurable
      (fun x => fderiv ℝ (boxCutoff a b ε) x (Pi.single i 1)) (boxMeasure a b) := fun ε =>
    (((contDiff_boxCutoff (a := a) (b := b) ε).continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable
  have T1 : Tendsto (fun ε => ∫ x, g x * (ψ x * boxCutoff a b ε x) ∂boxMeasure a b) l
      (𝓝 (∫ x, g x * ψ x ∂boxMeasure a b)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖ * max M 0)
      (Eventually.of_forall fun ε => h.2.1.aestronglyMeasurable.mul (hmeasψ.mul (hmeasχ ε)))
      ?_ (h.2.1.norm.mul_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [hae] with x hx
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (boxCutoff_nonneg ε x)]
      gcongr
      calc |ψ x| * boxCutoff a b ε x ≤ |ψ x| * 1 := by
            gcongr; exact boxCutoff_le_one ε x
        _ ≤ max M 0 := by rw [mul_one]; exact hM' x hx
    · filter_upwards [hae] with x hx
      refine tendsto_const_nhds.congr' ((eventually_boxCutoff_eq_one hx).mono fun ε hε => ?_)
      simp [hε]
  have T2 : Tendsto (fun ε => ∫ x, f x * (ψ x * fderiv ℝ (boxCutoff a b ε) x (Pi.single i 1) +
        boxCutoff a b ε x * fderiv ℝ ψ x (Pi.single i 1)) ∂boxMeasure a b) l
      (𝓝 (∫ x, f x * fderiv ℝ ψ x (Pi.single i 1) ∂boxMeasure a b)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖f x‖ * (2 * max L 0 * K + max L 0))
      (Eventually.of_forall fun ε => h.1.aestronglyMeasurable.mul
        ((hmeasψ.mul (hmeasDχ ε)).add ((hmeasχ ε).mul hmeasD)))
      ?_ (h.1.norm.mul_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := hε
      filter_upwards [hae] with x hx
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs]
      have hDχ := abs_fderiv_boxCutoff_apply_le (a := a) (b := b) (K := K / ε) hε'
        (fun α β t => hK α β ε t hε') x i
      have hnn : (0 : ℝ) ≤ max L 0 := le_max_right _ _
      have h1 : |ψ x * fderiv ℝ (boxCutoff a b ε) x (Pi.single i 1)| ≤ 2 * max L 0 * K := by
        by_cases hz : fderiv ℝ (boxCutoff a b ε) x (Pi.single i 1) = 0
        · rw [hz, mul_zero, abs_zero]; positivity
        · have hstrip : x i - a i ≤ 2 * ε ∨ b i - x i ≤ 2 * ε := by
            by_contra hcon
            push_neg at hcon
            refine hz ?_
            rw [fderiv_boxCutoff_apply, dcutoff1D_eq_zero hε' (by linarith [hcon.1])
              (by linarith [hcon.2]), zero_mul]
          have hpsi : |ψ x| ≤ max L 0 * (2 * ε) := by
            rcases hstrip with hs | hs
            · exact (hface x hx).1.trans (mul_le_mul_of_nonneg_left hs hnn)
            · exact (hface x hx).2.trans (mul_le_mul_of_nonneg_left hs hnn)
          rw [abs_mul]
          calc |ψ x| * |fderiv ℝ (boxCutoff a b ε) x (Pi.single i 1)|
              ≤ (max L 0 * (2 * ε)) * (K / ε) :=
                mul_le_mul hpsi hDχ (abs_nonneg _) (by positivity)
            _ = 2 * max L 0 * K := by field_simp
      have h2 : |boxCutoff a b ε x * fderiv ℝ ψ x (Pi.single i 1)| ≤ max L 0 := by
        rw [abs_mul, abs_of_nonneg (boxCutoff_nonneg ε x)]
        calc boxCutoff a b ε x * |fderiv ℝ ψ x (Pi.single i 1)| ≤ 1 * max L 0 :=
              mul_le_mul (boxCutoff_le_one ε x) (hD' x hx) (abs_nonneg _) zero_le_one
          _ = max L 0 := one_mul _
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    · filter_upwards [hae] with x hx
      have h2 : ∀ c : ℝ, 0 < c → ∀ᶠ ε in 𝓝 (0 : ℝ), 2 * ε < c := fun c hc =>
        (Continuous.tendsto (f := fun ε : ℝ => 2 * ε) (by fun_prop) 0).eventually
          (gt_mem_nhds (show (2 : ℝ) * 0 < c by linarith))
      have hxi := (mem_boxOpen a b).1 hx i
      have hev : ∀ᶠ ε in l, 2 * ε < x i - a i ∧ 2 * ε < b i - x i :=
        eventually_nhdsWithin_of_eventually_nhds
          ((h2 _ (sub_pos.2 hxi.1)).and (h2 _ (sub_pos.2 hxi.2)))
      refine tendsto_const_nhds.congr' ((hev.and ((eventually_boxCutoff_eq_one hx).and
        self_mem_nhdsWithin)).mono fun ε ⟨he, hc, hpos⟩ => ?_)
      have hz : fderiv ℝ (boxCutoff a b ε) x (Pi.single i 1) = 0 := by
        rw [fderiv_boxCutoff_apply, dcutoff1D_eq_zero hpos (by linarith [he.1])
          (by linarith [he.2]), zero_mul]
      simp only [hz, hc, mul_zero, zero_add, one_mul]
  have hEq : (fun ε => ∫ x, g x * (ψ x * boxCutoff a b ε x) ∂boxMeasure a b) =ᶠ[l]
      fun ε => -∫ x, f x * (ψ x * fderiv ℝ (boxCutoff a b ε) x (Pi.single i 1) +
        boxCutoff a b ε x * fderiv ℝ ψ x (Pi.single i 1)) ∂boxMeasure a b := by
    filter_upwards [self_mem_nhdsWithin] with ε hε using hid ε hε
  have hneg := T2.neg
  exact tendsto_nhds_unique (T1.congr' hEq) hneg

end Key

/-! ### The reflections and the folded test function -/

section Cells

variable {N : ℕ} {a b : Fin N → ℝ}

theorem contDiff_cellMap1D (α β : ℝ) (σ : SignType) : ContDiff ℝ ∞ (cellMap1D α β σ) := by
  cases σ <;> simp only [cellMap1D] <;> fun_prop

theorem contDiff_boxCellMap (s : Fin N → SignType) : ContDiff ℝ ∞ (boxCellMap a b s) :=
  contDiff_pi.2 fun k => (contDiff_cellMap1D (a k) (b k) (s k)).comp
    (contDiff_apply ℝ (fun _ : Fin N => ℝ) k)

/-- The reflection moves the line `y + t eᵢ` to the line through `Φ y` with speed `σᵢ`. -/
theorem boxCellMap_add_smul_single (s : Fin N → SignType) (y : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    boxCellMap a b s (y + t • Pi.single i 1) =
      boxCellMap a b s y + (boxCellSign s i * t) • Pi.single i 1 := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp only [boxCellMap, boxCellSign, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one]
    cases s k <;> simp [cellMap1D, cellSign1D] <;> ring
  · simp [boxCellMap, hk]

/-- **The chain rule for the reflection**: `∂ᵢ (φ ∘ Φₛ) = σᵢˢ · (∂ᵢ φ) ∘ Φₛ`. -/
theorem fderiv_comp_boxCellMap_single {φ : (Fin N → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (s : Fin N → SignType) (y : Fin N → ℝ) (i : Fin N) :
    fderiv ℝ (fun y => φ (boxCellMap a b s y)) y (Pi.single i 1) =
      boxCellSign s i * fderiv ℝ φ (boxCellMap a b s y) (Pi.single i 1) := by
  have hd : DifferentiableAt ℝ (fun y => φ (boxCellMap a b s y)) y :=
    (hφ.comp (contDiff_boxCellMap s)).differentiable (by simp) y
  have h1 := hasDerivAt_line hd (Pi.single i 1)
  have heq : (fun t : ℝ => φ (boxCellMap a b s (y + t • Pi.single i 1))) = fun t =>
      (fun u : ℝ => φ (boxCellMap a b s y + u • Pi.single i 1)) (boxCellSign s i * t) := by
    funext t; rw [boxCellMap_add_smul_single]
  rw [heq] at h1
  have h2 : HasDerivAt (fun u : ℝ => φ (boxCellMap a b s y + u • Pi.single i 1))
      (fderiv ℝ φ (boxCellMap a b s y) (Pi.single i 1)) (boxCellSign s i * 0) := by
    rw [mul_zero]
    exact hasDerivAt_line (hφ.differentiable (by simp) _) _
  have h3 := h2.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul (boxCellSign s i))
  have := h1.unique h3
  rw [this]; simp [mul_comm]

/-- The sign of a reflection squares to one. -/
theorem boxCellSign_mul_self (s : Fin N → SignType) (i : Fin N) :
    boxCellSign s i * boxCellSign s i = 1 := by
  rcases boxCellSign_eq s i with h | h <;> rw [h] <;> norm_num

/-- The test function `ψᵢ = ∑ₛ σᵢˢ · φ ∘ Φₛ` obtained by folding `φ` back to the box. -/
def foldedTest (a b : Fin N → ℝ) (φ : (Fin N → ℝ) → ℝ) (i : Fin N) (y : Fin N → ℝ) : ℝ :=
  ∑ s : Fin N → SignType, boxCellSign s i * φ (boxCellMap a b s y)

theorem contDiff_foldedTest {φ : (Fin N → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin N) :
    ContDiff ℝ ∞ (foldedTest a b φ i) :=
  ContDiff.sum fun s _ => contDiff_const.mul (hφ.comp (contDiff_boxCellMap s))

/-- **The derivative of the folded test function** is the sum of the derivatives of `φ` over the
cells: the signs cancel. -/
theorem fderiv_foldedTest_single {φ : (Fin N → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin N)
    (y : Fin N → ℝ) : fderiv ℝ (foldedTest a b φ i) y (Pi.single i 1) =
      ∑ s : Fin N → SignType, fderiv ℝ φ (boxCellMap a b s y) (Pi.single i 1) := by
  have hdiff : ∀ s ∈ (Finset.univ : Finset (Fin N → SignType)),
      DifferentiableAt ℝ (fun y => boxCellSign s i * φ (boxCellMap a b s y)) y :=
    fun s _ => (contDiff_const.mul (hφ.comp (contDiff_boxCellMap s))).differentiable
      (by simp) y
  unfold foldedTest
  rw [fderiv_fun_sum hdiff, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hd : DifferentiableAt ℝ (fun y => φ (boxCellMap a b s y)) y :=
    (hφ.comp (contDiff_boxCellMap s)).differentiable (by simp) y
  rw [fderiv_const_mul hd]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [fderiv_comp_boxCellMap_single hφ, ← mul_assoc, boxCellSign_mul_self, one_mul]

/-- A test function of the expanded box vanishes outside it. -/
theorem boxTest_apply_eq_zero_of_le {a' b' : Fin N → ℝ} (φ : BoxTest a' b') {x : Fin N → ℝ}
    (i : Fin N) (hx : x i ≤ a' i ∨ b' i ≤ x i) : φ x = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
  have := (mem_boxOpen a' b').1 (φ.support_subset hmem) i
  rcases hx with h | h <;> linarith [this.1, this.2]

/-- Toggles for the two faces: pair the central cell with the reflected cell at the face. -/
def toggleLeft : SignType → SignType
  | SignType.zero => SignType.neg
  | SignType.neg => SignType.zero
  | SignType.pos => SignType.pos

/-- The toggle for the right face. -/
def toggleRight : SignType → SignType
  | SignType.zero => SignType.pos
  | SignType.neg => SignType.neg
  | SignType.pos => SignType.zero

theorem sum_eq_zero_of_toggle (w : (Fin N → SignType) → ℝ) (t : SignType → SignType)
    (ht : ∀ σ, t (t σ) = σ) (i : Fin N)
    (h1 : ∀ s, w s + w (Function.update s i (t (s i))) = 0)
    (h2 : ∀ s, w s ≠ 0 → t (s i) ≠ s i) : ∑ s, w s = 0 := by
  classical
  refine Finset.sum_involution (fun s _ => Function.update s i (t (s i))) (fun s _ => h1 s)
    (fun s _ hs hss => h2 s hs ?_) (fun _ _ => Finset.mem_univ _) (fun s _ => ?_)
  · have := congrFun hss i
    simpa using this
  · simp [ht]

/-- **The folded test function vanishes on the faces perpendicular to `eᵢ`.** This is the
cancellation behind the absence of interface terms: the reflected copies of `φ` meet with
opposite signs at `xᵢ = aᵢ` and `xᵢ = bᵢ`, and `φ` vanishes on the outer faces of the expanded
box. -/
theorem foldedTest_eq_zero {φ : BoxTest (fun k => 2 * a k - b k) (fun k => 2 * b k - a k)}
    (hab : a ≤ b) (i : Fin N) {y : Fin N → ℝ} (hy : y i = a i ∨ y i = b i) :
    foldedTest a b φ i y = 0 := by
  have hi := hab i
  rcases hy with hy | hy
  · refine sum_eq_zero_of_toggle _ toggleLeft (fun σ => by cases σ <;> rfl) i (fun s => ?_)
      (fun s hs => ?_)
    · have e : ∀ s : Fin N → SignType, s i ≠ SignType.pos →
          boxCellMap a b (Function.update s i (toggleLeft (s i))) y = boxCellMap a b s y := by
        intro s hs
        funext k
        by_cases hk : k = i
        · subst hk
          cases h : s k <;> simp_all [boxCellMap, toggleLeft, cellMap1D] <;> linarith
        · simp [boxCellMap, hk]
      by_cases hs : s i = SignType.pos
      · have hz : φ (boxCellMap a b s y) = 0 := by
          refine boxTest_apply_eq_zero_of_le φ i (Or.inr ?_)
          simp [boxCellMap, hs, cellMap1D, hy]
        rw [show toggleLeft (s i) = s i by simp [toggleLeft, hs], Function.update_eq_self]
        simp [hz]
      · rw [e s hs]
        have : boxCellSign (Function.update s i (toggleLeft (s i))) i = - boxCellSign s i := by
          cases h : s i <;> simp_all [boxCellSign, toggleLeft, cellSign1D]
        rw [this]; ring
    · by_contra hcon
      apply hs
      have : s i = SignType.pos := by
        cases h : s i <;> simp_all [toggleLeft]
      have hz : φ (boxCellMap a b s y) = 0 := by
        refine boxTest_apply_eq_zero_of_le φ i (Or.inr ?_)
        simp [boxCellMap, this, cellMap1D, hy]
      simp [hz]
  · refine sum_eq_zero_of_toggle _ toggleRight (fun σ => by cases σ <;> rfl) i (fun s => ?_)
      (fun s hs => ?_)
    · have e : ∀ s : Fin N → SignType, s i ≠ SignType.neg →
          boxCellMap a b (Function.update s i (toggleRight (s i))) y = boxCellMap a b s y := by
        intro s hs
        funext k
        by_cases hk : k = i
        · subst hk
          cases h : s k <;> simp_all [boxCellMap, toggleRight, cellMap1D] <;> linarith
        · simp [boxCellMap, hk]
      by_cases hs : s i = SignType.neg
      · have hz : φ (boxCellMap a b s y) = 0 := by
          refine boxTest_apply_eq_zero_of_le φ i (Or.inl ?_)
          simp [boxCellMap, hs, cellMap1D, hy]
        rw [show toggleRight (s i) = s i by simp [toggleRight, hs], Function.update_eq_self]
        simp [hz]
      · rw [e s hs]
        have : boxCellSign (Function.update s i (toggleRight (s i))) i = - boxCellSign s i := by
          cases h : s i <;> simp_all [boxCellSign, toggleRight, cellSign1D]
        rw [this]; ring
    · by_contra hcon
      apply hs
      have : s i = SignType.neg := by
        cases h : s i <;> simp_all [toggleRight]
      have hz : φ (boxCellMap a b s y) = 0 := by
        refine boxTest_apply_eq_zero_of_le φ i (Or.inl ?_)
        simp [boxCellMap, this, cellMap1D, hy]
      simp [hz]

end Cells

/-! ### Weak derivatives of `v ∘ boxFold` -/

section Main

variable {N : ℕ} {a b : Fin N → ℝ}

/-- An integrable function times a continuous compactly supported function composed with a
reflection is integrable. -/
theorem integrable_mul_comp_boxCellMap {g : (Fin N → ℝ) → ℝ} (hg : Integrable g (boxMeasure a b))
    {φ : (Fin N → ℝ) → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (s : Fin N → SignType) :
    Integrable (fun y => g y * φ (boxCellMap a b s y)) (boxMeasure a b) := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hc
  exact hg.mul_bdd (c := C) (hφ.comp (contDiff_boxCellMap s).continuous).aestronglyMeasurable
    (Eventually.of_forall fun y => hC _)

/-- **The fold preserves weak derivatives, with no interface term.** If `∂ᵢ f = g` weakly on
`Ω`, then on the expanded box `U` the function `f ∘ boxFold` has weak derivative
`σᵢ(x) · g(boxFold x)`, where `σᵢ = ±1` is the slope of the fold: the gradient of the folded
function is the reflected gradient with the cell's signs. -/
theorem hasBoxWeakDeriv_comp_boxFold (hab : a ≤ b) {i : Fin N} {f g : (Fin N → ℝ) → ℝ}
    (h : HasBoxWeakDeriv a b i f g) :
    HasBoxWeakDeriv (fun k => 2 * a k - b k) (fun k => 2 * b k - a k) i
      (fun x => f (boxFold a b x)) (fun x => boxFoldSign a b x i * g (boxFold a b x)) := by
  have hmeas : boxMeasure (fun k => 2 * a k - b k) (fun k => 2 * b k - a k) =
      volume.restrict (expandedBox a b) := rfl
  have hper : ∀ (G : (Fin N → ℝ) → ℝ) (s : Fin N → SignType), ∀ᵐ y ∂boxMeasure a b,
      G (boxFold a b (boxCellMap a b s y)) = G y := fun G s => by
    filter_upwards [ae_restrict_mem (measurableSet_boxOpen a b)] with y hy
    rw [boxCellMap_comp_boxFold hab s (boxOpen_subset_Icc a b hy)]
  have hsign : ∀ s : Fin N → SignType, ∀ᵐ y ∂boxMeasure a b,
      boxFoldSign a b (boxCellMap a b s y) i = boxCellSign s i := fun s => by
    filter_upwards [ae_restrict_mem (measurableSet_boxOpen a b)] with y hy
    rw [boxFoldSign_eq_boxCellSign hab (boxCellMap_mem_boxCell hy)]
  refine ⟨?_, ?_, fun φ => ?_⟩
  · rw [hmeas]
    exact integrableOn_expandedBox_comp_boxFold hab h.1
  · rw [hmeas]
    show IntegrableOn _ (expandedBox a b)
    rw [integrableOn_expandedBox_iff hab]
    intro s
    refine (h.2.1.const_mul (boxCellSign s i)).congr ?_
    filter_upwards [hper g s, hsign s] with y hy1 hy2
    rw [hy1, hy2]
  · have hL : ∫ x, boxFoldSign a b x i * g (boxFold a b x) * φ x ∂boxMeasure
        (fun k => 2 * a k - b k) (fun k => 2 * b k - a k) =
        ∫ y, g y * foldedTest a b φ i y ∂boxMeasure a b := by
      have hterm : ∀ s : Fin N → SignType, ∀ᵐ y ∂boxMeasure a b,
          boxFoldSign a b (boxCellMap a b s y) i * g (boxFold a b (boxCellMap a b s y)) *
            φ (boxCellMap a b s y) = boxCellSign s i * (g y * φ (boxCellMap a b s y)) :=
        fun s => by
          filter_upwards [hper g s, hsign s] with y hy1 hy2
          rw [hy1, hy2]; ring
      have hint_s : ∀ s : Fin N → SignType, Integrable
          (fun y => boxCellSign s i * (g y * φ (boxCellMap a b s y))) (boxMeasure a b) :=
        fun s => (integrable_mul_comp_boxCellMap h.2.1 φ.continuous φ.compactSupport
          s).const_mul _
      have hintU : IntegrableOn (fun x => boxFoldSign a b x i * g (boxFold a b x) * φ x)
          (expandedBox a b) := by
        rw [integrableOn_expandedBox_iff hab]
        exact fun s => (hint_s s).congr (by filter_upwards [hterm s] with y hy using hy.symm)
      rw [hmeas]
      show ∫ x in expandedBox a b, _ = _
      rw [integral_expandedBox_eq_sum hab hintU,
        Finset.sum_congr rfl fun s _ => integral_congr_ae (hterm s),
        ← integral_finset_sum _ fun s _ => hint_s s]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [foldedTest, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    have hR : ∫ x, f (boxFold a b x) * φ.pderiv i x ∂boxMeasure
        (fun k => 2 * a k - b k) (fun k => 2 * b k - a k) =
        ∫ y, f y * fderiv ℝ (foldedTest a b φ i) y (Pi.single i 1) ∂boxMeasure a b := by
      have hterm : ∀ s : Fin N → SignType, ∀ᵐ y ∂boxMeasure a b,
          f (boxFold a b (boxCellMap a b s y)) * φ.pderiv i (boxCellMap a b s y) =
            f y * φ.pderiv i (boxCellMap a b s y) := fun s => by
        filter_upwards [hper f s] with y hy
        rw [hy]
      have hint_s : ∀ s : Fin N → SignType, Integrable
          (fun y => f y * φ.pderiv i (boxCellMap a b s y)) (boxMeasure a b) :=
        fun s => integrable_mul_comp_boxCellMap h.1 (φ.continuous_partial i)
          (φ.hasCompactSupport_partial i) s
      have hintU : IntegrableOn (fun x => f (boxFold a b x) * φ.pderiv i x) (expandedBox a b) := by
        rw [integrableOn_expandedBox_iff hab]
        exact fun s => (hint_s s).congr (by filter_upwards [hterm s] with y hy using hy.symm)
      rw [hmeas]
      show ∫ x in expandedBox a b, _ = _
      rw [integral_expandedBox_eq_sum hab hintU,
        Finset.sum_congr rfl fun s _ => integral_congr_ae (hterm s),
        ← integral_finset_sum _ fun s _ => hint_s s]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      beta_reduce
      rw [fderiv_foldedTest_single φ.smooth, Finset.mul_sum]
      rfl
    rw [hL, hR]
    exact weak_deriv_of_vanishing_faces h (contDiff_foldedTest φ.smooth i)
      fun y hy => foldedTest_eq_zero hab i hy

/-- The same for a Sobolev element `u ∈ W^{1,p}(Ω)`, given by its function class and its
weak-gradient classes (`BoxW1p`). -/
theorem hasBoxWeakDeriv_comp_boxFold_of_mem {p : ℝ≥0∞} [Fact (1 ≤ p)] (hab : a ≤ b)
    {u : Ambient a b p} (hu : u ∈ boxWeakGradientGraph a b p) (i : Fin N) :
    HasBoxWeakDeriv (fun k => 2 * a k - b k) (fun k => 2 * b k - a k) i
      (fun x => u.1 (boxFold a b x)) (fun x => boxFoldSign a b x i * u.2 i (boxFold a b x)) :=
  hasBoxWeakDeriv_comp_boxFold hab (f := ⇑u.1) (g := ⇑(u.2 i))
    ((mem_boxWeakGradientGraph_iff u).1 hu i)

end Main

end

end AnalysisBase.Sobolev.BoxFoldSobolev
