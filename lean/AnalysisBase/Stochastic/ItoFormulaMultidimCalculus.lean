/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Calculus of a `C²` function on a closed half-space, for the multidimensional Itô formula

Deterministic groundwork for the general Itô formula (Øksendal, *Stochastic Differential
Equations*, Theorem 4.2.1). There `g(t, x)` is `C²` on `[0, ∞) × ℝⁿ`, that is,
`ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)`, and its derivatives are taken
along lines inside that set: `∂ₜg(t, x)` is the derivative of `r ↦ g r x` within `[0, ∞)`
(one-sided at `t = 0`), and `Dg(t, x)`, `D²g(t, x)` are the first and second Fréchet derivatives
of `g t` at `x`. The proof of the theorem needs these derivatives to be continuous, a second-order
Taylor expansion of `g` with a remainder that is uniformly small on compact sets, and the
expressions of `Dg` and `D²g` through the partial derivatives `∂ᵢg` and `∂ᵢⱼg` in the standard
basis of `ℝⁿ`. This file is the `n`-dimensional analogue of
`AnalysisBase.Stochastic.ItoFormulaCalculus`, for the one-dimensional formula (Theorem 4.1.2).
The space variable lies in a real normed space `E`, finite-dimensional for the Taylor bound, and
`E = EuclideanSpace ℝ (Fin n)` for the coordinate forms. No probability is involved.

## Main results

* `contDiff_slice_space_multidim`, `contDiffOn_slice_time_multidim`: the slices `x ↦ g t x`
  (for `t ≥ 0`) and `r ↦ g r x` are `C²`, on `E` and on `[0, ∞)`.
* `continuousOn_partialTime_multidim`, `continuousOn_fderiv_slice_multidim`,
  `continuousOn_fderiv_fderiv_slice_multidim`: `∂ₜg`, `Dg` and `D²g` are continuous on
  `[0, ∞) × E`.
* `exists_taylor_remainder_le_multidim`: for `E` finite-dimensional, on
  `[0, N] × closedBall 0 R`, the remainder of the expansion
  `g(s', x') ≈ g(s, x) + ∂ₜg(s, x)(s' - s) + Dg(s, x)(x' - x) + ½ D²g(s, x)(x' - x)(x' - x)`
  is at most `ε ((s' - s) + ‖x' - x‖²)` once the increments are small enough.
* `fderiv_apply_eq_sum_partial`, `fderiv_partial_eq_fderiv_fderiv`,
  `fderiv_fderiv_apply_eq_sum_partial`: on `ℝⁿ`, `Dg(x) h = ∑ᵢ hᵢ ∂ᵢg(x)`,
  `∂ⱼ(∂ᵢg)(x) = D²g(x) e_j eᵢ`, and `D²g(x) h h = ∑ᵢ ∑ⱼ hᵢ hⱼ ∂ⱼ(∂ᵢg)(x)`.

## Method

With `L` the derivative of `Function.uncurry g` within `[0, ∞) × E`, the chain rule along the
affine maps `y ↦ (t, y)` and `r ↦ (r, x)` gives `Dg(t, x) = L (t, x) ∘ inr` and
`∂ₜg(t, x) = L (t, x) (1, 0)`. Since `L` is `C¹` on the half-space, the same argument applied to
`p ↦ L p ∘ inr` handles `D²g`. The Taylor bound splits the increment of `g` into a time step at
the new space point and a space step at the old time. The time step is estimated by the mean value
inequality, with the uniform continuity of `∂ₜg` on the compact set `[0, N] × closedBall 0 R`. The
space step is the one-variable second-order Taylor bound applied to `r ↦ g s (x + r • (x' - x))`
on `[0, 1]`, whose second derivative is `D²g(s, x + r • (x' - x)) (x' - x) (x' - x)`, with the
uniform continuity of `D²g` in operator norm.
-/

open Set

namespace AnalysisBase.Stochastic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E → ℝ}

/-! ### Derivatives along lines in the closed half-space -/

/-- The closed half-space `[0, ∞) × E` has unique derivatives. -/
private lemma uniqueDiffOn_halfSpace : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ (univ : Set E)) :=
  (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

/-- Along the affine map `z ↦ (t, z)`, with `t ≥ 0`, a function differentiable within the closed
half-space has derivative its derivative within the half-space composed with `inr`. -/
private lemma hasFDerivAt_slice_space_halfSpace {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : ℝ × E → G} (hF : DifferentiableOn ℝ F (Ici 0 ×ˢ univ)) {t : ℝ}
    (ht : 0 ≤ t) (y : E) :
    HasFDerivAt (fun z ↦ F (t, z))
      ((fderivWithin ℝ F (Ici 0 ×ˢ univ) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y := by
  have hF' : HasFDerivWithinAt F (fderivWithin ℝ F (Ici 0 ×ˢ univ) (t, y)) (Ici 0 ×ˢ univ)
      (t, y) :=
    (hF (t, y) ⟨ht, trivial⟩).hasFDerivWithinAt
  have hmaps : MapsTo (fun z : E ↦ (t, z)) univ (Ici 0 ×ˢ univ) := fun _ _ ↦ ⟨ht, trivial⟩
  exact hasFDerivWithinAt_univ.mp
    (hF'.comp y (hasFDerivAt_prodMk_right t y).hasFDerivWithinAt hmaps)

/-- Along the line `r ↦ (r, x)`, within `[0, ∞)`, a function differentiable within the closed
half-space has derivative at `t ≥ 0` its derivative within the half-space applied to `(1, 0)`. -/
private lemma hasDerivWithinAt_slice_time_halfSpace {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : ℝ × E → G} (hF : DifferentiableOn ℝ F (Ici 0 ×ˢ univ)) {t : ℝ}
    (ht : 0 ≤ t) (x : E) :
    HasDerivWithinAt (fun r ↦ F (r, x)) (fderivWithin ℝ F (Ici 0 ×ˢ univ) (t, x) (1, 0))
      (Ici 0) t := by
  have hF' : HasFDerivWithinAt F (fderivWithin ℝ F (Ici 0 ×ˢ univ) (t, x)) (Ici 0 ×ˢ univ)
      (t, x) :=
    (hF (t, x) ⟨ht, trivial⟩).hasFDerivWithinAt
  have hpath : HasDerivWithinAt (fun r : ℝ ↦ (r, x)) ((1 : ℝ), (0 : E)) (Ici 0) t :=
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt
  have hmaps : MapsTo (fun r : ℝ ↦ (r, x)) (Ici 0) (Ici 0 ×ˢ univ) := fun _ hr ↦ ⟨hr, trivial⟩
  exact hF'.comp_hasDerivWithinAt t hpath hmaps

/-- The space derivative `(t, x) ↦ D_x F(t, x)` of a `C¹` function on the closed half-space is
continuous there. -/
private lemma continuousOn_fderiv_slice_space_halfSpace {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : ℝ × E → G} (hF : ContDiffOn ℝ 1 F (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (fun z ↦ F (p.1, z)) p.2) (Ici 0 ×ˢ univ) := by
  have hcont : ContinuousOn
      (fun p : ℝ × E ↦ (fderivWithin ℝ F (Ici 0 ×ˢ univ) p).comp (ContinuousLinearMap.inr ℝ ℝ E))
      (Ici 0 ×ˢ univ) :=
    (hF.continuousOn_fderivWithin uniqueDiffOn_halfSpace le_rfl).clm_comp continuousOn_const
  refine hcont.congr fun p hp ↦ ?_
  exact (hasFDerivAt_slice_space_halfSpace (hF.differentiableOn one_ne_zero) hp.1 p.2).fderiv

/-- The time derivative `(t, x) ↦ ∂ₜF(t, x)`, taken within `[0, ∞)`, of a `C¹` function on the
closed half-space is continuous there. -/
private lemma continuousOn_derivWithin_slice_time_halfSpace {F : ℝ × E → ℝ}
    (hF : ContDiffOn ℝ 1 F (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × E ↦ derivWithin (fun r ↦ F (r, p.2)) (Ici 0) p.1)
      (Ici 0 ×ˢ univ) := by
  have hcont : ContinuousOn (fun p : ℝ × E ↦ fderivWithin ℝ F (Ici 0 ×ˢ univ) p (1, 0))
      (Ici 0 ×ˢ univ) :=
    (hF.continuousOn_fderivWithin uniqueDiffOn_halfSpace le_rfl).clm_apply continuousOn_const
  refine hcont.congr fun p hp ↦ ?_
  exact (hasDerivWithinAt_slice_time_halfSpace (hF.differentiableOn one_ne_zero) hp.1
    p.2).derivWithin (uniqueDiffOn_Ici 0 p.1 hp.1)

/-! ### Slices and derivatives -/

/-- For `t ≥ 0`, the slice `x ↦ g t x` of a `C²` function on `[0, ∞) × E` is `C²` on `E`. -/
theorem contDiff_slice_space_multidim
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ 2 (g t) := by
  rw [← contDiffOn_univ]
  exact hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ ↦ ⟨ht, trivial⟩

/-- The slice `r ↦ g r x` of a `C²` function on `[0, ∞) × E` is `C²` on `[0, ∞)`. -/
theorem contDiffOn_slice_time_multidim
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) (x : E) :
    ContDiffOn ℝ 2 (fun r ↦ g r x) (Set.Ici 0) :=
  hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hr ↦ ⟨hr, trivial⟩

/-- `∂ₜg`, taken within `[0, ∞)`, is continuous on `[0, ∞) × E`. -/
theorem continuousOn_partialTime_multidim
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × E ↦ derivWithin (fun r ↦ g r p.2) (Set.Ici 0) p.1)
      (Set.Ici 0 ×ˢ Set.univ) :=
  continuousOn_derivWithin_slice_time_halfSpace (F := Function.uncurry g)
    (hg.of_le (by norm_num))

/-- The space derivative `Dg(t, x) = fderiv ℝ (g t) x` is continuous on `[0, ∞) × E`. -/
theorem continuousOn_fderiv_slice_multidim
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (g p.1) p.2) (Set.Ici 0 ×ˢ Set.univ) :=
  continuousOn_fderiv_slice_space_halfSpace (F := Function.uncurry g) (hg.of_le (by norm_num))

/-- The second space derivative `D²g(t, x) = fderiv ℝ (fderiv ℝ (g t)) x` is continuous on
`[0, ∞) × E`. -/
theorem continuousOn_fderiv_fderiv_slice_multidim
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (fderiv ℝ (g p.1)) p.2) (Set.Ici 0 ×ˢ Set.univ) := by
  -- `Dg(t, y) = L (t, y) ∘ inr` with `L` the derivative of `g` within the half-space, and
  -- `p ↦ L p ∘ inr` is `C¹` there.
  have hL : ContDiffOn ℝ 1
      (fun p : ℝ × E ↦ (fderivWithin ℝ (Function.uncurry g) (Ici 0 ×ˢ univ) p).comp
        (ContinuousLinearMap.inr ℝ ℝ E))
      (Ici 0 ×ˢ univ) :=
    (hg.fderivWithin uniqueDiffOn_halfSpace (by norm_num)).clm_comp contDiffOn_const
  refine (continuousOn_fderiv_slice_space_halfSpace hL).congr fun p hp ↦ ?_
  have h : fderiv ℝ (g p.1) = fun z ↦
      (fderivWithin ℝ (Function.uncurry g) (Ici 0 ×ˢ univ) (p.1, z)).comp
        (ContinuousLinearMap.inr ℝ ℝ E) :=
    funext fun z ↦
      (hasFDerivAt_slice_space_halfSpace (F := Function.uncurry g)
        (hg.differentiableOn two_ne_zero) hp.1 z).fderiv
  simp only [h]

/-! ### The Taylor bound -/

/-- Second-order Taylor bound in one variable: if `f'' = (f')'` stays within `ε` of `f''(x)`
between `x` and `x'`, the remainder of `f(x') ≈ f(x) + f'(x)(x' - x) + ½ f''(x)(x' - x)²` is at
most `ε (x' - x)²`. -/
private lemma abs_taylor2_sub_le_line {f f' f'' : ℝ → ℝ} (hf : ∀ z, HasDerivAt f (f' z) z)
    (hf' : ∀ z, HasDerivAt f' (f'' z) z) {x x' ε : ℝ}
    (hb : ∀ z ∈ uIcc x x', |f'' z - f'' x| ≤ ε) :
    |f x' - f x - f' x * (x' - x) - f'' x * (x' - x) ^ 2 / 2| ≤ ε * (x' - x) ^ 2 := by
  have hconv : Convex ℝ (uIcc x x') := convex_uIcc x x'
  have hx_mem : x ∈ uIcc x x' := left_mem_uIcc
  have hx'_mem : x' ∈ uIcc x x' := right_mem_uIcc
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hb x hx_mem)
  -- The derivative of the first-order remainder is at most `ε |x' - x|` between `x` and `x'`.
  have hd1 : ∀ z, HasDerivAt (fun y ↦ f' y - f'' x * (y - x)) (f'' z - f'' x) z := by
    intro z
    exact ((hf' z).sub (((hasDerivAt_id' z).sub_const x).const_mul (f'' x))).congr_deriv
      (by ring)
  have step1 : ∀ y ∈ uIcc x x', ‖f' y - f'' x * (y - x) - f' x‖ ≤ ε * |x' - x| := by
    intro y hy
    have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (hd1 z).hasDerivWithinAt)
      (fun z hz ↦ (Real.norm_eq_abs _).trans_le (hb z hz)) hx_mem hy
    simp only [sub_self, mul_zero, sub_zero, Real.norm_eq_abs] at h
    rw [Real.norm_eq_abs]
    exact h.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hy) hε)
  -- Hence the second-order remainder is at most `ε |x' - x| · |x' - x|`.
  have hd0 : ∀ z, HasDerivAt (fun y ↦ f y - f' x * (y - x) - f'' x * (y - x) ^ 2 / 2)
      (f' z - f'' x * (z - x) - f' x) z := by
    intro z
    have h1 := ((hasDerivAt_id' z).sub_const x).const_mul (f' x)
    have h2 := ((((hasDerivAt_id' z).sub_const x).pow 2).const_mul (f'' x)).div_const 2
    convert ((hf z).sub h1).sub h2 using 1
    simp only [mul_one, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hd0 z).hasDerivWithinAt) step1 hx_mem hx'_mem
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have hsq : (x' - x) ^ 2 = |x' - x| * |x' - x| := by rw [abs_mul_abs_self, sq]
  calc |f x' - f x - f' x * (x' - x) - f'' x * (x' - x) ^ 2 / 2|
      = |(f x' - f' x * (x' - x) - f'' x * (x' - x) ^ 2 / 2)
          - (f x - f' x * (x - x) - f'' x * (x - x) ^ 2 / 2)| := by
        congr 1; ring
    _ ≤ ε * |x' - x| * |x' - x| := h
    _ = ε * (x' - x) ^ 2 := by rw [hsq]; ring

/-- Second-order Taylor bound along a segment of `E`: if the second derivative of a `C²`
function `f` stays within `ε`, in operator norm, of `D²f(x)` on the segment from `x` to `x + h`,
the remainder of `f(x + h) ≈ f(x) + Df(x) h + ½ D²f(x) h h` is at most `ε ‖h‖²`. -/
private lemma abs_taylor2_sub_le_segment {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x h : E) {ε : ℝ}
    (hb : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (x + r • h) - fderiv ℝ (fderiv ℝ f) x‖ ≤ ε) :
    |f (x + h) - f x - fderiv ℝ f x h - fderiv ℝ (fderiv ℝ f) x h h / 2| ≤ ε * ‖h‖ ^ 2 := by
  have hDf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  -- The line `r ↦ x + r • h` and the derivatives of `f` along it.
  have hline : ∀ r : ℝ, HasDerivAt (fun r : ℝ ↦ x + r • h) h r := fun r ↦
    (((hasDerivAt_id' r).smul_const h).const_add x).congr_deriv (one_smul ℝ h)
  have hφ : ∀ r : ℝ, HasDerivAt (fun r ↦ f (x + r • h)) (fderiv ℝ f (x + r • h) h) r :=
    fun r ↦ ((hf.differentiable two_ne_zero) (x + r • h)).hasFDerivAt.comp_hasDerivAt r (hline r)
  have hφ' : ∀ r : ℝ, HasDerivAt (fun r ↦ fderiv ℝ f (x + r • h) h)
      (fderiv ℝ (fderiv ℝ f) (x + r • h) h h) r := by
    intro r
    have h1 : HasDerivAt (fun r ↦ fderiv ℝ f (x + r • h))
        (fderiv ℝ (fderiv ℝ f) (x + r • h) h) r :=
      (hDf (x + r • h)).hasFDerivAt.comp_hasDerivAt r (hline r)
    exact (h1.clm_apply (hasDerivAt_const r h)).congr_deriv (by simp)
  -- On `[0, 1]`, the second derivative along the line stays within `ε ‖h‖²` of its value at `0`.
  have hb' : ∀ z ∈ uIcc (0 : ℝ) 1, |fderiv ℝ (fderiv ℝ f) (x + z • h) h h
      - fderiv ℝ (fderiv ℝ f) (x + (0 : ℝ) • h) h h| ≤ ε * ‖h‖ ^ 2 := by
    intro z hz
    rw [uIcc_of_le zero_le_one] at hz
    have hsub : fderiv ℝ (fderiv ℝ f) (x + z • h) h h - fderiv ℝ (fderiv ℝ f) x h h
        = (fderiv ℝ (fderiv ℝ f) (x + z • h) - fderiv ℝ (fderiv ℝ f) x) h h := by
      simp only [sub_apply]
    rw [zero_smul, add_zero, hsub, ← Real.norm_eq_abs]
    calc ‖(fderiv ℝ (fderiv ℝ f) (x + z • h) - fderiv ℝ (fderiv ℝ f) x) h h‖
        ≤ ‖fderiv ℝ (fderiv ℝ f) (x + z • h) - fderiv ℝ (fderiv ℝ f) x‖ * ‖h‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ ε * ‖h‖ * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hb z hz) (norm_nonneg _)) (norm_nonneg _)
      _ = ε * ‖h‖ ^ 2 := by ring
  have key := abs_taylor2_sub_le_line (f := fun r ↦ f (x + r • h))
    (f' := fun r ↦ fderiv ℝ f (x + r • h) h)
    (f'' := fun r ↦ fderiv ℝ (fderiv ℝ f) (x + r • h) h h) hφ hφ' hb'
  have hx1 : x + (1 : ℝ) • h = x + h := by rw [one_smul]
  have hx0 : x + (0 : ℝ) • h = x := by rw [zero_smul, add_zero]
  simp only [hx1, hx0, sub_zero, one_pow, mul_one] at key
  exact key

/-- **Taylor bound** for the multidimensional Itô formula. For `E` finite-dimensional, on
`[0, N] × closedBall 0 R`, the remainder of the expansion
`g(s', x') ≈ g(s, x) + ∂ₜg(s, x)(s' - s) + Dg(s, x)(x' - x) + ½ D²g(s, x)(x' - x)(x' - x)` is at
most `ε ((s' - s) + ‖x' - x‖²)` once the increments are at most `δ`. -/
theorem exists_taylor_remainder_le_multidim [FiniteDimensional ℝ E]
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) (N R ε : ℝ)
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ (s s' : ℝ) (x x' : E), 0 ≤ s → s ≤ s' → s' ≤ N → ‖x‖ ≤ R → ‖x'‖ ≤ R →
      s' - s ≤ δ → ‖x' - x‖ ≤ δ →
      |g s' x' - g s x - derivWithin (fun r ↦ g r x) (Set.Ici 0) s * (s' - s)
          - fderiv ℝ (g s) x (x' - x) - fderiv ℝ (fderiv ℝ (g s)) x (x' - x) (x' - x) / 2|
        ≤ ε * ((s' - s) + ‖x' - x‖ ^ 2) := by
  -- Uniform continuity of `∂ₜg` and `D²g` on the compact set `[0, N] × closedBall 0 R`.
  have hK : IsCompact (Icc 0 N ×ˢ Metric.closedBall (0 : E) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  have hKS : Icc 0 N ×ˢ Metric.closedBall (0 : E) R ⊆ Ici 0 ×ˢ (univ : Set E) :=
    fun p hp ↦ ⟨hp.1.1, trivial⟩
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous ((continuousOn_partialTime_multidim hg).mono hKS)) ε hε
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous
      ((continuousOn_fderiv_fderiv_slice_multidim hg).mono hKS)) ε hε
  have hm : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  refine ⟨min δ₁ δ₂ / 2, by positivity, ?_⟩
  intro s s' x x' hs hss' hs'N hx hx' hδs hδx
  have hlt₁ : min δ₁ δ₂ / 2 < δ₁ := by linarith [min_le_left δ₁ δ₂]
  have hlt₂ : min δ₁ δ₂ / 2 < δ₂ := by linarith [min_le_right δ₁ δ₂]
  have hxR : x ∈ Metric.closedBall (0 : E) R := mem_closedBall_zero_iff.mpr hx
  have hx'R : x' ∈ Metric.closedBall (0 : E) R := mem_closedBall_zero_iff.mpr hx'
  -- The time step, at the new space point `x'`.
  have htime : |(g s' x' - s' * derivWithin (fun r ↦ g r x) (Ici 0) s)
      - (g s x' - s * derivWithin (fun r ↦ g r x) (Ici 0) s)| ≤ ε * (s' - s) := by
    have hderiv : ∀ r ∈ Icc s s', HasDerivWithinAt
        (fun r ↦ g r x' - r * derivWithin (fun r ↦ g r x) (Ici 0) s)
        (derivWithin (fun r ↦ g r x') (Ici 0) r - derivWithin (fun r ↦ g r x) (Ici 0) s)
        (Icc s s') r := by
      intro r hr
      have h1 : HasDerivWithinAt (fun r ↦ g r x') (derivWithin (fun r ↦ g r x') (Ici 0) r)
          (Ici 0) r :=
        ((contDiffOn_slice_time_multidim hg x').differentiableOn two_ne_zero r
          (hs.trans hr.1)).hasDerivWithinAt
      have hsub : Icc s s' ⊆ Ici 0 := fun q hq ↦ hs.trans hq.1
      exact (h1.mono hsub).sub
        ((hasDerivWithinAt_id r (Icc s s')).mul_const _ |>.congr_deriv (one_mul _))
    have hbound : ∀ r ∈ Ico s s', ‖derivWithin (fun r ↦ g r x') (Ici 0) r
        - derivWithin (fun r ↦ g r x) (Ici 0) s‖ ≤ ε := by
      intro r hr
      have hdist : dist (r, x') (s, x) < δ₁ := by
        rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, abs_of_nonneg (by linarith [hr.1])]
        exact max_lt (by linarith [hr.2]) (by linarith)
      have := hδ₁' (r, x') ⟨⟨hs.trans hr.1, by linarith [hr.2]⟩, hx'R⟩ (s, x)
        ⟨⟨hs, hss'.trans hs'N⟩, hxR⟩ hdist
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs]
      exact this.le
    have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound s' ⟨hss', le_rfl⟩
    rwa [Real.norm_eq_abs] at this
  -- The space step, at the old time `s`, along the segment from `x` to `x'`.
  have hspace : |g s x' - g s x - fderiv ℝ (g s) x (x' - x)
      - fderiv ℝ (fderiv ℝ (g s)) x (x' - x) (x' - x) / 2| ≤ ε * ‖x' - x‖ ^ 2 := by
    -- On the segment, which stays in `closedBall 0 R`, `D²g(s, ·)` is within `ε` of `D²g(s, x)`.
    have hb : ∀ r ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ (g s)) (x + r • (x' - x))
        - fderiv ℝ (fderiv ℝ (g s)) x‖ ≤ ε := by
      intro r hr
      have hyR : x + r • (x' - x) ∈ Metric.closedBall (0 : E) R :=
        (convex_closedBall (0 : E) R).add_smul_sub_mem hxR hx'R hr
      have hdist : dist (s, x + r • (x' - x)) (s, x) < δ₂ := by
        rw [Prod.dist_eq, dist_self, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hr.1]
        refine max_lt hδ₂ ?_
        calc r * ‖x' - x‖ ≤ 1 * ‖x' - x‖ := mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)
          _ < δ₂ := by linarith
      have := hδ₂' (s, x + r • (x' - x)) ⟨⟨hs, hss'.trans hs'N⟩, hyR⟩ (s, x)
        ⟨⟨hs, hss'.trans hs'N⟩, hxR⟩ hdist
      rw [dist_eq_norm] at this
      exact this.le
    have key := abs_taylor2_sub_le_segment (contDiff_slice_space_multidim hg hs) x (x' - x) hb
    rwa [show x + (x' - x) = x' by abel] at key
  calc |g s' x' - g s x - derivWithin (fun r ↦ g r x) (Set.Ici 0) s * (s' - s)
          - fderiv ℝ (g s) x (x' - x) - fderiv ℝ (fderiv ℝ (g s)) x (x' - x) (x' - x) / 2|
      = |((g s' x' - s' * derivWithin (fun r ↦ g r x) (Ici 0) s)
          - (g s x' - s * derivWithin (fun r ↦ g r x) (Ici 0) s))
          + (g s x' - g s x - fderiv ℝ (g s) x (x' - x)
            - fderiv ℝ (fderiv ℝ (g s)) x (x' - x) (x' - x) / 2)| := by
        congr 1; ring
    _ ≤ |(g s' x' - s' * derivWithin (fun r ↦ g r x) (Ici 0) s)
          - (g s x' - s * derivWithin (fun r ↦ g r x) (Ici 0) s)|
        + |g s x' - g s x - fderiv ℝ (g s) x (x' - x)
            - fderiv ℝ (fderiv ℝ (g s)) x (x' - x) (x' - x) / 2| := abs_add_le _ _
    _ ≤ ε * (s' - s) + ε * ‖x' - x‖ ^ 2 := add_le_add htime hspace
    _ = ε * ((s' - s) + ‖x' - x‖ ^ 2) := by ring

/-! ### Coordinates in `ℝⁿ` -/

/-- A continuous linear functional on `ℝⁿ` is determined by its values on the standard basis:
`φ h = ∑ᵢ hᵢ φ(eᵢ)`. With `φ = Dg(t, x)`, this writes the first-order term of the Itô formula
through the partial derivatives `∂ᵢg(t, x) = Dg(t, x) eᵢ`. -/
theorem fderiv_apply_eq_sum_partial {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (h : EuclideanSpace ℝ (Fin n)) : φ h = ∑ i, h i * φ (EuclideanSpace.single i 1) := by
  have hv : h = ∑ i : Fin n, h i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- For a `C²` function `f` on `ℝⁿ`, the derivative in the direction `e_j` of the partial
derivative `∂ᵢf = Df(·) eᵢ` is the second derivative `D²f(x) e_j eᵢ`. -/
theorem fderiv_partial_eq_fderiv_fderiv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  have hDf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x
      hDf.hasFDerivAt
  rw [hcomp.fderiv]
  rfl

/-- For a `C²` function `f` on `ℝⁿ`, the second-order term of the Taylor expansion in coordinates:
`D²f(x) h h = ∑ᵢ ∑ⱼ hᵢ hⱼ ∂ᵢⱼf(x)`, with `∂ᵢⱼf(x)` the derivative in the direction `e_j` of
`∂ᵢf = Df(·) eᵢ`, as in the statement of the Itô formula. -/
theorem fderiv_fderiv_apply_eq_sum_partial {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (x h : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ f) x h h = ∑ i, ∑ j, h i * h j *
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) := by
  have hi : ∀ i, fderiv ℝ (fderiv ℝ f) x h (EuclideanSpace.single i 1) =
      ∑ j, h j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) :=
    fun i ↦
      fderiv_apply_eq_sum_partial ((fderiv ℝ (fderiv ℝ f) x).flip (EuclideanSpace.single i 1)) h
  rw [fderiv_apply_eq_sum_partial (fderiv ℝ (fderiv ℝ f) x h) h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hi i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fderiv_partial_eq_fderiv_fderiv hf x i j]
  ring

end AnalysisBase.Stochastic
