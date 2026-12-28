/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Calculus of a `C²` function on the closed half-plane, for the Itô formula

Deterministic groundwork for the one-dimensional Itô formula (Øksendal, *Stochastic Differential
Equations*, Theorem 4.1.2). There `g(t, x)` is `C²` on `[0, ∞) × ℝ`, that is,
`ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)`, and its partial derivatives are
taken along lines inside that set: `∂ₜg(t, x)` is the derivative of `r ↦ g r x` within `[0, ∞)`
(one-sided at `t = 0`), and `∂ₓg(t, x)`, `∂ₓₓg(t, x)` are the first and second derivatives of
`g t` at `x`. The proof of the theorem needs these partial derivatives to be continuous, and a
second-order Taylor expansion of `g` with a remainder that is uniformly small on compact sets.
No probability is involved.

## Main results

* `contDiff_slice_space`, `contDiffOn_slice_time`: the slices `x ↦ g t x` (for `t ≥ 0`) and
  `r ↦ g r x` are `C²`, on `ℝ` and on `[0, ∞)`.
* `continuousOn_partialTime`, `continuousOn_partialSpace`, `continuousOn_partialSpace2`: `∂ₜg`,
  `∂ₓg` and `∂ₓₓg` are continuous on `[0, ∞) × ℝ`.
* `exists_taylor_remainder_le`: on `[0, N] × [-R, R]`, the remainder of the expansion
  `g(s', x') ≈ g(s, x) + ∂ₜg(s, x)(s' - s) + ∂ₓg(s, x)(x' - x) + ½ ∂ₓₓg(s, x)(x' - x)²`
  is at most `ε ((s' - s) + (x' - x)²)` once the increments are small enough.

## Method

With `L` the derivative of `Function.uncurry g` within `[0, ∞) × ℝ`, the chain rule along the
lines `y ↦ (t, y)` and `r ↦ (r, x)` gives `∂ₓg(t, x) = L (t, x) (0, 1)` and
`∂ₜg(t, x) = L (t, x) (1, 0)`. Since `L` is `C¹` on the half-plane, the same argument applied to
`p ↦ L p (0, 1)` handles `∂ₓₓg`. The Taylor bound splits the increment of `g` into a time step at
the new space point and a space step at the old time. Each is estimated by the mean value
inequality, with the uniform continuity of `∂ₜg` and `∂ₓₓg` on the compact rectangle.
-/

open Set

namespace AnalysisBase.Stochastic

variable {g : ℝ → ℝ → ℝ}

/-! ### Derivatives along lines in the closed half-plane -/

/-- The closed half-plane `[0, ∞) × ℝ` has unique derivatives. -/
private lemma uniqueDiffOn_halfPlane : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
  (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

/-- Along the line `z ↦ (t, z)`, with `t ≥ 0`, a function differentiable within the closed
half-plane has derivative its derivative within the half-plane applied to `(0, 1)`. -/
private lemma hasDerivAt_slice_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : DifferentiableOn ℝ F (Ici 0 ×ˢ univ)) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    HasDerivAt (fun z ↦ F (t, z)) (fderivWithin ℝ F (Ici 0 ×ˢ univ) (t, y) (0, 1)) y := by
  have hF' : HasFDerivWithinAt F (fderivWithin ℝ F (Ici 0 ×ˢ univ) (t, y)) (Ici 0 ×ˢ univ)
      (t, y) :=
    (hF (t, y) ⟨ht, trivial⟩).hasFDerivWithinAt
  have hpath : HasDerivWithinAt (fun z : ℝ ↦ (t, z)) ((0 : ℝ), (1 : ℝ)) univ y :=
    ((hasDerivAt_const y t).prodMk (hasDerivAt_id' y)).hasDerivWithinAt
  have hmaps : MapsTo (fun z : ℝ ↦ (t, z)) univ (Ici 0 ×ˢ univ) := fun _ _ ↦ ⟨ht, trivial⟩
  exact hasDerivWithinAt_univ.mp (hF'.comp_hasDerivWithinAt y hpath hmaps)

/-- Along the line `r ↦ (r, x)`, within `[0, ∞)`, a function differentiable within the closed
half-plane has derivative at `t ≥ 0` its derivative within the half-plane applied to `(1, 0)`. -/
private lemma hasDerivWithinAt_slice_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : DifferentiableOn ℝ F (Ici 0 ×ˢ univ)) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivWithinAt (fun r ↦ F (r, x)) (fderivWithin ℝ F (Ici 0 ×ˢ univ) (t, x) (1, 0))
      (Ici 0) t := by
  have hF' : HasFDerivWithinAt F (fderivWithin ℝ F (Ici 0 ×ˢ univ) (t, x)) (Ici 0 ×ˢ univ)
      (t, x) :=
    (hF (t, x) ⟨ht, trivial⟩).hasFDerivWithinAt
  have hpath : HasDerivWithinAt (fun r : ℝ ↦ (r, x)) ((1 : ℝ), (0 : ℝ)) (Ici 0) t :=
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt
  have hmaps : MapsTo (fun r : ℝ ↦ (r, x)) (Ici 0) (Ici 0 ×ˢ univ) := fun _ hr ↦ ⟨hr, trivial⟩
  exact hF'.comp_hasDerivWithinAt t hpath hmaps

/-- The space derivative `(t, x) ↦ ∂ₓF(t, x)` of a `C¹` function on the closed half-plane is
continuous there. -/
private lemma continuousOn_deriv_slice_space {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun z ↦ F (p.1, z)) p.2) (Ici 0 ×ˢ univ) := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ fderivWithin ℝ F (Ici 0 ×ˢ univ) p (0, 1))
      (Ici 0 ×ˢ univ) :=
    (hF.continuousOn_fderivWithin uniqueDiffOn_halfPlane le_rfl).clm_apply continuousOn_const
  refine hcont.congr fun p hp ↦ ?_
  exact (hasDerivAt_slice_space (hF.differentiableOn one_ne_zero) hp.1 p.2).deriv

/-- The time derivative `(t, x) ↦ ∂ₜF(t, x)`, taken within `[0, ∞)`, of a `C¹` function on the
closed half-plane is continuous there. -/
private lemma continuousOn_derivWithin_slice_time {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun r ↦ F (r, p.2)) (Ici 0) p.1)
      (Ici 0 ×ˢ univ) := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ fderivWithin ℝ F (Ici 0 ×ˢ univ) p (1, 0))
      (Ici 0 ×ˢ univ) :=
    (hF.continuousOn_fderivWithin uniqueDiffOn_halfPlane le_rfl).clm_apply continuousOn_const
  refine hcont.congr fun p hp ↦ ?_
  exact (hasDerivWithinAt_slice_time (hF.differentiableOn one_ne_zero) hp.1 p.2).derivWithin
    (uniqueDiffOn_Ici 0 p.1 hp.1)

/-! ### Slices and partial derivatives -/

/-- For `t ≥ 0`, the slice `x ↦ g t x` of a `C²` function on `[0, ∞) × ℝ` is `C²` on `ℝ`. -/
theorem contDiff_slice_space (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ 2 (g t) := by
  rw [← contDiffOn_univ]
  exact hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ ↦ ⟨ht, trivial⟩

/-- The slice `r ↦ g r x` is `C²` on `[0, ∞)`. -/
theorem contDiffOn_slice_time (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))
    (x : ℝ) : ContDiffOn ℝ 2 (fun r ↦ g r x) (Set.Ici 0) :=
  hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hr ↦ ⟨hr, trivial⟩

/-- `∂ₜg`, taken within `[0, ∞)`, is continuous on `[0, ∞) × ℝ`. -/
theorem continuousOn_partialTime
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun r ↦ g r p.2) (Set.Ici 0) p.1)
      (Set.Ici 0 ×ˢ Set.univ) :=
  continuousOn_derivWithin_slice_time (F := Function.uncurry g) (hg.of_le (by norm_num))

/-- `∂ₓg` is continuous on `[0, ∞) × ℝ`. -/
theorem continuousOn_partialSpace
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (g p.1) p.2) (Set.Ici 0 ×ˢ Set.univ) :=
  continuousOn_deriv_slice_space (F := Function.uncurry g) (hg.of_le (by norm_num))

/-- `∂ₓₓg` is continuous on `[0, ∞) × ℝ`. -/
theorem continuousOn_partialSpace2
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (g p.1)) p.2) (Set.Ici 0 ×ˢ Set.univ) := by
  -- `∂ₓg (t, y) = L (t, y) (0, 1)` with `L` the derivative of `g` within the half-plane, and
  -- `p ↦ L p (0, 1)` is `C¹` there.
  have hL : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ ↦ fderivWithin ℝ (Function.uncurry g) (Ici 0 ×ˢ univ) p (0, 1))
      (Ici 0 ×ˢ univ) :=
    (hg.fderivWithin uniqueDiffOn_halfPlane (by norm_num)).clm_apply contDiffOn_const
  refine (continuousOn_deriv_slice_space hL).congr fun p hp ↦ ?_
  have h : deriv (g p.1) =
      fun z ↦ fderivWithin ℝ (Function.uncurry g) (Ici 0 ×ˢ univ) (p.1, z) (0, 1) :=
    funext fun z ↦
      (hasDerivAt_slice_space (F := Function.uncurry g) (hg.differentiableOn two_ne_zero)
        hp.1 z).deriv
  simp only [h]

/-! ### The Taylor bound -/

/-- Second-order Taylor bound in one variable: if `f'' = (f')'` stays within `ε` of `f''(x)`
between `x` and `x'`, the remainder of `f(x') ≈ f(x) + f'(x)(x' - x) + ½ f''(x)(x' - x)²` is at
most `ε (x' - x)²`. -/
private lemma abs_taylor2_sub_le {f f' f'' : ℝ → ℝ} (hf : ∀ z, HasDerivAt f (f' z) z)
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

/-- **Taylor bound** for the Itô formula. On `[0, N] × [-R, R]`, the remainder of the expansion
`g(s', x') ≈ g(s, x) + ∂ₜg(s, x)(s' - s) + ∂ₓg(s, x)(x' - x) + ½ ∂ₓₓg(s, x)(x' - x)²` is at most
`ε ((s' - s) + (x' - x)²)` once the increments are at most `δ`. -/
theorem exists_taylor_remainder_le
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) (N R ε : ℝ)
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ s s' x x' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ N → |x| ≤ R → |x'| ≤ R →
      s' - s ≤ δ → |x' - x| ≤ δ →
      |g s' x' - g s x - derivWithin (fun r ↦ g r x) (Set.Ici 0) s * (s' - s)
          - deriv (g s) x * (x' - x) - deriv (deriv (g s)) x * (x' - x) ^ 2 / 2|
        ≤ ε * ((s' - s) + (x' - x) ^ 2) := by
  -- Uniform continuity of `∂ₜg` and `∂ₓₓg` on the compact rectangle `[0, N] × [-R, R]`.
  have hK : IsCompact (Icc 0 N ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  have hKS : Icc 0 N ×ˢ Icc (-R) R ⊆ Ici 0 ×ˢ (univ : Set ℝ) :=
    fun p hp ↦ ⟨hp.1.1, trivial⟩
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous ((continuousOn_partialTime hg).mono hKS)) ε hε
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous ((continuousOn_partialSpace2 hg).mono hKS)) ε hε
  have hm : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  refine ⟨min δ₁ δ₂ / 2, by positivity, ?_⟩
  intro s s' x x' hs hss' hs'N hx hx' hδs hδx
  have hlt₁ : min δ₁ δ₂ / 2 < δ₁ := by linarith [min_le_left δ₁ δ₂]
  have hlt₂ : min δ₁ δ₂ / 2 < δ₂ := by linarith [min_le_right δ₁ δ₂]
  have hxR := abs_le.mp hx
  have hx'R := abs_le.mp hx'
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
        ((contDiffOn_slice_time hg x').differentiableOn two_ne_zero r
          (hs.trans hr.1)).hasDerivWithinAt
      have hsub : Icc s s' ⊆ Ici 0 := fun q hq ↦ hs.trans hq.1
      exact (h1.mono hsub).sub
        ((hasDerivWithinAt_id r (Icc s s')).mul_const _ |>.congr_deriv (one_mul _))
    have hbound : ∀ r ∈ Ico s s', ‖derivWithin (fun r ↦ g r x') (Ici 0) r
        - derivWithin (fun r ↦ g r x) (Ici 0) s‖ ≤ ε := by
      intro r hr
      have hdist : dist (r, x') (s, x) < δ₁ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
        exact max_lt (by linarith [hr.2]) (by linarith)
      have := hδ₁' (r, x') ⟨⟨hs.trans hr.1, by linarith [hr.2]⟩, hx'R⟩ (s, x)
        ⟨⟨hs, hss'.trans hs'N⟩, hxR⟩ hdist
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs]
      exact this.le
    have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound s' ⟨hss', le_rfl⟩
    rwa [Real.norm_eq_abs] at this
  -- The space step, at the old time `s`.
  have hspace : |g s x' - g s x - deriv (g s) x * (x' - x)
      - deriv (deriv (g s)) x * (x' - x) ^ 2 / 2| ≤ ε * (x' - x) ^ 2 := by
    have hgs := contDiff_slice_space hg hs
    refine abs_taylor2_sub_le (fun z ↦ ((hgs.differentiable two_ne_zero) z).hasDerivAt)
      (fun z ↦ (hgs.differentiable_deriv_two z).hasDerivAt) fun z hz ↦ ?_
    have hzR : z ∈ Icc (-R) R := uIcc_subset_Icc hxR hx'R hz
    have hdist : dist (s, z) (s, x) < δ₂ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      refine max_lt hδ₂ ?_
      linarith [abs_sub_left_of_mem_uIcc hz]
    have := hδ₂' (s, z) ⟨⟨hs, hss'.trans hs'N⟩, hzR⟩ (s, x) ⟨⟨hs, hss'.trans hs'N⟩, hxR⟩ hdist
    rw [Real.dist_eq] at this
    exact this.le
  calc |g s' x' - g s x - derivWithin (fun r ↦ g r x) (Set.Ici 0) s * (s' - s)
          - deriv (g s) x * (x' - x) - deriv (deriv (g s)) x * (x' - x) ^ 2 / 2|
      = |((g s' x' - s' * derivWithin (fun r ↦ g r x) (Ici 0) s)
          - (g s x' - s * derivWithin (fun r ↦ g r x) (Ici 0) s))
          + (g s x' - g s x - deriv (g s) x * (x' - x)
            - deriv (deriv (g s)) x * (x' - x) ^ 2 / 2)| := by
        congr 1; ring
    _ ≤ |(g s' x' - s' * derivWithin (fun r ↦ g r x) (Ici 0) s)
          - (g s x' - s * derivWithin (fun r ↦ g r x) (Ici 0) s)|
        + |g s x' - g s x - deriv (g s) x * (x' - x)
            - deriv (deriv (g s)) x * (x' - x) ^ 2 / 2| := abs_add_le _ _
    _ ≤ ε * (s' - s) + ε * (x' - x) ^ 2 := add_le_add htime hspace
    _ = ε * ((s' - s) + (x' - x) ^ 2) := by ring

end AnalysisBase.Stochastic
