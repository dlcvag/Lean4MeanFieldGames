/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

/-!
# The perspective of a convex function of one variable

Calculus, convexity, supporting hyperplane, monotonicity, and Legendre-duality identities on the
open right half-plane `ℝ × (0, ∞)` for the scalar perspective function `G(j, m) = m * L(j / m)` of
a function `L : ℝ → ℝ`, motivated by Almadeh, Bakaryan, Gomes, and Üçer, *Ranking Mean-Field
Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`):

* `AnalysisBase.Convex.hasFDerivAt_perspective` (`rem:Lagrangian`, `eq:pers-derivatives`,
  lines 438–444): joint Fréchet derivative and coordinate partial derivatives of
  `(j, m) ↦ m * L(j / m)` for `m > 0`.
* `AnalysisBase.Convex.perspective_euler` (1-homogeneity Euler identity used in Remark 1.5,
  lines 393–398; Theorem 1.2 proof, lines 641–643; and Proposition 3.19 proof, lines 1270–1274):
  `L'(j / m) * j + (-L'(j / m) * (j / m) + L(j / m)) * m = m * L(j / m)` for `m > 0`.
* `AnalysisBase.Convex.perspective_tangent_le` (Lemma 2.2, `lem:pers-mu`, lines 449–461): linear
  minorant inequality `F_j(j, m) j₀ + F_m(j, m) m₀ ≤ m₀ L(j₀ / m₀)` for `m, m₀ > 0`.
* `AnalysisBase.Convex.perspective_tangent_eq_iff` (strict-convexity equality case of Lemma 2.2,
  used in Theorem 1.2 proof, lines 645–650): equality holds if and only if `j / m = j₀ / m₀`.
* `AnalysisBase.Convex.convexOn_perspective` (`rem:Lagrangian`, line 446): joint convexity of
  `(j, m) ↦ m * L(j / m)` on `Set.univ ×ˢ Set.Ioi 0`.
* `AnalysisBase.Convex.perspective_monotone_nonneg` and
  `AnalysisBase.Convex.perspective_monotone_eq_zero_iff` (uniqueness integrand, Theorem 1.2 proof,
  lines 640–652, and monotonicity of the perspective operator, Proposition 3.14,
  `Monotonicity theorem`, lines 1119–1134): pointwise monotonicity of `(F_j, F_m)` on
  `ℝ × (0, ∞)` and characterization of equality by `j₁ / m₁ = j₂ / m₂` under strict convexity.
* `AnalysisBase.Convex.perspective_legendre_eq` (`gen_pers_func` and `non-sing pers func`,
  lines 323–330): representation `⨆ p, (-(j * p) - m * h p) = m * L(j / m)` for `m > 0` when the
  defining supremum for `L(j / m)` is attained.
-/

open Set

namespace AnalysisBase.Convex

private theorem scalar_tangent_le {L : ℝ → ℝ} (hL : ConvexOn ℝ univ L)
    {v l : ℝ} (hv : HasDerivAt L l v) (w : ℝ) :
    L v + l * (w - v) ≤ L w := by
  rcases lt_trichotomy v w with hvw | rfl | hwv
  · have hsl := hL.le_slope_of_hasDerivAt (mem_univ v) (mem_univ w) hvw hv
    rw [slope_def_field] at hsl
    have hmul := (le_div_iff₀ (sub_pos.mpr hvw)).mp hsl
    linarith
  · simp
  · have hsl := hL.slope_le_of_hasDerivAt (mem_univ w) (mem_univ v) hwv hv
    rw [slope_def_field] at hsl
    have hmul := (div_le_iff₀ (sub_pos.mpr hwv)).mp hsl
    linarith

private theorem scalar_tangent_lt {L : ℝ → ℝ} (hL : StrictConvexOn ℝ univ L)
    {v l : ℝ} (hv : HasDerivAt L l v) {w : ℝ} (hvw : v ≠ w) :
    L v + l * (w - v) < L w := by
  set u : ℝ := (1 / 2 : ℝ) * v + (1 / 2 : ℝ) * w
  have htan := scalar_tangent_le hL.convexOn hv u
  have hmid : L u < (1 / 2 : ℝ) * L v + (1 / 2 : ℝ) * L w := by
    simpa only [smul_eq_mul] using
      hL.2 (mem_univ v) (mem_univ w) hvw (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hdiff : u - v = (1 / 2 : ℝ) * (w - v) := by
    dsimp [u]
    ring
  rw [hdiff] at htan
  linarith

/-- Joint Fréchet differentiability and coordinate partial derivatives of the scalar perspective
`(j, m) ↦ m * L(j / m)` at a point `(j, m)` with `0 < m` (`rem:Lagrangian`, `eq:pers-derivatives`,
lines 438–444 of `main.tex`).

In the source, `L` depends on a spatial parameter `x ∈ [0, 1]` that is held fixed in `F_j` and
`F_m`, and `L(x, ·)` is assumed `C¹` on `ℝ` (lines 427 and 446). Here the fixed parameter `x` is
suppressed into `L : ℝ → ℝ`, and differentiability is stated via `HasFDerivAt` and `HasDerivAt`
rather than `fderiv` or `deriv` (which default to `0` where a function is not differentiable);
only pointwise differentiability `HasDerivAt L (L' (j / m)) (j / m)` at `v = j / m` and `0 < m`
are needed for the quotient, chain, and product rules at `(j, m)`. -/
theorem hasFDerivAt_perspective
    {L L' : ℝ → ℝ} {j m : ℝ} (hm : 0 < m)
    (hL' : HasDerivAt L (L' (j / m)) (j / m)) :
    HasFDerivAt (fun p : ℝ × ℝ => p.2 * L (p.1 / p.2))
      (L' (j / m) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(L' (j / m)) * (j / m) + L (j / m)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (j, m) ∧
      HasDerivAt (fun j' : ℝ => m * L (j' / m)) (L' (j / m)) j ∧
      HasDerivAt (fun m' : ℝ => m' * L (j / m'))
        (-(L' (j / m)) * (j / m) + L (j / m)) m := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (j, m) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (j, m) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hinv : HasFDerivAt (fun p : ℝ × ℝ => p.2⁻¹)
      ((-(m ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) (j, m) :=
    (hasDerivAt_inv hm_ne).comp_hasFDerivAt (j, m) hsnd
  have hdiv : HasFDerivAt (fun p : ℝ × ℝ => p.1 / p.2)
      (j • ((-(m ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        m⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) (j, m) := by
    simp only [div_eq_mul_inv]
    exact hfst.mul hinv
  have hcomp : HasFDerivAt (fun p : ℝ × ℝ => L (p.1 / p.2))
      (L' (j / m) • (j • ((-(m ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        m⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ)) (j, m) :=
    hL'.comp_hasFDerivAt (j, m) hdiv
  have hprod : HasFDerivAt (fun p : ℝ × ℝ => p.2 * L (p.1 / p.2))
      (m • (L' (j / m) • (j • ((-(m ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          m⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        L (j / m) • ContinuousLinearMap.snd ℝ ℝ ℝ) (j, m) :=
    hsnd.mul hcomp
  have hclm :
      m • (L' (j / m) • (j • ((-(m ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          m⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        L (j / m) • ContinuousLinearMap.snd ℝ ℝ ℝ =
      L' (j / m) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(L' (j / m)) * (j / m) + L (j / m)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext
    rintro ⟨dj, dm⟩
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    field_simp [hm_ne]
    ring
  rw [hclm] at hprod
  refine ⟨hprod, ?_, ?_⟩
  · have hj_curve : HasDerivAt (fun j' : ℝ => (j', m)) (1, 0) j :=
      (hasDerivAt_id j).prodMk (hasDerivAt_const j m)
    have hj_raw := hprod.comp_hasDerivAt j hj_curve
    simpa only [Function.comp_def, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero] using hj_raw
  · have hm_curve : HasDerivAt (fun m' : ℝ => (j, m')) (0, 1) m :=
      (hasDerivAt_const m j).prodMk (hasDerivAt_id m)
    have hm_raw := hprod.comp_hasDerivAt m hm_curve
    simpa only [Function.comp_def, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, mul_one, zero_add] using hm_raw

/-- Euler's 1-homogeneity identity `F_j(j, m) * j + F_m(j, m) * m = m * L(j / m)` for `0 < m`,
used with the partial-derivative formulas `eq:pers-derivatives` (lines 439–444) in the uniqueness
calculation of Theorem 1.2 (`uniq. assoc. prob.`, lines 641–643) and the a priori energy estimate
of Proposition 3.19 (`Estimates`, lines 1270–1274) of `main.tex`.

Because `F_j` and `F_m` are written directly via the algebraic expressions of `eq:pers-derivatives`,
the identity holds for arbitrary `L, L' : ℝ → ℝ` whenever `0 < m` (ensuring `m ≠ 0` so `j / m` is
honest division); when `HasDerivAt L (L' (j / m)) (j / m)` holds, `hasFDerivAt_perspective`
identifies the two coefficients with the partial derivatives of `(j, m) ↦ m * L(j / m)`. -/
theorem perspective_euler
    (L L' : ℝ → ℝ) (j : ℝ) {m : ℝ} (hm : 0 < m) :
    L' (j / m) * j + (-(L' (j / m)) * (j / m) + L (j / m)) * m = m * L (j / m) := by
  have hm_ne : m ≠ 0 := hm.ne'
  field_simp [hm_ne]
  ring

/-- Linear minorant inequality for the perspective function (Lemma 2.2, `lem:pers-mu`, lines
449–461 of `main.tex`): for convex `L : ℝ → ℝ` differentiable at `j / m` and `0 < m`, `0 < m₀`,
`F_j(j, m) * j₀ + F_m(j, m) * m₀ ≤ m₀ * L(j₀ / m₀)`.

Lemma 2.2 in the source states this under Assumption 1 (`assump:H`, lines 412–421) for fixed
`x ∈ [0, 1]`, using only the convexity of `L(x, ·)` and the tangent-line inequality at `j / m`
evaluated at `j₀ / m₀` (lines 455–460). Here `x` is suppressed and only `ConvexOn ℝ univ L`,
`HasDerivAt L (L' (j / m)) (j / m)`, `0 < m`, and `0 < m₀` are required. -/
theorem perspective_tangent_le
    {L L' : ℝ → ℝ} (hL : ConvexOn ℝ univ L)
    {j m : ℝ} (j₀ : ℝ) {m₀ : ℝ} (hm : 0 < m) (hm₀ : 0 < m₀)
    (hL' : HasDerivAt L (L' (j / m)) (j / m)) :
    L' (j / m) * j₀ + (-(L' (j / m)) * (j / m) + L (j / m)) * m₀ ≤
      m₀ * L (j₀ / m₀) := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hm₀_ne : m₀ ≠ 0 := hm₀.ne'
  have hrew : L' (j / m) * j₀ + (-(L' (j / m)) * (j / m) + L (j / m)) * m₀ =
      m₀ * (L (j / m) + L' (j / m) * (j₀ / m₀ - j / m)) := by
    field_simp [hm_ne, hm₀_ne]
    ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_left (scalar_tangent_le hL hL' (j₀ / m₀)) hm₀.le

/-- Equality case in Lemma 2.2 (`lem:pers-mu`, lines 449–461, and uniqueness proof of Theorem 1.2,
`uniq. assoc. prob.`, lines 645–650 of `main.tex`): when `L : ℝ → ℝ` is strictly convex on `ℝ` and
differentiable at `j / m`, and `0 < m`, `0 < m₀`, equality in `perspective_tangent_le` holds if and
only if `j / m = j₀ / m₀`.

The source invokes strict convexity of `L(x, ·)` at lines 645–650 via the strict tangent inequality
`L(b) + D_v L(b) (a - b) < L(a)` for `a ≠ b`; multiplying by `m₀ > 0` makes equality equivalent to
equality of the velocity ratios `j / m = j₀ / m₀`. -/
theorem perspective_tangent_eq_iff
    {L L' : ℝ → ℝ} (hL : StrictConvexOn ℝ univ L)
    {j m j₀ m₀ : ℝ} (hm : 0 < m) (hm₀ : 0 < m₀)
    (hL' : HasDerivAt L (L' (j / m)) (j / m)) :
    L' (j / m) * j₀ + (-(L' (j / m)) * (j / m) + L (j / m)) * m₀ =
        m₀ * L (j₀ / m₀) ↔
      j / m = j₀ / m₀ := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hm₀_ne : m₀ ≠ 0 := hm₀.ne'
  have hrew : L' (j / m) * j₀ + (-(L' (j / m)) * (j / m) + L (j / m)) * m₀ =
      m₀ * (L (j / m) + L' (j / m) * (j₀ / m₀ - j / m)) := by
    field_simp [hm_ne, hm₀_ne]
    ring
  rw [hrew]
  constructor
  · intro heq
    by_contra hne
    have hlt := mul_lt_mul_of_pos_left (scalar_tangent_lt hL hL' hne) hm₀
    linarith
  · intro hratio
    rw [← hratio]
    ring

/-- Joint convexity of the perspective function `(j, m) ↦ m * L(j / m)` on `ℝ × (0, ∞)` for any
convex `L : ℝ → ℝ` (`rem:Lagrangian`, line 446 of `main.tex`).

At the end of Remark 2.1 (line 446), the source deduces joint convexity of `F(x, ·, ·)` from its
representation `gen_pers_func` (line 323) as a supremum of affine functions. On the positive
half-plane `Set.univ ×ˢ Set.Ioi 0`, where `F(x, j, m) = m * L(x, j / m)` (`non-sing pers func`,
line 327), joint convexity holds directly for any `ConvexOn ℝ univ L` without assuming `L` is a
Legendre transform or differentiable. -/
theorem convexOn_perspective
    {L : ℝ → ℝ} (hL : ConvexOn ℝ univ L) :
    ConvexOn ℝ (univ ×ˢ Ioi (0 : ℝ)) (fun p : ℝ × ℝ => p.2 * L (p.1 / p.2)) := by
  refine ⟨convex_univ.prod (convex_Ioi (0 : ℝ)), ?_⟩
  rintro ⟨j₁, m₁⟩ ⟨_, hm₁⟩ ⟨j₂, m₂⟩ ⟨_, hm₂⟩ a b ha hb hab
  simp only [mem_Ioi] at hm₁ hm₂
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  set M : ℝ := a * m₁ + b * m₂
  have hM_pos : 0 < M := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      dsimp [M]
      rw [zero_mul, zero_add, hb1, one_mul]
      exact hm₂
    · have hbm₂ : 0 ≤ b * m₂ := mul_nonneg hb hm₂.le
      have ham₁ : 0 < a * m₁ := mul_pos ha_pos hm₁
      dsimp [M]
      linarith
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hm₁_ne : m₁ ≠ 0 := hm₁.ne'
  have hm₂_ne : m₂ ≠ 0 := hm₂.ne'
  have hα : 0 ≤ a * m₁ / M := div_nonneg (mul_nonneg ha hm₁.le) hM_pos.le
  have hβ : 0 ≤ b * m₂ / M := div_nonneg (mul_nonneg hb hm₂.le) hM_pos.le
  have hαβ : a * m₁ / M + b * m₂ / M = 1 := by
    rw [← add_div]
    exact div_self hM_ne
  have hcomb : (a * j₁ + b * j₂) / M =
      (a * m₁ / M) * (j₁ / m₁) + (b * m₂ / M) * (j₂ / m₂) := by
    field_simp [hM_ne, hm₁_ne, hm₂_ne]
  have hconv := hL.2 (mem_univ (j₁ / m₁)) (mem_univ (j₂ / m₂)) hα hβ hαβ
  simp only [smul_eq_mul] at hconv
  rw [← hcomb] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hM_pos.le
  have hrhs : M * (a * m₁ / M * L (j₁ / m₁) + b * m₂ / M * L (j₂ / m₂)) =
      a * (m₁ * L (j₁ / m₁)) + b * (m₂ * L (j₂ / m₂)) := by
    field_simp [hM_ne]
  linarith

/-- Pointwise monotonicity of the perspective gradient `(F_j, F_m)` on `ℝ × (0, ∞)`, appearing as
the nonnegativity of the integrand in the uniqueness proof of Theorem 1.2 (`uniq. assoc. prob.`,
lines 640–648) and underlying the monotonicity of the perspective part of the regularized operator
in Proposition 3.14 (`Monotonicity theorem`, lines 1119–1134) of `main.tex`.

In Theorem 1.2 (lines 641–648), with `j_i = -φ_t^i` and `m_i = φ_x^i > 0`, this expression equals
`-(F_j^2 - F_j^1)(φ_t^2 - φ_t^1) + (F_m^2 - F_m^1)(φ_x^2 - φ_x^1)`. In Proposition 3.14 (lines
1125–1133), the source argues via the Gâteaux derivative of the integral functional; integrating
this pointwise convexity inequality (proved from `perspective_euler` and `perspective_tangent_le`
twice) gives the same monotonicity without differentiating under the integral sign. -/
theorem perspective_monotone_nonneg
    {L L' : ℝ → ℝ} (hL : ConvexOn ℝ univ L)
    {j₁ m₁ j₂ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hL'₁ : HasDerivAt L (L' (j₁ / m₁)) (j₁ / m₁))
    (hL'₂ : HasDerivAt L (L' (j₂ / m₂)) (j₂ / m₂)) :
    0 ≤ (L' (j₁ / m₁) - L' (j₂ / m₂)) * (j₁ - j₂) +
      ((-(L' (j₁ / m₁)) * (j₁ / m₁) + L (j₁ / m₁)) -
        (-(L' (j₂ / m₂)) * (j₂ / m₂) + L (j₂ / m₂))) * (m₁ - m₂) := by
  have he₁ := perspective_euler L L' j₁ hm₁
  have he₂ := perspective_euler L L' j₂ hm₂
  have htan₁₂ := perspective_tangent_le hL j₂ hm₁ hm₂ hL'₁
  have htan₂₁ := perspective_tangent_le hL j₁ hm₂ hm₁ hL'₂
  linarith

/-- Strict-convexity characterization of vanishing in `perspective_monotone_nonneg`, formalizing
the key deduction in the uniqueness proof of Theorem 1.2 (`uniq. assoc. prob.`, lines 640–652 of
`main.tex`): when `L : ℝ → ℝ` is strictly convex on `ℝ` and `0 < m₁`, `0 < m₂`, the monotonicity
pairing vanishes if and only if `j₁ / m₁ = j₂ / m₂`.

As in lines 643–650 of the source, Euler's identity splits the pairing into two nonnegative defect
terms bounded via `perspective_tangent_le`; their sum vanishes only when each term vanishes, which
by `perspective_tangent_eq_iff` occurs precisely when `j₁ / m₁ = j₂ / m₂`. -/
theorem perspective_monotone_eq_zero_iff
    {L L' : ℝ → ℝ} (hL : StrictConvexOn ℝ univ L)
    {j₁ m₁ j₂ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hL'₁ : HasDerivAt L (L' (j₁ / m₁)) (j₁ / m₁))
    (hL'₂ : HasDerivAt L (L' (j₂ / m₂)) (j₂ / m₂)) :
    (L' (j₁ / m₁) - L' (j₂ / m₂)) * (j₁ - j₂) +
        ((-(L' (j₁ / m₁)) * (j₁ / m₁) + L (j₁ / m₁)) -
          (-(L' (j₂ / m₂)) * (j₂ / m₂) + L (j₂ / m₂))) * (m₁ - m₂) = 0 ↔
      j₁ / m₁ = j₂ / m₂ := by
  constructor
  · intro hzero
    have he₁ := perspective_euler L L' j₁ hm₁
    have he₂ := perspective_euler L L' j₂ hm₂
    have htan₁₂ := perspective_tangent_le hL.convexOn j₂ hm₁ hm₂ hL'₁
    have htan₂₁ := perspective_tangent_le hL.convexOn j₁ hm₂ hm₁ hL'₂
    have heq₁₂ : L' (j₁ / m₁) * j₂ +
        (-(L' (j₁ / m₁)) * (j₁ / m₁) + L (j₁ / m₁)) * m₂ = m₂ * L (j₂ / m₂) := by
      linarith
    exact (perspective_tangent_eq_iff hL hm₁ hm₂ hL'₁).mp heq₁₂
  · intro hratio
    rw [hratio]
    ring

/-- Representation of the partial Legendre transform for positive density (`gen_pers_func` and
`non-sing pers func`, lines 323–330 of `main.tex`, with `Legendre trans`, line 263): if `0 < m`
and `L(j / m) = ⨆ p : ℝ, (-((j / m) * p) - h p)` is attained by a global maximizer `p₀`, then the
same `p₀` attains the maximum of `p ↦ -(j * p) - m * h p` with value `m * L(j / m)`, and
`⨆ p : ℝ, (-(j * p) - m * h p) = m * L(j / m)`.

Because Lean's conditional supremum `⨆ p : ℝ, f p` defaults to `0` when `f` is unbounded above,
attainment is stated as `∃ p₀, ∀ p, f p ≤ f p₀` (a genuine global maximizer, which holds in the
source under the superlinearity of Assumption 1, line 419), guaranteeing boundedness above of both
suprema and excluding the unbounded-above default value `0`. -/
theorem perspective_legendre_eq
    {L h : ℝ → ℝ} {j m : ℝ} (hm : 0 < m)
    (hL : L (j / m) = ⨆ p : ℝ, (-((j / m) * p) - h p))
    (hatt : ∃ p₀ : ℝ, ∀ p : ℝ, -((j / m) * p) - h p ≤ -((j / m) * p₀) - h p₀) :
    (∃ p₀ : ℝ, -(j * p₀) - m * h p₀ = m * L (j / m) ∧
      ∀ p : ℝ, -(j * p) - m * h p ≤ m * L (j / m)) ∧
      (⨆ p : ℝ, (-(j * p) - m * h p)) = m * L (j / m) := by
  obtain ⟨p₀, hp₀⟩ := hatt
  have hm_ne : m ≠ 0 := hm.ne'
  have hbdd₁ : BddAbove (range (fun p : ℝ => -((j / m) * p) - h p)) :=
    ⟨-((j / m) * p₀) - h p₀, forall_mem_range.mpr hp₀⟩
  have hsup₁ : (⨆ p : ℝ, (-((j / m) * p) - h p)) = -((j / m) * p₀) - h p₀ :=
    le_antisymm (ciSup_le hp₀) (le_ciSup hbdd₁ p₀)
  have hval₁ : -((j / m) * p₀) - h p₀ = L (j / m) := hL.trans hsup₁ |>.symm
  have hscale : ∀ p : ℝ, -(j * p) - m * h p = m * (-((j / m) * p) - h p) := fun p => by
    field_simp [hm_ne]
  have hval₂ : -(j * p₀) - m * h p₀ = m * L (j / m) := by
    rw [hscale p₀, hval₁]
  have hbound₂ : ∀ p : ℝ, -(j * p) - m * h p ≤ m * L (j / m) := fun p => by
    rw [hscale p, ← hval₁]
    exact mul_le_mul_of_nonneg_left (hp₀ p) hm.le
  have hbdd₂ : BddAbove (range (fun p : ℝ => -(j * p) - m * h p)) :=
    ⟨m * L (j / m), forall_mem_range.mpr hbound₂⟩
  refine ⟨⟨p₀, hval₂, hbound₂⟩, ?_⟩
  exact le_antisymm (ciSup_le hbound₂) (hval₂ ▸ le_ciSup hbdd₂ p₀)

end AnalysisBase.Convex

/-!
# The perspective of a convex function on a normed space, with the vacuum convention

The perspective of a real function `L` on a normed space is the extended-real function
`(m, w) ↦ m * L (w / m)` for `m > 0`, `0` at the vacuum `(0, 0)` and `+∞` elsewhere (negative
density, or zero density with nonzero flux). This is the convention of the density–flux action of
Gomes–Ricciardi (paper lines 497–506): `m L(x, w/m)` is `+∞` if `m = 0` and `w ≠ 0`, and `0` if
`m = 0` and `w = 0`, while negative densities are excluded by the constraint `m ≥ 0`.

## Main results

* `AnalysisBase.Convex.perspective`: the definition.
* `AnalysisBase.Convex.perspective_convex`: convexity on the finite domain, including the vacuum.
* `AnalysisBase.Convex.perspective_lowerSemicontinuous`: lower semicontinuity under superlinear
  growth (without growth, the vacuum convention need not be lower semicontinuous).
* `AnalysisBase.Convex.perspective_equality`: equality in convex interpolation holds exactly
  along rays; the perspective alone is positively homogeneous and not strictly convex.
* `AnalysisBase.Convex.perspective_add_strictConvex`: adding a strictly convex density cost
  `F(m)` gives a strictly convex function on the finite domain.
-/

open Set Filter Topology

namespace AnalysisBase.Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Classical in
/-- The perspective of a finite function `L`, with the vacuum convention: it is
`m * L (m⁻¹ • w)` when `m > 0`, `0` at `(0, 0)` and `⊤` everywhere else. -/
noncomputable def perspective (L : E → ℝ) (z : ℝ × E) : EReal :=
  if 0 < z.1 then ((z.1 * L (z.1⁻¹ • z.2) : ℝ) : EReal)
  else if z = 0 then 0 else ⊤

theorem perspective_of_pos (L : E → ℝ) {m : ℝ} (hm : 0 < m) (w : E) :
    perspective L (m, w) = ((m * L (m⁻¹ • w) : ℝ) : EReal) := by
  simp [perspective, hm]

@[simp] theorem perspective_zero (L : E → ℝ) : perspective L 0 = 0 := by
  simp [perspective]

theorem perspective_of_not_pos (L : E → ℝ) {z : ℝ × E} (h1 : ¬ 0 < z.1) (h2 : z ≠ 0) :
    perspective L z = ⊤ := by
  simp [perspective, h1, h2]

theorem perspective_ne_bot (L : E → ℝ) (z : ℝ × E) : perspective L z ≠ ⊥ := by
  by_cases h1 : 0 < z.1
  · obtain ⟨m, w⟩ := z
    rw [perspective_of_pos L h1]
    exact EReal.coe_ne_bot _
  · by_cases h2 : z = 0
    · simp [h2]
    · rw [perspective_of_not_pos L h1 h2]
      simp

/-- The finite domain of the perspective: positive density, or the vacuum. -/
theorem perspective_lt_top_iff (L : E → ℝ) (z : ℝ × E) :
    perspective L z < ⊤ ↔ 0 < z.1 ∨ z = 0 := by
  by_cases h1 : 0 < z.1
  · obtain ⟨m, w⟩ := z
    simp only at h1
    rw [perspective_of_pos L h1]
    simp only [h1, true_or, iff_true]
    exact EReal.coe_lt_top _
  · by_cases h2 : z = 0
    · simp [h2]
    · simp [perspective_of_not_pos L h1 h2, h1, h2]

theorem perspective_toReal_of_pos (L : E → ℝ) {m : ℝ} (hm : 0 < m) (w : E) :
    (perspective L (m, w)).toReal = m * L (m⁻¹ • w) := by
  rw [perspective_of_pos L hm, EReal.toReal_coe]

theorem perspective_eq_coe (L : E → ℝ) {z : ℝ × E} (hz : perspective L z < ⊤) :
    perspective L z = ((perspective L z).toReal : EReal) :=
  (EReal.coe_toReal hz.ne (perspective_ne_bot L z)).symm

/-- Positive homogeneity on the real part, valid at the vacuum and where the value is `⊤`
(whose real part is `0` on both sides). -/
theorem perspective_toReal_smul (L : E → ℝ) {c : ℝ} (hc : 0 ≤ c) (z : ℝ × E) :
    (perspective L (c • z)).toReal = c * (perspective L z).toReal := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  by_cases h1 : 0 < z.1
  · obtain ⟨m, w⟩ := z
    simp only at h1
    have hcm : 0 < c * m := mul_pos hc h1
    have : c • ((m, w) : ℝ × E) = (c * m, c • w) := by simp
    have key : (c * m)⁻¹ • (c • w) = m⁻¹ • w := by
      rw [smul_smul]; congr 1; field_simp
    rw [this, perspective_toReal_of_pos L hcm, perspective_toReal_of_pos L h1, key]
    ring
  · by_cases h2 : z = 0
    · simp [h2]
    · have h3 : ¬ 0 < (c • z).1 := by
        simpa [hc] using h1
      rw [perspective_of_not_pos L h1 h2, perspective_of_not_pos L h3 (smul_ne_zero hc.ne' h2)]
      simp

/-- The finite domain of the perspective is convex. -/
theorem convex_perspective_domain (L : E → ℝ) :
    Convex ℝ {z : ℝ × E | perspective L z < ⊤} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, perspective_lt_top_iff] at hx hy ⊢
  have hx1 : 0 ≤ x.1 := by rcases hx with h | h <;> [exact h.le; simp [h]]
  have hy1 : 0 ≤ y.1 := by rcases hy with h | h <;> [exact h.le; simp [h]]
  have hfst : (a • x + b • y).1 = a * x.1 + b * y.1 := by simp
  by_cases hpos : 0 < a * x.1 + b * y.1
  · exact Or.inl (by rw [hfst]; exact hpos)
  · right
    have h1 : a * x.1 = 0 := by nlinarith [mul_nonneg ha hx1, mul_nonneg hb hy1]
    have h2 : b * y.1 = 0 := by nlinarith [mul_nonneg ha hx1, mul_nonneg hb hy1]
    have hax : a • x = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · simp [h]
      · rcases hx with hx | hx
        · exact absurd h hx.ne'
        · simp [hx]
    have hby : b • y = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · simp [h]
      · rcases hy with hy | hy
        · exact absurd h hy.ne'
        · simp [hy]
    rw [hax, hby, add_zero]

/-- A positive combination has positive total mass. -/
theorem perspective_mass_pos {m m' a b : ℝ} (hm : 0 < m) (hm' : 0 < m') (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : 0 < a * m + b * m' := by
  have h : 0 < a ∨ 0 < b := by
    by_contra h
    push Not at h
    linarith [h.1, h.2]
  rcases h with h | h
  · have := mul_pos h hm
    have := mul_nonneg hb hm'.le
    linarith
  · have := mul_pos h hm'
    have := mul_nonneg ha hm.le
    linarith

/-- The mass-weighted combination of the two ratios `w / m`, `w' / m'` is the ratio of the
combinations. -/
theorem perspective_ratio_combination {m m' a b : ℝ} (hm : 0 < m) (hm' : 0 < m') (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) (w w' : E) :
    (a * m + b * m')⁻¹ • (a • w + b • w') =
      (a * m / (a * m + b * m')) • (m⁻¹ • w) +
        (b * m' / (a * m + b * m')) • (m'⁻¹ • w') := by
  have hM := perspective_mass_pos hm hm' ha hb hab
  rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 2 <;> field_simp

theorem perspective_weights_add {m m' a b : ℝ} (hm : 0 < m) (hm' : 0 < m') (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    a * m / (a * m + b * m') + b * m' / (a * m + b * m') = 1 := by
  have hM := perspective_mass_pos hm hm' ha hb hab
  field_simp

/-- Convexity of the perspective at two points of positive density. -/
theorem perspective_combo_le_of_pos (L : E → ℝ) (hL : ConvexOn ℝ univ L) {m m' a b : ℝ}
    (hm : 0 < m) (hm' : 0 < m') (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (w w' : E) :
    (a * m + b * m') * L ((a * m + b * m')⁻¹ • (a • w + b • w')) ≤
      a * (m * L (m⁻¹ • w)) + b * (m' * L (m'⁻¹ • w')) := by
  have hM := perspective_mass_pos hm hm' ha hb hab
  rw [perspective_ratio_combination hm hm' ha hb hab]
  have h := hL.2 (mem_univ (m⁻¹ • w)) (mem_univ (m'⁻¹ • w'))
    (div_nonneg (mul_nonneg ha hm.le) hM.le) (div_nonneg (mul_nonneg hb hm'.le) hM.le)
    (perspective_weights_add hm hm' ha hb hab)
  simp only [smul_eq_mul] at h
  have h2 := mul_le_mul_of_nonneg_left h hM.le
  calc _ ≤ _ := h2
    _ = _ := by field_simp

/-- Strict convexity of the perspective at two points of positive density with distinct
ratios `w / m`, `w' / m'`, for strictly positive weights. -/
theorem perspective_combo_lt_of_pos (L : E → ℝ) (hL : StrictConvexOn ℝ univ L) {m m' a b : ℝ}
    (hm : 0 < m) (hm' : 0 < m') (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (w w' : E)
    (hne : m⁻¹ • w ≠ m'⁻¹ • w') :
    (a * m + b * m') * L ((a * m + b * m')⁻¹ • (a • w + b • w')) <
      a * (m * L (m⁻¹ • w)) + b * (m' * L (m'⁻¹ • w')) := by
  have hM := perspective_mass_pos hm hm' ha.le hb.le hab
  rw [perspective_ratio_combination hm hm' ha.le hb.le hab]
  have h := hL.2 (mem_univ (m⁻¹ • w)) (mem_univ (m'⁻¹ • w')) hne
    (div_pos (mul_pos ha hm) hM) (div_pos (mul_pos hb hm') hM)
    (perspective_weights_add hm hm' ha.le hb.le hab)
  simp only [smul_eq_mul] at h
  have h2 := mul_lt_mul_of_pos_left h hM
  calc _ < _ := h2
    _ = _ := by field_simp

/-- At equal ratios the perspective is affine along the segment. -/
theorem perspective_combo_eq_of_pos (L : E → ℝ) {m m' a b : ℝ}
    (hm : 0 < m) (hm' : 0 < m') (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (w w' : E)
    (heq : m⁻¹ • w = m'⁻¹ • w') :
    (a * m + b * m') * L ((a * m + b * m')⁻¹ • (a • w + b • w')) =
      a * (m * L (m⁻¹ • w)) + b * (m' * L (m'⁻¹ • w')) := by
  have hM := perspective_mass_pos hm hm' ha hb hab
  rw [perspective_ratio_combination hm hm' ha hb hab, ← heq, ← add_smul,
    perspective_weights_add hm hm' ha hb hab, one_smul]
  ring_nf

theorem perspective_pos_combo (L : E → ℝ) {m m' a b : ℝ} (hm : 0 < m) (hm' : 0 < m')
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (w w' : E) :
    (perspective L (a • ((m, w) : ℝ × E) + b • ((m', w') : ℝ × E))).toReal =
      (a * m + b * m') * L ((a * m + b * m')⁻¹ • (a • w + b • w')) := by
  have hM := perspective_mass_pos hm hm' ha hb hab
  have : a • ((m, w) : ℝ × E) + b • ((m', w') : ℝ × E) = (a * m + b * m', a • w + b • w') := by
    simp
  rw [this, perspective_toReal_of_pos L hM]

theorem perspective_ratio_eq_iff {m m' : ℝ} (hm : 0 < m) (hm' : 0 < m') (w w' : E) :
    m⁻¹ • w = m'⁻¹ • w' ↔ m' • w = m • w' := by
  have e1 : (m * m') • (m⁻¹ • w) = m' • w := by rw [smul_smul]; congr 1; field_simp
  have e2 : (m * m') • (m'⁻¹ • w') = m • w' := by rw [smul_smul]; congr 1; field_simp
  rw [← (smul_right_injective E (mul_pos hm hm').ne').eq_iff, e1, e2]

/-- Convexity of the perspective of a convex function on its finite domain, vacuum included,
and properness: the perspective is never `⊥` and is finite at the vacuum. -/
theorem perspective_convex (L : E → ℝ) (hL : ConvexOn ℝ univ L) :
    IsProper (perspective L) ∧
      ConvexOn ℝ {z | perspective L z < ⊤} (fun z => (perspective L z).toReal) := by
  refine ⟨⟨perspective_ne_bot L, 0, by simp⟩, convex_perspective_domain L, ?_⟩
  intro z hz z' hz' a b ha hb hab
  simp only [mem_ofPred_eq, perspective_lt_top_iff] at hz hz'
  simp only [smul_eq_mul]
  rcases hz with hz | rfl
  · rcases hz' with hz' | rfl
    · obtain ⟨m, w⟩ := z
      obtain ⟨m', w'⟩ := z'
      simp only at hz hz'
      rw [perspective_pos_combo L hz hz' ha hb hab, perspective_toReal_of_pos L hz,
        perspective_toReal_of_pos L hz']
      exact perspective_combo_le_of_pos L hL hz hz' ha hb hab w w'
    · simp [perspective_toReal_smul L ha]
  · simp [perspective_toReal_smul L hb]

/-- Equality in the convex interpolation inequality for the perspective: it holds precisely along
rays (`z₁.1 • z₀.2 = z₀.1 • z₁.2`), including when an endpoint is the vacuum. -/
theorem perspective_equality (L : E → ℝ) (hL : StrictConvexOn ℝ univ L)
    (z₀ z₁ : ℝ × E) (h₀ : perspective L z₀ < ⊤) (h₁ : perspective L z₁ < ⊤)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    (perspective L ((1 - t) • z₀ + t • z₁)).toReal =
      (1 - t) * (perspective L z₀).toReal + t * (perspective L z₁).toReal ↔
    z₁.1 • z₀.2 = z₀.1 • z₁.2 := by
  have ha : 0 < 1 - t := by linarith
  have hab : (1 - t) + t = 1 := by ring
  rw [perspective_lt_top_iff] at h₀ h₁
  rcases h₀ with h₀ | rfl
  · rcases h₁ with h₁ | rfl
    · obtain ⟨m, w⟩ := z₀
      obtain ⟨m', w'⟩ := z₁
      simp only at h₀ h₁ ⊢
      rw [perspective_pos_combo L h₀ h₁ ha.le ht.le hab, perspective_toReal_of_pos L h₀,
        perspective_toReal_of_pos L h₁]
      have hc := perspective_ratio_eq_iff h₀ h₁ w w'
      constructor
      · intro h
        by_contra hne
        have := perspective_combo_lt_of_pos L hL h₀ h₁ ha ht hab w w' (fun h' => hne (hc.mp h'))
        linarith
      · intro h
        have := perspective_combo_eq_of_pos L h₀ h₁ ha.le ht.le hab w w' (hc.mpr h)
        linarith
    · simp [perspective_toReal_smul L ha.le]
  · simp [perspective_toReal_smul L ht.le]

/-- Real part of the perspective at the vacuum-or-positive points is strictly below the chord
unless the two points lie on a common ray. -/
theorem perspective_add_strictConvex (L : E → ℝ) (F : ℝ → ℝ)
    (hL : StrictConvexOn ℝ univ L) (hF : StrictConvexOn ℝ (Ici 0) F) :
    StrictConvexOn ℝ {z | perspective L z < ⊤}
      (fun z => (perspective L z).toReal + F z.1) := by
  refine ⟨convex_perspective_domain L, ?_⟩
  intro z hz z' hz' hne a b ha hb hab
  have hcv := (perspective_convex L hL.convexOn).2.2 hz hz' ha.le hb.le hab
  simp only [mem_ofPred_eq, perspective_lt_top_iff] at hz hz'
  simp only [smul_eq_mul] at hcv ⊢
  have hz1 : 0 ≤ z.1 := by rcases hz with h | h <;> [exact h.le; simp [h]]
  have hz1' : 0 ≤ z'.1 := by rcases hz' with h | h <;> [exact h.le; simp [h]]
  have hfst : (a • z + b • z').1 = a * z.1 + b * z'.1 := by simp
  by_cases hm : z.1 = z'.1
  · -- equal densities: the perspective part is strict
    have hpos : 0 < z.1 := by
      rcases hz with h | h
      · exact h
      · rcases hz' with h' | h'
        · rw [hm]; exact h'
        · exact absurd (h.trans h'.symm) hne
    have hpos' : 0 < z'.1 := hm ▸ hpos
    obtain ⟨m, w⟩ := z
    obtain ⟨m', w'⟩ := z'
    simp only at hpos hpos' hm hfst
    subst hm
    have hw : w ≠ w' := fun h => hne (by rw [h])
    have hlt : (perspective L (a • ((m, w) : ℝ × E) + b • ((m, w') : ℝ × E))).toReal <
        a * (perspective L (m, w)).toReal + b * (perspective L (m, w')).toReal := by
      rw [perspective_pos_combo L hpos hpos ha.le hb.le hab, perspective_toReal_of_pos L hpos,
        perspective_toReal_of_pos L hpos]
      refine perspective_combo_lt_of_pos L hL hpos hpos ha hb hab w w' ?_
      intro h
      exact hw (smul_right_injective E (inv_ne_zero hpos.ne') h)
    have hF' : F (a * m + b * m) = a * F m + b * F m := by
      have : a * m + b * m = m := by rw [← add_mul, hab, one_mul]
      rw [this]
      calc F m = (a + b) * F m := by rw [hab, one_mul]
        _ = _ := by ring
    simp only [hfst]
    rw [hF']
    linarith
  · have hF' := hF.2 (show z.1 ∈ Ici (0 : ℝ) from hz1) (show z'.1 ∈ Ici (0 : ℝ) from hz1') hm ha hb
      hab
    simp only [smul_eq_mul] at hF'
    rw [hfst]
    linarith

/-- The lower growth bound of `L` transfers to the perspective at positive density. -/
theorem perspective_lower_bound (L : E → ℝ) (r C : ℝ)
    (hlower : ∀ x, C⁻¹ * ‖x‖ ^ r - C ≤ L x) {m : ℝ} (hm : 0 < m) (w : E) :
    C⁻¹ * ‖w‖ ^ r * m ^ (1 - r) - C * m ≤ (perspective L (m, w)).toReal := by
  rw [perspective_toReal_of_pos L hm]
  have h1 := mul_le_mul_of_nonneg_left (hlower (m⁻¹ • w)) hm.le
  have h2 : ‖m⁻¹ • w‖ ^ r = (m ^ r)⁻¹ * ‖w‖ ^ r := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hm,
      Real.mul_rpow (inv_nonneg.mpr hm.le) (norm_nonneg _), Real.inv_rpow hm.le]
  have h3 : m * (m ^ r)⁻¹ = m ^ (1 - r) := by
    rw [Real.rpow_sub hm, Real.rpow_one, div_eq_mul_inv]
  calc C⁻¹ * ‖w‖ ^ r * m ^ (1 - r) - C * m
      = m * (C⁻¹ * ‖m⁻¹ • w‖ ^ r - C) := by rw [h2, ← h3]; ring
    _ ≤ _ := h1

/-- Superlinear growth makes the vacuum convention lower semicontinuous. Without growth the
statement fails: for `L = 0` the perspective is not lower semicontinuous at `(0, w)`, `w ≠ 0`. -/
theorem perspective_lowerSemicontinuous (L : E → ℝ) (hL : LowerSemicontinuous L)
    (r C : ℝ) (hr : 1 < r) (hC : 0 < C) (hlower : ∀ x, C⁻¹ * ‖x‖ ^ r - C ≤ L x) :
    LowerSemicontinuous (perspective L) := by
  intro z₀ y hy
  induction y using EReal.rec with
  | bot => exact Eventually.of_forall fun z => lt_of_le_of_ne bot_le (perspective_ne_bot L z).symm
  | top => exact absurd hy (not_lt_of_ge le_top)
  | coe y =>
  have hy : (y : EReal) < perspective L z₀ := hy
  by_cases h1 : 0 < z₀.1
  · -- positive density
    obtain ⟨m₀, w₀⟩ := z₀
    simp only at h1
    rw [perspective_of_pos L h1, EReal.coe_lt_coe_iff] at hy
    obtain ⟨c, hyc, hcL⟩ := exists_between hy
    set κ := c / m₀ with hκ
    have hκL : κ < L (m₀⁻¹ • w₀) := by
      rw [hκ, div_lt_iff₀ h1]; linarith
    have hc1 : Continuous (fun z : ℝ × E => z.1) := continuous_fst
    have hcm : ContinuousAt (fun z : ℝ × E => z.1⁻¹ • z.2) (m₀, w₀) :=
      (continuousAt_fst.inv₀ h1.ne').smul continuousAt_snd
    have e1 : ∀ᶠ z in 𝓝 ((m₀, w₀) : ℝ × E), 0 < z.1 :=
      continuousAt_fst.eventually (lt_mem_nhds h1)
    have e2 : ∀ᶠ z in 𝓝 ((m₀, w₀) : ℝ × E), κ < L (z.1⁻¹ • z.2) :=
      hcm.eventually (hL _ κ hκL)
    have e3 : ∀ᶠ z in 𝓝 ((m₀, w₀) : ℝ × E), y < z.1 * κ := by
      have hct : ContinuousAt (fun z : ℝ × E => z.1 * κ) (m₀, w₀) :=
        continuousAt_fst.mul continuousAt_const
      refine hct.eventually (lt_mem_nhds ?_)
      change y < m₀ * κ
      rw [hκ, mul_div_cancel₀ _ h1.ne']; exact hyc
    filter_upwards [e1, e2, e3] with z hz1 hz2 hz3
    obtain ⟨m, w⟩ := z
    simp only at hz1 hz2 hz3
    rw [perspective_of_pos L hz1, gt_iff_lt, EReal.coe_lt_coe_iff]
    calc y < m * κ := hz3
      _ < m * L (m⁻¹ • w) := mul_lt_mul_of_pos_left hz2 hz1
  · by_cases h2 : z₀ = 0
    · -- the vacuum
      subst h2
      rw [perspective_zero] at hy
      have hy' : y < 0 := by exact_mod_cast hy
      have hε : 0 < -y / C := div_pos (by linarith) hC
      filter_upwards [continuousAt_fst.eventually (gt_mem_nhds
        (show (0 : ℝ × E).1 < -y / C by simpa using hε))] with z hz
      by_cases hz1 : 0 < z.1
      · obtain ⟨m, w⟩ := z
        simp only at hz hz1
        have hb := perspective_lower_bound L r C hlower hz1 w
        have hnn : 0 ≤ C⁻¹ * ‖w‖ ^ r * m ^ (1 - r) :=
          mul_nonneg (mul_nonneg (inv_nonneg.mpr hC.le) (Real.rpow_nonneg (norm_nonneg _) _))
            (Real.rpow_nonneg hz1.le _)
        have : y < -(C * m) := by
          rw [lt_div_iff₀ hC] at hz; linarith
        rw [perspective_eq_coe L ((perspective_lt_top_iff L _).mpr (Or.inl hz1)),
          gt_iff_lt, EReal.coe_lt_coe_iff]
        linarith
      · by_cases hz0 : z = 0
        · subst hz0; simpa using hy
        · rw [perspective_of_not_pos L hz1 hz0]; exact EReal.coe_lt_top _
    · -- a point where the perspective is `⊤`
      rw [perspective_of_not_pos L h1 h2] at hy
      have h1' : z₀.1 ≤ 0 := not_lt.mp h1
      rcases h1'.lt_or_eq with hneg | hzero
      · filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hneg)] with z hz
        have : ¬ 0 < z.1 := not_lt.mpr hz.le
        rw [perspective_of_not_pos L this (fun h => by simp [h] at hz)]
        exact EReal.coe_lt_top _
      · obtain ⟨m₀, w₀⟩ := z₀
        simp only at hzero
        subst hzero
        have hw₀ : w₀ ≠ 0 := fun h => h2 (by simp [h])
        have hδ : 0 < ‖w₀‖ / 2 := by have := norm_pos_iff.mpr hw₀; linarith
        set δ := ‖w₀‖ / 2 with hδdef
        set Y := max (y + C) 1 with hY
        have hY1 : 0 < Y := lt_of_lt_of_le one_pos (le_max_right _ _)
        have hδr : 0 < δ ^ r := Real.rpow_pos_of_pos hδ r
        set T := Y * C / δ ^ r with hT
        have hlim : Tendsto (fun m : ℝ => (m⁻¹) ^ (r - 1)) (𝓝[>] 0) atTop :=
          (tendsto_rpow_atTop (by linarith)).comp tendsto_inv_nhdsGT_zero
        have hev : {m : ℝ | T < (m⁻¹) ^ (r - 1) ∧ m < 1} ∈ 𝓝[>] (0 : ℝ) :=
          Filter.Eventually.and (hlim.eventually_gt_atTop T)
            (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ))
              fun m hm => hm.2)
        obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
        have hu' : (0 : ℝ) < u := hu
        have hnorm : δ < ‖w₀‖ := by rw [hδdef]; linarith
        filter_upwards [continuousAt_fst.eventually (gt_mem_nhds
          (show ((0 : ℝ), w₀).1 < u from hu')),
          continuousAt_snd.norm.eventually (lt_mem_nhds
            (show δ < ‖((0 : ℝ), w₀).2‖ from hnorm))] with z hz hz'
        obtain ⟨m, w⟩ := z
        simp only at hz hz'
        by_cases hm : 0 < m
        · obtain ⟨hT', hm1⟩ := hsub ⟨hm, hz⟩
          have hb := perspective_lower_bound L r C hlower hm w
          have hpow : m ^ (1 - r) = (m⁻¹) ^ (r - 1) := by
            rw [Real.inv_rpow hm.le, ← Real.rpow_neg hm.le]; congr 1; ring
          have hwr : δ ^ r ≤ ‖w‖ ^ r := Real.rpow_le_rpow hδ.le hz'.le (by linarith)
          have hmr : 0 < m ^ (1 - r) := Real.rpow_pos_of_pos hm _
          have hTm : T < m ^ (1 - r) := hpow ▸ hT'
          have h4 : Y < C⁻¹ * δ ^ r * m ^ (1 - r) := by
            have : C⁻¹ * δ ^ r * T = Y := by rw [hT]; field_simp
            calc Y = C⁻¹ * δ ^ r * T := this.symm
              _ < _ := mul_lt_mul_of_pos_left hTm (mul_pos (inv_pos.mpr hC) hδr)
          have h5 : C⁻¹ * δ ^ r * m ^ (1 - r) ≤ C⁻¹ * ‖w‖ ^ r * m ^ (1 - r) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwr (inv_nonneg.mpr hC.le))
              hmr.le
          have h6 : C * m < C := by nlinarith
          have h7 : y + C ≤ Y := le_max_left _ _
          rw [perspective_eq_coe L ((perspective_lt_top_iff L _).mpr (Or.inl hm)),
            gt_iff_lt, EReal.coe_lt_coe_iff]
          linarith
        · have hw : w ≠ 0 := by
            intro h; rw [h, norm_zero] at hz'; linarith
          rw [perspective_of_not_pos L (by simpa using hm)
            (fun h => hw (by simpa using congrArg Prod.snd h))]
          exact EReal.coe_lt_top _

end AnalysisBase.Convex
