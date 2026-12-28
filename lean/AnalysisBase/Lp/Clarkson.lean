/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Clarkson's First Inequality and Uniform Convexity of Lp for p ≥ 2

This module proves Clarkson's first inequality in the range `p ≥ 2`, both
as a scalar statement on `ℝ` and integrated up to `L^p(μ)`, and derives
uniform convexity of `L^p` for `p ≥ 2`.

The `p = 2` case is already handled by the inner product structure (see
`L2Hilbert.lean`); the content here is the general `p ≥ 2` case.

## Main results

* `AnalysisBase.Lp.norm_add_rpow_add_norm_sub_rpow_le`: Clarkson's first inequality in `Lp ℝ p μ`.
* `AnalysisBase.Lp.uniformConvexSpace_of_two_le`: `Lp ℝ p μ` is uniformly convex.

Ported and modified from `LpSpaces/LpSpaces/Clarkson.lean`. See `NOTICE.md`.

## Proof outline (scalar)

Let `u := (a+b)²`, `v := (a-b)²`. For `p/2 ≥ 1`:

Step 1 (super-additivity of `t ↦ t^(p/2)`):
`|a+b|^p + |a-b|^p = u^(p/2) + v^(p/2) ≤ (u + v)^(p/2) = (2a² + 2b²)^(p/2)`.

Step 2 (power-mean / convexity of `t ↦ t^(p/2)`):
`(a² + b²)^(p/2) ≤ 2^(p/2 - 1) * (a^p + b^p)`.

Combining the two steps (and using `(2a²+2b²)^(p/2) = 2^(p/2)·(a²+b²)^(p/2)`)
gives the bound with constant `2^(p-1)`.

Source: `LpSpaces/LpSpaces/Clarkson.lean` (Diogo Gomes, Apache 2.0). This file is modified from it
(only the `p ≥ 2` part, modified). Source commit: `LpSpaces` commit `4bdceb6` (2026-04-26). See
`NOTICE.md`.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp

/-! ## Scalar Clarkson inequality -/

/-- Helper: `|x|^p = (x^2)^(p/2)` as `Real.rpow`, for any real `x` and `p`. -/
private lemma abs_rpow_eq_sq_rpow_half (x : ℝ) (p : ℝ) :
    |x| ^ p = (x ^ 2) ^ (p / 2) := by
  have habs : (0 : ℝ) ≤ |x| := abs_nonneg _
  rw [show x ^ 2 = |x| ^ (2 : ℝ) from by rw [Real.rpow_two, sq_abs],
      ← Real.rpow_mul habs]
  congr 1; ring

/-- **Scalar Clarkson inequality** (`p ≥ 2` range).
For real numbers `a, b` and `p ≥ 2`:
`|a + b|^p + |a − b|^p ≤ 2^(p-1) · (|a|^p + |b|^p)`.

All exponentiations are `Real.rpow`. -/
theorem scalar_clarkson_p_ge_two (a b : ℝ) {p : ℝ} (hp : 2 ≤ p) :
    |a + b| ^ p + |a - b| ^ p ≤ (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
  -- Set-up.
  have hp2 : 1 ≤ p / 2 := by linarith
  have hab_sq_nn : 0 ≤ (a + b) ^ 2 := sq_nonneg _
  have hab_diff_sq_nn : 0 ≤ (a - b) ^ 2 := sq_nonneg _
  have ha2_nn : 0 ≤ a ^ 2 := sq_nonneg _
  have hb2_nn : 0 ≤ b ^ 2 := sq_nonneg _
  have h2pos : (0 : ℝ) < 2 := by norm_num
  -- Rewrite the LHS using `|x|^p = (x^2)^(p/2)`.
  have hLrewrite : |a + b| ^ p + |a - b| ^ p
      = ((a + b) ^ 2) ^ (p / 2) + ((a - b) ^ 2) ^ (p / 2) := by
    rw [abs_rpow_eq_sq_rpow_half, abs_rpow_eq_sq_rpow_half]
  -- Step 1: super-additivity of `t ↦ t^(p/2)`.
  have hstep1 :
      ((a + b) ^ 2) ^ (p / 2) + ((a - b) ^ 2) ^ (p / 2)
        ≤ ((a + b) ^ 2 + (a - b) ^ 2) ^ (p / 2) :=
    Real.add_rpow_le_rpow_add hab_sq_nn hab_diff_sq_nn hp2
  -- Simplify `(a+b)² + (a-b)² = 2a² + 2b²`.
  have hsum : (a + b) ^ 2 + (a - b) ^ 2 = 2 * (a ^ 2 + b ^ 2) := by ring
  -- Pull out the factor of `2^(p/2)`.
  have hfactor : (2 * (a ^ 2 + b ^ 2)) ^ (p / 2)
      = (2 : ℝ) ^ (p / 2) * (a ^ 2 + b ^ 2) ^ (p / 2) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
  -- Step 2: power-mean style bound `(a² + b²)^(p/2) ≤ 2^(p/2-1) * (a^p + b^p)`.
  -- Use `Real.rpow_arith_mean_le_arith_mean2_rpow`-like reasoning via
  -- `Real.add_rpow_le_mul_rpow_add_rpow` — we derive it directly from
  -- the NNReal version.
  have hstep2 : (a ^ 2 + b ^ 2) ^ (p / 2)
      ≤ (2 : ℝ) ^ (p / 2 - 1) * ((a ^ 2) ^ (p / 2) + (b ^ 2) ^ (p / 2)) := by
    -- Lift to NNReal.
    set A : ℝ≥0 := ⟨a ^ 2, ha2_nn⟩ with hA
    set B : ℝ≥0 := ⟨b ^ 2, hb2_nn⟩ with hB
    have hnn := NNReal.rpow_add_le_mul_rpow_add_rpow A B hp2
    -- Cast back to Real.
    have hAB_nn : (0 : ℝ) ≤ (A : ℝ) + (B : ℝ) := by positivity
    have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (p / 2 - 1) := Real.rpow_nonneg (by norm_num) _
    -- Apply the cast.
    have := (NNReal.coe_le_coe.mpr hnn)
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_rpow] at this
    -- `(A : ℝ) = a^2`, `(B : ℝ) = b^2`, `((2 : ℝ≥0) : ℝ) = 2`.
    have hA_cast : ((A : ℝ≥0) : ℝ) = a ^ 2 := rfl
    have hB_cast : ((B : ℝ≥0) : ℝ) = b ^ 2 := rfl
    have h2_cast : (((2 : ℝ≥0) : ℝ)) = 2 := by norm_num
    rw [hA_cast, hB_cast, h2_cast] at this
    exact this
  -- Convert `(a^2)^(p/2) = |a|^p`.
  have hA_sq_rpow : (a ^ 2) ^ (p / 2) = |a| ^ p := (abs_rpow_eq_sq_rpow_half a p).symm
  have hB_sq_rpow : (b ^ 2) ^ (p / 2) = |b| ^ p := (abs_rpow_eq_sq_rpow_half b p).symm
  -- Assemble.
  calc
    |a + b| ^ p + |a - b| ^ p
        = ((a + b) ^ 2) ^ (p / 2) + ((a - b) ^ 2) ^ (p / 2) := hLrewrite
    _ ≤ ((a + b) ^ 2 + (a - b) ^ 2) ^ (p / 2) := hstep1
    _ = (2 * (a ^ 2 + b ^ 2)) ^ (p / 2) := by rw [hsum]
    _ = (2 : ℝ) ^ (p / 2) * (a ^ 2 + b ^ 2) ^ (p / 2) := hfactor
    _ ≤ (2 : ℝ) ^ (p / 2)
          * ((2 : ℝ) ^ (p / 2 - 1) * ((a ^ 2) ^ (p / 2) + (b ^ 2) ^ (p / 2))) := by
        have h2_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (p / 2) := Real.rpow_nonneg (by norm_num) _
        exact mul_le_mul_of_nonneg_left hstep2 h2_pos
    _ = (2 : ℝ) ^ (p - 1) * ((a ^ 2) ^ (p / 2) + (b ^ 2) ^ (p / 2)) := by
        rw [← mul_assoc, ← Real.rpow_add h2pos]
        ring_nf
    _ = (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
        rw [hA_sq_rpow, hB_sq_rpow]

/-! ## Pointwise ENNReal form of scalar Clarkson -/

/-- Pointwise ENNReal form of `scalar_clarkson_p_ge_two`. For real `x, y` and `q ≥ 2`:
`‖x + y‖ₑ^q + ‖x − y‖ₑ^q ≤ 2^(q-1) * (‖x‖ₑ^q + ‖y‖ₑ^q)` in `ℝ≥0∞`. -/
theorem enorm_clarkson_p_ge_two (x y : ℝ) {q : ℝ} (hq : 2 ≤ q) :
    ‖x + y‖ₑ ^ q + ‖x - y‖ₑ ^ q
      ≤ (2 : ℝ≥0∞) ^ (q - 1) * (‖x‖ₑ ^ q + ‖y‖ₑ ^ q) := by
  have hq0 : 0 ≤ q := le_trans (by norm_num) hq
  have hq1 : 0 ≤ q - 1 := by linarith
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  -- Rewrite each `‖·‖ₑ^q` using `ofReal |·|^q`.
  have hx_en : ‖x‖ₑ ^ q = ENNReal.ofReal (|x| ^ q) := by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0]
  have hy_en : ‖y‖ₑ ^ q = ENNReal.ofReal (|y| ^ q) := by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0]
  have hxy_en : ‖x + y‖ₑ ^ q = ENNReal.ofReal (|x + y| ^ q) := by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0]
  have hxny_en : ‖x - y‖ₑ ^ q = ENNReal.ofReal (|x - y| ^ q) := by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0]
  -- Assemble LHS.
  have hLHS_nn : 0 ≤ |x + y| ^ q + |x - y| ^ q :=
    add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hRHS_nn : 0 ≤ |x| ^ q + |y| ^ q :=
    add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have h2qm1_nn : 0 ≤ (2 : ℝ) ^ (q - 1) := Real.rpow_nonneg h2 _
  -- Scalar Clarkson on the reals.
  have hscalar := scalar_clarkson_p_ge_two x y hq
  -- Now convert.
  rw [hxy_en, hxny_en, hx_en, hy_en]
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)]
  -- The factor 2^(q-1) as ENNReal.ofReal.
  have h2cast : (2 : ℝ≥0∞) ^ (q - 1) = ENNReal.ofReal ((2 : ℝ) ^ (q - 1)) := by
    rw [show ((2 : ℝ≥0∞)) = ENNReal.ofReal 2 by norm_num]
    rw [← ENNReal.ofReal_rpow_of_nonneg h2 hq1]
  rw [h2cast, ← ENNReal.ofReal_mul h2qm1_nn]
  exact ENNReal.ofReal_le_ofReal hscalar

/-! ## Integrated (Lp) Clarkson inequality -/

section LpClarkson

variable {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}

/-- **Lp Clarkson inequality** (`p ≥ 2` range), ENNReal form.

For `p : ℝ≥0∞` with `2 ≤ p` and `p ≠ ∞`, and a.e.-strongly-measurable
real-valued functions `f, g`, the `p`-th powers of the `Lp`-seminorms
satisfy:
`eLpNorm (f + g) p μ ^ p.toReal + eLpNorm (f − g) p μ ^ p.toReal
  ≤ 2^(p.toReal − 1) · (eLpNorm f p μ ^ p.toReal + eLpNorm g p μ ^ p.toReal)`.

The proof integrates the pointwise ENNReal form `enorm_clarkson_p_ge_two`. -/
theorem eLpNorm_add_pow_add_eLpNorm_sub_pow_le
    {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) ≤ p) (hp_top : p ≠ ∞)
    {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f + g) p μ ^ p.toReal + eLpNorm (f - g) p μ ^ p.toReal
      ≤ (2 : ℝ≥0∞) ^ (p.toReal - 1)
          * (eLpNorm f p μ ^ p.toReal + eLpNorm g p μ ^ p.toReal) := by
  -- Basic facts about `q = p.toReal`.
  set q : ℝ := p.toReal with hq_def
  have h2R : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hq2 : 2 ≤ q := by
    have := ENNReal.toReal_mono hp_top hp2
    rwa [h2R] at this
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) hq2
  have hp_ne_zero : p ≠ 0 := by
    intro h; rw [h] at hp2
    exact absurd hp2 (by norm_num)
  -- Rewrite each `eLpNorm _ p μ ^ q` as `∫⁻ ‖·‖ₑ^q ∂μ`.
  have hfplusg_mem : AEStronglyMeasurable (f + g) μ := hf.add hg
  have hfminusg_mem : AEStronglyMeasurable (f - g) μ := hf.sub hg
  have hpow_lintegral : ∀ {h : α → ℝ}, AEStronglyMeasurable h μ →
      eLpNorm h p μ ^ q = ∫⁻ a, ‖h a‖ₑ ^ q ∂μ := by
    intro h hh
    rw [eLpNorm_eq_eLpNorm' hp_ne_zero hp_top hh]
    exact (lintegral_rpow_enorm_eq_rpow_eLpNorm' hq_pos).symm
  rw [hpow_lintegral hfplusg_mem, hpow_lintegral hfminusg_mem,
      hpow_lintegral hf, hpow_lintegral hg]
  -- Combine the two lintegrals on the left.
  rw [← lintegral_add_left' (hfplusg_mem.enorm.pow_const _)]
  rw [← lintegral_add_left' (hf.enorm.pow_const _)]
  -- Pull the scalar `2^(q-1)` inside the integral on the right.
  have h2ne : (2 : ℝ≥0∞) ^ (q - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  rw [← lintegral_const_mul' _ _ h2ne]
  -- Reduce to the pointwise inequality almost everywhere.
  refine lintegral_mono_ae ?_
  -- Apply the pointwise `enorm_clarkson_p_ge_two` almost everywhere.
  -- (We need `(f + g) a = f a + g a` and `(f - g) a = f a - g a` as bare functions,
  --  which is definitional via `Pi.add_apply`/`Pi.sub_apply`.)
  filter_upwards with a
  have hpt := enorm_clarkson_p_ge_two (f a) (g a) hq2
  simpa [Pi.add_apply, Pi.sub_apply] using hpt

end LpClarkson

/-! ## Uniform convexity of Lp for p ≥ 2 -/

section LpUniformConvex

variable {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}

/-- **Lp Clarkson for `Lp` elements.** Version of
`eLpNorm_add_pow_add_eLpNorm_sub_pow_le` formulated in terms of the
norms of `Lp ℝ p μ` elements (real-valued). -/
theorem norm_add_rpow_add_norm_sub_rpow_le
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : (2 : ℝ≥0∞) ≤ p) (hp_top : p ≠ ∞)
    (F G : Lp ℝ p μ) :
    ‖F + G‖ ^ p.toReal + ‖F - G‖ ^ p.toReal
      ≤ (2 : ℝ) ^ (p.toReal - 1) * (‖F‖ ^ p.toReal + ‖G‖ ^ p.toReal) := by
  set q : ℝ := p.toReal with hq_def
  have h2R : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hq2 : 2 ≤ q := by
    have := ENNReal.toReal_mono hp_top hp2
    rwa [h2R] at this
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) hq2
  -- Bare-function form of Clarkson for the coercions of `F, G`.
  have hfg := eLpNorm_add_pow_add_eLpNorm_sub_pow_le (μ := μ) (p := p) hp2 hp_top
    (f := (⇑F : α → ℝ)) (g := (⇑G : α → ℝ))
    (Lp.aestronglyMeasurable F) (Lp.aestronglyMeasurable G)
  -- `eLpNorm (⇑F + ⇑G) p μ = eLpNorm (F + G) p μ` via `coeFn_add`.
  have hFG_add : eLpNorm ((⇑F : α → ℝ) + ⇑G) p μ = eLpNorm (⇑(F + G)) p μ :=
    (eLpNorm_congr_ae (Lp.coeFn_add F G)).symm
  have hFG_sub : eLpNorm ((⇑F : α → ℝ) - ⇑G) p μ = eLpNorm (⇑(F - G)) p μ :=
    (eLpNorm_congr_ae (Lp.coeFn_sub F G)).symm
  rw [hFG_add, hFG_sub] at hfg
  -- Now convert each `eLpNorm _ p μ` to `ENNReal.ofReal ‖_‖` using `norm_def`.
  -- Key lemma: `eLpNorm (⇑F) p μ = ‖F‖ₑ = ENNReal.ofNNReal ⟨‖F‖, _⟩`.
  have hFnorm : eLpNorm (⇑F : α → ℝ) p μ = ENNReal.ofReal ‖F‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F)]
  have hGnorm : eLpNorm (⇑G : α → ℝ) p μ = ENNReal.ofReal ‖G‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top G)]
  have hFpGnorm : eLpNorm (⇑(F + G) : α → ℝ) p μ = ENNReal.ofReal ‖F + G‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have hFmGnorm : eLpNorm (⇑(F - G) : α → ℝ) p μ = ENNReal.ofReal ‖F - G‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  rw [hFnorm, hGnorm, hFpGnorm, hFmGnorm] at hfg
  -- Fold `p.toReal` to `q` in `hfg`.
  change _ ≤ _ at hfg
  rw [show p.toReal = q from rfl] at hfg
  -- Rewrite each `(ENNReal.ofReal x)^q` as `ENNReal.ofReal (x^q)`.
  have hq_nn : 0 ≤ q := le_of_lt hq_pos
  have hFp_nn : 0 ≤ ‖F + G‖ := norm_nonneg _
  have hFm_nn : 0 ≤ ‖F - G‖ := norm_nonneg _
  have hF_nn : 0 ≤ ‖F‖ := norm_nonneg _
  have hG_nn : 0 ≤ ‖G‖ := norm_nonneg _
  rw [ENNReal.ofReal_rpow_of_nonneg hFp_nn hq_nn,
      ENNReal.ofReal_rpow_of_nonneg hFm_nn hq_nn,
      ENNReal.ofReal_rpow_of_nonneg hF_nn hq_nn,
      ENNReal.ofReal_rpow_of_nonneg hG_nn hq_nn] at hfg
  -- Combine the ofReals.
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg hFp_nn _) (Real.rpow_nonneg hFm_nn _),
      ← ENNReal.ofReal_add (Real.rpow_nonneg hF_nn _) (Real.rpow_nonneg hG_nn _)] at hfg
  -- Convert `(2 : ℝ≥0∞)^(q-1)` to `ENNReal.ofReal (2^(q-1))`.
  have h2cast : (2 : ℝ≥0∞) ^ (q - 1) = ENNReal.ofReal ((2 : ℝ) ^ (q - 1)) := by
    rw [show ((2 : ℝ≥0∞)) = ENNReal.ofReal 2 by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith)]
  rw [h2cast,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)] at hfg
  -- Finally extract from ENNReal.ofReal.
  have hRHS_nn : 0 ≤ (2 : ℝ) ^ (q - 1) * (‖F‖ ^ q + ‖G‖ ^ q) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (add_nonneg (Real.rpow_nonneg hF_nn _) (Real.rpow_nonneg hG_nn _))
  exact (ENNReal.ofReal_le_ofReal_iff hRHS_nn).mp hfg

/-- **Uniform convexity of `Lp ℝ p μ` for `p ≥ 2`** (standalone form).

For `p : ℝ≥0∞` with `2 ≤ p` and `p ≠ ∞`, the Banach space `Lp ℝ p μ`
satisfies the uniform-convexity condition: for every `ε > 0`, there is
`δ > 0` such that any two `Lp`-elements of norm `≤ 1` at distance `≥ ε`
have sum of norm `≤ 2 - δ`.

A concrete modulus is `δ(ε) := 2 − 2·(1 − min(1, ε/2)^p)^(1/p)`; the
argument uses Clarkson's inequality. This is the key step toward the
`UniformConvexSpace` typeclass instance. -/
theorem uniformConvex_of_two_le
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : (2 : ℝ≥0∞) ≤ p) (hp_top : p ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ ⦃F : Lp ℝ p μ⦄, ‖F‖ ≤ 1 → ∀ ⦃G : Lp ℝ p μ⦄, ‖G‖ ≤ 1 →
      ε ≤ ‖F - G‖ → ‖F + G‖ ≤ 2 - δ := by
  set q : ℝ := p.toReal with hq_def
  have h2R : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hq2 : 2 ≤ q := by
    have := ENNReal.toReal_mono hp_top hp2
    rwa [h2R] at this
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) hq2
  -- Restrict to ε' = min ε 1, so that the hypothesis is non-vacuous, ε' ≤ 1 < 2.
  set ε' : ℝ := min ε 1 with hε'_def
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_lt2 : ε' < 2 := lt_of_le_of_lt hε'_le1 (by norm_num)
  -- Define the modulus δ.
  set δ : ℝ := 2 - (2 ^ q - ε' ^ q) ^ (1 / q) with hδ_def
  -- Verify δ > 0. We need (2^q - ε'^q)^(1/q) < 2, i.e., 2^q - ε'^q < 2^q.
  have hε'q_pos : 0 < ε' ^ q := Real.rpow_pos_of_pos hε'_pos _
  have h2q : (2 : ℝ) ^ q = 2 ^ q := rfl
  have h2q_pos : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) _
  have hdiff_pos : 0 < (2 : ℝ) ^ q - ε' ^ q := by
    -- `ε' < 2` and `q > 0`, so `ε'^q < 2^q` strictly.
    have : ε' ^ q < (2 : ℝ) ^ q :=
      Real.rpow_lt_rpow (le_of_lt hε'_pos) hε'_lt2 hq_pos
    linarith
  have hdiff_lt_2q : (2 : ℝ) ^ q - ε' ^ q < (2 : ℝ) ^ q := by linarith
  have hδ_pos : 0 < δ := by
    rw [hδ_def]
    have h1 : ((2 : ℝ) ^ q - ε' ^ q) ^ (1 / q) < ((2 : ℝ) ^ q) ^ (1 / q) :=
      Real.rpow_lt_rpow (le_of_lt hdiff_pos) hdiff_lt_2q (by positivity)
    have h2 : ((2 : ℝ) ^ q) ^ (1 / q) = 2 := by
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      rw [mul_one_div, div_self hq_pos.ne']
      exact Real.rpow_one _
    linarith
  -- Now prove the UC condition.
  refine ⟨δ, hδ_pos, ?_⟩
  intro F hF G hG hdist
  -- From Clarkson: ‖F+G‖^q + ‖F-G‖^q ≤ 2^(q-1) (‖F‖^q + ‖G‖^q) ≤ 2^(q-1)·2 = 2^q.
  have hclarkson := norm_add_rpow_add_norm_sub_rpow_le (μ := μ) hp2 hp_top F G
  have hF_q : ‖F‖ ^ q ≤ 1 := by
    have : ‖F‖ ^ q ≤ (1 : ℝ) ^ q :=
      Real.rpow_le_rpow (norm_nonneg _) hF (le_of_lt hq_pos)
    simpa using this
  have hG_q : ‖G‖ ^ q ≤ 1 := by
    have : ‖G‖ ^ q ≤ (1 : ℝ) ^ q :=
      Real.rpow_le_rpow (norm_nonneg _) hG (le_of_lt hq_pos)
    simpa using this
  have hFG_sum_q : ‖F‖ ^ q + ‖G‖ ^ q ≤ 2 := by linarith
  have h2pow_nn : 0 ≤ (2 : ℝ) ^ (q - 1) := Real.rpow_nonneg (by norm_num) _
  have hclarkson' :
      ‖F + G‖ ^ q + ‖F - G‖ ^ q ≤ (2 : ℝ) ^ (q - 1) * 2 := by
    calc
      ‖F + G‖ ^ q + ‖F - G‖ ^ q
          ≤ (2 : ℝ) ^ (q - 1) * (‖F‖ ^ q + ‖G‖ ^ q) := hclarkson
      _ ≤ (2 : ℝ) ^ (q - 1) * 2 :=
          mul_le_mul_of_nonneg_left hFG_sum_q h2pow_nn
  -- Simplify 2^(q-1) * 2 = 2^q.
  have h2pow_eq : (2 : ℝ) ^ (q - 1) * 2 = (2 : ℝ) ^ q := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have : (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (1 : ℝ) = (2 : ℝ) ^ q := by
      rw [← Real.rpow_add h2pos]; ring_nf
    simpa using this
  rw [h2pow_eq] at hclarkson'
  -- Hence ‖F + G‖^q ≤ 2^q - ‖F - G‖^q ≤ 2^q - ε'^q (using ‖F-G‖ ≥ ε ≥ ε').
  have hε_le_dist : ε' ≤ ‖F - G‖ := le_trans (min_le_left _ _) hdist
  have hε'q_le_FmGq : ε' ^ q ≤ ‖F - G‖ ^ q :=
    Real.rpow_le_rpow (le_of_lt hε'_pos) hε_le_dist (le_of_lt hq_pos)
  have hFpG_q_le : ‖F + G‖ ^ q ≤ (2 : ℝ) ^ q - ε' ^ q := by linarith
  -- Take q-th root.
  have hFpG_nn : 0 ≤ ‖F + G‖ := norm_nonneg _
  have hFpG_q_nn : 0 ≤ ‖F + G‖ ^ q := Real.rpow_nonneg hFpG_nn _
  have hdiff_nn : 0 ≤ (2 : ℝ) ^ q - ε' ^ q := le_of_lt hdiff_pos
  -- Raise both sides of hFpG_q_le to 1/q.
  have hqinv_pos : 0 < 1 / q := by positivity
  have hqinv_nn : 0 ≤ 1 / q := le_of_lt hqinv_pos
  have hroot : (‖F + G‖ ^ q) ^ (1 / q) ≤ ((2 : ℝ) ^ q - ε' ^ q) ^ (1 / q) :=
    Real.rpow_le_rpow hFpG_q_nn hFpG_q_le hqinv_nn
  have hroot_simp : (‖F + G‖ ^ q) ^ (1 / q) = ‖F + G‖ := by
    rw [← Real.rpow_mul hFpG_nn]
    rw [mul_one_div, div_self hq_pos.ne', Real.rpow_one]
  rw [hroot_simp] at hroot
  -- Conclude.
  rw [hδ_def]
  linarith

/-- `L^p` is uniformly convex for `2 ≤ p < ∞`. -/
theorem uniformConvexSpace_of_two_le
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : (2 : ℝ≥0∞) ≤ p) (hp_top : p ≠ ∞) :
    UniformConvexSpace (Lp ℝ p μ) where
  uniform_convex ε hε := by
    obtain ⟨δ, hδ, h⟩ := uniformConvex_of_two_le (μ := μ) hp2 hp_top hε
    exact ⟨δ, hδ, fun F hF G hG hFG => h hF.le hG.le hFG⟩

end LpUniformConvex
end AnalysisBase.Lp
