import LpSpaces.MinkowskiIntegral
import LpSpaces.LpOnSet

/-!
# Young's Convolution Inequality

Young's convolution inequality states that for `1 ≤ p, q, r < ∞` with
`1 + 1/r = 1/p + 1/q`,
```
‖f ⋆ g‖_r ≤ ‖f‖_p · ‖g‖_q.
```

This module provides:
* The **`p = 1` case** (equivalently, `q = r`):
  `‖f ⋆ g‖_r ≤ ‖f‖_1 · ‖g‖_r`.
* The symmetric **`q = 1` case** (equivalently, `p = r`):
  `‖f ⋆ g‖_r ≤ ‖f‖_r · ‖g‖_1`.
* The **general finite case**: any `1 ≤ p, q, r < ∞` satisfying Young's
  relation.

The L¹ case follows directly from Minkowski's integral inequality
(`lintegral_Lp_lintegral_le` in `MinkowskiIntegral.lean`) combined with
translation invariance of Lebesgue measure. The symmetric L¹ case
reduces to the L¹ case by a measure-preserving change of variables
`z := x - y`. The general case follows from the classical three-factor
Hölder trick: decompose
```
f(y) · g(x - y) = (f(y)^p · g(x-y)^q)^{1/r} · f(y)^{(r-p)/r} · g(x-y)^{(r-q)/r}
```
and apply Hölder twice (via `ENNReal.lintegral_mul_le_Lp_mul_Lq`).

## Main results

* `lintegral_convolution_Lp_le`: the ENNReal convolution-kernel bound
  `(∫ (∫ f(y) · g(x-y) dy)^p dx)^{1/p} ≤ (∫ f) · (∫ g^p)^{1/p}`.
* `lintegral_convolution_Lp_le_of_L1_right`: symmetric form,
  `(∫ (∫ f(y) · g(x-y) dy)^p dx)^{1/p} ≤ (∫ f^p)^{1/p} · (∫ g)`.
* `lintegral_convolution_Young_of_finite`: the general case for real
  exponents `1 ≤ p, q, r` with `1 + 1/r = 1/p + 1/q`.

## Relation to Mathlib

Mathlib has `Integrable.integrable_convolution` (the L¹ × L¹ → L¹
qualitative statement: convolution of two integrable functions is
integrable) but not the quantitative Lp bound for general `p, q, r ≥ 1`.
This file provides the quantitative form in ENNReal.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace LpSpaces

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Young's convolution inequality (L¹ case, ENNReal form).**
For measurable `f, g : E → ℝ≥0∞` and real `p ≥ 1`,
```
(∫⁻ x, (∫⁻ y, f y * g (x - y) ∂volume) ^ p ∂volume) ^ (1/p)
  ≤ (∫⁻ y, f y ∂volume) * (∫⁻ x, g x ^ p ∂volume) ^ (1/p).
```
This is the L¹ × L^p → L^p case of Young's convolution inequality.
Proved via Minkowski's integral inequality (`lintegral_Lp_lintegral_le`)
applied to `F(x, y) = f y * g (x - y)`, using translation invariance of
Lebesgue measure to reduce the inner integral to `(f y)^p · ‖g‖_p^p`. -/
theorem lintegral_convolution_Lp_le
    {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ y, f y * g (x - y) ∂volume) ^ p ∂volume) ^ (1 / p) ≤
      (∫⁻ y, f y ∂volume) * (∫⁻ x, (g x) ^ p ∂volume) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le one_pos hp
  -- Set F(x, y) := f y * g (x - y).
  set F : E → E → ℝ≥0∞ := fun x y => f y * g (x - y) with hF_def
  -- Joint measurability of the uncurry.
  have hF_meas : Measurable (Function.uncurry F) := by
    show Measurable (fun p : E × E => f p.2 * g (p.1 - p.2))
    exact (hf.comp measurable_snd).mul
      (hg.comp (measurable_fst.sub measurable_snd))
  -- Apply Minkowski's integral inequality.
  have hMink := lintegral_Lp_lintegral_le
    (μ := (volume : Measure E)) (ν := (volume : Measure E)) hp hF_meas
  refine hMink.trans ?_
  -- Simplify the inner integral, per fixed y:
  --   ∫⁻ x, F x y ^ p dx = (f y)^p · ∫⁻ x, g(x-y)^p dx
  --                     = (f y)^p · ∫⁻ x, g(x)^p dx    (translation invariance).
  have h_inner : ∀ y : E, ∫⁻ x, F x y ^ p ∂(volume : Measure E) =
      (f y) ^ p * ∫⁻ x, (g x) ^ p ∂(volume : Measure E) := by
    intro y
    have hg_p : Measurable (fun x : E => (g x) ^ p) := hg.pow_const p
    have hg_p_shift : Measurable (fun x : E => (g (x - y)) ^ p) :=
      hg_p.comp (measurable_id.sub_const y)
    have hmp : MeasurePreserving (fun x : E => x - y) volume volume := by
      have := measurePreserving_add_right (volume : Measure E) (-y)
      simpa [sub_eq_add_neg] using this
    calc ∫⁻ x, F x y ^ p ∂volume
        = ∫⁻ x, (f y * g (x - y)) ^ p ∂volume := by
            simp only [hF_def]
      _ = ∫⁻ x, (f y) ^ p * (g (x - y)) ^ p ∂volume := by
            refine lintegral_congr (fun x => ?_)
            exact ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
      _ = (f y) ^ p * ∫⁻ x, (g (x - y)) ^ p ∂volume :=
            lintegral_const_mul _ hg_p_shift
      _ = (f y) ^ p * ∫⁻ x, (g x) ^ p ∂volume := by
            congr 1
            exact hmp.lintegral_comp hg_p
  -- Compute the 1/p power of the inner integral.
  have h_rpow_inner : ∀ y : E,
      (∫⁻ x, F x y ^ p ∂(volume : Measure E)) ^ (1 / p) =
        f y * (∫⁻ x, (g x) ^ p ∂(volume : Measure E)) ^ (1 / p) := by
    intro y
    rw [h_inner y, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 1 / p),
        ← ENNReal.rpow_mul, mul_one_div, div_self hp_pos.ne', ENNReal.rpow_one]
  -- Pull out the constant `(∫⁻ g^p)^(1/p)` from the outer integral in y.
  refine le_of_eq ?_
  calc ∫⁻ y, (∫⁻ x, F x y ^ p ∂volume) ^ (1 / p) ∂(volume : Measure E)
      = ∫⁻ y, f y * (∫⁻ x, (g x) ^ p ∂volume) ^ (1 / p) ∂volume :=
          lintegral_congr h_rpow_inner
    _ = (∫⁻ y, f y ∂volume) * (∫⁻ x, (g x) ^ p ∂volume) ^ (1 / p) :=
          lintegral_mul_const _ hf

/-- Measure-preserving map `y ↦ x - y` on `E`. Used to change variables
in the convolution integrand. -/
private lemma measurePreserving_sub_left_euclidean (x : E) :
    MeasurePreserving (fun y : E => x - y) volume volume := by
  have h1 : MeasurePreserving (fun y : E => -y) (volume : Measure E) volume :=
    Measure.measurePreserving_neg (volume : Measure E)
  have h2 : MeasurePreserving (fun y : E => x + y) (volume : Measure E) volume :=
    measurePreserving_add_left volume x
  have h3 : MeasurePreserving (fun y : E => x + (-y)) (volume : Measure E) volume :=
    h2.comp h1
  have hfun : (fun y : E => x + (-y)) = (fun y : E => x - y) := by
    funext y; rw [sub_eq_add_neg]
  rw [hfun] at h3
  exact h3

/-- **Young's convolution inequality (symmetric L¹ case).**
For measurable `f, g : E → ℝ≥0∞` and real `p ≥ 1`,
```
(∫⁻ x, (∫⁻ y, f y * g (x - y) ∂volume) ^ p ∂volume) ^ (1/p)
  ≤ (∫⁻ y, f y ^ p ∂volume) ^ (1/p) * (∫⁻ y, g y ∂volume).
```
This is the L^p × L¹ → L^p case. Reduced to the L¹ case
(`lintegral_convolution_Lp_le`) by the change of variables `z := x - y`,
which is measure-preserving (it is reflection composed with translation). -/
theorem lintegral_convolution_Lp_le_of_L1_right
    {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ y, f y * g (x - y) ∂volume) ^ p ∂volume) ^ (1 / p) ≤
      (∫⁻ y, f y ^ p ∂volume) ^ (1 / p) * (∫⁻ y, g y ∂volume) := by
  -- Change variable `z := x - y` in the inner integral:
  --   ∫⁻ y, f y * g (x - y) dy = ∫⁻ z, f (x - z) * g z dz = ∫⁻ z, g z * f (x - z) dz.
  have h_inner_eq : ∀ x : E,
      ∫⁻ y, f y * g (x - y) ∂(volume : Measure E) =
        ∫⁻ z, g z * f (x - z) ∂(volume : Measure E) := by
    intro x
    have hmp := measurePreserving_sub_left_euclidean (d := d) x
    have hprod_meas : Measurable (fun y : E => f y * g (x - y)) :=
      hf.mul (hg.comp (measurable_const.sub measurable_id))
    have hstep := hmp.lintegral_comp hprod_meas
    -- hstep : ∫⁻ z, f (x - z) * g (x - (x - z)) ∂vol = ∫⁻ y, f y * g (x - y) ∂vol
    have hrw : ∀ z : E, f (x - z) * g (x - (x - z)) = g z * f (x - z) := by
      intro z
      have hz : x - (x - z) = z := sub_sub_self x z
      rw [hz, mul_comm]
    calc ∫⁻ y, f y * g (x - y) ∂(volume : Measure E)
        = ∫⁻ z, f (x - z) * g (x - (x - z)) ∂volume := hstep.symm
      _ = ∫⁻ z, g z * f (x - z) ∂volume :=
            lintegral_congr (fun z => hrw z)
  -- Rewrite the outer integral.
  have h_rewrite : ∫⁻ x, (∫⁻ y, f y * g (x - y) ∂volume) ^ p ∂(volume : Measure E) =
      ∫⁻ x, (∫⁻ z, g z * f (x - z) ∂volume) ^ p ∂volume := by
    refine lintegral_congr (fun x => ?_)
    rw [h_inner_eq x]
  rw [h_rewrite]
  -- Apply the L¹ case with roles of `f, g` swapped.
  have hconv := lintegral_convolution_Lp_le (f := g) (g := f) hg hf hp
  calc (∫⁻ x, (∫⁻ z, g z * f (x - z) ∂volume) ^ p ∂volume) ^ (1 / p)
      ≤ (∫⁻ y, g y ∂volume) * (∫⁻ x, (f x) ^ p ∂volume) ^ (1 / p) := hconv
    _ = (∫⁻ y, f y ^ p ∂volume) ^ (1 / p) * (∫⁻ y, g y ∂volume) := by ring

/-! ## Three-factor Hölder helper -/

/-- **Three-factor Hölder inequality in ENNReal.**
For positive real exponents `a, b, c` with `1 < a`, `0 < b`, `0 < c`,
and `1/a + 1/b + 1/c = 1`, and AE-measurable `h₁, h₂, h₃ : α → ℝ≥0∞`,
```
∫⁻ x, h₁ x * h₂ x * h₃ x ∂μ ≤
  (∫⁻ x, h₁ x ^ a ∂μ)^{1/a} * (∫⁻ x, h₂ x ^ b ∂μ)^{1/b} *
    (∫⁻ x, h₃ x ^ c ∂μ)^{1/c}.
```
Derived from two applications of the standard two-factor Hölder
(`ENNReal.lintegral_mul_le_Lp_mul_Lq`). -/
private lemma lintegral_mul_three_le_prod_Lp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a b c : ℝ}
    (ha : 1 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : 1 / a + 1 / b + 1 / c = 1)
    {h₁ h₂ h₃ : α → ℝ≥0∞}
    (hh₁ : AEMeasurable h₁ μ) (hh₂ : AEMeasurable h₂ μ) (hh₃ : AEMeasurable h₃ μ) :
    ∫⁻ x, h₁ x * h₂ x * h₃ x ∂μ ≤
      (∫⁻ x, h₁ x ^ a ∂μ) ^ (1 / a) *
      (∫⁻ x, h₂ x ^ b ∂μ) ^ (1 / b) *
      (∫⁻ x, h₃ x ^ c ∂μ) ^ (1 / c) := by
  have ha_pos : 0 < a := lt_trans one_pos ha
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hb_ne : b ≠ 0 := hb.ne'
  have hc_ne : c ≠ 0 := hc.ne'
  -- Conjugate exponent `a' := a/(a-1)`.
  set a' : ℝ := a / (a - 1) with ha'_def
  have ha1_pos : 0 < a - 1 := by linarith
  have ha1_ne : a - 1 ≠ 0 := ha1_pos.ne'
  have ha'_pos : 0 < a' := by rw [ha'_def]; positivity
  have ha'_ne : a' ≠ 0 := ha'_pos.ne'
  have ha'_nonneg : 0 ≤ a' := ha'_pos.le
  have haa' : a.HolderConjugate a' := by
    refine ⟨?_, ha_pos, ha'_pos⟩
    rw [ha'_def]
    rw [inv_one, inv_div]
    field_simp
    ring
  -- From haa': 1/a + 1/a' = 1.
  have h_one_a_a' : 1 / a + 1 / a' = 1 := by
    have h := haa'.inv_add_inv_eq_inv
    rw [← one_div, ← one_div] at h
    simpa using h
  have h_one_div_a' : 1 / a' = 1 / b + 1 / c := by linarith
  -- Second split: B = b / a', C = c / a'; HolderConjugate.
  set B : ℝ := b / a' with hB_def
  set C : ℝ := c / a' with hC_def
  have hB_pos : 0 < B := by rw [hB_def]; positivity
  have hC_pos : 0 < C := by rw [hC_def]; positivity
  have hBC : B.HolderConjugate C := by
    refine ⟨?_, hB_pos, hC_pos⟩
    -- Goal: B⁻¹ + C⁻¹ = 1⁻¹
    have habc' : (1 : ℝ) / b + 1 / c = 1 / a' := h_one_div_a'.symm
    have hB_eq : (1 : ℝ) / B = a' / b := by rw [hB_def, one_div, inv_div]
    have hC_eq : (1 : ℝ) / C = a' / c := by rw [hC_def, one_div, inv_div]
    have h1 : B⁻¹ + C⁻¹ = 1 / B + 1 / C := by rw [one_div, one_div]
    rw [h1, hB_eq, hC_eq, div_add_div _ _ hb_ne hc_ne, inv_one]
    -- Goal: (a' * c + b * a') / (b * c) = 1.
    have heq : a' * (1 / b + 1 / c) = 1 := by
      rw [habc']; field_simp
    have heq2 : a' * c + b * a' = b * c := by
      have := heq
      field_simp at this
      linarith
    rw [heq2, div_self (by positivity : (b * c : ℝ) ≠ 0)]
  -- Measurability auxiliaries.
  have hh23 : AEMeasurable (fun x => h₂ x * h₃ x) μ := hh₂.mul hh₃
  have hu : AEMeasurable (fun x => h₂ x ^ a') μ := hh₂.pow_const _
  have hv : AEMeasurable (fun x => h₃ x ^ a') μ := hh₃.pow_const _
  -- First Hölder: h₁ · (h₂ h₃).
  have hHolder1 :
      ∫⁻ x, h₁ x * (h₂ x * h₃ x) ∂μ ≤
        (∫⁻ x, h₁ x ^ a ∂μ) ^ (1 / a) *
          (∫⁻ x, (h₂ x * h₃ x) ^ a' ∂μ) ^ (1 / a') := by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ haa' hh₁ hh23
    simpa [Pi.mul_apply] using this
  -- Second Hölder on (h₂^a') · (h₃^a') with exponents (B, C).
  have ha'B : a' * B = b := by rw [hB_def]; field_simp
  have ha'C : a' * C = c := by rw [hC_def]; field_simp
  have hHolder2_inner :
      ∫⁻ x, h₂ x ^ a' * h₃ x ^ a' ∂μ ≤
        (∫⁻ x, h₂ x ^ b ∂μ) ^ (1 / B) *
          (∫⁻ x, h₃ x ^ c ∂μ) ^ (1 / C) := by
    have hbase := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hBC hu hv
    -- hbase : ∫⁻ (h₂^a' * h₃^a') ≤ (∫⁻ (h₂^a')^B)^(1/B) · (∫⁻ (h₃^a')^C)^(1/C)
    have hrw_u : (fun x => (h₂ x ^ a') ^ B) = (fun x => h₂ x ^ b) := by
      funext x; rw [← ENNReal.rpow_mul, ha'B]
    have hrw_v : (fun x => (h₃ x ^ a') ^ C) = (fun x => h₃ x ^ c) := by
      funext x; rw [← ENNReal.rpow_mul, ha'C]
    calc ∫⁻ x, h₂ x ^ a' * h₃ x ^ a' ∂μ
        = ∫⁻ x, ((fun x => h₂ x ^ a') * (fun x => h₃ x ^ a')) x ∂μ := by
            refine lintegral_congr (fun x => ?_); rfl
      _ ≤ (∫⁻ x, (h₂ x ^ a') ^ B ∂μ) ^ (1 / B) *
            (∫⁻ x, (h₃ x ^ a') ^ C ∂μ) ^ (1 / C) := hbase
      _ = (∫⁻ x, h₂ x ^ b ∂μ) ^ (1 / B) *
            (∫⁻ x, h₃ x ^ c ∂μ) ^ (1 / C) := by rw [hrw_u, hrw_v]
  -- Combine `(h₂ h₃)^a' = h₂^a' * h₃^a'`.
  have hint_combine : ∫⁻ x, (h₂ x * h₃ x) ^ a' ∂μ =
      ∫⁻ x, h₂ x ^ a' * h₃ x ^ a' ∂μ := by
    refine lintegral_congr (fun x => ?_)
    exact ENNReal.mul_rpow_of_nonneg _ _ ha'_nonneg
  -- Raise hHolder2_inner to the power 1/a' to get the desired piece.
  have h_one_div_B : 1 / a' * (1 / B) = 1 / b := by
    rw [hB_def]; field_simp
  have h_one_div_C : 1 / a' * (1 / C) = 1 / c := by
    rw [hC_def]; field_simp
  have hHolder2 :
      (∫⁻ x, (h₂ x * h₃ x) ^ a' ∂μ) ^ (1 / a') ≤
        (∫⁻ x, h₂ x ^ b ∂μ) ^ (1 / b) *
          (∫⁻ x, h₃ x ^ c ∂μ) ^ (1 / c) := by
    rw [hint_combine]
    have hstep1 := ENNReal.rpow_le_rpow hHolder2_inner (by positivity : (0 : ℝ) ≤ 1 / a')
    refine hstep1.trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / a'),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        mul_comm (1 / B) (1 / a'), mul_comm (1 / C) (1 / a'),
        h_one_div_B, h_one_div_C]
  -- Final combination.
  calc ∫⁻ x, h₁ x * h₂ x * h₃ x ∂μ
      = ∫⁻ x, h₁ x * (h₂ x * h₃ x) ∂μ := by
          refine lintegral_congr (fun x => ?_); ring
    _ ≤ (∫⁻ x, h₁ x ^ a ∂μ) ^ (1 / a) *
          (∫⁻ x, (h₂ x * h₃ x) ^ a' ∂μ) ^ (1 / a') := hHolder1
    _ ≤ (∫⁻ x, h₁ x ^ a ∂μ) ^ (1 / a) *
          ((∫⁻ x, h₂ x ^ b ∂μ) ^ (1 / b) *
            (∫⁻ x, h₃ x ^ c ∂μ) ^ (1 / c)) := by
          gcongr
    _ = (∫⁻ x, h₁ x ^ a ∂μ) ^ (1 / a) *
          (∫⁻ x, h₂ x ^ b ∂μ) ^ (1 / b) *
          (∫⁻ x, h₃ x ^ c ∂μ) ^ (1 / c) := by ring

/-! ## Pointwise decomposition lemma -/

/-- For ENNReal values `u, v` and reals `p, q, r` with `p, q ≥ 1` and
`p < r, q < r`, the identity
```
u · v = (u^p · v^q)^{1/r} · u^{(r-p)/r} · v^{(r-q)/r}
```
holds pointwise (case analysis on zero/top). -/
private lemma ennreal_conv_decomp (u v : ℝ≥0∞) {p q r : ℝ}
    (hp_pos : 0 < p) (hq_pos : 0 < q) (hr_pos : 0 < r)
    (hrp_pos : 0 < r - p) (hrq_pos : 0 < r - q) :
    u * v = (u ^ p * v ^ q) ^ (1 / r) * u ^ ((r - p) / r) * v ^ ((r - q) / r) := by
  have hrp_div : 0 < (r - p) / r := div_pos hrp_pos hr_pos
  have hrq_div : 0 < (r - q) / r := div_pos hrq_pos hr_pos
  have hp_div : 0 < p / r := div_pos hp_pos hr_pos
  have hq_div : 0 < q / r := div_pos hq_pos hr_pos
  have hone_div_r_pos : 0 < 1 / r := by positivity
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hsum_u : p / r + (r - p) / r = 1 := by
    rw [← add_div]; field_simp; ring
  have hsum_v : q / r + (r - q) / r = 1 := by
    rw [← add_div]; field_simp; ring
  -- Case u = 0.
  by_cases hu : u = 0
  · subst hu
    simp [ENNReal.zero_rpow_of_pos hp_pos, ENNReal.zero_rpow_of_pos hone_div_r_pos,
          ENNReal.zero_rpow_of_pos hrp_div]
  by_cases hv : v = 0
  · subst hv
    simp [ENNReal.zero_rpow_of_pos hq_pos, ENNReal.zero_rpow_of_pos hone_div_r_pos,
          ENNReal.zero_rpow_of_pos hrq_div]
  -- Common step: (u^p * v^q)^(1/r) = u^(p/r) * v^(q/r) for any u, v (using u, v ≠ 0).
  have h_split : (u ^ p * v ^ q) ^ (1 / r) = u ^ (p / r) * v ^ (q / r) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hone_div_r_pos.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div, mul_one_div]
  by_cases hu_top : u = ⊤
  · subst hu_top
    have hlhs : (⊤ : ℝ≥0∞) * v = ⊤ := ENNReal.top_mul hv
    rw [hlhs, h_split]
    -- RHS = ⊤^(p/r) * v^(q/r) * ⊤^((r-p)/r) * v^((r-q)/r)
    -- = ⊤ * v^(q/r) * ⊤ * v^((r-q)/r). Since v ≠ 0, v^(q/r) and v^((r-q)/r) are nonzero.
    rw [ENNReal.top_rpow_of_pos hp_div, ENNReal.top_rpow_of_pos hrp_div]
    have hv_pos : 0 < v := pos_iff_ne_zero.mpr hv
    by_cases hv_top : v = ⊤
    · subst hv_top
      rw [ENNReal.top_rpow_of_pos hq_div, ENNReal.top_rpow_of_pos hrq_div]
      rw [ENNReal.top_mul_top, ENNReal.top_mul_top, ENNReal.top_mul_top]
    have hvq_ne : v ^ (q / r) ≠ 0 := (ENNReal.rpow_pos hv_pos hv_top).ne'
    have hvrq_ne : v ^ ((r - q) / r) ≠ 0 := (ENNReal.rpow_pos hv_pos hv_top).ne'
    rw [ENNReal.top_mul hvq_ne, ENNReal.top_mul_top, ENNReal.top_mul hvrq_ne]
  by_cases hv_top : v = ⊤
  · subst hv_top
    have hlhs : u * (⊤ : ℝ≥0∞) = ⊤ := ENNReal.mul_top hu
    rw [hlhs, h_split]
    rw [ENNReal.top_rpow_of_pos hq_div, ENNReal.top_rpow_of_pos hrq_div]
    have hu_pos : 0 < u := pos_iff_ne_zero.mpr hu
    have hupr_ne : u ^ (p / r) ≠ 0 := (ENNReal.rpow_pos hu_pos hu_top).ne'
    have hurp_ne : u ^ ((r - p) / r) ≠ 0 := (ENNReal.rpow_pos hu_pos hu_top).ne'
    -- Goal: ⊤ = u^(p/r) * ⊤ * u^((r-p)/r) * ⊤.
    rw [ENNReal.mul_top hupr_ne]
    -- Goal: ⊤ = ⊤ * u^((r-p)/r) * ⊤.
    rw [show (⊤ : ℝ≥0∞) * u ^ ((r - p) / r) * ⊤ = ⊤ * (u ^ ((r - p) / r) * ⊤) from by ring,
        ENNReal.mul_top hurp_ne, ENNReal.top_mul_top]
  -- Generic case.
  rw [h_split]
  calc u * v = u ^ (1 : ℝ) * v ^ (1 : ℝ) := by rw [ENNReal.rpow_one, ENNReal.rpow_one]
    _ = u ^ (p / r + (r - p) / r) * v ^ (q / r + (r - q) / r) := by rw [hsum_u, hsum_v]
    _ = (u ^ (p / r) * u ^ ((r - p) / r)) * (v ^ (q / r) * v ^ ((r - q) / r)) := by
        rw [ENNReal.rpow_add _ _ hu hu_top, ENNReal.rpow_add _ _ hv hv_top]
    _ = u ^ (p / r) * v ^ (q / r) * u ^ ((r - p) / r) * v ^ ((r - q) / r) := by ring

/-! ## General case -/

/-- **Young's convolution inequality (finite case, ENNReal form).**
For measurable `f, g : E → ℝ≥0∞` and real exponents `1 ≤ p, q, r`
satisfying Young's relation `1 + 1/r = 1/p + 1/q`,
```
(∫⁻ x, (∫⁻ y, f y * g (x - y) ∂volume) ^ r ∂volume) ^ (1/r)
  ≤ (∫⁻ y, f y ^ p ∂volume) ^ (1/p) * (∫⁻ y, g y ^ q ∂volume) ^ (1/q).
```

The proof splits into three cases. When `p = 1` (so `q = r`), we apply
`lintegral_convolution_Lp_le`; when `q = 1` (so `p = r`), we apply the
symmetric `lintegral_convolution_Lp_le_of_L1_right`. Otherwise both
`p > 1` and `q > 1`, and we use the three-factor Hölder decomposition. -/
theorem lintegral_convolution_Young_of_finite
    {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : 1 + 1 / r = 1 / p + 1 / q) :
    (∫⁻ x, (∫⁻ y, f y * g (x - y) ∂volume) ^ r ∂volume) ^ (1 / r) ≤
      (∫⁻ y, f y ^ p ∂volume) ^ (1 / p) *
        (∫⁻ y, g y ^ q ∂volume) ^ (1 / q) := by
  have hp_pos : 0 < p := lt_of_lt_of_le one_pos hp
  have hq_pos : 0 < q := lt_of_lt_of_le one_pos hq
  have hr_pos : 0 < r := lt_of_lt_of_le one_pos hr
  have hone_div_r_pos : 0 < 1 / r := by positivity
  -- Case p = 1.
  rcases eq_or_lt_of_le hp with hp_eq | hp_lt
  · -- p = 1 ⟹ q = r.
    have hp1 : p = 1 := hp_eq.symm
    have hq_eq_r : q = r := by
      have h1 : (1 : ℝ) / p = 1 := by rw [hp1]; norm_num
      rw [h1] at hpqr
      have : 1 / r = 1 / q := by linarith
      have hqne : q ≠ 0 := hq_pos.ne'
      have hrne : r ≠ 0 := hr_pos.ne'
      field_simp at this
      linarith
    -- Rewrite using hp1 and hq_eq_r but avoid subst (which may eliminate wrong var).
    rw [hp1, hq_eq_r]
    -- Goal: (∫⁻ x, (∫⁻ y, f y * g (x - y))^r)^(1/r) ≤
    --       (∫⁻ y, f y ^ 1)^(1/1) * (∫⁻ y, g y ^ r)^(1/r)
    have hconv := lintegral_convolution_Lp_le (f := f) (g := g) hf hg hr
    have hfp_int : ∫⁻ y, (f y) ^ (1 : ℝ) ∂(volume : Measure E) = ∫⁻ y, f y ∂volume :=
      lintegral_congr (fun y => ENNReal.rpow_one _)
    calc (∫⁻ x, (∫⁻ y, f y * g (x - y) ∂volume) ^ r ∂volume) ^ (1 / r)
        ≤ (∫⁻ y, f y ∂volume) * (∫⁻ y, g y ^ r ∂volume) ^ (1 / r) := hconv
      _ = (∫⁻ y, f y ^ (1 : ℝ) ∂volume) ^ (1 / (1 : ℝ)) *
            (∫⁻ y, g y ^ r ∂volume) ^ (1 / r) := by
          have h11 : (1 : ℝ) / 1 = 1 := by norm_num
          rw [h11, ENNReal.rpow_one, ← hfp_int]
  -- Case q = 1.
  rcases eq_or_lt_of_le hq with hq_eq | hq_lt
  · have hq1 : q = 1 := hq_eq.symm
    have hp_eq_r : p = r := by
      have h1 : (1 : ℝ) / q = 1 := by rw [hq1]; norm_num
      rw [h1] at hpqr
      have : 1 / r = 1 / p := by linarith
      have hpne : p ≠ 0 := hp_pos.ne'
      have hrne : r ≠ 0 := hr_pos.ne'
      field_simp at this
      linarith
    rw [hq1, hp_eq_r]
    have hconv := lintegral_convolution_Lp_le_of_L1_right
      (f := f) (g := g) hf hg hr
    have hgq_int : ∫⁻ y, (g y) ^ (1 : ℝ) ∂(volume : Measure E) = ∫⁻ y, g y ∂volume :=
      lintegral_congr (fun y => ENNReal.rpow_one _)
    calc (∫⁻ x, (∫⁻ y, f y * g (x - y) ∂volume) ^ r ∂volume) ^ (1 / r)
        ≤ (∫⁻ y, f y ^ r ∂volume) ^ (1 / r) * (∫⁻ y, g y ∂volume) := hconv
      _ = (∫⁻ y, f y ^ r ∂volume) ^ (1 / r) *
            (∫⁻ y, g y ^ (1 : ℝ) ∂volume) ^ (1 / (1 : ℝ)) := by
          have h11 : (1 : ℝ) / 1 = 1 := by norm_num
          rw [h11, ENNReal.rpow_one, ← hgq_int]
  -- Now 1 < p and 1 < q.
  -- Derive p < r and q < r.
  have hpr_lt : p < r := by
    have h_one_div_q_lt_one : 1 / q < 1 := by rw [div_lt_one hq_pos]; exact hq_lt
    -- 1/r = 1/p + 1/q - 1 < 1/p (since 1/q < 1).
    have h1r_lt_1p : 1 / r < 1 / p := by linarith
    rwa [one_div_lt_one_div hr_pos hp_pos] at h1r_lt_1p
  have hqr_lt : q < r := by
    have h_one_div_p_lt_one : 1 / p < 1 := by rw [div_lt_one hp_pos]; exact hp_lt
    have h1r_lt_1q : 1 / r < 1 / q := by linarith
    rwa [one_div_lt_one_div hr_pos hq_pos] at h1r_lt_1q
  have hrp_pos : 0 < r - p := by linarith
  have hrq_pos : 0 < r - q := by linarith
  have hr_gt_one : 1 < r := by linarith
  -- Exponents for three-factor Hölder.
  set a : ℝ := r with ha_def
  set b : ℝ := p * r / (r - p) with hb_def
  set c : ℝ := q * r / (r - q) with hc_def
  have ha_pos : 0 < a := hr_pos
  have ha_gt_one : 1 < a := hr_gt_one
  have hb_pos : 0 < b := by rw [hb_def]; positivity
  have hc_pos : 0 < c := by rw [hc_def]; positivity
  -- Compute 1/a + 1/b + 1/c = 1.
  have h_sum_inv : 1 / a + 1 / b + 1 / c = 1 := by
    have hp_ne : p ≠ 0 := hp_pos.ne'
    have hq_ne : q ≠ 0 := hq_pos.ne'
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hrp_ne : r - p ≠ 0 := hrp_pos.ne'
    have hrq_ne : r - q ≠ 0 := hrq_pos.ne'
    -- 1/a = 1/r; 1/b = (r-p)/(p r); 1/c = (r-q)/(q r).
    have h1a : 1 / a = 1 / r := by rw [ha_def]
    have h1b : 1 / b = (r - p) / (p * r) := by
      rw [hb_def, one_div, inv_div]
    have h1c : 1 / c = (r - q) / (q * r) := by
      rw [hc_def, one_div, inv_div]
    rw [h1a, h1b, h1c]
    -- Goal: 1/r + (r-p)/(pr) + (r-q)/(qr) = 1.
    -- Multiply through by pqr: pq + q(r-p) + p(r-q) = pqr.
    -- = pq + qr - pq + pr - pq = qr + pr - pq = r(p+q) - pq.
    -- We have 1 + 1/r = 1/p + 1/q ⟹ pq r + pq = qr + pr (× pqr).
    -- Actually: 1 + 1/r = 1/p + 1/q. Multiply by pqr: pqr + pq = qr + pr.
    -- So qr + pr - pq = pqr, i.e., r(p+q) - pq = pqr. Then divide by pqr:
    -- 1/p + 1/q - 1/r = 1; rearranged: 1 = 1/r + (1/p - 1/r + 1/q - 1/r + 1/r) hmm.
    -- Simpler: the target is 1/r + (r-p)/(pr) + (r-q)/(qr) = 1.
    -- = 1/r + 1/p - 1/r + 1/q - 1/r = 1/p + 1/q - 1/r = 1 (by hpqr).
    have hA : (r - p) / (p * r) = 1 / p - 1 / r := by
      have : 1 / p - 1 / r = (r - p) / (p * r) := by
        rw [div_sub_div _ _ hp_ne hr_ne, one_mul, mul_one]
      linarith [this]
    have hB : (r - q) / (q * r) = 1 / q - 1 / r := by
      have : 1 / q - 1 / r = (r - q) / (q * r) := by
        rw [div_sub_div _ _ hq_ne hr_ne, one_mul, mul_one]
      linarith [this]
    rw [hA, hB]
    linarith
  -- Pointwise decomposition factor bound.
  have hg_shift : ∀ x : E, Measurable (fun y : E => g (x - y)) := fun x =>
    hg.comp (measurable_const.sub measurable_id)
  -- Build h₁, h₂, h₃ as functions of (x, y), but apply per-x to get pointwise bound.
  -- For fixed x:
  have h_ptwise : ∀ x : E,
      ∫⁻ y, f y * g (x - y) ∂(volume : Measure E) ≤
        (∫⁻ y, f y ^ p * g (x - y) ^ q ∂volume) ^ (1 / r) *
          (∫⁻ y, f y ^ p ∂volume) ^ ((r - p) / (p * r)) *
          (∫⁻ y, g (x - y) ^ q ∂volume) ^ ((r - q) / (q * r)) := by
    intro x
    set h₁ : E → ℝ≥0∞ := fun y => (f y ^ p * g (x - y) ^ q) ^ (1 / r) with hh1_def
    set h₂ : E → ℝ≥0∞ := fun y => f y ^ ((r - p) / r) with hh2_def
    set h₃ : E → ℝ≥0∞ := fun y => g (x - y) ^ ((r - q) / r) with hh3_def
    have hh₁_meas : Measurable h₁ :=
      ((hf.pow_const _).mul ((hg_shift x).pow_const _)).pow_const _
    have hh₂_meas : Measurable h₂ := hf.pow_const _
    have hh₃_meas : Measurable h₃ := (hg_shift x).pow_const _
    -- Pointwise: h₁ y * h₂ y * h₃ y = f y * g(x-y).
    have hdecomp : ∀ y, h₁ y * h₂ y * h₃ y = f y * g (x - y) := by
      intro y
      simp only [hh1_def, hh2_def, hh3_def]
      exact (ennreal_conv_decomp (f y) (g (x - y)) hp_pos hq_pos hr_pos hrp_pos hrq_pos).symm
    -- Apply three-factor Hölder.
    have h_triple := lintegral_mul_three_le_prod_Lp
      (μ := (volume : Measure E)) (a := a) (b := b) (c := c)
      ha_gt_one hb_pos hc_pos h_sum_inv hh₁_meas.aemeasurable hh₂_meas.aemeasurable
      hh₃_meas.aemeasurable
    have h_int_eq : ∫⁻ y, h₁ y * h₂ y * h₃ y ∂(volume : Measure E) =
        ∫⁻ y, f y * g (x - y) ∂volume :=
      lintegral_congr (fun y => hdecomp y)
    -- Compute each factor.
    have h_piece1 : (∫⁻ y, h₁ y ^ a ∂(volume : Measure E)) ^ (1 / a) =
        (∫⁻ y, f y ^ p * g (x - y) ^ q ∂volume) ^ (1 / r) := by
      rw [ha_def]
      congr 1
      refine lintegral_congr (fun y => ?_)
      simp only [hh1_def]
      rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hr_pos.ne', ENNReal.rpow_one]
    have h_piece2 : (∫⁻ y, h₂ y ^ b ∂(volume : Measure E)) ^ (1 / b) =
        (∫⁻ y, f y ^ p ∂volume) ^ ((r - p) / (p * r)) := by
      have hexp : (r - p) / r * b = p := by
        rw [hb_def]
        have hp_ne : p ≠ 0 := hp_pos.ne'
        have hr_ne : r ≠ 0 := hr_pos.ne'
        have hrp_ne : r - p ≠ 0 := hrp_pos.ne'
        field_simp
      have hpow : ∀ y, (h₂ y) ^ b = (f y) ^ p := by
        intro y
        simp only [hh2_def]
        rw [← ENNReal.rpow_mul, hexp]
      have hint : ∫⁻ y, h₂ y ^ b ∂(volume : Measure E) = ∫⁻ y, f y ^ p ∂volume :=
        lintegral_congr (fun y => hpow y)
      rw [hint]
      have h1b : (1 : ℝ) / b = (r - p) / (p * r) := by
        rw [hb_def, one_div, inv_div]
      rw [h1b]
    have h_piece3 : (∫⁻ y, h₃ y ^ c ∂(volume : Measure E)) ^ (1 / c) =
        (∫⁻ y, g (x - y) ^ q ∂volume) ^ ((r - q) / (q * r)) := by
      have hexp : (r - q) / r * c = q := by
        rw [hc_def]
        have hq_ne : q ≠ 0 := hq_pos.ne'
        have hr_ne : r ≠ 0 := hr_pos.ne'
        have hrq_ne : r - q ≠ 0 := hrq_pos.ne'
        field_simp
      have hpow : ∀ y, (h₃ y) ^ c = (g (x - y)) ^ q := by
        intro y
        simp only [hh3_def]
        rw [← ENNReal.rpow_mul, hexp]
      have hint : ∫⁻ y, h₃ y ^ c ∂(volume : Measure E) = ∫⁻ y, (g (x - y)) ^ q ∂volume :=
        lintegral_congr (fun y => hpow y)
      rw [hint]
      have h1c : (1 : ℝ) / c = (r - q) / (q * r) := by
        rw [hc_def, one_div, inv_div]
      rw [h1c]
    calc ∫⁻ y, f y * g (x - y) ∂(volume : Measure E)
        = ∫⁻ y, h₁ y * h₂ y * h₃ y ∂volume := h_int_eq.symm
      _ ≤ (∫⁻ y, h₁ y ^ a ∂volume) ^ (1 / a) *
            (∫⁻ y, h₂ y ^ b ∂volume) ^ (1 / b) *
            (∫⁻ y, h₃ y ^ c ∂volume) ^ (1 / c) := h_triple
      _ = (∫⁻ y, f y ^ p * g (x - y) ^ q ∂volume) ^ (1 / r) *
            (∫⁻ y, f y ^ p ∂volume) ^ ((r - p) / (p * r)) *
            (∫⁻ y, g (x - y) ^ q ∂volume) ^ ((r - q) / (q * r)) := by
          rw [h_piece1, h_piece2, h_piece3]
  -- Simplify: ∫⁻ y, g (x - y)^q = ∫⁻ y, g y^q (translation invariance).
  have h_shift_g : ∀ x : E,
      ∫⁻ y, (g (x - y)) ^ q ∂(volume : Measure E) = ∫⁻ y, (g y) ^ q ∂volume := by
    intro x
    have hmp := measurePreserving_sub_left_euclidean (d := d) x
    exact hmp.lintegral_comp (hg.pow_const _)
  -- Denote the r-th power of the RHS pieces:
  set Cfp : ℝ≥0∞ := (∫⁻ y, f y ^ p ∂(volume : Measure E)) ^ ((r - p) / p) with hCfp_def
  set Cgq : ℝ≥0∞ := (∫⁻ y, g y ^ q ∂(volume : Measure E)) ^ ((r - q) / q) with hCgq_def
  -- Raise h_ptwise to the r-th power and integrate.
  have h_ptwise_r : ∀ x : E,
      (∫⁻ y, f y * g (x - y) ∂(volume : Measure E)) ^ r ≤
        (∫⁻ y, f y ^ p * g (x - y) ^ q ∂volume) *
          (∫⁻ y, f y ^ p ∂volume) ^ ((r - p) / p) *
          (∫⁻ y, g y ^ q ∂volume) ^ ((r - q) / q) := by
    intro x
    have hpt := h_ptwise x
    -- Replace g(x-·)^q integral by g^q integral.
    rw [h_shift_g x] at hpt
    have hstep := ENNReal.rpow_le_rpow hpt hr_pos.le
    refine hstep.trans_eq ?_
    -- Compute RHS^r.
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
        ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    -- (1/r) * r = 1, ((r-p)/(pr)) * r = (r-p)/p, ((r-q)/(qr)) * r = (r-q)/q.
    have hA : (1 : ℝ) / r * r = 1 := by
      rw [one_div, inv_mul_cancel₀ hr_pos.ne']
    have hB : (r - p) / (p * r) * r = (r - p) / p := by
      have hp_ne : p ≠ 0 := hp_pos.ne'
      have hr_ne : r ≠ 0 := hr_pos.ne'
      field_simp
    have hC : (r - q) / (q * r) * r = (r - q) / q := by
      have hq_ne : q ≠ 0 := hq_pos.ne'
      have hr_ne : r ≠ 0 := hr_pos.ne'
      field_simp
    rw [hA, hB, hC, ENNReal.rpow_one]
  -- Integrate over x.
  have h_outer :
      ∫⁻ x, (∫⁻ y, f y * g (x - y) ∂volume) ^ r ∂(volume : Measure E) ≤
        (∫⁻ y, f y ^ p ∂volume) ^ ((r - p) / p) *
          (∫⁻ y, g y ^ q ∂volume) ^ ((r - q) / q) *
          ∫⁻ x, ∫⁻ y, f y ^ p * g (x - y) ^ q ∂volume ∂volume := by
    calc ∫⁻ x, (∫⁻ y, f y * g (x - y) ∂volume) ^ r ∂(volume : Measure E)
        ≤ ∫⁻ x, (∫⁻ y, f y ^ p * g (x - y) ^ q ∂volume) *
              (∫⁻ y, f y ^ p ∂volume) ^ ((r - p) / p) *
              (∫⁻ y, g y ^ q ∂volume) ^ ((r - q) / q) ∂volume :=
          lintegral_mono h_ptwise_r
      _ = (∫⁻ y, f y ^ p ∂volume) ^ ((r - p) / p) *
            (∫⁻ y, g y ^ q ∂volume) ^ ((r - q) / q) *
            ∫⁻ x, ∫⁻ y, f y ^ p * g (x - y) ^ q ∂volume ∂volume := by
          -- Pull out the two constants.
          have hmeas_inner : Measurable
              (fun x : E => ∫⁻ y, f y ^ p * g (x - y) ^ q ∂(volume : Measure E)) := by
            have huncurry : Measurable
                (Function.uncurry (fun x y : E => f y ^ p * g (x - y) ^ q)) := by
              show Measurable (fun pq : E × E => f pq.2 ^ p * g (pq.1 - pq.2) ^ q)
              exact ((hf.comp measurable_snd).pow_const _).mul
                ((hg.comp (measurable_fst.sub measurable_snd)).pow_const _)
            exact huncurry.lintegral_prod_right'
          -- ∫⁻ x, A(x) * c₁ * c₂ = c₁ * c₂ * ∫⁻ x, A(x).
          rw [show (fun x : E => (∫⁻ y, f y ^ p * g (x - y) ^ q ∂volume) *
                (∫⁻ y, f y ^ p ∂volume) ^ ((r - p) / p) *
                (∫⁻ y, g y ^ q ∂volume) ^ ((r - q) / q)) =
              (fun x : E =>
                ((∫⁻ y, f y ^ p ∂volume) ^ ((r - p) / p) *
                  (∫⁻ y, g y ^ q ∂volume) ^ ((r - q) / q)) *
                ∫⁻ y, f y ^ p * g (x - y) ^ q ∂volume) from by
            funext x; ring]
          exact lintegral_const_mul _ hmeas_inner
  -- Fubini + translation: ∫⁻ x ∫⁻ y f y^p g(x-y)^q = (∫⁻ f^p) (∫⁻ g^q).
  have h_Fubini_swap :
      ∫⁻ x, ∫⁻ y, f y ^ p * g (x - y) ^ q ∂(volume : Measure E) ∂volume =
        (∫⁻ y, f y ^ p ∂volume) * (∫⁻ y, g y ^ q ∂volume) := by
    -- Swap integrals using Fubini (both functions nonneg, jointly measurable).
    have huncurry : Measurable
        (Function.uncurry (fun x y : E => f y ^ p * g (x - y) ^ q)) := by
      show Measurable (fun pq : E × E => f pq.2 ^ p * g (pq.1 - pq.2) ^ q)
      exact ((hf.comp measurable_snd).pow_const _).mul
        ((hg.comp (measurable_fst.sub measurable_snd)).pow_const _)
    have hswap :
        ∫⁻ x, ∫⁻ y, f y ^ p * g (x - y) ^ q ∂volume ∂(volume : Measure E) =
          ∫⁻ y, ∫⁻ x, f y ^ p * g (x - y) ^ q ∂volume ∂volume :=
      MeasureTheory.lintegral_lintegral_swap huncurry.aemeasurable
    rw [hswap]
    -- Inner ∫⁻ x, f y^p * g(x-y)^q = f y^p * ∫⁻ x, g(x-y)^q = f y^p * ∫⁻ x, g x^q.
    have hinner : ∀ y : E,
        ∫⁻ x, f y ^ p * g (x - y) ^ q ∂(volume : Measure E) =
          f y ^ p * ∫⁻ x, (g x) ^ q ∂volume := by
      intro y
      have hgq_shift : Measurable (fun x : E => (g (x - y)) ^ q) :=
        ((hg.comp (measurable_id.sub_const y))).pow_const _
      have hmp : MeasurePreserving (fun x : E => x - y) volume volume := by
        have := measurePreserving_add_right (volume : Measure E) (-y)
        simpa [sub_eq_add_neg] using this
      calc ∫⁻ x, f y ^ p * g (x - y) ^ q ∂(volume : Measure E)
          = f y ^ p * ∫⁻ x, (g (x - y)) ^ q ∂volume :=
            lintegral_const_mul _ hgq_shift
        _ = f y ^ p * ∫⁻ x, (g x) ^ q ∂volume := by
            congr 1; exact hmp.lintegral_comp (hg.pow_const _)
    have hinner_apply : ∫⁻ y, ∫⁻ x, f y ^ p * g (x - y) ^ q ∂volume ∂(volume : Measure E) =
        ∫⁻ y, f y ^ p * ∫⁻ x, (g x) ^ q ∂volume ∂volume :=
      lintegral_congr (fun y => hinner y)
    rw [hinner_apply, lintegral_mul_const _ (hf.pow_const _)]
  -- Combine.
  rw [h_Fubini_swap] at h_outer
  -- Now take the r-th root.
  have hLHS_bd :
      ∫⁻ x, (∫⁻ y, f y * g (x - y) ∂volume) ^ r ∂(volume : Measure E) ≤
        (∫⁻ y, f y ^ p ∂volume) ^ (r / p) *
          (∫⁻ y, g y ^ q ∂volume) ^ (r / q) := by
    refine h_outer.trans_eq ?_
    -- ((r-p)/p + 1) = r/p; ((r-q)/q + 1) = r/q.
    have hp_ne : p ≠ 0 := hp_pos.ne'
    have hq_ne : q ≠ 0 := hq_pos.ne'
    have hA : (r - p) / p + 1 = r / p := by field_simp; ring
    have hB : (r - q) / q + 1 = r / q := by field_simp; ring
    have hApos : 0 ≤ (r - p) / p := by positivity
    have hBpos : 0 ≤ (r - q) / q := by positivity
    set A := ∫⁻ y, f y ^ p ∂(volume : Measure E)
    set Bℓ := ∫⁻ y, g y ^ q ∂(volume : Measure E)
    calc A ^ ((r - p) / p) * Bℓ ^ ((r - q) / q) * (A * Bℓ)
        = (A ^ ((r - p) / p) * A) * (Bℓ ^ ((r - q) / q) * Bℓ) := by ring
      _ = (A ^ ((r - p) / p) * A ^ (1 : ℝ)) *
            (Bℓ ^ ((r - q) / q) * Bℓ ^ (1 : ℝ)) := by
          rw [ENNReal.rpow_one, ENNReal.rpow_one]
      _ = A ^ ((r - p) / p + 1) * Bℓ ^ ((r - q) / q + 1) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ hApos zero_le_one,
              ← ENNReal.rpow_add_of_nonneg _ _ hBpos zero_le_one]
      _ = A ^ (r / p) * Bℓ ^ (r / q) := by rw [hA, hB]
  -- Finally, raise to the 1/r power.
  have hfinal := ENNReal.rpow_le_rpow hLHS_bd hone_div_r_pos.le
  refine hfinal.trans_eq ?_
  -- ((r/p) * (1/r)) = 1/p, ((r/q) * (1/r)) = 1/q.
  rw [ENNReal.mul_rpow_of_nonneg _ _ hone_div_r_pos.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hA : r / p * (1 / r) = 1 / p := by field_simp
  have hB : r / q * (1 / r) = 1 / q := by field_simp
  rw [hA, hB]

end LpSpaces
