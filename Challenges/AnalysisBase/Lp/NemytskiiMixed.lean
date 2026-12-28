/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Two-Exponent Nemytskii Boundedness and Continuity

Target statements for `AnalysisBase.Lp.NemytskiiMixed`. The four membership targets hold for
`1 ≤ s ≤ ∞`; the four continuity targets retain finite real `s`:

* `AnalysisBase.Lp.memLp_nemytskii_mixed_vec`
* `AnalysisBase.Lp.tendsto_nemytskii_mixed_vec`
* `AnalysisBase.Lp.memLp_nemytskii_mixed_nonneg_vec`
* `AnalysisBase.Lp.tendsto_nemytskii_mixed_nonneg_vec`
* `AnalysisBase.Lp.memLp_nemytskii_mixed`
* `AnalysisBase.Lp.tendsto_nemytskii_mixed`
* `AnalysisBase.Lp.memLp_nemytskii_mixed_nonneg`
* `AnalysisBase.Lp.tendsto_nemytskii_mixed_nonneg`
-/

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators

namespace AnalysisBase.Lp

/-- **Vector-valued two-exponent Nemytskii boundedness.** If `F : Ω → E → ℝ → V` is a.e. strongly
measurable in `x`, continuous in `(p, m)` for a.e. `x`, and satisfies
`‖F x p m‖ ≤ C * (‖p‖ ^ a + |m| ^ b + g x)` a.e. with `a, b > 0`, `1 ≤ s`, and `g ∈ L^s(μ)`, then
for `P ∈ L^{a s}(μ; E)` and `M ∈ L^{b s}(μ)` the composition `x ↦ F x (P x) (M x)` lies in
`L^s(μ; V)`, including `s = ∞`. -/
theorem memLp_nemytskii_mixed_vec
    {Ω E V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup V] {F : Ω → E → ℝ → V}
    (hmeas : ∀ p m, AEStronglyMeasurable (fun x => F x p m) μ)
    (hcont : ∀ᵐ x ∂μ, Continuous (fun pm : E × ℝ => F x pm.1 pm.2))
    {a b : ℝ} {s : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s)
    {g : Ω → ℝ} (hg : MemLp g s μ) {C : ℝ}
    (hgrowth : ∀ᵐ x ∂μ, ∀ p m, ‖F x p m‖ ≤ C * (‖p‖ ^ a + |m| ^ b + g x))
    {P : Ω → E} (hP : MemLp P (ENNReal.ofReal a * s) μ)
    {M : Ω → ℝ} (hM : MemLp M (ENNReal.ofReal b * s) μ) :
    MemLp (fun x => F x (P x) (M x)) s μ := by
  sorry

/-- **Vector-valued two-exponent Nemytskii continuity.** Under the hypotheses of
`memLp_nemytskii_mixed_vec`, with `s` finite, together with `1 ≤ a * s` and `1 ≤ b * s`, if
`P n → P₀` in `L^{a s}(μ; E)` and `M n → M₀` in `L^{b s}(μ)`, then
`F(·, P n, M n) → F(·, P₀, M₀)` in `L^s(μ; V)`. -/
theorem tendsto_nemytskii_mixed_vec
    {Ω E V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup V] {F : Ω → E → ℝ → V}
    (hmeas : ∀ p m, AEStronglyMeasurable (fun x => F x p m) μ)
    (hcont : ∀ᵐ x ∂μ, Continuous (fun pm : E × ℝ => F x pm.1 pm.2))
    {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s) (has : 1 ≤ a * s) (hbs : 1 ≤ b * s)
    {g : Ω → ℝ} (hg : MemLp g (ENNReal.ofReal s) μ) {C : ℝ}
    (hgrowth : ∀ᵐ x ∂μ, ∀ p m, ‖F x p m‖ ≤ C * (‖p‖ ^ a + |m| ^ b + g x))
    {P : ℕ → Ω → E} {P₀ : Ω → E}
    (hP : ∀ n, MemLp (P n) (ENNReal.ofReal (a * s)) μ)
    (hP₀ : MemLp P₀ (ENNReal.ofReal (a * s)) μ)
    (hlimP : Tendsto (fun n => eLpNorm (P n - P₀) (ENNReal.ofReal (a * s)) μ) atTop (𝓝 0))
    {M : ℕ → Ω → ℝ} {M₀ : Ω → ℝ}
    (hM : ∀ n, MemLp (M n) (ENNReal.ofReal (b * s)) μ)
    (hM₀ : MemLp M₀ (ENNReal.ofReal (b * s)) μ)
    (hlimM : Tendsto (fun n => eLpNorm (M n - M₀) (ENNReal.ofReal (b * s)) μ) atTop (𝓝 0)) :
    Tendsto (fun n =>
      eLpNorm (fun x => F x (P n x) (M n x) - F x (P₀ x) (M₀ x)) (ENNReal.ofReal s) μ)
      atTop (𝓝 0) := by
  sorry

/-- **Vector-valued two-exponent Nemytskii boundedness on `{m ≥ 0}`.** Same as
`memLp_nemytskii_mixed_vec` when section measurability, continuity, and the growth bound hold only
for `0 ≤ m` and `M` is nonnegative a.e.; this includes `s = ∞`. -/
theorem memLp_nemytskii_mixed_nonneg_vec
    {Ω E V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup V] {F : Ω → E → ℝ → V}
    (hmeas : ∀ p m, 0 ≤ m → AEStronglyMeasurable (fun x => F x p m) μ)
    (hcont : ∀ᵐ x ∂μ, ContinuousOn (fun pm : E × ℝ => F x pm.1 pm.2) {pm | 0 ≤ pm.2})
    {a b : ℝ} {s : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s)
    {g : Ω → ℝ} (hg : MemLp g s μ) {C : ℝ}
    (hgrowth : ∀ᵐ x ∂μ, ∀ p m, 0 ≤ m → ‖F x p m‖ ≤ C * (‖p‖ ^ a + m ^ b + g x))
    {P : Ω → E} (hP : MemLp P (ENNReal.ofReal a * s) μ)
    {M : Ω → ℝ} (hM : MemLp M (ENNReal.ofReal b * s) μ)
    (hM_nn : ∀ᵐ x ∂μ, 0 ≤ M x) :
    MemLp (fun x => F x (P x) (M x)) s μ := by
  sorry

/-- **Vector-valued two-exponent Nemytskii continuity on `{m ≥ 0}`.** Same as
`tendsto_nemytskii_mixed_vec`, with `s` finite, when section measurability, continuity, and the
growth bound hold only for `0 ≤ m` and `M n`, `M₀` are nonnegative a.e. -/
theorem tendsto_nemytskii_mixed_nonneg_vec
    {Ω E V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup V] {F : Ω → E → ℝ → V}
    (hmeas : ∀ p m, 0 ≤ m → AEStronglyMeasurable (fun x => F x p m) μ)
    (hcont : ∀ᵐ x ∂μ, ContinuousOn (fun pm : E × ℝ => F x pm.1 pm.2) {pm | 0 ≤ pm.2})
    {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s) (has : 1 ≤ a * s) (hbs : 1 ≤ b * s)
    {g : Ω → ℝ} (hg : MemLp g (ENNReal.ofReal s) μ) {C : ℝ}
    (hgrowth : ∀ᵐ x ∂μ, ∀ p m, 0 ≤ m → ‖F x p m‖ ≤ C * (‖p‖ ^ a + m ^ b + g x))
    {P : ℕ → Ω → E} {P₀ : Ω → E}
    (hP : ∀ n, MemLp (P n) (ENNReal.ofReal (a * s)) μ)
    (hP₀ : MemLp P₀ (ENNReal.ofReal (a * s)) μ)
    (hlimP : Tendsto (fun n => eLpNorm (P n - P₀) (ENNReal.ofReal (a * s)) μ) atTop (𝓝 0))
    {M : ℕ → Ω → ℝ} {M₀ : Ω → ℝ}
    (hM : ∀ n, MemLp (M n) (ENNReal.ofReal (b * s)) μ)
    (hM₀ : MemLp M₀ (ENNReal.ofReal (b * s)) μ)
    (hM_nn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ M n x)
    (hM₀_nn : ∀ᵐ x ∂μ, 0 ≤ M₀ x)
    (hlimM : Tendsto (fun n => eLpNorm (M n - M₀) (ENNReal.ofReal (b * s)) μ) atTop (𝓝 0)) :
    Tendsto (fun n =>
      eLpNorm (fun x => F x (P n x) (M n x) - F x (P₀ x) (M₀ x)) (ENNReal.ofReal s) μ)
      atTop (𝓝 0) := by
  sorry

/-- **Two-exponent Nemytskii boundedness (scalar).** If `F : Ω → E → ℝ → ℝ` is a.e. strongly
measurable in `x`, continuous in `(p, m)` for a.e. `x`, and satisfies
`|F x p m| ≤ C * (‖p‖ ^ a + |m| ^ b + g x)` a.e. with `a, b > 0`, `1 ≤ s`, and `g ∈ L^s(μ)`, then
for `P ∈ L^{a s}(μ; E)` and `M ∈ L^{b s}(μ)` the composition `x ↦ F x (P x) (M x)` lies in
`L^s(μ)`, including `s = ∞`. -/
theorem memLp_nemytskii_mixed
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {F : Ω → E → ℝ → ℝ}
    (hmeas : ∀ p m, AEStronglyMeasurable (fun x => F x p m) μ)
    (hcont : ∀ᵐ x ∂μ, Continuous (fun pm : E × ℝ => F x pm.1 pm.2))
    {a b : ℝ} {s : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s)
    {g : Ω → ℝ} (hg : MemLp g s μ) {C : ℝ}
    (hgrowth : ∀ᵐ x ∂μ, ∀ p m, |F x p m| ≤ C * (‖p‖ ^ a + |m| ^ b + g x))
    {P : Ω → E} (hP : MemLp P (ENNReal.ofReal a * s) μ)
    {M : Ω → ℝ} (hM : MemLp M (ENNReal.ofReal b * s) μ) :
    MemLp (fun x => F x (P x) (M x)) s μ := by
  sorry

/-- **Two-exponent Nemytskii continuity (scalar).** Under the hypotheses of `memLp_nemytskii_mixed`
with `s` finite, together with `1 ≤ a * s` and `1 ≤ b * s`, if `P n → P₀` in `L^{a s}(μ; E)`
and `M n → M₀` in `L^{b s}(μ)`, then `F(·, P n, M n) → F(·, P₀, M₀)` in `L^s(μ)`. -/
theorem tendsto_nemytskii_mixed
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {F : Ω → E → ℝ → ℝ}
    (hmeas : ∀ p m, AEStronglyMeasurable (fun x => F x p m) μ)
    (hcont : ∀ᵐ x ∂μ, Continuous (fun pm : E × ℝ => F x pm.1 pm.2))
    {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s) (has : 1 ≤ a * s) (hbs : 1 ≤ b * s)
    {g : Ω → ℝ} (hg : MemLp g (ENNReal.ofReal s) μ) {C : ℝ}
    (hgrowth : ∀ᵐ x ∂μ, ∀ p m, |F x p m| ≤ C * (‖p‖ ^ a + |m| ^ b + g x))
    {P : ℕ → Ω → E} {P₀ : Ω → E}
    (hP : ∀ n, MemLp (P n) (ENNReal.ofReal (a * s)) μ)
    (hP₀ : MemLp P₀ (ENNReal.ofReal (a * s)) μ)
    (hlimP : Tendsto (fun n => eLpNorm (P n - P₀) (ENNReal.ofReal (a * s)) μ) atTop (𝓝 0))
    {M : ℕ → Ω → ℝ} {M₀ : Ω → ℝ}
    (hM : ∀ n, MemLp (M n) (ENNReal.ofReal (b * s)) μ)
    (hM₀ : MemLp M₀ (ENNReal.ofReal (b * s)) μ)
    (hlimM : Tendsto (fun n => eLpNorm (M n - M₀) (ENNReal.ofReal (b * s)) μ) atTop (𝓝 0)) :
    Tendsto (fun n =>
      eLpNorm (fun x => F x (P n x) (M n x) - F x (P₀ x) (M₀ x)) (ENNReal.ofReal s) μ)
      atTop (𝓝 0) := by
  sorry

/-- **Two-exponent Nemytskii boundedness on `{m ≥ 0}` (scalar).** Same as `memLp_nemytskii_mixed`
when section measurability, continuity, and the growth bound hold only for `0 ≤ m` and `M` is
nonnegative a.e.; this includes `s = ∞`. -/
theorem memLp_nemytskii_mixed_nonneg
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {F : Ω → E → ℝ → ℝ}
    (hmeas : ∀ p m, 0 ≤ m → AEStronglyMeasurable (fun x => F x p m) μ)
    (hcont : ∀ᵐ x ∂μ, ContinuousOn (fun pm : E × ℝ => F x pm.1 pm.2) {pm | 0 ≤ pm.2})
    {a b : ℝ} {s : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s)
    {g : Ω → ℝ} (hg : MemLp g s μ) {C : ℝ}
    (hgrowth : ∀ᵐ x ∂μ, ∀ p m, 0 ≤ m → |F x p m| ≤ C * (‖p‖ ^ a + m ^ b + g x))
    {P : Ω → E} (hP : MemLp P (ENNReal.ofReal a * s) μ)
    {M : Ω → ℝ} (hM : MemLp M (ENNReal.ofReal b * s) μ)
    (hM_nn : ∀ᵐ x ∂μ, 0 ≤ M x) :
    MemLp (fun x => F x (P x) (M x)) s μ := by
  sorry

/-- **Two-exponent Nemytskii continuity on `{m ≥ 0}` (scalar).** Same as `tendsto_nemytskii_mixed`
with `s` finite, when section measurability, continuity, and the growth bound hold only for `0 ≤ m`
and `M n`, `M₀` are nonnegative a.e. -/
theorem tendsto_nemytskii_mixed_nonneg
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {F : Ω → E → ℝ → ℝ}
    (hmeas : ∀ p m, 0 ≤ m → AEStronglyMeasurable (fun x => F x p m) μ)
    (hcont : ∀ᵐ x ∂μ, ContinuousOn (fun pm : E × ℝ => F x pm.1 pm.2) {pm | 0 ≤ pm.2})
    {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s) (has : 1 ≤ a * s) (hbs : 1 ≤ b * s)
    {g : Ω → ℝ} (hg : MemLp g (ENNReal.ofReal s) μ) {C : ℝ}
    (hgrowth : ∀ᵐ x ∂μ, ∀ p m, 0 ≤ m → |F x p m| ≤ C * (‖p‖ ^ a + m ^ b + g x))
    {P : ℕ → Ω → E} {P₀ : Ω → E}
    (hP : ∀ n, MemLp (P n) (ENNReal.ofReal (a * s)) μ)
    (hP₀ : MemLp P₀ (ENNReal.ofReal (a * s)) μ)
    (hlimP : Tendsto (fun n => eLpNorm (P n - P₀) (ENNReal.ofReal (a * s)) μ) atTop (𝓝 0))
    {M : ℕ → Ω → ℝ} {M₀ : Ω → ℝ}
    (hM : ∀ n, MemLp (M n) (ENNReal.ofReal (b * s)) μ)
    (hM₀ : MemLp M₀ (ENNReal.ofReal (b * s)) μ)
    (hM_nn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ M n x)
    (hM₀_nn : ∀ᵐ x ∂μ, 0 ≤ M₀ x)
    (hlimM : Tendsto (fun n => eLpNorm (M n - M₀) (ENNReal.ofReal (b * s)) μ) atTop (𝓝 0)) :
    Tendsto (fun n =>
      eLpNorm (fun x => F x (P n x) (M n x) - F x (P₀ x) (M₀ x)) (ENNReal.ofReal s) μ)
      atTop (𝓝 0) := by
  sorry

end AnalysisBase.Lp
