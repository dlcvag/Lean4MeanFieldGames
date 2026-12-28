/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.WeakConvergence
import AnalysisBase.FunctionalAnalysis.WeakProduct

/-!
# The nonnegative cone of `Lᵖ` and weak–strong integral pairing

For a measure space `(α, μ)` and `1 ≤ p`, this module proves that the almost-everywhere nonnegative
cone `{f : Lp ℝ p μ | 0 ≤ᵐ[μ] (f : α → ℝ)}` is convex, norm-closed, and weakly sequentially closed,
and establishes the integral pairing limits for weakly convergent sequences in `Lᵖ` paired with
fixed or norm-convergent elements of the conjugate space `L^q`:

* `AnalysisBase.Lp.convex_nonnegCone`: `{f : Lp ℝ p μ | 0 ≤ᵐ[μ] (f : α → ℝ)}` is convex.
* `AnalysisBase.Lp.isClosed_nonnegCone`: `{f : Lp ℝ p μ | 0 ≤ᵐ[μ] (f : α → ℝ)}` is norm-closed.
* `AnalysisBase.Lp.ae_nonneg_of_weakly_tendsto`: if `0 ≤ᵐ[μ] (f n : α → ℝ)` for all `n` and `f n`
  converges weakly to `f₀` in `Lp ℝ p μ`, then `0 ≤ᵐ[μ] (f₀ : α → ℝ)`.
* `AnalysisBase.Lp.tendsto_integral_mul_of_weakly_tendsto`: if `f n` converges weakly to `f₀` in
  `Lp ℝ p μ` and `g : Lp ℝ q μ` (`[ENNReal.HolderConjugate p q]`), then
  `∫ x, f n x * g x ∂μ → ∫ x, f₀ x * g x ∂μ`.
* `AnalysisBase.Lp.tendsto_integral_mul_of_weakly_tendsto_of_tendsto`: if `f n` converges weakly to
  `f₀` in `Lp ℝ p μ` and `g n → g₀` in norm in `Lp ℝ q μ` (`[ENNReal.HolderConjugate p q]`), then
  `∫ x, f n x * g n x ∂μ → ∫ x, f₀ x * g₀ x ∂μ`.
-/

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AnalysisBase.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **The almost-everywhere nonnegative cone in `Lᵖ` is convex.** -/
theorem convex_nonnegCone {p : ℝ≥0∞} :
    Convex ℝ {f : Lp ℝ p μ | 0 ≤ᵐ[μ] (f : α → ℝ)} := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb _
  change 0 ≤ᵐ[μ] ((a • f₁ + b • f₂ : Lp ℝ p μ) : α → ℝ)
  filter_upwards [Lp.coeFn_add (a • f₁) (b • f₂), Lp.coeFn_smul a f₁, Lp.coeFn_smul b f₂,
    hf₁, hf₂] with x hadd ha₁ hb₂ hx₁ hx₂
  rw [hadd, Pi.add_apply, ha₁, hb₂, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hx₂)

/-- **The almost-everywhere nonnegative cone in `Lᵖ` (`1 ≤ p`) is norm-closed.** -/
theorem isClosed_nonnegCone {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    IsClosed {f : Lp ℝ p μ | 0 ≤ᵐ[μ] (f : α → ℝ)} := by
  have h_eq : {f : Lp ℝ p μ | 0 ≤ᵐ[μ] (f : α → ℝ)} = Set.Ici (0 : Lp ℝ p μ) := by
    ext f
    exact Lp.coeFn_nonneg f
  rw [h_eq]
  exact isClosed_Ici

/-- **The almost-everywhere nonnegative cone in `Lᵖ` (`1 ≤ p`) is weakly sequentially closed.**
If `0 ≤ᵐ[μ] f n` for every `n` and `f n` converges weakly to `f₀` in `Lp ℝ p μ`, then
`0 ≤ᵐ[μ] f₀`. -/
theorem ae_nonneg_of_weakly_tendsto {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℕ → Lp ℝ p μ} (hf : ∀ n, 0 ≤ᵐ[μ] (f n : α → ℝ)) {f₀ : Lp ℝ p μ}
    (hweak : ∀ φ : StrongDual ℝ (Lp ℝ p μ), Tendsto (fun n => φ (f n)) atTop (𝓝 (φ f₀))) :
    0 ≤ᵐ[μ] (f₀ : α → ℝ) :=
  AnalysisBase.FunctionalAnalysis.mem_of_weakly_tendsto
    (E := Lp ℝ p μ) (K := {g : Lp ℝ p μ | 0 ≤ᵐ[μ] (g : α → ℝ)}) (u := f) (x := f₀)
    convex_nonnegCone isClosed_nonnegCone hf hweak

/-- **Weak convergence in `Lᵖ` implies convergence of integrals against `L^q`.** For Hölder
conjugate exponents `p` and `q`, if `f n` converges weakly to `f₀` in `Lp ℝ p μ` and
`g : Lp ℝ q μ`, then `∫ x, f n x * g x ∂μ → ∫ x, f₀ x * g x ∂μ`. -/
theorem tendsto_integral_mul_of_weakly_tendsto {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    {f : ℕ → Lp ℝ p μ} {f₀ : Lp ℝ p μ}
    (hweak : ∀ φ : StrongDual ℝ (Lp ℝ p μ), Tendsto (fun n => φ (f n)) atTop (𝓝 (φ f₀)))
    (g : Lp ℝ q μ) :
    Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop (𝓝 (∫ x, f₀ x * g x ∂μ)) := by
  have : ENNReal.HolderConjugate q p := ENNReal.HolderConjugate.symm
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.mul ℝ ℝ).flip
  have h := hweak (B.lpPairing μ q p g)
  simpa only [B.lpPairing_eq_integral, B, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply'] using h

/-- **Weak–strong integral pairing in `Lᵖ` and `L^q`.** For Hölder conjugate exponents `p` and `q`,
if `f n` converges weakly to `f₀` in `Lp ℝ p μ` and `g n → g₀` in norm in `Lp ℝ q μ`, then
`∫ x, f n x * g n x ∂μ → ∫ x, f₀ x * g₀ x ∂μ`. -/
theorem tendsto_integral_mul_of_weakly_tendsto_of_tendsto {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    {f : ℕ → Lp ℝ p μ} {f₀ : Lp ℝ p μ}
    (hweak : ∀ φ : StrongDual ℝ (Lp ℝ p μ), Tendsto (fun n => φ (f n)) atTop (𝓝 (φ f₀)))
    {g : ℕ → Lp ℝ q μ} {g₀ : Lp ℝ q μ} (hg : Tendsto g atTop (𝓝 g₀)) :
    Tendsto (fun n => ∫ x, f n x * g n x ∂μ) atTop (𝓝 (∫ x, f₀ x * g₀ x ∂μ)) := by
  have : ENNReal.HolderConjugate q p := ENNReal.HolderConjugate.symm
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.mul ℝ ℝ).flip
  have hg_dual : Tendsto (fun n => B.lpPairing μ q p (g n)) atTop (𝓝 (B.lpPairing μ q p g₀)) :=
    ((B.lpPairing μ q p).continuous.tendsto g₀).comp hg
  have h := AnalysisBase.FunctionalAnalysis.tendsto_apply_of_weakly_tendsto_of_tendsto hweak hg_dual
  simpa only [B.lpPairing_eq_integral, B, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply'] using h

end AnalysisBase.Lp
