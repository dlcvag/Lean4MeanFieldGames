/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.WholeSpace

/-!
# Challenge: Brezis's Sobolev inequality, Morrey's inequality and Poincaré's inequality

Statements of Theorems 9.9, 9.12 and Corollary 9.19 of Brezis, *Functional Analysis, Sobolev
Spaces and Partial Differential Equations*, on the project's Sobolev spaces
(`AnalysisBase.Sobolev.W1p`, `AnalysisBase.Sobolev.w1p0Submodule`) of `AnalysisBase.Interface`.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace AnalysisBase.Sobolev

/-- **Sobolev–Gagliardo–Nirenberg inequality on `W^{1,p}(E)`** (Brezis, Theorem 9.9). For
`1 ≤ p < n` and `1/p⋆ + 1/n = 1/p`, every `u ∈ W^{1,p}(E)` obeys `‖u‖_{p⋆} ≤ C ‖∇u‖_p`. -/
theorem w1p_eLpNorm_le_gradient_wholeSpace
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {p pstar : ENNReal} [Fact (1 ≤ p)]
    (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (u : W1p mu ⊤ p) :
    eLpNorm (TauCeti.W1p.value u : E → ℝ) pstar mu ≤
      SNormLESNormFDerivOfEqConst ℝ mu p.toReal * ‖TauCeti.W1p.gradient u‖ₑ := by
  sorry

/-- **Morrey's Hölder estimate on `W^{1,p}(E)`** (Brezis, Theorem 9.12, inequality (25)). For
`n < p < ∞` and `u ∈ W^{1,p}(E)`, there is a function `g`, equal to `u` almost everywhere, that is
Hölder continuous of exponent `1 - n / p` with constant `C ‖∇u‖_p`, where `C` depends only on `p`,
`n` and `μ`. -/
theorem w1p_holderWith_ae_eq_value_wholeSpace
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : (finrank ℝ E : ℝ≥0) < p)
    (u : W1p mu ⊤ (p : ℝ≥0∞)) :
    ∃ g : E → ℝ,
      HolderWith (Real.toNNReal (2 ^ (finrank ℝ E + 1) / (finrank ℝ E * mu.real (Metric.ball 0 1)) *
          (finrank ℝ E * mu.real (Metric.ball 0 1) * (p - 1) / (p - finrank ℝ E)) ^
            (1 - 1 / (p : ℝ)) *
            2 ^ (1 - finrank ℝ E / (p : ℝ))) * ‖TauCeti.W1p.gradient u‖₊)
        (1 - finrank ℝ E / p) g ∧
      TauCeti.W1p.value u =ᵐ[mu] g := by
  sorry

/-- **Poincaré's inequality on `W^{1,p}_0(Ω)` for `Ω` in a slab** (Brezis, Corollary 9.19, for the
bounded open sets, all of which lie in a slab). For `1 ≤ p ≤ ∞` and `Ω` contained in
`{a ≤ x i ≤ b}`, every `u ∈ W^{1,p}_0(Ω)` obeys `‖u‖_p ≤ (b - a) ‖∇u‖_p`. -/
theorem w1p0_norm_value_le_gradient_of_subset_slab
    {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {p : ENNReal} [Fact (1 ≤ p)]
    {i : Fin (n + 1)} {a b : ℝ} (hab : a ≤ b)
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), x i ∈ Icc a b)
    {u : W1p volume Omega p} (hu : u ∈ w1p0Submodule volume Omega p) :
    ‖TauCeti.W1p.value u‖ ≤ (b - a) * ‖TauCeti.W1p.gradient u‖ := by
  sorry

/-- **Poincaré's inequality on `W^{1,p}_0(Ω)` for bounded `Ω`** (Brezis, Corollary 9.19). For
`1 ≤ p ≤ ∞` and bounded open `Ω ⊆ ℝ^(n+1)` there is `C` with `‖u‖_p ≤ C ‖∇u‖_p` for every
`u ∈ W^{1,p}_0(Ω)`. Brezis has `p < ∞`; the slab theorem gives `p = ∞` as well. -/
theorem w1p0_norm_value_le_gradient_of_isBounded
    {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {p : ENNReal} [Fact (1 ≤ p)]
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ C : ℝ, ∀ u : W1p volume Omega p, u ∈ w1p0Submodule volume Omega p →
      ‖TauCeti.W1p.value u‖ ≤ C * ‖TauCeti.W1p.gradient u‖ := by
  sorry


/-- **Morrey's embedding into `L^∞`** (Brezis, Theorem 9.12, inequality (24)). For `n < p < ∞`
there is `C` such that every `u ∈ W^{1,p}(E)` agrees almost everywhere with a function `g` with
`|g x| ≤ C ‖u‖_{W^{1,p}}` for all `x`. -/
theorem w1p_exists_bound_ae_eq_value_wholeSpace
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : (finrank ℝ E : ℝ≥0) < p) :
    ∃ C : ℝ, ∀ u : W1p mu ⊤ (p : ℝ≥0∞), ∃ g : E → ℝ,
      TauCeti.W1p.value u =ᵐ[mu] g ∧ ∀ x, |g x| ≤ C * ‖u‖ := by
  sorry


/-- **Morrey's estimate at `p = ∞`** (Brezis, Theorem 9.12, inequality (25), `α = 1`). There is `C`
such that every `u ∈ W^{1,∞}(E)` agrees almost everywhere with a function `g` with
`|g x - g y| ≤ C ‖∇u‖_∞ |x - y|` for all `x`, `y`. -/
theorem w1p_exists_lipschitz_ae_eq_value_wholeSpace
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] :
    ∃ C : ℝ, ∀ u : W1p mu ⊤ ⊤, ∃ g : E → ℝ,
      TauCeti.W1p.value u =ᵐ[mu] g ∧
        ∀ x y, |g x - g y| ≤ C * ‖TauCeti.W1p.gradient u‖ * dist x y := by
  sorry

end AnalysisBase.Sobolev
