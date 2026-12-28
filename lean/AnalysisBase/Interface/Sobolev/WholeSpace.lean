/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding
import TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin

/-!
# Whole-space and open-set Sobolev space interface to TauCeti

Thin interface layer re-exporting Sobolev space definitions and theorems on open sets and the whole
space from TauCeti in `AnalysisBase.Sobolev`, corresponding to L. C. Evans, *Partial Differential
Equations*, 2nd ed., Chapter 5 (§5.3 Theorems 2–3 and §5.6 Theorems 1, 3, 5, and 6).

This library's torus and cylinder Sobolev spaces in `AnalysisBase.Spec.Sobolev` are separate
definitions; no bridge between them and TauCeti's open-set spaces is stated here.

## Definitions (abbreviations of TauCeti)

* `AnalysisBase.Sobolev.W1p`: first-order Sobolev space `W^{1,p}(Ω)` (`TauCeti.W1p`).
* `AnalysisBase.Sobolev.w1p0Submodule`: closed submodule `W^{1,p}_0(Ω) ⊆ W^{1,p}(Ω)`
  (`TauCeti.w1p0Submodule`).
* `AnalysisBase.Sobolev.W1p0`: bundled space `W^{1,p}_0(Ω)` (`TauCeti.W1p0`).
* `AnalysisBase.Sobolev.Wkp`: arbitrary-order Sobolev space `W^{k,p}(Ω)` (`TauCeti.Wkp`).
* `AnalysisBase.Sobolev.HolderSpace`: global bounded `α`-Hölder Banach space
  (`TauCeti.HolderSpace`).

## Main declarations

* `AnalysisBase.Sobolev.exists_contDiffOn_approximation` and
  `AnalysisBase.Sobolev.dense_contDiffOn_representatives`: Meyers–Serrin global interior smooth
  approximation in `W^{k,p}(Ω)` (Evans §5.3.2, Theorem 2, p. 265).
* `AnalysisBase.Sobolev.gagliardo_nirenberg_sobolev_wholeSpace`: Gagliardo–Nirenberg–Sobolev
  inequality on `W^{1,p}(E)` (Evans §5.6.1, Theorem 1, p. 277, extended from `C_c¹` to `W^{1,p}`).
* `AnalysisBase.Sobolev.gagliardo_nirenberg_sobolev_w1p0`,
  `AnalysisBase.Sobolev.gagliardo_nirenberg_sobolev_w1p0_of_isBounded`,
  `AnalysisBase.Sobolev.w1p0_sobolevEmbeddingL`,
  `AnalysisBase.Sobolev.coeFn_w1p0_sobolevEmbeddingL`,
  `AnalysisBase.Sobolev.norm_w1p0_sobolevEmbeddingL_le`, and
  `AnalysisBase.Sobolev.poincare_w1p0_of_subset_slab`: Sobolev and Poincaré estimates on
  `W^{1,p}_0(Ω)` (Evans §5.6.1, Theorem 3, p. 281).
* `AnalysisBase.Sobolev.morreyEmbedding`, `AnalysisBase.Sobolev.value_ae_eq_morreyEmbedding`,
  `AnalysisBase.Sobolev.morreyEmbedding_injective`, and
  `AnalysisBase.Sobolev.exists_holderWith_ae_eq_value`: Morrey's embedding of `W^{1,p}(E)` into
  `C^{0, 1 - n/p}(E)` for `n < p < ∞` (Evans §5.6.2, Theorem 5, p. 283, whole-space case).
* `AnalysisBase.Sobolev.wkp_toZeroAtInfty`, `AnalysisBase.Sobolev.value_ae_eq_wkp_toZeroAtInfty`,
  `AnalysisBase.Sobolev.wkp_toZeroAtInfty_injective`,
  `AnalysisBase.Sobolev.exists_continuousOn_ae_eq_of_wkp_two`, and
  `AnalysisBase.Sobolev.exists_contDiffOn_ae_eq_of_wkp_two`: `L²` Sobolev embeddings
  `W^{k,2}(E) →L C₀(E)` and `W^{k+j,2}(Ω) ⊆ Cʲ(Ω)` for `2k > n` (Evans §5.6.3, Theorem 6,
  p. 284, `p = 2` cases).
-/

noncomputable section

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology ZeroAtInfty

namespace AnalysisBase.Sobolev

/-! ### Abbreviations for TauCeti's Sobolev and Hölder spaces -/

/-- First-order weak Sobolev space `W^{1,p}(Ω)` on an open subset `Ω` of a finite-dimensional real
inner product space `E` (upstream `TauCeti.W1p`). -/
abbrev W1p {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ENNReal) [Fact (1 ≤ p)] :=
  TauCeti.W1p mu Omega p

/-- Closed subspace `W^{1,p}_0(Ω) ⊆ W^{1,p}(Ω)`, the closure of compactly supported smooth test
functions (upstream `TauCeti.w1p0Submodule`). -/
abbrev w1p0Submodule {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ENNReal) [Fact (1 ≤ p)] :=
  TauCeti.w1p0Submodule mu Omega p

/-- Bundled Sobolev space `W^{1,p}_0(Ω)` with zero boundary trace (upstream `TauCeti.W1p0`). -/
abbrev W1p0 {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ENNReal) [Fact (1 ≤ p)] :=
  TauCeti.W1p0 mu Omega p

/-- Arbitrary-order weak Sobolev space `W^{k,p}(Ω)` on an open subset `Ω` of a finite-dimensional
real inner product space `E` (upstream `TauCeti.Wkp`). -/
abbrev Wkp {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ENNReal) [Fact (1 ≤ p)]
    (k : ℕ) :=
  TauCeti.Wkp mu Omega p k

/-- Global bounded `α`-Hölder Banach space `C^{0,α}(X, Y)` equipped with the supremum-plus-Hölder
norm (upstream `TauCeti.HolderSpace`). -/
abbrev HolderSpace (α : ℝ≥0) (X Y : Type*) [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  TauCeti.HolderSpace α X Y

/-! ### Global approximation by smooth functions (Evans §5.3.2, Theorem 2) -/

/-- **Meyers–Serrin global approximation by smooth functions in `W^{k,p}(Ω)`** (Evans, §5.3.2,
Theorem 2, p. 265; upstream `TauCeti.Wkp.exists_contDiffOn_approximation`). For `1 ≤ p < ∞`, every
order `k`, and an arbitrary open set `Ω` (no boundedness or boundary regularity required), every
`u ∈ W^{k,p}(Ω)` is a `W^{k,p}`-norm limit of elements represented by functions in `C^∞(Ω)`. -/
theorem exists_contDiffOn_approximation
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (k : ℕ) (u : Wkp mu Omega p k) :
    ∃ (v : ℕ → Wkp mu Omega p k) (f : ℕ → E → ℝ),
      (∀ j, ContDiffOn ℝ (∞ : WithTop ℕ∞) (f j) Omega) ∧
      (∀ j, (TauCeti.Wkp.value k (v j) : E → ℝ) =ᵐ[mu.restrict Omega] f j) ∧
      Tendsto v atTop (𝓝 u) :=
  TauCeti.Wkp.exists_contDiffOn_approximation hp k u

/-- **Meyers–Serrin density (`H = W`) in `W^{k,p}(Ω)`** (Evans, Section 5.3.2, Theorem 2, p. 265;
upstream `TauCeti.Wkp.dense_contDiffOn_representatives`). Elements represented by functions smooth
on `Ω` are dense in `W^{k,p}(Ω)` for `1 ≤ p < ∞` and any open set `Ω`. -/
theorem dense_contDiffOn_representatives
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (k : ℕ) :
    Dense {u : Wkp mu Omega p k | ∃ f : E → ℝ, ContDiffOn ℝ (∞ : WithTop ℕ∞) f Omega ∧
      (TauCeti.Wkp.value k u : E → ℝ) =ᵐ[mu.restrict Omega] f} :=
  TauCeti.Wkp.dense_contDiffOn_representatives hp k

/-! ### Gagliardo–Nirenberg–Sobolev and `W^{1,p}_0` estimates (Evans §5.6.1, Theorems 1 & 3) -/

/-- **Gagliardo–Nirenberg–Sobolev inequality on `W^{1,p}(E)`** (Evans, Section 5.6.1, Theorem 1,
p. 277, extended from `C_c¹(ℝⁿ)` to `W^{1,p}(ℝⁿ)`; upstream
`TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient` and `TauCeti.W1p.mem_w1p0Submodule_top`). For
`1 ≤ p < n` and Sobolev conjugate `p⋆` satisfying `1/p⋆ + 1/n = 1/p`, every `u ∈ W^{1,p}(E)` obeys
`‖u‖_{p⋆} ≤ C(E, μ, p) ‖∇u‖_p`. -/
theorem gagliardo_nirenberg_sobolev_wholeSpace
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {p pstar : ENNReal} [Fact (1 ≤ p)]
    (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (u : W1p mu ⊤ p) :
    eLpNorm (TauCeti.W1p.value u : E → ℝ) pstar mu ≤
      SNormLESNormFDerivOfEqConst ℝ mu p.toReal * ‖TauCeti.W1p.gradient u‖ₑ := by
  have hp : p ≠ ⊤ := by
    intro h
    rw [h, ENNReal.inv_top, add_eq_zero] at hexp
    exact ENNReal.natCast_ne_top (finrank ℝ E) (ENNReal.inv_eq_zero.1 hexp.2)
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient hpstar hexp
      (TauCeti.W1p.mem_w1p0Submodule_top hp u)

/-- **Gagliardo–Nirenberg–Sobolev inequality on `W^{1,p}_0(Ω)`** (Evans, Section 5.6.1, Theorem 3,
p. 281, critical exponent `q = p⋆`; upstream `TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient`).
Requires no boundedness or boundary regularity of `Ω`. -/
theorem gagliardo_nirenberg_sobolev_w1p0
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p pstar : ENNReal} [Fact (1 ≤ p)]
    (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p) :
    eLpNorm (TauCeti.W1p.value u : E → ℝ) pstar (mu.restrict Omega) ≤
      SNormLESNormFDerivOfEqConst ℝ mu p.toReal * ‖TauCeti.W1p.gradient u‖ₑ :=
  TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient hpstar hexp hu

/-- **Subcritical Sobolev estimate on `W^{1,p}_0(Ω)` for bounded `Ω`** (Evans, Section 5.6.1,
Theorem 3, p. 281, range `q ≤ p⋆`; upstream
`TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient_of_isBounded`). For `1 ≤ p < n`, bounded open `Ω`,
and `1/p - 1/n ≤ 1/q`, every `u ∈ W^{1,p}_0(Ω)` obeys `‖u‖_q ≤ C(E, μ, Ω, p, q) ‖∇u‖_p`. -/
theorem gagliardo_nirenberg_sobolev_w1p0_of_isBounded
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {q : ℝ≥0}
    (hpn : p < (finrank ℝ E : ℝ≥0∞))
    (hpq : (p.toReal)⁻¹ - (finrank ℝ E : ℝ)⁻¹ ≤ (q : ℝ)⁻¹)
    (hOmega : Bornology.IsBounded (Omega : Set E))
    {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p) :
    eLpNorm (TauCeti.W1p.value u : E → ℝ) q (mu.restrict Omega) ≤
      eLpNormLESNormFDerivOfLeConst ℝ mu (Omega : Set E) p.toNNReal q *
        ‖TauCeti.W1p.gradient u‖ₑ :=
  TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient_of_isBounded hpn hpq hOmega hu

/-- **Critical Sobolev embedding `W^{1,p}_0(Ω) →L[ℝ] L^{p⋆}(Ω)`** (Evans, Section 5.6.1, Theorem 3,
p. 281; upstream `TauCeti.W1p0.sobolevEmbeddingL`). -/
abbrev w1p0_sobolevEmbeddingL
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p pstar : ENNReal} [Fact (1 ≤ p)]
    (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :=
  TauCeti.W1p0.sobolevEmbeddingL (mu := mu) (Omega := Omega) (p := p) hpstar hexp

/-- The Sobolev embedding `w1p0_sobolevEmbeddingL` sends `u` to its own underlying function
almost everywhere (Evans, Section 5.6.1, Theorem 3, p. 281; upstream
`TauCeti.W1p0.coeFn_sobolevEmbeddingL`). -/
theorem coeFn_w1p0_sobolevEmbeddingL
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p pstar : ENNReal} [Fact (1 ≤ p)]
    (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (u : W1p0 mu Omega p) :
    w1p0_sobolevEmbeddingL hpstar hexp u =ᵐ[mu.restrict Omega]
      (TauCeti.W1p.value (u : W1p mu Omega p) : E → ℝ) :=
  TauCeti.W1p0.coeFn_sobolevEmbeddingL hpstar hexp u

/-- Quantitative gradient-only bound for `w1p0_sobolevEmbeddingL` (Evans, Section 5.6.1, Theorem 3,
p. 281; upstream `TauCeti.W1p0.norm_sobolevEmbeddingL_le`). -/
theorem norm_w1p0_sobolevEmbeddingL_le
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p pstar : ENNReal} [Fact (1 ≤ p)]
    (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (u : W1p0 mu Omega p) :
    letI := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
    ‖w1p0_sobolevEmbeddingL hpstar hexp u‖ ≤
      SNormLESNormFDerivOfEqConst ℝ mu p.toReal *
        ‖TauCeti.W1p.gradient (u : W1p mu Omega p)‖ :=
  TauCeti.W1p0.norm_sobolevEmbeddingL_le hpstar hexp u

/-- **Poincaré inequality on `W^{1,p}_0(Ω)` for slab-contained domains** (Evans, Section 5.6.1,
Theorem 3, p. 281, `‖u‖_{Lᵖ} ≤ C ‖Du‖_{Lᵖ}` for `1 ≤ p ≤ ∞`; upstream
`TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab`). -/
theorem poincare_w1p0_of_subset_slab
    {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {p : ENNReal} [Fact (1 ≤ p)]
    {i : Fin (n + 1)} {a b : ℝ} (hab : a ≤ b)
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), x i ∈ Icc a b)
    {u : W1p volume Omega p} (hu : u ∈ w1p0Submodule volume Omega p) :
    ‖TauCeti.W1p.value u‖ ≤ (b - a) * ‖TauCeti.W1p.gradient u‖ :=
  TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab hab hOmega hu

/-! ### Morrey's embedding for `W^{1,p}` with `n < p < ∞` (Evans §5.6.2, Theorem 5) -/

/-- **Morrey's embedding `W^{1,p}(E) →L[ℝ] C^{0, 1 - n/p}(E)`** (Evans, Section 5.6.2, Theorem 5,
p. 283, whole-space case `n < p < ∞`; upstream `TauCeti.W1p.morreyEmbedding`). Sends a whole-space
`W^{1,p}` function to its unique continuous representative in the global Hölder space of exponent
`1 - n / p`. -/
abbrev morreyEmbedding
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : (finrank ℝ E : ℝ≥0) < p) :
    W1p mu ⊤ (p : ℝ≥0∞) →L[ℝ] HolderSpace (1 - finrank ℝ E / p) E ℝ :=
  TauCeti.W1p.morreyEmbedding hp

/-- The Hölder function produced by `morreyEmbedding` is a version of `u` almost everywhere
(Evans, Section 5.6.2, Theorem 5, p. 283; upstream `TauCeti.W1p.value_ae_eq_morreyEmbedding`). -/
theorem value_ae_eq_morreyEmbedding
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : (finrank ℝ E : ℝ≥0) < p)
    (u : W1p mu ⊤ (p : ℝ≥0∞)) :
    TauCeti.W1p.value u =ᵐ[mu] morreyEmbedding hp u :=
  TauCeti.W1p.value_ae_eq_morreyEmbedding hp u

/-- Morrey's embedding is injective (Evans, Section 5.6.2, Theorem 5, p. 283; upstream
`TauCeti.W1p.morreyEmbedding_injective`). -/
theorem morreyEmbedding_injective
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : (finrank ℝ E : ℝ≥0) < p) :
    Function.Injective (morreyEmbedding (mu := mu) hp) :=
  TauCeti.W1p.morreyEmbedding_injective hp

/-- **Explicit gradient-controlled Morrey Hölder estimate on `W^{1,p}(E)`** (Evans, Section 5.6.2,
Theorem 5, p. 283, whole-space case `n < p < ∞`; upstream
`TauCeti.W1p.exists_holderWith_ae_eq_value`). -/
theorem exists_holderWith_ae_eq_value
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
      TauCeti.W1p.value u =ᵐ[mu] g :=
  TauCeti.W1p.exists_holderWith_ae_eq_value hp u

/-! ### General Sobolev inequalities, `p = 2` cases (Evans §5.6.3, Theorem 6) -/

/-- **Sobolev embedding `W^{k,2}(E) →L[ℝ] C₀(E, ℝ)` for `2k > dim E`** (Evans, Section 5.6.3,
Theorem 6(ii), p. 284, whole-space `p = 2` continuity and sup-norm case; upstream
`TauCeti.Wkp.toZeroAtInfty`). -/
abbrev wkp_toZeroAtInfty
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {k : ℕ} (hk : finrank ℝ E < 2 * k) :
    Wkp (volume : Measure E) ⊤ 2 k →L[ℝ] C₀(E, ℝ) :=
  TauCeti.Wkp.toZeroAtInfty hk

/-- The `C₀` function produced by `wkp_toZeroAtInfty` represents `u` almost everywhere (Evans,
Section 5.6.3, Theorem 6(ii), p. 284; upstream `TauCeti.Wkp.value_ae_eq_toZeroAtInfty`). -/
theorem value_ae_eq_wkp_toZeroAtInfty
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {k : ℕ} (hk : finrank ℝ E < 2 * k)
    (u : Wkp (volume : Measure E) ⊤ 2 k) :
    TauCeti.Wkp.value k u =ᵐ[volume] wkp_toZeroAtInfty hk u :=
  TauCeti.Wkp.value_ae_eq_toZeroAtInfty hk u

/-- The embedding `wkp_toZeroAtInfty` is injective (Evans, Section 5.6.3, Theorem 6(ii), p. 284;
upstream `TauCeti.Wkp.toZeroAtInfty_injective`). -/
theorem wkp_toZeroAtInfty_injective
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {k : ℕ} (hk : finrank ℝ E < 2 * k) :
    Function.Injective (wkp_toZeroAtInfty (E := E) hk) :=
  TauCeti.Wkp.toZeroAtInfty_injective hk

/-- **Interior Sobolev embedding `W^{k,2}(Ω) ⊆ C(Ω)` for `2k > dim E`** (Evans, Section 5.6.3,
Theorem 6(ii), p. 284, interior `p = 2`, `j = 0` case; upstream
`TauCeti.Wkp.exists_continuousOn_ae_eq`). -/
theorem exists_continuousOn_ae_eq_of_wkp_two
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {Omega : Opens E} {k : ℕ}
    (hk : finrank ℝ E < 2 * k) (u : Wkp (volume : Measure E) Omega 2 k) :
    ∃ g : E → ℝ, ContinuousOn g Omega ∧
      (TauCeti.Wkp.value k u : E → ℝ) =ᵐ[volume.restrict Omega] g :=
  TauCeti.Wkp.exists_continuousOn_ae_eq hk u

/-- **Interior Sobolev embedding `W^{k+j,2}(Ω) ⊆ Cʲ(Ω)` for `2k > dim E`** (Evans, Section 5.6.3,
Theorem 6(ii), p. 284, interior `p = 2` higher-regularity case; upstream
`TauCeti.Wkp.exists_contDiffOn_ae_eq`). -/
theorem exists_contDiffOn_ae_eq_of_wkp_two
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {Omega : Opens E} {k : ℕ}
    (hk : finrank ℝ E < 2 * k) (j : ℕ) (u : Wkp (volume : Measure E) Omega 2 (k + j)) :
    ∃ g : E → ℝ, ContDiffOn ℝ j g Omega ∧
      (TauCeti.Wkp.value (k + j) u : E → ℝ) =ᵐ[volume.restrict Omega] g :=
  TauCeti.Wkp.exists_contDiffOn_ae_eq hk j u

end AnalysisBase.Sobolev
