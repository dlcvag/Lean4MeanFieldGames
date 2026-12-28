/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.WholeSpace
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import TauCeti.Analysis.Sobolev.Wkp.Restriction

/-!
# Gradient interpolation and higher-order Sobolev restriction interface to TauCeti

Thin interface layer re-exporting higher-order zero-boundary Sobolev spaces, restriction on
`W^{k,p}`, and the `Lᵖ` interpolation inequality for the weak gradient from TauCeti in
`AnalysisBase.Sobolev`, corresponding to D. Gilbarg and N. S. Trudinger, *Elliptic Partial
Differential Equations of Second Order* (2001), Theorem 7.28 (p. 173).

## Definitions (abbreviations of TauCeti)

* `AnalysisBase.Sobolev.wkp0Submodule`: closed submodule `W^{k,p}_0(Ω) ⊆ W^{k,p}(Ω)`
  (`TauCeti.wkp0Submodule`).
* `AnalysisBase.Sobolev.Wkp0`: bundled zero-boundary Sobolev space `W^{k,p}_0(Ω)`
  (`TauCeti.Wkp0`).
* `AnalysisBase.Sobolev.wkp_restrictL`: restriction `W^{k,p}(Ω) →L[ℝ] W^{k,p}(U)` to an open
  subdomain `U ≤ Ω` (`TauCeti.Wkp.restrictL`).

## Main declarations

* `AnalysisBase.Sobolev.wkp_norm_gradient_le_of_mem_wkp0Submodule`: interpolation inequality
  `‖∇u‖_p ≤ ε ‖D²u‖_p + (n² / ε) ‖u‖_p` for `u ∈ W^{2,p}_0(Ω)` (`1 ≤ p < ∞`, `ε > 0`).
* `AnalysisBase.Sobolev.wkp_norm_gradient_le_wholeSpace`: interpolation inequality on
  `W^{2,p}(E)` (`1 ≤ p < ∞`, `ε > 0`).
-/

noncomputable section

open MeasureTheory Module TopologicalSpace
open scoped ENNReal

namespace AnalysisBase.Sobolev

/-! ### Zero-boundary spaces and restriction on `W^{k,p}` -/

/-- Closed subspace `W^{k,p}_0(Ω) ⊆ W^{k,p}(Ω)`, the closure of compactly supported smooth test
functions in the iterated graph norm (upstream `TauCeti.wkp0Submodule`). -/
abbrev wkp0Submodule {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ENNReal) [Fact (1 ≤ p)]
    (k : ℕ) :=
  TauCeti.wkp0Submodule mu Omega p k

/-- Bundled zero-boundary Sobolev space `W^{k,p}_0(Ω)` (upstream `TauCeti.Wkp0`). -/
abbrev Wkp0 {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ENNReal) [Fact (1 ≤ p)]
    (k : ℕ) :=
  TauCeti.Wkp0 mu Omega p k

/-- Restriction `W^{k,p}(Ω) →L[ℝ] W^{k,p}(U)` to an open subdomain `U ≤ Ω` (upstream
`TauCeti.Wkp.restrictL`). -/
abbrev wkp_restrictL {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega U : Opens E} {p : ENNReal} [Fact (1 ≤ p)]
    (hU : U ≤ Omega) (k : ℕ) : Wkp mu Omega p k →L[ℝ] Wkp mu U p k :=
  TauCeti.Wkp.restrictL hU k

/-! ### Gradient interpolation in `W^{2,p}_0(Ω)` and `W^{2,p}(E)` (Gilbarg–Trudinger, Thm. 7.28) -/

/-- **Gradient interpolation inequality in `W^{2,p}_0(Ω)`** (Gilbarg–Trudinger, Theorem 7.28,
p. 173; upstream `TauCeti.Wkp.norm_iteratedGradient_lowerOrder_le_of_mem_wkp0Submodule`). For an
open subset `Ω ⊆ E`, `1 ≤ p < ∞`, and `ε > 0`, every `u ∈ W^{2,p}_0(Ω)` satisfies
`‖∇u‖_{Lᵖ(Ω)} ≤ ε ‖D²u‖_{Lᵖ(Ω)} + (dim E)² / ε ‖u‖_{Lᵖ(Ω)}`. -/
theorem wkp_norm_gradient_le_of_mem_wkp0Submodule
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {u : Wkp mu Omega p 2} (hu : u ∈ wkp0Submodule mu Omega p 2) {ε : ℝ} (hε : 0 < ε) :
    ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)‖ ≤
      ε * ‖TauCeti.Wkp.iteratedGradient 1 u‖ +
        (finrank ℝ E) ^ 2 / ε * ‖TauCeti.Wkp.value 2 u‖ :=
  TauCeti.Wkp.norm_iteratedGradient_lowerOrder_le_of_mem_wkp0Submodule hp hu hε

/-- **Gradient interpolation inequality in `W^{2,p}(E)`** (Gilbarg–Trudinger, Theorem 7.28,
p. 173; upstream `TauCeti.Wkp.norm_iteratedGradient_lowerOrder_le`). For `1 ≤ p < ∞` and `ε > 0`,
every `u ∈ W^{2,p}(E)` satisfies
`‖∇u‖_{Lᵖ(E)} ≤ ε ‖D²u‖_{Lᵖ(E)} + (dim E)² / ε ‖u‖_{Lᵖ(E)}`. -/
theorem wkp_norm_gradient_le_wholeSpace
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : Wkp mu ⊤ p 2) {ε : ℝ} (hε : 0 < ε) :
    ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)‖ ≤
      ε * ‖TauCeti.Wkp.iteratedGradient 1 u‖ +
        (finrank ℝ E) ^ 2 / ε * ‖TauCeti.Wkp.value 2 u‖ :=
  TauCeti.Wkp.norm_iteratedGradient_lowerOrder_le hp u hε

end AnalysisBase.Sobolev
