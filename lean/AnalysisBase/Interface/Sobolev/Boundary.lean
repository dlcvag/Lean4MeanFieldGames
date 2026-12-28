/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.WholeSpace
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
import TauCeti.Analysis.Sobolev.W1p.DirichletGrowth
import TauCeti.Analysis.Sobolev.Trace.HalfSpace
import TauCeti.Analysis.Sobolev.Trace.Hyperplane
import TauCeti.Analysis.Sobolev.Trace.Extension
import TauCeti.Analysis.Sobolev.Trace.Kernel
import TauCeti.Analysis.Sobolev.Trace.IntegrationByParts
import TauCeti.Analysis.Sobolev.Trace.Multiplication
import TauCeti.Analysis.Sobolev.Trace.Epigraph.Basic
import TauCeti.Analysis.Sobolev.Trace.Epigraph.Extension
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.DeGiorgi
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Analysis.Sobolev.RellichKondrachov

/-!
# Boundary-oriented Sobolev interface to TauCeti

Thin interface layer restating, in `AnalysisBase.Sobolev`, what the pinned TauCeti proves about
first-order Sobolev spaces `W^{1,p}(Ω)` on open sets, beyond
`AnalysisBase.Interface.Sobolev.WholeSpace`: truncation and composition, restriction,
zero extension and cut-offs, flat traces on half-spaces and regions above Lipschitz graphs,
Poincaré inequalities with mean and De Giorgi's isoperimetric inequality on convex sets,
interior Hölder estimates, changes of variables, the distributional
Laplacian of `W^{2,p}` functions and Rellich–Kondrachov on `W_0^{1,p}`. It reuses `W1p`,
`w1p0Submodule`, `W1p0` and `Wkp` from `SobolevWholeSpace` and duplicates nothing there.

Every restatement is an `abbrev` or a `theorem` proved by applying the named upstream declaration.
Hypotheses are TauCeti's; where they are narrower than the textbook statement (traces only for
`p = 1` and `p = 2`, boundary only a half-space or the region above a Lipschitz graph, truncation
levels `k ≥ 0`, interior Hölder estimates only) the docstring names the upstream declaration and the
accompanying proposal records what is missing.

## Definitions (abbreviations of TauCeti)

* `normalHalfSpace`, `normalEpigraph`: the half-space `{x | a < x.fst}` and the region
  `{x | φ x.snd < x.fst}` above a graph in `WithLp 2 (ℝ × E)`.
* `w1p_posPartAbove`, `w1p_posPart`, `w1p_posPartAboveOfMemLp`, `w1p_contDiffComp`: truncation and
  composition as elements of `W^{1,p}(Ω)`.
* `w1p_restrictL`, `w1p0_extendByZeroL`, `w1p_contDiffSMul`, `w1p_contDiffSMulL`,
  `w1p_localizeL`: restriction, zero extension and cut-off operators.
* `w1p_hyperplaneTraceOne`, `w1p_hyperplaneTrace`, `w1p_halfSpaceTraceOne`, `w1p_halfSpaceTrace`,
  `w1p_normalEpigraphTrace`: the `L¹` and `L²` traces.
* `w1p_extendByReflectionL`, `w1p_normalEpigraphEquivL`, `w1p_normalEpigraphExtensionL`: extension
  and flattening operators.
* `w1p_compL`, `w1p_compMeasurePreservingL`: composition with changes of variables.

The traces are bounded linear maps into `Lᵖ(E)` for Lebesgue measure on the parameter space `E` of
the hyperplane `{a} × E`, or of the graph `y ↦ (φ y, y)`; for the graph this is not surface measure.
-/

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace AnalysisBase.Sobolev

/-! ### Composition with `C¹` functions and truncation -/

section

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]
  {F : ℝ → ℝ} {M : ℝ≥0}

/-- Weak chain rule for composition with a `C¹` function of bounded derivative (upstream
`TauCeti.W1p.hasWeakFDerivOn_comp`). -/
theorem w1p_hasWeakFDerivOn_comp (hp : p ≠ ⊤) (hF : ContDiff ℝ 1 F)
    (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (u : W1p mu Omega p) :
    TauCeti.HasWeakFDerivOn mu Omega (fun x => F (TauCeti.W1p.value u x))
      fun x => innerSL ℝ (deriv F (TauCeti.W1p.value u x) • TauCeti.W1p.gradient u x) :=
  TauCeti.W1p.hasWeakFDerivOn_comp hp hF hM u

/-- Composition `F ∘ u` with a `C¹` function `F` with `F 0 = 0` and bounded derivative, as
an element of `W^{1,p}(Ω)` (upstream `TauCeti.W1p.contDiffComp`). -/
abbrev w1p_contDiffComp (hp : p ≠ ⊤) (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M)
    (hF0 : F 0 = 0) (u : W1p mu Omega p) : W1p mu Omega p :=
  TauCeti.W1p.contDiffComp hp hF hM hF0 u

/-- The value of `F ∘ u` is `F ∘ u` almost everywhere (upstream
`TauCeti.W1p.value_contDiffComp_ae`). -/
theorem w1p_value_contDiffComp_ae (hp : p ≠ ⊤) (hF : ContDiff ℝ 1 F)
    (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0) (u : W1p mu Omega p) :
    ⇑(TauCeti.W1p.value (w1p_contDiffComp hp hF hM hF0 u)) =ᵐ[mu.restrict Omega]
      fun x => F (TauCeti.W1p.value u x) :=
  TauCeti.W1p.value_contDiffComp_ae hp hF hM hF0 u

/-- The weak gradient of `F ∘ u` is `F'(u) ∇u` almost everywhere (upstream
`TauCeti.W1p.gradient_contDiffComp_ae`). -/
theorem w1p_gradient_contDiffComp_ae (hp : p ≠ ⊤) (hF : ContDiff ℝ 1 F)
    (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0) (u : W1p mu Omega p) :
    ⇑(TauCeti.W1p.gradient (w1p_contDiffComp hp hF hM hF0 u)) =ᵐ[mu.restrict Omega]
      fun x => deriv F (TauCeti.W1p.value u x) • TauCeti.W1p.gradient u x :=
  TauCeti.W1p.gradient_contDiffComp_ae hp hF hM hF0 u

/-- `(u - k)⁺` has weak gradient `1_{u > k} ∇u`, for every real `k` (upstream
`TauCeti.W1p.hasWeakFDerivOn_posPartAbove`). -/
theorem w1p_hasWeakFDerivOn_posPartAbove (hp : p ≠ ⊤) (k : ℝ) (u : W1p mu Omega p) :
    TauCeti.HasWeakFDerivOn mu Omega (fun x => max (TauCeti.W1p.value u x - k) 0)
      fun x => innerSL ℝ ({x | k < TauCeti.W1p.value u x}.indicator (⇑(TauCeti.W1p.gradient u)) x)
        :=
  TauCeti.W1p.hasWeakFDerivOn_posPartAbove hp k u

/-- `(u - k)⁺` as an element of `W^{1,p}(Ω)` for any real `k`, given that it is in `Lᵖ`
(upstream `TauCeti.W1p.posPartAboveOfMemLp`). -/
abbrev w1p_posPartAboveOfMemLp (hp : p ≠ ⊤) (k : ℝ) (u : W1p mu Omega p)
    (hmem : MemLp (fun x => max (TauCeti.W1p.value u x - k) 0) p (mu.restrict Omega)) :
    W1p mu Omega p :=
  TauCeti.W1p.posPartAboveOfMemLp hp k u hmem

/-- The value of `posPartAboveOfMemLp` is `(u - k)⁺` (upstream
`TauCeti.W1p.value_posPartAboveOfMemLp_ae`). -/
theorem w1p_value_posPartAboveOfMemLp_ae (hp : p ≠ ⊤) (k : ℝ) (u : W1p mu Omega p)
    (hmem : MemLp (fun x => max (TauCeti.W1p.value u x - k) 0) p (mu.restrict Omega)) :
    ⇑(TauCeti.W1p.value (w1p_posPartAboveOfMemLp hp k u hmem)) =ᵐ[mu.restrict Omega]
      fun x => max (TauCeti.W1p.value u x - k) 0 :=
  TauCeti.W1p.value_posPartAboveOfMemLp_ae hp k u hmem

/-- The gradient of `posPartAboveOfMemLp` is `1_{u > k} ∇u` (upstream
`TauCeti.W1p.gradient_posPartAboveOfMemLp_ae`). -/
theorem w1p_gradient_posPartAboveOfMemLp_ae (hp : p ≠ ⊤) (k : ℝ) (u : W1p mu Omega p)
    (hmem : MemLp (fun x => max (TauCeti.W1p.value u x - k) 0) p (mu.restrict Omega)) :
    ⇑(TauCeti.W1p.gradient (w1p_posPartAboveOfMemLp hp k u hmem)) =ᵐ[mu.restrict Omega]
      {x | k < TauCeti.W1p.value u x}.indicator ⇑(TauCeti.W1p.gradient u) :=
  TauCeti.W1p.gradient_posPartAboveOfMemLp_ae hp k u hmem

/-- `(u - k)⁺` as an element of `W^{1,p}(Ω)`, for `0 ≤ k` and `p < ∞` (upstream
`TauCeti.W1p.posPartAbove`). -/
abbrev w1p_posPartAbove (hp : p ≠ ⊤) {k : ℝ} (hk : 0 ≤ k) (u : W1p mu Omega p) :
    W1p mu Omega p :=
  TauCeti.W1p.posPartAbove hp hk u

/-- The value of `(u - k)⁺` is `max (u - k) 0` almost everywhere (upstream
`TauCeti.W1p.value_posPartAbove_ae`). -/
theorem w1p_value_posPartAbove_ae (hp : p ≠ ⊤) {k : ℝ} (hk : 0 ≤ k)
    (u : W1p mu Omega p) :
    ⇑(TauCeti.W1p.value (w1p_posPartAbove hp hk u)) =ᵐ[mu.restrict Omega]
      fun x => max (TauCeti.W1p.value u x - k) 0 :=
  TauCeti.W1p.value_posPartAbove_ae hp hk u

/-- The weak gradient of `(u - k)⁺` is `1_{u > k} ∇u` almost everywhere (upstream
`TauCeti.W1p.gradient_posPartAbove_ae`). -/
theorem w1p_gradient_posPartAbove_ae (hp : p ≠ ⊤) {k : ℝ} (hk : 0 ≤ k)
    (u : W1p mu Omega p) :
    ⇑(TauCeti.W1p.gradient (w1p_posPartAbove hp hk u)) =ᵐ[mu.restrict Omega]
      {x | k < TauCeti.W1p.value u x}.indicator ⇑(TauCeti.W1p.gradient u) :=
  TauCeti.W1p.gradient_posPartAbove_ae hp hk u

end

/-! ### Continuity of truncation and zero boundary values -/

section

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- Truncation `u ↦ (u - k)⁺` is continuous in the Sobolev norm (upstream
`TauCeti.W1p.continuous_posPartAbove`). -/
theorem w1p_continuous_posPartAbove (hp : p ≠ ⊤) {k : ℝ} (hk : 0 ≤ k) :
    Continuous (w1p_posPartAbove (mu := mu) (Omega := Omega) hp hk) :=
  TauCeti.W1p.continuous_posPartAbove hp hk

/-- `u ∈ W^{1,p}_0(Ω)` implies `(u - k)⁺ ∈ W^{1,p}_0(Ω)` for `k ≥ 0` (upstream
`TauCeti.W1p.posPartAbove_mem_w1p0Submodule`). -/
theorem w1p_posPartAbove_mem_w1p0Submodule (hp : p ≠ ⊤) {k : ℝ} (hk : 0 ≤ k)
    {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p) :
    w1p_posPartAbove hp hk u ∈ w1p0Submodule mu Omega p :=
  TauCeti.W1p.posPartAbove_mem_w1p0Submodule hp hk hu

/-- `(u - k)⁺ ∈ W^{1,p}_0(Ω)` implies `(u - l)⁺ ∈ W^{1,p}_0(Ω)` for `l ≥ k ≥ 0` (upstream
`TauCeti.W1p.posPartAbove_mem_w1p0Submodule_of_le`). -/
theorem w1p_posPartAbove_mem_w1p0Submodule_of_le (hp : p ≠ ⊤) {k l : ℝ} (hk : 0 ≤ k)
    (hkl : k ≤ l) {u : W1p mu Omega p}
    (hu : w1p_posPartAbove hp hk u ∈ w1p0Submodule mu Omega p) :
    w1p_posPartAbove hp (hk.trans hkl) u ∈ w1p0Submodule mu Omega p :=
  TauCeti.W1p.posPartAbove_mem_w1p0Submodule_of_le hp hk hkl hu

end

/-! ### Restriction -/

section

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]
  {U V : Opens E} {S : Set E}

/-- Restriction `W^{1,p}(Ω) →L[ℝ] W^{1,p}(U)` to a smaller open set (upstream
`TauCeti.W1p.restrictL`). -/
abbrev w1p_restrictL (hU : U ≤ Omega) : W1p mu Omega p →L[ℝ] W1p mu U p :=
  TauCeti.W1p.restrictL hU

/-- The value of the restriction is the restriction of the value (upstream
`TauCeti.W1p.value_restrictL_ae`). -/
theorem w1p_value_restrictL_ae (hU : U ≤ Omega) (u : W1p mu Omega p) :
    TauCeti.W1p.value (w1p_restrictL hU u) =ᵐ[mu.restrict U] TauCeti.W1p.value u :=
  TauCeti.W1p.value_restrictL_ae hU u

/-- The gradient of the restriction is the restriction of the gradient (upstream
`TauCeti.W1p.gradient_restrictL_ae`). -/
theorem w1p_gradient_restrictL_ae (hU : U ≤ Omega) (u : W1p mu Omega p) :
    TauCeti.W1p.gradient (w1p_restrictL hU u) =ᵐ[mu.restrict U] TauCeti.W1p.gradient u :=
  TauCeti.W1p.gradient_restrictL_ae hU u

/-- Restriction does not increase the Sobolev norm (upstream
`TauCeti.W1p.norm_restrictL_le`). -/
theorem w1p_norm_restrictL_le (hU : U ≤ Omega) (u : W1p mu Omega p) :
    ‖w1p_restrictL hU u‖ ≤ ‖u‖ :=
  TauCeti.W1p.norm_restrictL_le hU u

end

/-! ### Extension by zero -/

section

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]
  {Omega' : Opens E}

/-- Extension by zero `W^{1,p}_0(Ω) →L[ℝ] W^{1,p}_0(Ω')` for `Ω ≤ Ω'` (upstream
`TauCeti.W1p0.extendByZeroL`). -/
abbrev w1p0_extendByZeroL (hsub : Omega ≤ Omega') :
    W1p0 mu Omega p →L[ℝ] W1p0 mu Omega' p :=
  TauCeti.W1p0.extendByZeroL hsub

/-- The extension by zero of a `W^{1,p}_0(Ω)` function vanishes almost everywhere off `Ω`
(upstream `TauCeti.W1p0.value_extendByZeroL_ae_eq_zero_compl`). -/
theorem w1p0_value_extendByZeroL_ae_eq_zero_compl (u : W1p0 mu Omega p) :
    ∀ᵐ x ∂mu, x ∉ (Omega : Set E) →
      TauCeti.W1p.value (w1p0_extendByZeroL le_top u : W1p mu ⊤ p) x = 0 :=
  TauCeti.W1p0.value_extendByZeroL_ae_eq_zero_compl u

/-- The zero extension of value and gradient of a `W_0^{1,p}(Ω)` function is a weak gradient
pair on `Ω'` (upstream `TauCeti.W1p0.hasWeakFDerivOn_indicator`). -/
theorem w1p0_hasWeakFDerivOn_indicator (hsub : Omega ≤ Omega')
    (u : W1p0 mu Omega p) :
    TauCeti.HasWeakFDerivOn mu Omega'
      ((Omega : Set E).indicator (TauCeti.W1p.value (u : W1p mu Omega p) : E → ℝ))
      fun x => innerSL ℝ
        ((Omega : Set E).indicator (TauCeti.W1p.gradient (u : W1p mu Omega p) : E → E) x) :=
  TauCeti.W1p0.hasWeakFDerivOn_indicator hsub u

end

/-! ### Multiplication by smooth cut-offs -/

section

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]
  {psi : E → ℝ} {M : ℝ} {K : Set E}

/-- Multiplication of `u ∈ W^{1,p}(Ω)` by a smooth function with bounded value and gradient
on `Ω` (upstream `TauCeti.W1p.contDiffSMul`). -/
abbrev w1p_contDiffSMul (psi : E → ℝ) (hpsi : ContDiff ℝ ∞ psi) {M : ℝ}
    (hM : 0 ≤ M) (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M)
    (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M) (u : W1p mu Omega p) :
    W1p mu Omega p :=
  TauCeti.W1p.contDiffSMul psi hpsi hM hpsiM hgradM u

/-- The value of `ψ u` is `ψ u` almost everywhere (upstream
`TauCeti.W1p.value_contDiffSMul_ae`). -/
theorem w1p_value_contDiffSMul_ae (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      TauCeti.W1p.value (w1p_contDiffSMul psi hpsi hM hpsiM hgradM u) x
        = psi x • TauCeti.W1p.value u x :=
  TauCeti.W1p.value_contDiffSMul_ae hpsi hM hpsiM hgradM u

/-- The gradient of `ψ u` is `ψ ∇u + u ∇ψ` almost everywhere (upstream
`TauCeti.W1p.gradient_contDiffSMul_ae`). -/
theorem w1p_gradient_contDiffSMul_ae (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      TauCeti.W1p.gradient (w1p_contDiffSMul psi hpsi hM hpsiM hgradM u) x
        = psi x • TauCeti.W1p.gradient u x + TauCeti.W1p.value u x • ∇ psi x :=
  TauCeti.W1p.gradient_contDiffSMul_ae hpsi hM hpsiM hgradM u

/-- `u ∈ W_0^{1,p}(Ω)` implies `ψ u ∈ W_0^{1,p}(Ω)` (upstream
`TauCeti.W1p.contDiffSMul_mem_w1p0Submodule`). -/
theorem w1p_contDiffSMul_mem_w1p0Submodule (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p) :
    w1p_contDiffSMul psi hpsi hM hpsiM hgradM u ∈ w1p0Submodule mu Omega p :=
  TauCeti.W1p.contDiffSMul_mem_w1p0Submodule hpsi hM hpsiM hgradM hu

/-- A compactly supported smooth cut-off times any `u ∈ W^{1,p}(Ω)` lies in `W_0^{1,p}(Ω)`
(upstream `TauCeti.W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport`). -/
theorem w1p_contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (hp : p ≠ (⊤ : ℝ≥0∞))
    {psi : E → ℝ}
    (hpsi : ContDiff ℝ ∞ psi) {M : ℝ} (hM : 0 ≤ M) (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M)
    (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M) (hcpt : HasCompactSupport psi)
    (hts : tsupport psi ⊆ (Omega : Set E)) (u : W1p mu Omega p) :
    w1p_contDiffSMul psi hpsi hM hpsiM hgradM u ∈ w1p0Submodule mu Omega p :=
  TauCeti.W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport hp hpsi hM hpsiM hgradM hcpt hts u

/-- A whole-space `W^{1,p}` function cut off inside `Ω` restricts to `W_0^{1,p}(Ω)`
(upstream `TauCeti.W1p.restrictL_contDiffSMul_mem_w1p0Submodule`). -/
theorem w1p_restrictL_contDiffSMul_mem_w1p0Submodule (hp : p ≠ (⊤ : ℝ≥0∞)) {psi : E → ℝ}
    (hpsi : ContDiff ℝ ∞ psi) {M : ℝ} (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ (⊤ : Opens E), |psi x| ≤ M) (hgradM : ∀ x ∈ (⊤ : Opens E), ‖∇ psi x‖ ≤ M)
    (hts : tsupport psi ⊆ (Omega : Set E)) (w : W1p mu ⊤ p) :
    w1p_restrictL le_top (w1p_contDiffSMul psi hpsi hM hpsiM hgradM w) ∈
      w1p0Submodule mu Omega p :=
  TauCeti.W1p.restrictL_contDiffSMul_mem_w1p0Submodule hp hpsi hM hpsiM hgradM hts w

/-- A `W^{1,p}(Ω)` function vanishing off a compact subset of `Ω` lies in `W_0^{1,p}(Ω)`
(upstream `TauCeti.W1p.mem_w1p0Submodule_of_isCompact`). -/
theorem w1p_mem_w1p0Submodule_of_isCompact (hp : p ≠ (⊤ : ℝ≥0∞)) {u : W1p mu Omega p}
    (hK : IsCompact K) (hKO : K ⊆ (Omega : Set E))
    (hu : ∀ᵐ x ∂mu.restrict (Omega : Set E), x ∉ K → TauCeti.W1p.value u x = 0) :
    u ∈ w1p0Submodule mu Omega p :=
  TauCeti.W1p.mem_w1p0Submodule_of_isCompact hp hK hKO hu

/-- `W^{1,p}_0` of the whole space is all of `W^{1,p}`, for `p < ∞` (upstream
`TauCeti.W1p.mem_w1p0Submodule_top`). -/
theorem w1p_mem_w1p0Submodule_top (hp : p ≠ ⊤) (u : W1p mu ⊤ p) :
    u ∈ w1p0Submodule mu ⊤ p :=
  TauCeti.W1p.mem_w1p0Submodule_top hp u

/-- On a bounded `Ω`, a `W^{1,p}` function with a representative continuous on the closure
and zero on the boundary lies in `W_0^{1,p}(Ω)` (upstream
`TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure`). -/
theorem w1p_mem_w1p0Submodule_of_continuousOn_closure (hp : p ≠ ⊤)
    (hb : Bornology.IsBounded (Omega : Set E)) {g : E → ℝ}
    (hg : ContinuousOn g (closure (Omega : Set E)))
    (hg0 : ∀ x ∈ frontier (Omega : Set E), g x = 0) {u : W1p mu Omega p}
    (hu : TauCeti.W1p.value u =ᵐ[mu.restrict Omega] g) : u ∈ w1p0Submodule mu Omega p :=
  TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure hp hb hg hg0 hu

end

/-! ### Localization -/

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ψ : E → ℝ} {M : ℝ}

/-- Cut-off localization `W^{1,p}(U) →L[ℝ] W^{1,p}(Ω)`: multiply by `ψ` and extend by zero
(upstream `TauCeti.W1p.localizeL`). -/
abbrev w1p_localizeL (hU : U ≤ Ω) (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ U, |ψ x| ≤ M) (hgM : ∀ x ∈ U, ‖∇ ψ x‖ ≤ M)
    (hs : (Ω : Set E) ∩ tsupport ψ ⊆ U) : W1p μ U p →L[ℝ] W1p μ Ω p :=
  TauCeti.W1p.localizeL hU ψ hψ hM hψM hgM hs

/-- The value of the localization is `ψ u` on `U` and `0` elsewhere (upstream
`TauCeti.W1p.value_localizeL_ae`). -/
theorem w1p_value_localizeL_ae (hU : U ≤ Ω) (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ U, |ψ x| ≤ M) (hgM : ∀ x ∈ U, ‖∇ ψ x‖ ≤ M)
    (hs : (Ω : Set E) ∩ tsupport ψ ⊆ U) (u : W1p μ U p) :
    TauCeti.W1p.value (w1p_localizeL hU ψ hψ hM hψM hgM hs u) =ᵐ[μ.restrict Ω]
      (U : Set E).indicator (fun x => ψ x • TauCeti.W1p.value u x) :=
  TauCeti.W1p.value_localizeL_ae hU hψ hM hψM hgM hs u

/-- The gradient of the localization is `ψ ∇u + u ∇ψ` on `U` and `0` elsewhere (upstream
`TauCeti.W1p.gradient_localizeL_ae`). -/
theorem w1p_gradient_localizeL_ae (hU : U ≤ Ω) (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ U, |ψ x| ≤ M) (hgM : ∀ x ∈ U, ‖∇ ψ x‖ ≤ M)
    (hs : (Ω : Set E) ∩ tsupport ψ ⊆ U) (u : W1p μ U p) :
    TauCeti.W1p.gradient (w1p_localizeL hU ψ hψ hM hψM hgM hs u) =ᵐ[μ.restrict Ω]
      (U : Set E).indicator
        (fun x => ψ x • TauCeti.W1p.gradient u x + TauCeti.W1p.value u x • ∇ ψ x) :=
  TauCeti.W1p.gradient_localizeL_ae hU hψ hM hψM hgM hs u

end

/-! ### The half-space and the region above a graph -/

section

variable {E : Type*} [NormedAddCommGroup E]

/-- The open half-space `{x | a < x.fst}` of the Euclidean product `ℝ × E` (upstream
`TauCeti.normalHalfSpace`). -/
abbrev normalHalfSpace (a : ℝ) : Opens (WithLp 2 (ℝ × E)) :=
  TauCeti.normalHalfSpace a

/-- Membership in the half-space (upstream `TauCeti.mem_normalHalfSpace`). -/
theorem mem_normalHalfSpace (a : ℝ) (x : WithLp 2 (ℝ × E)) :
    x ∈ normalHalfSpace (E := E) a ↔ a < (WithLp.ofLp x).1 :=
  TauCeti.mem_normalHalfSpace a x

/-- The open region `{x | φ x.snd < x.fst}` above the graph of a continuous `φ` (upstream
`TauCeti.normalEpigraph`). -/
abbrev normalEpigraph (φ : C(E, ℝ)) : Opens (WithLp 2 (ℝ × E)) :=
  TauCeti.normalEpigraph φ

/-- Membership in the region above a graph (upstream `TauCeti.mem_normalEpigraph`). -/
theorem mem_normalEpigraph (φ : C(E, ℝ)) (x : WithLp 2 (ℝ × E)) :
    x ∈ normalEpigraph φ ↔ φ x.snd < x.fst :=
  TauCeti.mem_normalEpigraph φ x

/-- The region above the graph of `0` is the half-space `{0 < t}` (upstream
`TauCeti.normalEpigraph_zero`). -/
theorem normalEpigraph_zero : normalEpigraph (0 : C(E, ℝ)) = normalHalfSpace 0 :=
  TauCeti.normalEpigraph_zero

end

/-! ### Flat traces on hyperplanes -/

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ENNReal} [Fact (1 ≤ p)]

/-- The `L²` trace `W^{1,2}(ℝ × E) →L[ℝ] L²(E)` on the hyperplane `{a} × E` (upstream
`TauCeti.W1p.hyperplaneTrace`). -/
abbrev w1p_hyperplaneTrace (a : ℝ) :
    W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  TauCeti.W1p.hyperplaneTrace a

/-- The `L²` hyperplane trace has norm at most `1` (upstream
`TauCeti.W1p.norm_hyperplaneTrace_le`). -/
theorem w1p_norm_hyperplaneTrace_le (a : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2) :
    ‖w1p_hyperplaneTrace a u‖ ≤ ‖u‖ :=
  TauCeti.W1p.norm_hyperplaneTrace_le a u

end

/-! ### The trace and extension on a half-space -/

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ENNReal} [Fact (1 ≤ p)]

/-- Even reflection extension `W^{1,p}(H) →L[ℝ] W^{1,p}(ℝ × E)` from the half-space `H`, `1
≤ p ≤ ∞` (upstream `TauCeti.W1p.extendByReflectionL`). -/
abbrev w1p_extendByReflectionL (a : ℝ) :
    W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p →L[ℝ]
      W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p :=
  TauCeti.W1p.extendByReflectionL a

/-- Restriction to the half-space is a left inverse of the reflection extension (upstream
`TauCeti.W1p.restrictL_extendByReflectionL`). -/
theorem w1p_restrictL_extendByReflectionL (a : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p) :
    w1p_restrictL (show normalHalfSpace (E := E) a ≤ ⊤ from le_top)
      (w1p_extendByReflectionL a u) = u :=
  TauCeti.W1p.restrictL_extendByReflectionL a u

/-- The reflection extension has norm at most `2` (upstream
`TauCeti.W1p.norm_extendByReflectionL_le`). -/
theorem w1p_norm_extendByReflectionL_le (a : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p) :
    ‖w1p_extendByReflectionL a u‖ ≤ 2 * ‖u‖ :=
  TauCeti.W1p.norm_extendByReflectionL_le a u

/-- The `L²` trace `W^{1,2}(H) →L[ℝ] L²(E)` on the boundary hyperplane of the half-space `H`
(upstream `TauCeti.W1p.halfSpaceTrace`). -/
abbrev w1p_halfSpaceTrace (a : ℝ) :
    W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) 2 →L[ℝ]
      Lp ℝ 2 (volume : Measure E) :=
  TauCeti.W1p.halfSpaceTrace a

/-- The `L²` half-space trace has norm at most `1` (upstream
`TauCeti.W1p.norm_halfSpaceTrace_le`). -/
theorem w1p_norm_halfSpaceTrace_le (a : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) 2) :
    ‖w1p_halfSpaceTrace a u‖ ≤ ‖u‖ :=
  TauCeti.W1p.norm_halfSpaceTrace_le a u

/-- The half-space trace of a restriction is the hyperplane trace (upstream
`TauCeti.W1p.halfSpaceTrace_restrictL`). -/
theorem w1p_halfSpaceTrace_restrictL (a : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2) :
    w1p_halfSpaceTrace a (w1p_restrictL (show normalHalfSpace (E := E) a ≤ ⊤ from le_top) u) =
      w1p_hyperplaneTrace a u :=
  TauCeti.W1p.halfSpaceTrace_restrictL a u

/-- `W_0^{1,2}(H)` functions have zero half-space trace (upstream
`TauCeti.W1p.halfSpaceTrace_eq_zero_of_w1p0`). -/
theorem w1p_halfSpaceTrace_eq_zero_of_w1p0 (a : ℝ)
    (u : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) 2) :
    w1p_halfSpaceTrace a (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) 2) =
      0 :=
  TauCeti.W1p.halfSpaceTrace_eq_zero_of_w1p0 a u

/-- The `L¹` trace `W^{1,1}(H) →L[ℝ] L¹(E)` on the boundary hyperplane of the half-space `H`
(upstream `TauCeti.W1p.halfSpaceTraceOne`). -/
abbrev w1p_halfSpaceTraceOne (a : ℝ) :
    W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) 1 →L[ℝ]
      Lp ℝ 1 (volume : Measure E) :=
  TauCeti.W1p.halfSpaceTraceOne a

/-- The `L¹` half-space trace has norm at most `2` (upstream
`TauCeti.W1p.norm_halfSpaceTraceOne_le`). -/
theorem w1p_norm_halfSpaceTraceOne_le (a : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) 1) :
    ‖w1p_halfSpaceTraceOne a u‖ ≤ 2 * ‖u‖ :=
  TauCeti.W1p.norm_halfSpaceTraceOne_le a u

/-- A whole-space function vanishing off the half-space restricts to `W_0^{1,p}(H)`
(upstream `TauCeti.W1p.restrictL_mem_w1p0Submodule_normalHalfSpace`). -/
theorem w1p_restrictL_mem_w1p0Submodule_normalHalfSpace (hp : p ≠ (⊤ : ℝ≥0∞)) (a : ℝ)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p)
    (hw : ∀ᵐ x ∂volume, x ∉ normalHalfSpace (E := E) a → TauCeti.W1p.value w x = 0) :
    w1p_restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤) w ∈
      w1p0Submodule volume (normalHalfSpace (E := E) a) p :=
  TauCeti.W1p.restrictL_mem_w1p0Submodule_normalHalfSpace hp a w hw

/-- `u ∈ W_0^{1,p}(H)` iff its zero extension lies in `W^{1,p}(ℝ × E)`, for `p < ∞`
(upstream `TauCeti.W1p.mem_w1p0Submodule_normalHalfSpace_iff`). -/
theorem w1p_mem_w1p0Submodule_normalHalfSpace_iff (hp : p ≠ (⊤ : ℝ≥0∞)) (a : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p) :
    u ∈ w1p0Submodule volume (normalHalfSpace (E := E) a) p ↔
      TauCeti.Sobolev1JetLp.extendByZeroₗᵢ (le_top : normalHalfSpace (E := E) a ≤ ⊤)
        (u : TauCeti.Sobolev1JetLp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p) ∈
          TauCeti.w1pSubmodule volume ⊤ p :=
  TauCeti.W1p.mem_w1p0Submodule_normalHalfSpace_iff hp a u

/-- The kernel of the `L²` half-space trace is `W_0^{1,2}(H)` (upstream
`TauCeti.W1p.ker_halfSpaceTrace`). -/
theorem w1p_ker_halfSpaceTrace (a : ℝ) :
    LinearMap.ker (w1p_halfSpaceTrace (E := E) a).toLinearMap =
      (w1p0Submodule volume (normalHalfSpace (E := E) a) 2).toSubmodule :=
  TauCeti.W1p.ker_halfSpaceTrace a

/-- The kernel of the `L¹` half-space trace is `W_0^{1,1}(H)` (upstream
`TauCeti.W1p.ker_halfSpaceTraceOne`). -/
theorem w1p_ker_halfSpaceTraceOne (a : ℝ) :
    LinearMap.ker (w1p_halfSpaceTraceOne (E := E) a).toLinearMap =
      (w1p0Submodule volume (normalHalfSpace (E := E) a) 1).toSubmodule :=
  TauCeti.W1p.ker_halfSpaceTraceOne a

/-- Gauss–Green formula on the half-space for `W^{1,2}(H)`, with the `L²` trace as boundary
term (upstream `TauCeti.W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient`). -/
theorem w1p_setIntegral_fderiv_mul_value_add_mul_inner_gradient (a : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) 2)
    {χ : WithLp 2 (ℝ × E) → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (v : WithLp 2 (ℝ × E)) :
    ∫ x in normalHalfSpace (E := E) a,
        (fderiv ℝ χ x v * TauCeti.W1p.value u x + χ x * ⟪v, TauCeti.W1p.gradient u x⟫_ℝ) =
      -(v.fst * ∫ y : E, w1p_halfSpaceTrace a u y * χ (WithLp.toLp 2 (a, y))) :=
  TauCeti.W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient a u hχ hχc v

end

/-! ### Traces and cut-offs -/

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ENNReal} [Fact (1 ≤ p)]
  {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ}

/-- The half-space trace of `ψ u` is the boundary restriction of `ψ` times the trace of `u`
(upstream `TauCeti.W1p.halfSpaceTrace_contDiffSMul_ae`). -/
theorem w1p_halfSpaceTrace_contDiffSMul_ae (a : ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x, |ψ x| ≤ M) (hgradM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) 2) :
    ∀ᵐ y ∂(volume : Measure E),
      w1p_halfSpaceTrace a
          (w1p_contDiffSMul ψ hψ ((abs_nonneg _).trans (hψM 0))
            (fun x _ => hψM x) (fun x _ => hgradM x) u) y =
        ψ (WithLp.toLp 2 (a, y)) * w1p_halfSpaceTrace a u y :=
  TauCeti.W1p.halfSpaceTrace_contDiffSMul_ae a hψ hψM hgradM u

/-- Two half-space functions equal where a cut-off is nonzero have equal traces where it is
nonzero on the boundary (upstream
`TauCeti.W1p.halfSpaceTrace_ae_eq_on_of_value_ae_eq_on`). -/
theorem w1p_halfSpaceTrace_ae_eq_on_of_value_ae_eq_on (a : ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x, |ψ x| ≤ M) (hgradM : ∀ x, ‖∇ ψ x‖ ≤ M)
    {u v : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) 2}
    (huv : ∀ᵐ x ∂volume.restrict (normalHalfSpace (E := E) a),
      ψ x ≠ 0 → TauCeti.W1p.value u x = TauCeti.W1p.value v x) :
    ∀ᵐ y ∂(volume : Measure E), ψ (WithLp.toLp 2 (a, y)) ≠ 0 →
      w1p_halfSpaceTrace a u y = w1p_halfSpaceTrace a v y :=
  TauCeti.W1p.halfSpaceTrace_ae_eq_on_of_value_ae_eq_on a hψ hψM hgradM huv

end

/-! ### Regions above a Lipschitz graph -/

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ENNReal} [Fact (1 ≤ p)]
  {φ : C(E, ℝ)} {K : ℝ≥0}

/-- Flattening: `W^{1,p}` of the region above a `K`-Lipschitz graph is isomorphic to
`W^{1,p}` of the half-space `{0 < t}` (upstream `TauCeti.W1p.normalEpigraphEquivL`). -/
abbrev w1p_normalEpigraphEquivL (hφ : LipschitzWith K φ) :
    W1p volume (normalEpigraph φ) p ≃L[ℝ] W1p volume (normalHalfSpace (E := E) 0) p :=
  TauCeti.W1p.normalEpigraphEquivL hφ

/-- The flattening has norm at most `1 + K` (upstream
`TauCeti.W1p.norm_normalEpigraphEquivL_le`). -/
theorem w1p_norm_normalEpigraphEquivL_le (hφ : LipschitzWith K φ)
    (u : W1p volume (normalEpigraph φ) p) :
    ‖w1p_normalEpigraphEquivL hφ u‖ ≤ (1 + K) * ‖u‖ :=
  TauCeti.W1p.norm_normalEpigraphEquivL_le hφ u

/-- Flattening preserves and reflects `W_0^{1,p}`, for `p < ∞` (upstream
`TauCeti.W1p.normalEpigraphEquivL_mem_w1p0Submodule_iff`). -/
theorem w1p_normalEpigraphEquivL_mem_w1p0Submodule_iff (hp : p ≠ ⊤) (hφ : LipschitzWith K φ)
    (u : W1p volume (normalEpigraph φ) p) :
    w1p_normalEpigraphEquivL hφ u ∈ w1p0Submodule volume (normalHalfSpace 0) p ↔
      u ∈ w1p0Submodule volume (normalEpigraph φ) p :=
  TauCeti.W1p.normalEpigraphEquivL_mem_w1p0Submodule_iff hp hφ u

/-- The `L²` trace `W^{1,2}` of the region above a `K`-Lipschitz graph `→L[ℝ] L²(E)`,
against Lebesgue measure on `E` through the parametrization `y ↦ (φ y, y)` (upstream
`TauCeti.W1p.normalEpigraphTrace`). -/
abbrev w1p_normalEpigraphTrace (hφ : LipschitzWith K φ) :
    W1p volume (normalEpigraph φ) 2 →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  TauCeti.W1p.normalEpigraphTrace hφ

/-- The graph trace has norm at most `1 + K` (upstream
`TauCeti.W1p.norm_normalEpigraphTrace_le`). -/
theorem w1p_norm_normalEpigraphTrace_le (hφ : LipschitzWith K φ)
    (u : W1p volume (normalEpigraph φ) 2) :
    ‖w1p_normalEpigraphTrace hφ u‖ ≤ (1 + K) * ‖u‖ :=
  TauCeti.W1p.norm_normalEpigraphTrace_le hφ u

/-- The kernel of the graph trace is `W_0^{1,2}` (upstream
`TauCeti.W1p.ker_normalEpigraphTrace`). -/
theorem w1p_ker_normalEpigraphTrace (hφ : LipschitzWith K φ) :
    LinearMap.ker (w1p_normalEpigraphTrace hφ).toLinearMap =
      (w1p0Submodule volume (normalEpigraph φ) 2).toSubmodule :=
  TauCeti.W1p.ker_normalEpigraphTrace hφ

/-- Reflection extension `W^{1,p}` of the region above a Lipschitz graph `→L[ℝ] W^{1,p}(ℝ ×
E)`, `1 ≤ p ≤ ∞` (upstream `TauCeti.W1p.normalEpigraphExtensionL`). -/
abbrev w1p_normalEpigraphExtensionL (hφ : LipschitzWith K φ) :
    W1p volume (normalEpigraph φ) p →L[ℝ]
      W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) p :=
  TauCeti.W1p.normalEpigraphExtensionL hφ

/-- Restriction is a left inverse of the graph extension (upstream
`TauCeti.W1p.restrictL_normalEpigraphExtensionL`). -/
theorem w1p_restrictL_normalEpigraphExtensionL (hφ : LipschitzWith K φ)
    (u : W1p volume (normalEpigraph φ) p) :
    w1p_restrictL (le_top : normalEpigraph φ ≤ ⊤)
      (w1p_normalEpigraphExtensionL hφ u) = u :=
  TauCeti.W1p.restrictL_normalEpigraphExtensionL hφ u

/-- The graph extension has norm at most `2 (1 + K)²` (upstream
`TauCeti.W1p.norm_normalEpigraphExtensionL_le`). -/
theorem w1p_norm_normalEpigraphExtensionL_le (hφ : LipschitzWith K φ)
    (u : W1p volume (normalEpigraph φ) p) :
    ‖w1p_normalEpigraphExtensionL hφ u‖ ≤ (2 * (1 + K) ^ 2) * ‖u‖ :=
  TauCeti.W1p.norm_normalEpigraphExtensionL_le hφ u

end

/-! ### Poincaré inequality with mean and De Giorgi's isoperimetric inequality -/

section

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]
  {S : Set E}

/-- Poincaré–Wirtinger inequality on `W^{1,p}` of a bounded convex open set, with the mean
over a subset `S` of positive measure (upstream
`TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex`). -/
theorem w1p_eLpNorm_value_sub_setAverage_le_of_convex (hp : p ≠ ⊤)
    (hconv : Convex ℝ (Omega : Set E)) (hb : Bornology.IsBounded (Omega : Set E))
    (hSm : NullMeasurableSet S mu) (hS : S ⊆ (Omega : Set E)) (hS0 : mu S ≠ 0)
    (u : W1p mu Omega p) :
    eLpNorm (fun x ↦ TauCeti.W1p.value u x - ⨍ y in S, TauCeti.W1p.value u y ∂mu) p
      (mu.restrict Omega) ≤
      ENNReal.ofReal (mu.real (ball 0 1) * diam (Omega : Set E) ^ (finrank ℝ E + 1) / mu.real S) *
        ‖TauCeti.W1p.gradient u‖ₑ :=
  TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex hp hconv hb hSm hS hS0 u

/-- `L¹` Poincaré–Wirtinger inequality on a ball contained in `Ω` (upstream
`TauCeti.W1p.setIntegral_abs_value_sub_setAverage_le_of_ball_subset`). -/
theorem w1p_setIntegral_abs_value_sub_setAverage_le_of_ball_subset {c : E} {R : ℝ} (hR : 0 < R)
    (hball : ball c R ⊆ (Omega : Set E)) (u : W1p mu Omega p) :
    ∫ x in ball c R, |TauCeti.W1p.value u x - ⨍ y in ball c R, TauCeti.W1p.value u y ∂mu| ∂mu ≤
      2 ^ (finrank ℝ E + 1) * R * ∫ x in ball c R, ‖TauCeti.W1p.gradient u x‖ ∂mu :=
  TauCeti.W1p.setIntegral_abs_value_sub_setAverage_le_of_ball_subset hR hball u

/-- De Giorgi's isoperimetric inequality on a bounded convex open set (upstream
`TauCeti.W1p.sub_mul_measureReal_mul_measureReal_le_of_convex`). -/
theorem w1p_sub_mul_measureReal_mul_measureReal_le_of_convex
    (hconv : Convex ℝ (Omega : Set E)) (hb : Bornology.IsBounded (Omega : Set E))
    (u : W1p mu Omega p) {k l : ℝ} (hkl : k < l) :
    (l - k) * (mu.restrict Omega).real {x | l ≤ TauCeti.W1p.value u x} *
        (mu.restrict Omega).real {x | TauCeti.W1p.value u x ≤ k} ≤
      mu.real (ball 0 1) * diam (Omega : Set E) ^ (finrank ℝ E + 1) *
        ∫ x in {x | k < TauCeti.W1p.value u x ∧ TauCeti.W1p.value u x < l}, ‖TauCeti.W1p.gradient u
          x‖
          ∂mu.restrict Omega :=
  TauCeti.W1p.sub_mul_measureReal_mul_measureReal_le_of_convex hconv hb u hkl

/-- De Giorgi's isoperimetric inequality on a ball contained in `Ω` (upstream
`TauCeti.W1p.sub_mul_measureReal_mul_measureReal_le_of_ball_subset`). -/
theorem w1p_sub_mul_measureReal_mul_measureReal_le_of_ball_subset {c : E} {R : ℝ}
    (hR : 0 ≤ R) (hball : ball c R ⊆ (Omega : Set E)) (u : W1p mu Omega p)
    {k l : ℝ} (hkl : k < l) :
    (l - k) * (mu.restrict (ball c R)).real {x | l ≤ TauCeti.W1p.value u x} *
        (mu.restrict (ball c R)).real {x | TauCeti.W1p.value u x ≤ k} ≤
      mu.real (ball 0 1) * (2 * R) ^ (finrank ℝ E + 1) *
        ∫ x in {x | k < TauCeti.W1p.value u x ∧ TauCeti.W1p.value u x < l}, ‖TauCeti.W1p.gradient u
          x‖
          ∂mu.restrict (ball c R) :=
  TauCeti.W1p.sub_mul_measureReal_mul_measureReal_le_of_ball_subset hR hball u hkl

/-- Squared form of De Giorgi's isoperimetric inequality for `u ∈ W^{1,2}(Ω)`, with the
energy of `(u - k)⁺` (upstream
`TauCeti.W1p.sq_sub_mul_measureReal_mul_measureReal_le_of_ball_subset`). -/
theorem w1p_sq_sub_mul_measureReal_mul_measureReal_le_of_ball_subset {c : E} {R : ℝ}
    (hR : 0 ≤ R) (hball : ball c R ⊆ (Omega : Set E)) (u : W1p mu Omega 2) {k l : ℝ}
    (hkl : k < l) (hwLp : MemLp (fun x => max (TauCeti.W1p.value u x - k) 0) 2 (mu.restrict Omega))
      :
    ((l - k) * (mu.restrict (ball c R)).real {x | l ≤ TauCeti.W1p.value u x} *
        (mu.restrict (ball c R)).real {x | TauCeti.W1p.value u x ≤ k}) ^ 2 ≤
      (mu.real (ball 0 1) * (2 * R) ^ (finrank ℝ E + 1)) ^ 2 *
        (mu.restrict (ball c R)).real {x | k < TauCeti.W1p.value u x ∧ TauCeti.W1p.value u x < l} *
        ∫ x in ball c R,
          ‖TauCeti.W1p.gradient (w1p_posPartAboveOfMemLp (by norm_num) k u hwLp) x‖ ^ 2 ∂mu :=
  TauCeti.W1p.sq_sub_mul_measureReal_mul_measureReal_le_of_ball_subset hR hball u hkl hwLp

end

/-! ### Hölder continuity: interior Morrey estimate and Dirichlet growth -/

section

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- A Sobolev function agrees almost everywhere with its precise representative (upstream
`TauCeti.W1p.ae_eq_preciseRepresentative`). -/
theorem w1p_ae_eq_preciseRepresentative (u : W1p mu Omega p) :
    TauCeti.W1p.value u =ᵐ[mu.restrict Omega] TauCeti.MeasureTheory.preciseRepresentative mu
      (TauCeti.W1p.value u) :=
  TauCeti.W1p.ae_eq_preciseRepresentative u

/-- For `p > n` the precise representative is continuous on `Ω` (upstream
`TauCeti.W1p.continuousOn_preciseRepresentative`). -/
theorem w1p_continuousOn_preciseRepresentative (hp : (finrank ℝ E : ℝ≥0∞) < p)
    {Omega : Opens E} (u : W1p mu Omega p) :
    ContinuousOn (TauCeti.MeasureTheory.preciseRepresentative mu (TauCeti.W1p.value u)) Omega :=
  TauCeti.W1p.continuousOn_preciseRepresentative hp u

/-- For `p > n` the precise representative is `(1 - n/p)`-Hölder on every compact subset of
`Ω` (upstream `TauCeti.W1p.exists_holderOnWith_preciseRepresentative_of_isCompact`). -/
theorem w1p_exists_holderOnWith_preciseRepresentative_of_isCompact
    (hp : (finrank ℝ E : ℝ≥0∞) < p) {Omega : Opens E} (u : W1p mu Omega p) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ (Omega : Set E)) :
    ∃ C : ℝ≥0, HolderOnWith C ((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal
      (TauCeti.MeasureTheory.preciseRepresentative mu (TauCeti.W1p.value u)) K :=
  TauCeti.W1p.exists_holderOnWith_preciseRepresentative_of_isCompact hp u hK hKΩ

/-- A `W^{1,∞}(Ω)` function is Lipschitz on every compact subset of `Ω` (upstream
`TauCeti.W1p.exists_lipschitzOnWith_preciseRepresentative_of_isCompact`). -/
theorem w1p_exists_lipschitzOnWith_preciseRepresentative_of_isCompact {Omega : Opens E}
    (u : W1p mu Omega ⊤) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ (Omega : Set E)) :
    ∃ C : ℝ≥0, LipschitzOnWith C
      (TauCeti.MeasureTheory.preciseRepresentative mu (TauCeti.W1p.value u)) K :=
  TauCeti.W1p.exists_lipschitzOnWith_preciseRepresentative_of_isCompact u hK hKΩ

/-- Morrey's Dirichlet growth estimate between two points (upstream
`TauCeti.W1p.dist_preciseRepresentative_le_of_setIntegral_norm_gradient_le`). -/
theorem w1p_dist_preciseRepresentative_le_of_setIntegral_norm_gradient_le {α M : ℝ}
    (hα : 0 < α) (u : W1p mu Omega p) {x y : E}
    (hxy : closedBall x (2 * dist x y) ⊆ (Omega : Set E))
    (hx : ∀ r, 0 < r → r ≤ 2 * dist x y →
      ∫ z in ball x r, ‖TauCeti.W1p.gradient u z‖ ∂mu ≤ M * r ^ ((finrank ℝ E : ℝ) - 1 + α))
    (hy : ∀ r, 0 < r → r ≤ dist x y →
      ∫ z in ball y r, ‖TauCeti.W1p.gradient u z‖ ∂mu ≤ M * r ^ ((finrank ℝ E : ℝ) - 1 + α)) :
    dist (TauCeti.MeasureTheory.preciseRepresentative mu (TauCeti.W1p.value u) x)
      (TauCeti.MeasureTheory.preciseRepresentative mu (TauCeti.W1p.value u) y) ≤
      2 * 2 ^ α * (2 ^ finrank ℝ E / (1 - 2 ^ (-α))) *
        (2 ^ (finrank ℝ E + 1) / mu.real (ball (0 : E) 1) * M * dist x y ^ α) :=
  TauCeti.W1p.dist_preciseRepresentative_le_of_setIntegral_norm_gradient_le hα u hxy hx hy

/-- Morrey's Dirichlet growth theorem on a subset of `Ω` (upstream
`TauCeti.W1p.holderOnWith_preciseRepresentative_of_setIntegral_norm_gradient_le`). -/
theorem w1p_holderOnWith_preciseRepresentative_of_setIntegral_norm_gradient_le {α : ℝ≥0}
    (hα : 0 < α) {M R : ℝ} (u : W1p mu Omega p) {K : Set E}
    (hKR : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ R) (hK : cthickening (2 * R) K ⊆ (Omega : Set E))
    (hgrowth : ∀ x ∈ K, ∀ r, 0 < r → r ≤ 2 * R →
      ∫ z in ball x r, ‖TauCeti.W1p.gradient u z‖ ∂mu ≤ M * r ^ ((finrank ℝ E : ℝ) - 1 + α)) :
    HolderOnWith (2 * 2 ^ (α : ℝ) * (2 ^ finrank ℝ E / (1 - 2 ^ (-(α : ℝ)))) *
        (2 ^ (finrank ℝ E + 1) / mu.real (ball (0 : E) 1) * M)).toNNReal α
      (TauCeti.MeasureTheory.preciseRepresentative mu (TauCeti.W1p.value u)) K :=
  TauCeti.W1p.holderOnWith_preciseRepresentative_of_setIntegral_norm_gradient_le hα u hKR hK hgrowth

end

/-! ### Measure-preserving Lipschitz changes of variables -/

section

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {ν : Measure E'} [ν.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Opens E} {V : Opens E'} {Φ : E → E'} {M : ℝ}

/-- Precomposition with a measure-preserving locally Lipschitz map `Φ : U → V` (upstream
`TauCeti.W1p.compMeasurePreservingL`). -/
abbrev w1p_compMeasurePreservingL (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) :
    W1p ν V p →L[ℝ] W1p μ U p :=
  TauCeti.W1p.compMeasurePreservingL hΦ hUV hΦl hM

/-- The value of `u ∘ Φ` is `u ∘ Φ` (upstream
`TauCeti.W1p.value_compMeasurePreservingL_ae`). -/
theorem w1p_value_compMeasurePreservingL_ae (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    TauCeti.W1p.value (w1p_compMeasurePreservingL hΦ hUV hΦl hM u) =ᵐ[μ.restrict U]
      fun x => TauCeti.W1p.value u (Φ x) :=
  TauCeti.W1p.value_compMeasurePreservingL_ae hΦ hUV hΦl hM u

/-- The gradient of `u ∘ Φ` is `(DΦ)* ∇u ∘ Φ` (upstream
`TauCeti.W1p.gradient_compMeasurePreservingL_ae`). -/
theorem w1p_gradient_compMeasurePreservingL_ae (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    TauCeti.W1p.gradient (w1p_compMeasurePreservingL hΦ hUV hΦl hM u) =ᵐ[μ.restrict U]
      fun x => ContinuousLinearMap.adjoint (fderiv ℝ Φ x) (TauCeti.W1p.gradient u (Φ x)) :=
  TauCeti.W1p.gradient_compMeasurePreservingL_ae hΦ hUV hΦl hM u

/-- For `p < ∞` and proper `Φ`, composition preserves `W_0^{1,p}` (upstream
`TauCeti.W1p.compMeasurePreservingL_mem_w1p0Submodule`). -/
theorem w1p_compMeasurePreservingL_mem_w1p0Submodule (hp : p ≠ ⊤) (hΦp : IsProperMap Φ)
    (hΦ : MeasurePreserving Φ μ ν) (hUV : (U : Set E) = Φ ⁻¹' V)
    (hΦl : LocallyLipschitzOn U Φ) (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) {u : W1p ν V p}
    (hu : u ∈ w1p0Submodule ν V p) :
    w1p_compMeasurePreservingL hΦ hUV hΦl hM u ∈ w1p0Submodule μ U p :=
  TauCeti.W1p.compMeasurePreservingL_mem_w1p0Submodule hp hΦp hΦ hUV hΦl hM hu

end

/-! ### Rellich–Kondrachov on `W_0^{1,p}` -/

section

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- Rellich–Kondrachov: the value map `W_0^{1,p}(Ω) → Lᵖ(Ω)` is compact for bounded `Ω` and
`p < ∞` (upstream `TauCeti.W1p0.isCompactOperator_valueL`). -/
theorem w1p0_isCompactOperator_valueL (hp : p ≠ ⊤)
    (hOmega : Bornology.IsBounded (Omega : Set E)) :
    IsCompactOperator (TauCeti.W1p0.valueL (mu := mu) (Omega := Omega) (p := p)) :=
  TauCeti.W1p0.isCompactOperator_valueL hp hOmega

end
/-! ### Bi-Lipschitz-type changes of variables -/

section

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {U V : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {L c : ℝ}

/-- Change of variables in `W^{1,p}`: precomposition with a map `Φ` that is differentiable and
injective on `U` into `V`, with `‖DΦ‖ ≤ L` and `c ≤ |det DΦ|` on `U` (upstream
`TauCeti.W1p.compL`). -/
abbrev w1p_compL (Φ : E → E) (hp : p ≠ ⊤) (hΦ : DifferentiableOn ℝ Φ U) (hinj : InjOn Φ U)
    (hmaps : MapsTo Φ U V) (hL : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ L) (hc : 0 < c)
    (hdet : ∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ Φ x).det|) : W1p mu V p →L[ℝ] W1p mu U p :=
  TauCeti.W1p.compL Φ hp hΦ hinj hmaps hL hc hdet

/-- The value of `u ∘ Φ` is `u ∘ Φ` (upstream `TauCeti.W1p.value_compL_ae`). -/
theorem w1p_value_compL_ae (Φ : E → E) (hp : p ≠ ⊤) (hΦ : DifferentiableOn ℝ Φ U)
    (hinj : InjOn Φ U) (hmaps : MapsTo Φ U V) (hL : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ L)
    (hc : 0 < c) (hdet : ∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ Φ x).det|) (u : W1p mu V p) :
    TauCeti.W1p.value (w1p_compL Φ hp hΦ hinj hmaps hL hc hdet u) =ᵐ[mu.restrict U]
      fun x => TauCeti.W1p.value u (Φ x) :=
  TauCeti.W1p.value_compL_ae Φ hp hΦ hinj hmaps hL hc hdet u

/-- The gradient of `u ∘ Φ` is `(DΦ)* ∇u ∘ Φ` (upstream `TauCeti.W1p.gradient_compL_ae`). -/
theorem w1p_gradient_compL_ae (Φ : E → E) (hp : p ≠ ⊤) (hΦ : DifferentiableOn ℝ Φ U)
    (hinj : InjOn Φ U) (hmaps : MapsTo Φ U V) (hL : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ L)
    (hc : 0 < c) (hdet : ∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ Φ x).det|) (u : W1p mu V p) :
    TauCeti.W1p.gradient (w1p_compL Φ hp hΦ hinj hmaps hL hc hdet u) =ᵐ[mu.restrict U]
      fun x => (fderiv ℝ Φ x).adjoint (TauCeti.W1p.gradient u (Φ x)) :=
  TauCeti.W1p.gradient_compL_ae Φ hp hΦ hinj hmaps hL hc hdet u

/-- The norm of the change-of-variables operator is at most `max 1 L * c⁻¹ ^ (1 / p)` (upstream
`TauCeti.W1p.opNorm_compL_le`). -/
theorem w1p_opNorm_compL_le (Φ : E → E) (hp : p ≠ ⊤) (hΦ : DifferentiableOn ℝ Φ U)
    (hinj : InjOn Φ U) (hmaps : MapsTo Φ U V) (hL : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ L)
    (hc : 0 < c) (hdet : ∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ Φ x).det|) :
    ‖(w1p_compL Φ hp hΦ hinj hmaps hL hc hdet : W1p mu V p →L[ℝ] W1p mu U p)‖ ≤
      max 1 L * c⁻¹ ^ (1 / p).toReal :=
  TauCeti.W1p.opNorm_compL_le Φ hp hΦ hinj hmaps hL hc hdet

end

/-! ### Second order: the distributional Laplacian -/

section

open InnerProductSpace Laplacian

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- The distributional Laplacian of a `W^{2,p}` function is the trace of its weak Hessian:
`∫ Δφ • u = ∫ φ • tr D²u` for every test function `φ` (upstream
`TauCeti.Wkp.integral_laplacian_smul_value_eq`). -/
theorem wkp_integral_laplacian_smul_value_eq (u : Wkp mu Omega p 2) (φ : 𝓓(Omega, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • TauCeti.Wkp.value 2 u x ∂mu =
      ∫ x, (φ : E → ℝ) x • LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 u x) ∂mu :=
  TauCeti.Wkp.integral_laplacian_smul_value_eq u φ

/-- Weak and strong solutions of `Δu = f` agree in `W^{2,p}(Ω)` (upstream
`TauCeti.Wkp.forall_integral_laplacian_smul_value_eq_iff`). -/
theorem wkp_forall_integral_laplacian_smul_value_eq_iff (u : Wkp mu Omega p 2) {f : E → ℝ}
    (hf : LocallyIntegrableOn f Omega mu) :
    (∀ φ : 𝓓(Omega, ℝ),
        ∫ x, Δ (φ : E → ℝ) x • TauCeti.Wkp.value 2 u x ∂mu = ∫ x, (φ : E → ℝ) x • f x ∂mu) ↔
      (fun x => LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 u x)) =ᵐ[mu.restrict Omega]
        f :=
  TauCeti.Wkp.forall_integral_laplacian_smul_value_eq_iff u hf

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {Ω : Opens E}

/-- The weak divergence is the trace of the weak derivative: if `g` has weak derivative `G` on `Ω`,
then `∫ ⟪∇φ, g⟫ = -∫ φ • tr G` for every test function `φ` (upstream
`TauCeti.HasWeakFDerivOn.integral_inner_gradient_eq_neg_integral_smul_trace`). -/
theorem hasWeakFDerivOn_integral_inner_gradient_eq_neg_integral_smul_trace
    [OpensMeasurableSpace E] {g : E → E} {G : E → E →L[ℝ] E}
    (h : TauCeti.HasWeakFDerivOn μ Ω g G) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, ⟪∇ (φ : E → ℝ) x, g x⟫_ℝ ∂μ =
      -∫ x, (φ : E → ℝ) x • LinearMap.trace ℝ E (G x) ∂μ :=
  TauCeti.HasWeakFDerivOn.integral_inner_gradient_eq_neg_integral_smul_trace h φ

end

end AnalysisBase.Sobolev
