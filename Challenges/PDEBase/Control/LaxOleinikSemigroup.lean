/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import PDEBase.Spec.Control.PeriodicTonelli
import PDEBase.Spec.Control.LaxOleinikSemigroup

/-!
# Challenge: properties of the Lax–Oleinik semigroup

Targets from `PDEBase.Control.LaxOleinikSemigroup`, for Lemma 7.4 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter-weakkam.tex`, lines 178–192),
together with the facts that `T_t⁻` maps continuous periodic functions to continuous periodic
functions and contracts the sup norm. Each statement is the proved one, with `sorry` for its
proof.
-/

open MeasureTheory Set Filter Topology Metric intervalIntegral
open scoped NNReal

noncomputable section

namespace PDEBase.Control

/-- At `t = 0`, `T_0⁻ u₀ = u₀`. -/
theorem laxOleinikSemigroup_zero {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    laxOleinikSemigroup L 0 u₀ x = u₀ x := by
  sorry

/-- **Periodicity of `T_t⁻ u₀`** (Tran, `chapter-weakkam.tex`, Definition 7.3, lines 161–168):
if `L` is periodic Tonelli and `u₀` is `ℤⁿ`-periodic, then `laxOleinikSemigroup L t u₀` is
`ℤⁿ`-periodic. -/
theorem laxOleinikSemigroup_isPeriodic {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_per : AnalysisBase.Domains.IsPeriodic u₀) (t : ℝ) :
    AnalysisBase.Domains.IsPeriodic (laxOleinikSemigroup L t u₀) := by
  sorry

/-- **Continuity of `x ↦ T_t⁻ u₀ x`** (Tran, `chapter-weakkam.tex`, Definition 7.3, lines 161–168):
for `t ≥ 0` and continuous `ℤⁿ`-periodic `u₀`, `laxOleinikSemigroup L t u₀` is continuous on
`ℝⁿ`. -/
theorem laxOleinikSemigroup_continuous {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_per : AnalysisBase.Domains.IsPeriodic u₀)
    {t : ℝ} (ht : 0 ≤ t) :
    Continuous (laxOleinikSemigroup L t u₀) := by
  sorry

/-- **Lemma 7.4 (semigroup property)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-weakkam.tex`, lines 178–182): for `t, s ≥ 0`, `T_{t+s}⁻ v = T_t⁻ (T_s⁻ v)`. -/
theorem laxOleinikSemigroup_add {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : EuclideanSpace ℝ (Fin n)) :
    laxOleinikSemigroup L (t + s) v x =
      laxOleinikSemigroup L t (laxOleinikSemigroup L s v) x := by
  sorry

/-- **Lemma 7.4 (monotonicity)** (Tran, `chapter-weakkam.tex`, lines 178–184):
if `v ≤ w`, then `T_t⁻ v ≤ T_t⁻ w` for all `t ≥ 0`. -/
theorem laxOleinikSemigroup_mono {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {v w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v)
    (_hw_cont : Continuous w) (_hw_per : AnalysisBase.Domains.IsPeriodic w)
    (hvw : ∀ y, v y ≤ w y) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    laxOleinikSemigroup L t v x ≤ laxOleinikSemigroup L t w x := by
  sorry

/-- **Lemma 7.4 (commutation with constants)** (Tran, `chapter-weakkam.tex`, lines 178–186):
`T_t⁻ (v + c) = T_t⁻ v + c` for all `t ≥ 0` and `c ∈ ℝ`. -/
theorem laxOleinikSemigroup_add_const {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v)
    (c : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    laxOleinikSemigroup L t (fun y => v y + c) x = laxOleinikSemigroup L t v x + c := by
  sorry

/-- **Sup-norm contraction** (consequence of monotonicity and commutation with constants in
Lemma 7.4, `chapter-weakkam.tex`, lines 184–186):
`sup_x |T_t⁻ v x - T_t⁻ w x| ≤ sup_y |v y - w y|` for all `t ≥ 0`. -/
theorem laxOleinikSemigroup_iSup_abs_sub_le {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {v w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v)
    (hw_cont : Continuous w) (hw_per : AnalysisBase.Domains.IsPeriodic w)
    {t : ℝ} (ht : 0 ≤ t) :
    (⨆ x : EuclideanSpace ℝ (Fin n),
        |laxOleinikSemigroup L t v x - laxOleinikSemigroup L t w x|) ≤
      ⨆ y : EuclideanSpace ℝ (Fin n), |v y - w y| := by
  sorry

/-- **Lemma 7.4 (uniform convergence as `t → 0⁺`)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-weakkam.tex`, lines 178–188):
for continuous `ℤⁿ`-periodic `v`, `T_t⁻ v → v` uniformly on `ℝⁿ` as `t → 0⁺`. -/
theorem laxOleinikSemigroup_tendstoUniformly_zero {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v) :
    TendstoUniformly (fun t => laxOleinikSemigroup L t v) v (𝓝[≥] (0 : ℝ)) := by
  sorry

/-- **Lemma 7.4 (uniform continuity in time)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-weakkam.tex`, lines 178–190):
for continuous `ℤⁿ`-periodic `v`, `t ↦ T_t⁻ v` is uniformly continuous on `[0, ∞)` in the
uniform norm. -/
theorem laxOleinikSemigroup_uniformContinuous_time {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v) :
    ∀ ε > 0, ∃ δ > 0, ∀ t₁ ∈ Set.Ici (0 : ℝ), ∀ t₂ ∈ Set.Ici (0 : ℝ),
      |t₁ - t₂| < δ →
        (⨆ x : EuclideanSpace ℝ (Fin n),
          |laxOleinikSemigroup L t₁ v x - laxOleinikSemigroup L t₂ v x|) ≤ ε := by
  sorry

end PDEBase.Control
