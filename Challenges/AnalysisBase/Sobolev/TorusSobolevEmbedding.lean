/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Torus

/-!
# Challenge: The Sobolev embedding on the torus

Target statements for `AnalysisBase.Sobolev.TorusSobolevEmbedding`:

* `AnalysisBase.Sobolev.torus_sobolev_mono_exponent`
* `AnalysisBase.Sobolev.torus_sobolev_embedding_subcritical`
* `AnalysisBase.Sobolev.torus_sobolev_embedding_subcritical_le`
* `AnalysisBase.Sobolev.torus_sobolev_embedding_ge_dim`
* `AnalysisBase.Sobolev.torus_sobolev_embedding_dim_one`

For `d ≥ 2` and `d ≤ p`, the critical and supercritical target covers every finite `r ≥ 1`,
and also `r = ∞` when `p > d`, the Morrey endpoint. The case `p = d`, `r = ∞` stays excluded.
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter Function Finset Topology
open scoped ENNReal NNReal ContDiff
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

/-- **Monotonicity of torus Sobolev spaces in the exponent.** For `1 ≤ q ≤ p ≤ ∞` on `𝕋ᵈ`, every
`u ∈ W^{1,p}(𝕋ᵈ)` defines an element `v ∈ W^{1,q}(𝕋ᵈ)` with `‖v‖ ≤ ‖u‖` and the same almost
everywhere value and coordinate weak derivatives. -/
theorem torus_sobolev_mono_exponent {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q ≤ p) (u : Torus.W1p d p) :
    ∃ v : Torus.W1p d q,
      ‖v‖ ≤ ‖u‖ ∧
        (Torus.value v : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] Torus.value u ∧
        ∀ i : Fin d,
          (Torus.gradient i v : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
            Torus.gradient i u := by
  sorry

/-- **Subcritical Sobolev embedding on the torus** (adapted to `𝕋ᵈ` from Brezis, Theorem 9.9 and
Corollary 9.10, pp. 278–281). Assume `1 ≤ p < d` (which forces `2 ≤ d` and `p < ∞`) and set
`p* = d * p / (d - p)`. There exists `C > 0`, depending only on `d` and `p`, such that every
`u ∈ W^{1,p}(𝕋ᵈ)` belongs to `L^{p*}(𝕋ᵈ)` with `‖u‖_{L^{p*}(𝕋ᵈ)} ≤ C ‖u‖_{W^{1,p}(𝕋ᵈ)}`. -/
theorem torus_sobolev_embedding_subcritical {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpd : p < d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : Torus.W1p d p,
        MemLp (Torus.value u) (d * p / (d - p)) (torusMeasure d) ∧
          eLpNorm (Torus.value u) (d * p / (d - p)) (torusMeasure d) ≤
            ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  sorry

/-- **Subcritical Sobolev embedding for all exponents `1 ≤ r ≤ p*`** (adapted to `𝕋ᵈ` from Brezis,
Corollary 9.10 and Corollary 9.14, pp. 281, 284). For `1 ≤ p < d` and `1 ≤ r ≤ p*`, there exists
`C > 0` (depending only on `d` and `p`) such that every `u ∈ W^{1,p}(𝕋ᵈ)` belongs to `L^r(𝕋ᵈ)` with
`‖u‖_{L^r(𝕋ᵈ)} ≤ C ‖u‖_{W^{1,p}(𝕋ᵈ)}`. -/
theorem torus_sobolev_embedding_subcritical_le {d : ℕ} {p r : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpd : p < d) (hr : 1 ≤ r) (hr_le : r ≤ d * p / (d - p)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : Torus.W1p d p,
        MemLp (Torus.value u) r (torusMeasure d) ∧
          eLpNorm (Torus.value u) r (torusMeasure d) ≤
            ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  sorry

/-- **Critical and supercritical Sobolev embedding on the torus** (adapted to `𝕋ᵈ` from Brezis,
Corollary 9.11 and Theorem 9.12, pp. 281–282). For `d ≥ 2`, `d ≤ p`, and `r ≥ 1` with
`r < ∞` or `d < p`, there exists `C > 0`
(depending on `d`, `p`, and `r`) such that every `u ∈ W^{1,p}(𝕋ᵈ)` belongs to `L^r(𝕋ᵈ)` with
`‖u‖_{L^r(𝕋ᵈ)} ≤ C ‖u‖_{W^{1,p}(𝕋ᵈ)}`. -/
theorem torus_sobolev_embedding_ge_dim {d : ℕ} (hd : 2 ≤ d)
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] (hdp : (d : ℝ≥0∞) ≤ p) (hr : 1 ≤ r)
    (hr_top : r ≠ ⊤ ∨ (d : ℝ≥0∞) < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : Torus.W1p d p,
        MemLp (Torus.value u) r (torusMeasure d) ∧
          eLpNorm (Torus.value u) r (torusMeasure d) ≤
            ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  sorry

/-- **One-dimensional torus Sobolev embedding into `L^∞`** (adapted to `𝕋¹` from Brezis,
Theorem 8.8, p. 212). For every `1 ≤ p ≤ ∞`, there exists `C > 0` such that every
`u ∈ W^{1,p}(𝕋¹)` is essentially bounded (`MemLp (Torus.value u) ⊤ (torusMeasure 1)`) and satisfies
`‖u‖_{L^∞(𝕋¹)} ≤ C ‖u‖_{W^{1,p}(𝕋¹)}`. -/
theorem torus_sobolev_embedding_dim_one {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : Torus.W1p 1 p,
        MemLp (Torus.value u) ⊤ (torusMeasure 1) ∧
          eLpNorm (Torus.value u) ⊤ (torusMeasure 1) ≤
            ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  sorry

end AnalysisBase.Sobolev
