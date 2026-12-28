/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Sobolev.BoxSobolevDilation
import AnalysisBase.Sobolev.OpenWeak

/-!
# Bridge between the two weak-derivative predicates on an open set

`BoxSobolev.HasWeakDerivOn μ U e f g` (`BoxSobolevDilation.lean`) builds in no integrability and
tests against smooth compactly supported functions with support in `U`. `OpenWeak.HasWeakDirDerivOn
μ U e f g` (`OpenWeak.lean`) is the same identity with local integrability of `f` and `g` added.
So the second implies the first (`HasWeakDirDerivOn.hasWeakDerivOn`), and the first gives the second
once the two functions are locally integrable (`hasWeakDirDerivOn_iff`).

* `AnalysisBase.Sobolev.OpenWeak.HasWeakDirDerivOn.hasWeakDerivOn`
* `AnalysisBase.Sobolev.OpenWeak.hasWeakDirDerivOn_iff`
* `AnalysisBase.Sobolev.OpenWeak.hasWeakDerivOn_iff_of_locallyIntegrableOn`
-/

open MeasureTheory
open scoped ENNReal ContDiff

namespace AnalysisBase.Sobolev.OpenWeak

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U : Set E} {e : E} {f g : E → ℝ}

/-- The weak directional derivative of `OpenWeak` is a `BoxSobolev` weak derivative. -/
theorem HasWeakDirDerivOn.hasWeakDerivOn (h : HasWeakDirDerivOn μ U e f g) :
    BoxSobolev.HasWeakDerivOn μ U e f g := fun φ h1 h2 h3 => by
  have := h.2.2 φ ⟨h1, h2, h3⟩
  rw [this, neg_neg]

/-- With local integrability of `f` and `g`, the `BoxSobolev` predicate is the `OpenWeak` one. -/
theorem hasWeakDirDerivOn_of_hasWeakDerivOn (hf : LocallyIntegrableOn f U μ)
    (hg : LocallyIntegrableOn g U μ) (h : BoxSobolev.HasWeakDerivOn μ U e f g) :
    HasWeakDirDerivOn μ U e f g :=
  ⟨hf, hg, fun φ hφ => by rw [h φ hφ.1 hφ.2.1 hφ.2.2, neg_neg]⟩

/-- `OpenWeak.HasWeakDirDerivOn` is `BoxSobolev.HasWeakDerivOn` plus local integrability. -/
theorem hasWeakDirDerivOn_iff :
    HasWeakDirDerivOn μ U e f g ↔
      LocallyIntegrableOn f U μ ∧ LocallyIntegrableOn g U μ ∧
        BoxSobolev.HasWeakDerivOn μ U e f g :=
  ⟨fun h => ⟨h.1, h.2.1, h.hasWeakDerivOn⟩,
    fun h => hasWeakDirDerivOn_of_hasWeakDerivOn h.1 h.2.1 h.2.2⟩

end AnalysisBase.Sobolev.OpenWeak
