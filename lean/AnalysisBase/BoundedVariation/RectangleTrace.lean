/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.BoundedVariation.RectangleTrace.StripAverages
import AnalysisBase.BoundedVariation.RectangleTrace.GaussGreen
import AnalysisBase.BoundedVariation.RectangleTrace.Traces

/-! # Boundary traces and the Gauss–Green formula for BV functions on a planar rectangle

For functions of bounded variation on an open rectangle `Ω = Ioo a b ×ˢ Ioo c d` in `ℝ × ℝ`
(`a < b`, `c < d`), this module constructs the four integrable boundary traces
`f_a, f_b ∈ L¹(Ioo c d)` and `f_c, f_d ∈ L¹(Ioo a b)` as `L¹` limits of strip averages, proves the
Gauss–Green integration-by-parts formulas against every `ζ ∈ C¹(ℝ × ℝ)`, establishes uniqueness of
the four traces up to null sets, and identifies the traces of a function of class `C¹` on the
closed rectangle `Icc a b ×ˢ Icc c d` with its classical boundary values.

The source is Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games* (`main.tex`):
Theorem 3.5 (`thm:Gauss--Green-bv`, lines 910–920) and Definition 3.6 (lines 924–927), specialized
from bounded Lipschitz domains to an open planar rectangle.

This module is an umbrella that imports its pieces, in
`AnalysisBase/BoundedVariation/RectangleTrace/`:

* `StripAverages`: Strip averages
* `GaussGreen`: The Gauss–Green formula in the `t`-direction
* `Traces`: Existence, uniqueness and `C¹` traces
-/
