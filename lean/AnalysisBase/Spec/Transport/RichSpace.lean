/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Rich probability spaces: definition

A probability space `(Ω, P)` is *rich* if it carries a measurable random variable with the
uniform law on `[0, 1]`. On a rich space every law of a standard Borel space is the law of a random
variable (`AnalysisBase.Transport.exists_memLp_lawOfFun_eq`).

* `IsRichSpace P`: there is a measurable `Γ : Ω → ℝ` whose law is Lebesgue measure restricted to
  `[0, 1]`.
-/

open MeasureTheory Set

namespace AnalysisBase.Transport

/-- A measure space `(Ω, P)` is **rich** if it carries a measurable uniform random variable on
`[0, 1]`: a measurable `Γ : Ω → ℝ` whose law `P.map Γ` is Lebesgue measure restricted to
`[0, 1]`. Used with a probability measure `P`. -/
def IsRichSpace {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) : Prop :=
  ∃ Γ : Ω → ℝ, Measurable Γ ∧ P.map Γ = volume.restrict (Icc (0 : ℝ) 1)

end AnalysisBase.Transport
