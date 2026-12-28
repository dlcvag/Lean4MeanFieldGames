/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.WholeSpace

/-!
# Inequalities on the boundary in the sense of `W^{1,p}(Ω)`: definitions

For `u ∈ W^{1,p}(Ω)`, `1 ≤ p < ∞`, and a level `k`, "`u ≤ k` on `∂Ω`" is read in the sense of
Sobolev spaces, with no trace and no regularity of `∂Ω`: the positive part `(u - k)⁺` lies in
`W^{1,p}_0(Ω)` (Gilbarg and Trudinger, *Elliptic Partial Differential Equations of Second Order*,
2nd ed., §8.1, p. 179, for `p = 2`). On the relatively open portion `∂Ω ∩ B` of the boundary, for an
open set `B`, "`u ≤ k` on `∂Ω ∩ B`" means that `ζ (u - k)⁺` lies in `W^{1,p}_0(Ω)` for every
nonnegative smooth `ζ` with compact support in `B` (the sign of `ζ` does not matter, since a signed
`ζ` is `ζ η` with `η ≥ 0` equal to `1` on the support of `ζ`), which says that `(u - k)⁺` vanishes
on `∂Ω ∩ B` and imposes nothing elsewhere (compare Gilbarg and Trudinger, §8.10, p. 202). `B` is
open: for a set with empty interior every such `ζ` is `0`, and the condition would say nothing.

Both definitions ask for an element of `W^{1,p}_0(Ω)` whose value agrees almost everywhere on `Ω`
with the displayed function, so they do not need `(u - k)⁺` or `ζ (u - k)⁺` to be built as an
element of `W^{1,p}(Ω)` first.

Both definitions are made for every `1 ≤ p ≤ ∞`, but the boundary readings above hold only for
`p < ∞`. For `p = ∞`, `W^{1,∞}_0(Ω)` is the closure of the test functions in the `W^{1,∞}` norm
and contains only `C¹` functions, so the conditions also constrain `u` inside `Ω`: on
`Ω = (-2, 2)` with `k = 0`, the tent `max(0, 1 - |x|)` vanishes near `∂Ω` but satisfies neither
condition, even on `B = (-3/2, 3/2)`, where `∂Ω ∩ B` is empty.

## Main definitions

* `AnalysisBase.Sobolev.BoundaryLE u k`: `u ≤ k` on `∂Ω` in the sense of `W^{1,p}(Ω)`, for `p < ∞`.
* `AnalysisBase.Sobolev.BoundaryLEOn u k B`: `u ≤ k` on the relatively open portion
  `∂Ω ∩ B` of the boundary, for an open set `B`, in the sense of `W^{1,p}(Ω)`, for `p < ∞`.
-/

open MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal

namespace AnalysisBase.Sobolev

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `u ≤ k` on `∂Ω` in the sense of `W^{1,p}(Ω)`: some element of `W^{1,p}_0(Ω)` equals
`(u - k)⁺` almost everywhere on `Ω` (Gilbarg and Trudinger, §8.1, p. 179). This reading holds for
`p < ∞`; for `p = ∞` the condition also constrains `u` inside `Ω`. -/
def BoundaryLE (u : W1p mu Omega p) (k : ℝ) : Prop :=
  ∃ w ∈ w1p0Submodule mu Omega p,
    TauCeti.W1p.value w =ᵐ[mu.restrict Omega] fun x => max (TauCeti.W1p.value u x - k) 0

/-- `u ≤ k` on the relatively open portion `∂Ω ∩ B` of the boundary, for an open set `B`, in the
sense of `W^{1,p}(Ω)`: for every nonnegative smooth `ζ` with compact support inside `B`, some
element of `W^{1,p}_0(Ω)` equals `ζ (u - k)⁺` almost everywhere on `Ω`. This reading holds for
`p < ∞`; for `p = ∞` the condition also constrains `u` inside `Ω` (see the module docstring). -/
def BoundaryLEOn (u : W1p mu Omega p) (k : ℝ) (B : Opens E) : Prop :=
  ∀ ζ : E → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ B → (∀ x, 0 ≤ ζ x) →
    ∃ w ∈ w1p0Submodule mu Omega p,
      TauCeti.W1p.value w =ᵐ[mu.restrict Omega]
        fun x => ζ x * max (TauCeti.W1p.value u x - k) 0

end AnalysisBase.Sobolev
