/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.BoundaryInequality
import AnalysisBase.Interface.Sobolev.Boundary

/-!
# Challenge: inequalities on the boundary in the sense of `W^{1,p}(Ω)`

Domination in `W^{1,p}_0(Ω)`, the calculus of `BoundaryLEOn`, its agreement with `BoundaryLE` on
bounded sets, and restriction of a cut-off `W^{1,p}_0` function to a smaller open set.
-/

open MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal

namespace AnalysisBase.Sobolev

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A function of `W^{1,p}(Ω)` dominated in absolute value by a function of `W^{1,p}_0(Ω)` lies
in `W^{1,p}_0(Ω)`, for `p < ∞`. -/
theorem mem_w1p0Submodule_of_abs_le (hp : p ≠ ⊤) {u v : W1p mu Omega p}
    (hv : v ∈ w1p0Submodule mu Omega p)
    (huv : ∀ᵐ x ∂mu.restrict Omega, |TauCeti.W1p.value u x| ≤ TauCeti.W1p.value v x) :
    u ∈ w1p0Submodule mu Omega p := by
  sorry

/-- Majorization: if `u ≤ v` almost everywhere and `v ≤ k` on `∂Ω ∩ B`, then `u ≤ k` on
`∂Ω ∩ B`. -/
theorem BoundaryLEOn.of_ae_le (hp : p ≠ ⊤) {u v : W1p mu Omega p} {k : ℝ} {B : Opens E}
    (huv : ∀ᵐ x ∂mu.restrict Omega, TauCeti.W1p.value u x ≤ TauCeti.W1p.value v x)
    (hv : BoundaryLEOn v k B) : BoundaryLEOn u k B := by
  sorry

/-- Sums: if `u ≤ k` and `v ≤ l` on `∂Ω ∩ B`, then `u + v ≤ k + l` there. -/
theorem BoundaryLEOn.add (hp : p ≠ ⊤) {u v : W1p mu Omega p} {k l : ℝ} {B : Opens E}
    (hu : BoundaryLEOn u k B) (hv : BoundaryLEOn v l B) : BoundaryLEOn (u + v) (k + l) B := by
  sorry

/-- Nonnegative multiples: if `u ≤ k` on `∂Ω ∩ B` and `0 ≤ c`, then `c u ≤ c k` there. -/
theorem BoundaryLEOn.smul {u : W1p mu Omega p} {k c : ℝ} {B : Opens E} (hc : 0 ≤ c)
    (hu : BoundaryLEOn u k B) : BoundaryLEOn (c • u) (c * k) B := by
  sorry

/-- Raising the level and shrinking the portion: if `u ≤ k` on `∂Ω ∩ B`, `k ≤ l` and
`B' ≤ B`, then `u ≤ l` on `∂Ω ∩ B'`. -/
theorem BoundaryLEOn.mono (hp : p ≠ ⊤) {u : W1p mu Omega p} {k l : ℝ} {B B' : Opens E}
    (hu : BoundaryLEOn u k B) (hkl : k ≤ l) (hB : B' ≤ B) : BoundaryLEOn u l B' := by
  sorry

/-- Away from the boundary there is no condition: if `B ≤ Ω`, then `u ≤ k` on `∂Ω ∩ B` for
every `u` and every level `k`. -/
theorem boundaryLEOn_of_subset (hp : p ≠ ⊤) (u : W1p mu Omega p) (k : ℝ) {B : Opens E}
    (hB : B ≤ Omega) : BoundaryLEOn u k B := by
  sorry

/-- On a bounded open set, `u ≤ k` on all of `∂Ω` in the cut-off sense is the same as
`(u - k)⁺ ∈ W^{1,p}_0(Ω)`. -/
theorem boundaryLEOn_univ_iff (hOmega : Bornology.IsBounded (Omega : Set E))
    (u : W1p mu Omega p) (k : ℝ) : BoundaryLEOn u k ⊤ ↔ BoundaryLE u k := by
  sorry

/-- A function of `W^{1,p}_0(Ω)` times a smooth function with compact support inside an open `V`
restricts to a function of `W^{1,p}_0(Ω ∩ V)`. -/
theorem exists_mem_w1p0Submodule_inf_of_tsupport_subset {V : Opens E}
    {w : W1p mu Omega p} (hw : w ∈ w1p0Submodule mu Omega p) {ζ : E → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (hζV : tsupport ζ ⊆ V) :
    ∃ w' ∈ w1p0Submodule mu (Omega ⊓ V) p,
      TauCeti.W1p.value w' =ᵐ[mu.restrict (Omega ⊓ V : Opens E)]
        fun x => ζ x * TauCeti.W1p.value w x := by
  sorry

/-- Restriction: if `u ≤ k` on `∂Ω ∩ B` and `V` is open, then the restriction of `u` to `Ω ∩ V`
satisfies `u ≤ k` on `∂(Ω ∩ V) ∩ (B ∩ V)`. -/
theorem BoundaryLEOn.restrict {V : Opens E} {u : W1p mu Omega p} {k : ℝ}
    {B : Opens E} (hu : BoundaryLEOn u k B) :
    BoundaryLEOn (w1p_restrictL (inf_le_left : Omega ⊓ V ≤ Omega) u) k (B ⊓ V) := by
  sorry

end AnalysisBase.Sobolev
