/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Interval

/-!
# The two presentations of `W^{1,p}(I)` agree

`Spec/Sobolev/Interval.lean` defines the weak-derivative graph twice: `Interval.weakDerivGraph`,
as the common kernel of the `C_c¹(I)` test functionals, and `intervalSobolevGraph`, by the
integration-by-parts identity. Both live in the same ambient space (`IntervalJet I p` and
`Interval.Ambient I p` are the same `ℓ¹` product), and this file proves they are equal.

* `AnalysisBase.Sobolev.Interval.testPairing_apply`: `testPairing hψ hs u = ∫_I u ψ`.
* `AnalysisBase.Sobolev.Interval.mem_weakDerivGraph_iff_integral`: integration-by-parts
  description of membership in `weakDerivGraph`.
* `AnalysisBase.Sobolev.Interval.weakDerivGraph_eq_intervalSobolevGraph`.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace AnalysisBase.Sobolev.Interval

variable {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The pairing against a continuous compactly supported `ψ` is the integral `∫_I u ψ`. -/
theorem testPairing_apply {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ)
    (u : Lp ℝ p (volume.restrict (I : Set ℝ))) :
    testPairing (I := I) (p := p) hψ hs u = ∫ t in I, u t * ψ t := by
  let q := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  dsimp [testPairing]
  rw [(ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral]
  exact integral_congr_ae ((ae_eq_refl u).mul (MemLp.coeFn_toLp _))

/-- Membership in `weakDerivGraph I p` is the integration-by-parts identity against `C¹` functions
with compact support inside `I`. -/
theorem mem_weakDerivGraph_iff_integral (x : Ambient I p) :
    x ∈ weakDerivGraph I p ↔
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ I →
        ∫ t in I, x.fst t * deriv φ t = -∫ t in I, x.snd t * φ t := by
  unfold weakDerivGraph
  rw [Submodule.mem_iInf]
  constructor
  · intro h φ hφ hs hsub
    have := h ⟨φ, hφ, hs, hsub⟩
    rw [LinearMap.mem_ker] at this
    change testPairing (I := I) (p := p) (ψ := deriv φ) hφ.continuous_deriv_one hs.deriv x.fst +
      testPairing (I := I) (p := p) (ψ := φ) hφ.continuous hs x.snd = 0 at this
    rw [testPairing_apply, testPairing_apply] at this
    exact eq_neg_of_add_eq_zero_left this
  · intro h φ
    have := h φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset
    rw [LinearMap.mem_ker]
    change testPairing (I := I) (p := p) (ψ := deriv φ.toFun) φ.contDiff.continuous_deriv_one
        φ.hasCompactSupport.deriv x.fst +
      testPairing (I := I) (p := p) (ψ := φ.toFun) φ.contDiff.continuous φ.hasCompactSupport
        x.snd = 0
    rw [testPairing_apply, testPairing_apply]
    exact add_eq_zero_iff_eq_neg.mpr this

/-- **`weakDerivGraph` and `intervalSobolevGraph` are the same subspace** of the ambient `ℓ¹`
product `L^p(I) × L^p(I)`. -/
theorem weakDerivGraph_eq_intervalSobolevGraph (I : Opens ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    weakDerivGraph I p = intervalSobolevGraph I p := by
  ext x
  exact mem_weakDerivGraph_iff_integral x

end AnalysisBase.Sobolev.Interval
