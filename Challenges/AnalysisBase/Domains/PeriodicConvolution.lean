/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: convolving a function on `ℝᵈ` with a periodic function

Here `f` is periodic, and its norms are taken over the unit cell `(0, 1]ᵈ`.
-/

open MeasureTheory
open scoped ENNReal Convolution

namespace AnalysisBase.Domains

-- The unit cell `(0, 1]ᵈ`, written out in each statement.
set_option quotPrecheck false in
local notation "cell[" d "]" =>
  {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}

/-- **Young's inequality for a kernel on `ℝᵈ` and a periodic function.** The kernel's norm is the sum
over integer translates of the cell of its `L^q` norms, because the plain `L^q(ℝᵈ)` norm isn't
enough when `q > 1`: for `f = 1` and a nonnegative `k` outside `L¹`, the convolution diverges. -/
theorem young_periodic {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : 1 + r⁻¹ = p⁻¹ + q⁻¹)
    {k : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → F}
    (hk : AEStronglyMeasurable k volume)
    (hkq : ∑' n : Fin d → ℤ, eLpNorm k q (volume.restrict
      ((fun x => x + WithLp.toLp 2 (fun i => (n i : ℝ))) '' cell[d])) ≠ ⊤)
    (hper : ∀ (n : Fin d → ℤ) x, f (x + WithLp.toLp 2 (fun i => (n i : ℝ))) = f x)
    (hf : MemLp f p (volume.restrict cell[d])) :
    (∀ᵐ x, ConvolutionExistsAt k f x (ContinuousLinearMap.lsmul ℝ ℝ) volume) ∧
      (∀ (n : Fin d → ℤ) x,
        (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) (x + WithLp.toLp 2 (fun i => (n i : ℝ))) =
          (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x) ∧
      MemLp (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) r (volume.restrict cell[d]) ∧
      eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) r (volume.restrict cell[d]) ≤
        (∑' n : Fin d → ℤ, eLpNorm k q (volume.restrict
          ((fun x => x + WithLp.toLp 2 (fun i => (n i : ℝ))) '' cell[d]))) *
          eLpNorm f p (volume.restrict cell[d]) := by
  sorry

/-- **The `L¹` kernel case.** For `k ∈ L¹(ℝᵈ)` and a periodic `f`, the bound on the cell is
`‖k * f‖_p ≤ ‖k‖₁ ‖f‖_p`. -/
theorem young_periodic_L1 {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {k : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → F}
    (hk : MemLp k 1 volume)
    (hper : ∀ (n : Fin d → ℤ) x, f (x + WithLp.toLp 2 (fun i => (n i : ℝ))) = f x)
    (hf : MemLp f p (volume.restrict cell[d])) :
    (∀ᵐ x, ConvolutionExistsAt k f x (ContinuousLinearMap.lsmul ℝ ℝ) volume) ∧
      MemLp (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) p (volume.restrict cell[d]) ∧
      eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) p (volume.restrict cell[d]) ≤
        eLpNorm k 1 volume * eLpNorm f p (volume.restrict cell[d]) := by
  sorry

end AnalysisBase.Domains
