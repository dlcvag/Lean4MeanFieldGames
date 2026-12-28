/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.PeriodicTonelli
import PDEBase.Spec.Control.EulerLagrangeFlow
import PDEBase.Spec.HamiltonJacobi.AubrySet
import PDEBase.Spec.HamiltonJacobi.AubrySetLoops
import PDEBase.Control.AubryLagrangianCalibrated
import PDEBase.Control.AubryLagrangianMetric
import PDEBase.Control.AubryLoopsConverse
import PDEBase.Control.AubryLineCalibrated

/-!
# Calibrated curves and the projected Aubry set from the Lagrangian side

Solution of the targets of `Challenges.PDEBase.Control.AubryLagrangian` that are proved so far:
Theorem 7.6 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-weakkam.tex`, lines 226–234), for subsolutions and for backward characteristics, and
Theorem 7.41 (lines 1787–1794), the action formula for `S(x, y)`, whose proof is in
`PDEBase.Control.AubryLagrangianMetric`, Theorem 7.42 (lines 1800–1808), the loop characterization
of
the projected Aubry set, Theorem 7.47 (lines 2069–2097), the two-sided calibrated line through a
point of the projected Aubry set, and Proposition 7.46 (lines 2009–2012), the differentiability of
`S(·, y)` at `y`.

The proofs of 7.46 and 7.47 are in `PDEBase.Control.AubryLine*`. They depart from the book in the
compactness step: the loops of small action are Euler–Lagrange orbits (minimizers with a penalty
on the initial point), and their limits are taken with the continuity of the Euler–Lagrange flow
and not with Arzelà–Ascoli and lower semicontinuity of the action. The two halves of the line
have the same velocity at `y` because the glued curve is a minimizer, hence `C²`, and not by an
appeal to Theorem 7.6.

## Proof outline

The proof follows the book (lines 236–280): `u` is touched from above and below at `γ(t)` by the
smooth test functions `φ` and `ψ` built from the action of `γ` perturbed by `x - γ(t)`, which gives
differentiability (`PDEBase.Control.differentiableAt_of_calibrated`). The one departure is the
value of the gradient: the book computes `Dφ(y)` with the Euler–Lagrange equation, while here the
action inequality along segments shows that `γ'(t)` maximizes `w ↦ ⟪Du(y), w⟫ - L(y, w)`, whence
`Du(y) = D_vL(y, γ'(t))` (`PDEBase.Control.gradient_eq_DvL_of_calibrated`).

## Main declarations

* `PDEBase.Control.differentiableAt_of_isCalibratedOn`
* `PDEBase.Control.differentiableAt_backwardCharacteristic`
* `PDEBase.Control.isGLB_freeTimeAction`, `PDEBase.Control.mem_projectedAubrySet_iff_loops`
* `PDEBase.Control.exists_calibrated_line_aubry`
* `PDEBase.Control.differentiableAt_periodicMetricSubsolution`
-/

set_option autoImplicit false

open Set

noncomputable section

namespace PDEBase.Control

open AnalysisBase.Domains PDEBase.HamiltonJacobi

/-- **Theorem 7.6 for subsolutions** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, the argument of the proof of Theorem 7.6, `chapter-weakkam.tex`, lines 236–280,
which Remark 7.47 applies to subsolutions, lines 2087–2097): let `L` be a periodic Tonelli
Lagrangian and `u` a Lipschitz periodic subsolution of `H(x, Du) = c`. If a `C¹` curve `γ` is
calibrated by `u` for `L + c` on `[a, b]`, then `u` is differentiable at `γ(t)` for every
`t ∈ (a, b)`, with `Du(γ(t)) = D_vL(γ(t), γ'(t))`. -/
theorem differentiableAt_of_isCalibratedOn {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {a b t : ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)) (hcal : IsCalibratedOn L c u γ (Set.Icc a b))
    (ht : t ∈ Set.Ioo a b) :
    DifferentiableAt ℝ u (γ t) ∧ gradient u (γ t) = DvL L (γ t) (deriv γ t) := by
  have hab : a < b := lt_trans ht.1 ht.2
  have hcal' : ∀ a' ∈ Set.Icc a b, ∀ b' ∈ Set.Icc a b, a' ≤ b' →
      u (γ b') - u (γ a') = ∫ s in a'..b', (L (γ s) (derivWithin γ (Set.Icc a b) s) + c) :=
    fun a' ha' b' hb' h => (hcal a' ha' b' hb' h).2.2.2
  have hd := differentiableAt_of_calibrated hL hu ht.1 ht.2 hγ hcal'
  exact ⟨hd, gradient_eq_DvL_of_calibrated hL hu ht.1 ht.2 hγ hcal' hd⟩

/-- **Theorem 7.6** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: v is differentiable along backward char`, `chapter-weakkam.tex`, lines 226–234): let `L` be
a periodic Tonelli Lagrangian and `u` a continuous periodic solution of the cell problem
`H(x, Du) = c` (so `c = H̄(0)`). If `ξ` is a backward characteristic of `u`, a `C¹` curve on
`(-∞, 0]` calibrated by `u` for `L + c` (the identity `char`, lines 219–223), then `u` is
differentiable at `ξ(t)` for every `t < 0`, with `Du(ξ(t)) = D_vL(ξ(t), ξ'(t))`. -/
theorem differentiableAt_backwardCharacteristic {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : Continuous u) (hu_per : IsPeriodic u)
    (hu : IsCellSolution (hamOfTonelli L) 0 c u)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hξ : ContDiffOn ℝ 1 ξ (Set.Iic 0)) (hcal : IsCalibratedOn L c u ξ (Set.Iic 0))
    {t : ℝ} (ht : t < 0) :
    DifferentiableAt ℝ u (ξ t) ∧ gradient u (ξ t) = DvL L (ξ t) (deriv ξ t) := by
  obtain ⟨K, hK⟩ := (isPeriodicCoerciveHamiltonian_hamOfTonelli hL).exists_lipschitz_of_subsolution
    0 c hu_cont (by simpa only [zero_add] using hu.1)
  have hu' : u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c :=
    ⟨⟨K, hK⟩, hu_per, by simpa only [zero_add] using hu.1⟩
  have h2t : 2 * t < t := by linarith
  have ht0 : t < 0 := ht
  have hmono : Set.Icc (2 * t) 0 ⊆ Set.Iic 0 := fun s hs => hs.2
  have hγ : ContDiffOn ℝ 1 ξ (Set.Icc (2 * t) 0) := hξ.mono hmono
  -- derivatives agree off the endpoint `0`
  have hder : ∀ s ∈ Set.Ioo (2 * t) 0, derivWithin ξ (Set.Icc (2 * t) 0) s =
      derivWithin ξ (Set.Iic 0) s := by
    intro s hs
    have hd : DifferentiableAt ℝ ξ s :=
      (hξ.contDiffAt (Iic_mem_nhds hs.2)).differentiableAt one_ne_zero
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2),
      derivWithin_of_mem_nhds (Iic_mem_nhds hs.2)]
  have hcal' : ∀ a' ∈ Set.Icc (2 * t) 0, ∀ b' ∈ Set.Icc (2 * t) 0, a' ≤ b' →
      u (ξ b') - u (ξ a') =
        ∫ s in a'..b', (L (ξ s) (derivWithin ξ (Set.Icc (2 * t) 0) s) + c) := by
    intro a' ha' b' hb' hab'
    rw [(hcal a' ha'.2 b' hb'.2 hab').2.2.2]
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ s : ℝ, s ≠ 0 := by
      simpa using (Set.countable_singleton (0 : ℝ)).ae_notMem MeasureTheory.volume
    filter_upwards [hne] with s hs hmem
    rw [Set.uIoc_of_le hab'] at hmem
    have hs0 : s < 0 := lt_of_le_of_ne (hmem.2.trans hb'.2) hs
    rw [hder s ⟨lt_of_le_of_lt ha'.1 hmem.1, hs0⟩]
  have hd := differentiableAt_of_calibrated hL hu' h2t ht0 hγ hcal'
  have hgr := gradient_eq_DvL_of_calibrated hL hu' h2t ht0 hγ hcal' hd
  exact ⟨hd, hgr⟩

/-- **Theorem 7.41** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: representation of S(x,y)`, `chapter-weakkam.tex`, lines 1787–1794): for a periodic Tonelli
Lagrangian `L` and `c = H̄(0)`, `S(x, y)` is the infimum of the actions
`∫₀ᵗ (L(γ, γ') + c) ds` of the absolutely continuous curves on `𝕋ⁿ` from `y` to `x`, over all
times `t > 0`. -/
theorem isGLB_freeTimeAction {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} (hc : IsCellConstant (hamOfTonelli L) 0 c)
    (x y : EuclideanSpace ℝ (Fin n)) :
    IsGLB (freeTimeActionValues L c x y) (periodicMetricSubsolution (hamOfTonelli L) c x y) :=
  isGLB_freeTimeAction_aux hL hc x y

/-- **Theorem 7.42** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: equivalent characterization of Aubry set`, `chapter-weakkam.tex`, lines 1800–1808, read
with Remark 7.43, lines 1938–1948): for a periodic Tonelli Lagrangian `L`, `c = H̄(0)` and every
`δ > 0`, a point `y` is in the projected Aubry set if and only if the actions
`∫₀ᵗ (L(γ, γ') + c) ds` of the loops at `y` of duration `t > δ` have infimum `0`. -/
theorem mem_projectedAubrySet_iff_loops {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} (hc : IsCellConstant (hamOfTonelli L) 0 c)
    {δ : ℝ} (hδ : 0 < δ) :
    projectedAubrySetByLoops L c δ = projectedAubrySet (hamOfTonelli L) c :=
  Set.Subset.antisymm (projectedAubrySetByLoops_subset hL hc hδ)
    (projectedAubrySet_subset_projectedAubrySetByLoops hL hc hδ)

/-- **Remark 7.47** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`remark:two-sided min`, `chapter-weakkam.tex`, lines 2069–2097): for a periodic Tonelli
Lagrangian `L`, `c = H̄(0)` and `y` in the projected Aubry set, there is a `C¹` curve
`γ : ℝ → ℝⁿ` with `γ(0) = y` such that, for every `t`,
`S(γ(t), y) = -S(y, γ(t)) = ∫₀ᵗ (L(γ, γ') + c) ds` (the display `eq: diff in Aubry 3`), and every
Lipschitz periodic subsolution `u` of `H(x, Du) = c` calibrates `γ` on `ℝ`, is differentiable at
`y`, and has `Du(y) = D_vL(y, γ'(0)) = D_x S(y, y)`. -/
theorem exists_calibrated_line_aubry {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} (hc : IsCellConstant (hamOfTonelli L) 0 c)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ projectedAubrySet (hamOfTonelli L) c) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), ContDiff ℝ 1 γ ∧ γ 0 = y ∧
      (∀ t : ℝ, periodicMetricSubsolution (hamOfTonelli L) c (γ t) y =
          ∫ s in (0 : ℝ)..t, (L (γ s) (deriv γ s) + c) ∧
        periodicMetricSubsolution (hamOfTonelli L) c y (γ t) =
          -∫ s in (0 : ℝ)..t, (L (γ s) (deriv γ s) + c)) ∧
      ∀ u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c,
        IsCalibratedOn L c u γ Set.univ ∧ DifferentiableAt ℝ u y ∧
          gradient u y = DvL L y (deriv γ 0) ∧
          gradient u y =
            gradient (fun x => periodicMetricSubsolution (hamOfTonelli L) c x y) y := by
  obtain ⟨γ, hγ, hγ0, hS, hex⟩ := exists_line_calibrated hL hc hy
  obtain ⟨K, -, hSu⟩ := metric_mem_periodicLipschitzSubsolutions hL hc y
  have hdiff : ∀ u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c,
      DifferentiableAt ℝ u y ∧ gradient u y = DvL L y (deriv γ 0) := fun u hu => by
    have h := differentiableAt_of_isCalibratedOn hL hu hγ.contDiffOn
      (isCalibratedOn_Icc_of_exact hL c hγ (A := -1) (B := 1) (hex u hu))
      (t := 0) ⟨by norm_num, by norm_num⟩
    rwa [hγ0] at h
  refine ⟨γ, hγ, hγ0, hS, fun u hu => ?_⟩
  exact ⟨isCalibratedOn_univ_of_exact hL c hγ (hex u hu), (hdiff u hu).1, (hdiff u hu).2,
    (hdiff u hu).2.trans (hdiff _ hSu).2.symm⟩

/-- **Proposition 7.46** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`prop: differentiability in Aubry`, `chapter-weakkam.tex`, lines 2009–2012): for a periodic
Tonelli Lagrangian `L`, `c = H̄(0)` and `y` in the projected Aubry set, `x ↦ S(x, y)` is
differentiable at `y`. -/
theorem differentiableAt_periodicMetricSubsolution {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} (hc : IsCellConstant (hamOfTonelli L) 0 c)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ projectedAubrySet (hamOfTonelli L) c) :
    DifferentiableAt ℝ (fun x => periodicMetricSubsolution (hamOfTonelli L) c x y) y := by
  obtain ⟨γ, -, -, -, h⟩ := exists_calibrated_line_aubry hL hc hy
  obtain ⟨K, -, hSu⟩ := metric_mem_periodicLipschitzSubsolutions hL hc y
  exact (h _ hSu).2.1

end PDEBase.Control

end
