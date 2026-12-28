/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.MatherMinimization
import PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex
import PDEBase.HamiltonJacobi.ActionInequality

/-!
# The relaxed problem over closed measures (Theorem 7.18)

Helper file for `PDEBase.Control.MatherMeasures`: formalizes the lower bound of Theorem 7.18
(`thm: relaxed problem for H bar at 0`, `chapter-weakkam.tex`, lines 692–698, proof lines 704–757)
of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*: for every closed probability
measure `ν` on `𝕋ⁿ × ℝⁿ` of finite action, `-c ≤ ∫ L dν`.

## Proof outline

Let `v` be a continuous `ℤⁿ`-periodic cell solution at level `c`. By
`isStaticViscositySubsolution_tfae_action_inequality`, `H(y, Dv(y)) ≤ c` almost everywhere. For any
`ε > 0`, `IsPeriodicCoerciveHamiltonian.exists_smooth_periodic_subsolution` mollifies `v` to a
smooth `ℤⁿ`-periodic `w` satisfying `H(y, Dw(y)) ≤ c + ε` everywhere. Fenchel's inequality
`inner_sub_le_hamOfTonelli` then yields `-(c + ε) + ⟪v, Dw(x)⟫ ≤ L(x, v)`. Integrating against
`ν` kills the inner-product term by the closedness condition (`IsClosedMeasure`), and letting
`ε → 0⁺` gives `-c ≤ ∫ L dν`.

## Main declarations

* `PDEBase.Control.neg_le_integral_of_isClosedMeasure`: lower bound of Theorem 7.18.
-/

set_option autoImplicit false

open MeasureTheory Set

open scoped NNReal

noncomputable section

namespace PDEBase.Control

open AnalysisBase.Domains PDEBase.HamiltonJacobi

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-- **Lower bound for closed probability measures** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-weakkam.tex`, lines 704–747): if `c` is a cell constant of
`H = hamOfTonelli L` at `0` and `ν` is a closed probability measure on `𝕋ⁿ × ℝⁿ` for which `L` is
integrable, then `-c ≤ ∫ L dν`. -/
theorem neg_le_integral_of_isClosedMeasure (hL : IsPeriodicTonelli L θ) {c : ℝ}
    (hc : IsCellConstant (hamOfTonelli L) 0 c) (ν : ProbabilityMeasure (TorusPhase n))
    (hν : IsClosedMeasure (ν : Measure (TorusPhase n)))
    (hL_int : Integrable (torusLagrangian L) (ν : Measure (TorusPhase n))) :
    -c ≤ ∫ q, torusLagrangian L q ∂(ν : Measure (TorusPhase n)) := by
  obtain ⟨v, hv_cont, hv_per, hv⟩ := hc
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  obtain ⟨Kv, hKv⟩ := hH.exists_lipschitz_of_subsolution 0 c hv_cont
    (by simpa only [zero_add] using hv.1)
  have htfae := isStaticViscositySubsolution_tfae_action_inequality (K := Kv)
    (hamOfTonelli_bdd hL) (fun R _ => hH.uniformContinuousOn_ball R) (convexOn_hamOfTonelli hL)
    (hamOfTonelli_superlinear hL) 0 c hKv
  have hae : ∀ᵐ y ∂volume, hamOfTonelli L y (0 + gradient v y) ≤ c :=
    (htfae.out 1 2).1 hv.1
  let m : Measure (TorusPhase n) := (ν : Measure (TorusPhase n))
  have hm_prob : IsProbabilityMeasure m := ν.prop
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw_cd, hw_per, hw_le⟩ :=
    hH.exists_smooth_periodic_subsolution (convexOn_hamOfTonelli hL) 0 hKv hv_per hae hε
  have hw1 : ContDiff ℝ 1 w := hw_cd.of_le (by simp)
  have hgrad_cont : Continuous (gradient w) :=
    (InnerProductSpace.toDual ℝ (Euc n)).symm.continuous.comp (hw1.continuous_fderiv one_ne_zero)
  have hgrad_per : IsPeriodic (gradient w) := fun k x =>
    gradient_add_lattice_of_isPeriodic hw_per x k
  obtain ⟨Mw_raw, hMw⟩ := exists_bound_periodic_prod
    (f := fun z : Euc n × Euc n => gradient w z.1) (hgrad_cont.comp continuous_fst)
    (fun k y _ => hgrad_per k y) 0
  let Mw : ℝ := max Mw_raw 0
  have hgrad_bdd : ∀ x : Euc n, ‖gradient w x‖ ≤ Mw := fun x =>
    (by simpa using hMw x 0 (by simp : ‖(0 : Euc n)‖ ≤ 0) :
      ‖gradient w x‖ ≤ Mw_raw).trans (le_max_left _ _)
  let g : TorusPhase n → ℝ := fun q => inner ℝ q.2 (gradient w (torusSection n q.1))
  have hg_meas : Measurable g :=
    measurable_snd.inner
      (hgrad_cont.measurable.comp ((torusSection_measurable n).comp measurable_fst))
  have hg_bound : ∀ q : TorusPhase n, ‖g q‖ ≤ Mw * ‖q.2‖ := fun q => by
    calc ‖g q‖ ≤ ‖q.2‖ * ‖gradient w (torusSection n q.1)‖ := norm_inner_le_norm _ _
      _ ≤ ‖q.2‖ * Mw := by gcongr; exact hgrad_bdd _
      _ = Mw * ‖q.2‖ := mul_comm _ _
  have hg_int : Integrable g m :=
    Integrable.mono' (hν.1.const_mul Mw) hg_meas.aestronglyMeasurable (ae_of_all _ hg_bound)
  have hpoint : ∀ q : TorusPhase n, -(c + ε) + g q ≤ torusLagrangian L q := by
    intro q
    have hfen := inner_sub_le_hamOfTonelli hL (torusSection n q.1)
      (gradient w (torusSection n q.1)) q.2
    have hw_q := hw_le (torusSection n q.1)
    rw [zero_add] at hw_q
    change inner ℝ (gradient w (torusSection n q.1)) q.2 - torusLagrangian L q ≤ _ at hfen
    rw [real_inner_comm] at hfen
    linarith
  have hLHS_int : Integrable (fun q => -(c + ε) + g q) m :=
    (integrable_const (-(c + ε))).add hg_int
  have hint_mono := integral_mono hLHS_int hL_int hpoint
  have hg_zero : ∫ q, g q ∂m = 0 := hν.2 w hw1 hw_per
  rw [integral_add (integrable_const (-(c + ε))) hg_int, hg_zero, add_zero,
    MeasureTheory.integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul] at hint_mono
  linarith

end PDEBase.Control

end
