/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.PeriodicTonelli
import PDEBase.Spec.Control.LagrangianFlow
import PDEBase.Spec.Control.MatherMeasures
import PDEBase.Control.EulerLagrangeFlow
import AnalysisBase.Domains.TorusWeakDerivative
import PDEBase.HamiltonJacobi.AubrySet.Compact
import PDEBase.Control.MatherTimeAverages
import PDEBase.Control.MatherMinimization
import PDEBase.Control.MatherCalibration
import PDEBase.Control.MatherUniquenessSet
import PDEBase.Control.MatherSecondDifference
import PDEBase.Control.MatherLipschitzGraph
import PDEBase.Control.MatherRelaxed
import PDEBase.Control.MatherAubry

/-!
# Flow-invariant measures and closed measures

Solutions of the targets of `Challenges.PDEBase.Control.MatherMeasures` that do not use
Theorem 7.9 (Mather's minimization problem): the project lemma `isFlowInvariant_iff_integral`
that connects Definition 7.8 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter-weakkam.tex`, lines 327–333) with `IsFlowInvariant`, Lemma 7.17
(lines 665–668) and the corrected Lemma 7.20 (lines 773–780).

## Proof outline

The flow is continuous (`continuous_eulerLagrangeFlow`) and the lift to `ℝⁿ × ℝⁿ` is measurable,
so every time-`t` map of the torus flow is measurable. A finite measure is determined by its
integrals of bounded continuous functions, which gives the first target.

For Lemma 7.17, `ψ(q) = φ(x)` is bounded and measurable, so invariance gives
`∫ ψ ∘ Φ₁ dμ = ∫ ψ dμ`, while along each Euler–Lagrange curve
`φ(γ(1)) - φ(γ(0)) = ∫₀¹ ⟪γ'(s), Dφ(γ(s))⟫ ds`. Fubini's theorem exchanges the integrals, and
invariance of the integrable function `g(x, v) = ⟪v, Dφ(x)⟫` makes the inner integral independent
of `s`.

For Lemma 7.20, conservation of energy and the quadratic bounds on `L` bound the speed
`|γ'(t)| ≤ C (1 + |γ'(0)|)` along the flow, which is the domination needed to differentiate under
the integral.

## Main declarations

* `PDEBase.Control.isFlowInvariant_iff_integral`
* `PDEBase.Control.isClosedMeasure_of_isFlowInvariant`
* `PDEBase.Control.hasDerivAt_integral_flow_closedMeasure`
-/

set_option autoImplicit false

open scoped BoundedContinuousFunction

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section

namespace PDEBase.Control

open AnalysisBase.Domains PDEBase.HamiltonJacobi

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-! ### Measurability of the flow on the torus -/

/-- The lift from `𝕋ⁿ × ℝⁿ` to `ℝⁿ × ℝⁿ` is measurable. -/
lemma measurable_torusPhaseLift (n : ℕ) : Measurable (torusPhaseLift n) :=
  ((torusSection_measurable n).comp measurable_fst).prodMk measurable_snd

/-- The projection from `ℝⁿ × ℝⁿ` to `𝕋ⁿ × ℝⁿ` is continuous. -/
lemma continuous_torusPhaseProj (n : ℕ) : Continuous (torusPhaseProj n) :=
  ((continuous_torusQuotient n).comp continuous_fst).prodMk continuous_snd

/-- The flow on `ℝⁿ × ℝⁿ`, as a function of time and initial datum on the torus, is measurable. -/
lemma measurable_flow_lift_prod (hL : IsPeriodicTonelli L θ) :
    Measurable (fun p : ℝ × TorusPhase n => eulerLagrangeFlow L p.1 (torusPhaseLift n p.2)) :=
  (continuous_eulerLagrangeFlow hL).measurable.comp
    (measurable_fst.prodMk ((measurable_torusPhaseLift n).comp measurable_snd))

/-- At each time the flow on `ℝⁿ × ℝⁿ`, composed with the lift, is measurable. -/
lemma measurable_flow_lift (hL : IsPeriodicTonelli L θ) (t : ℝ) :
    Measurable (fun q : TorusPhase n => eulerLagrangeFlow L t (torusPhaseLift n q)) :=
  (measurable_flow_lift_prod hL).comp (measurable_const.prodMk measurable_id)

/-- Every time-`t` map of the flow on `𝕋ⁿ × ℝⁿ` is measurable. -/
lemma measurable_torusEulerLagrangeFlow (hL : IsPeriodicTonelli L θ) (t : ℝ) :
    Measurable (torusEulerLagrangeFlow L t) :=
  (continuous_torusPhaseProj n).measurable.comp (measurable_flow_lift hL t)

/-- **Definition 7.8 as printed** (project lemma for Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, label `def: flow invariant`, `chapter-weakkam.tex`, lines 327–333): for a
periodic Tonelli Lagrangian and a finite measure `μ` on `𝕋ⁿ × ℝⁿ`, `μ` is flow invariant in the
sense of `IsFlowInvariant` (every time-`t` map preserves `μ`) if and only if
`∫ ψ(Φ_t(x, v)) dμ = ∫ ψ dμ` for every bounded continuous `ψ` and every `t`, the book's form. -/
theorem isFlowInvariant_iff_integral {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (μ : MeasureTheory.Measure (TorusPhase n))
    [MeasureTheory.IsFiniteMeasure μ] :
    IsFlowInvariant L μ ↔ ∀ (t : ℝ) (ψ : TorusPhase n →ᵇ ℝ),
      ∫ q, ψ (torusEulerLagrangeFlow L t q) ∂μ = ∫ q, ψ q ∂μ := by
  constructor
  · intro h t ψ
    have hmeas := measurable_torusEulerLagrangeFlow hL t
    rw [← integral_map hmeas.aemeasurable ψ.continuous.aestronglyMeasurable, (h t).map_eq]
  · intro h t
    have hmeas := measurable_torusEulerLagrangeFlow hL t
    refine ⟨hmeas, ?_⟩
    have : IsFiniteMeasure (μ.map (torusEulerLagrangeFlow L t)) := inferInstance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ => ?_
    rw [integral_map hmeas.aemeasurable ψ.continuous.aestronglyMeasurable]
    exact h t ψ


/-! ### Periodic functions and the flow -/

/-- A `ℤⁿ`-periodic function takes the same value at a point of `ℝⁿ` and at the representative
of its class in the unit cell. -/
lemma periodic_section_quotient {E : Type*} {f : Euc n → E} (hf : IsPeriodic f) (x : Euc n) :
    f (torusSection n (torusQuotient n x)) = f x := by
  have h : torusQuotient n (torusSection n (torusQuotient n x)) = torusQuotient n x :=
    (cellEquiv n).symm_apply_apply (torusQuotient n x)
  obtain ⟨k, hk⟩ := (torusQuotient_eq_iff _ _).1 h
  rw [hk]
  exact hf k x

/-- The gradient of a `ℤⁿ`-periodic function is `ℤⁿ`-periodic. -/
lemma isPeriodic_gradient_of {φ : Euc n → ℝ} (hφ : IsPeriodic φ) : IsPeriodic (gradient φ) :=
  fun k x => gradient_add_lattice_of_isPeriodic hφ x k

/-- The gradient of a `C¹` function is continuous. -/
lemma continuous_gradient_of {φ : Euc n → ℝ} (hφ : ContDiff ℝ 1 φ) : Continuous (gradient φ) :=
  (InnerProductSpace.toDual ℝ (Euc n)).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)

/-- A continuous `ℤⁿ`-periodic function is bounded. -/
lemma exists_bound_of_isPeriodic {E : Type*} [NormedAddCommGroup E] {f : Euc n → E}
    (hf : Continuous f) (hper : IsPeriodic f) : ∃ M, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_periodic_prod (f := fun z : Euc n × Euc n => f z.1)
    (hf.comp continuous_fst) (fun k y v => hper k y) 0
  exact ⟨max M 0, le_max_right _ _, fun x => (hM x 0 (by simp)).trans (le_max_left _ _)⟩

/-- Every initial datum has an Euler–Lagrange curve that gives the flow at all times. -/
lemma exists_flow_curve (hL : IsPeriodicTonelli L θ) (z : Euc n × Euc n) :
    ∃ γ : ℝ → Euc n, IsEulerLagrangeCurve L γ ∧ γ 0 = z.1 ∧ deriv γ 0 = z.2 ∧
      ∀ t, eulerLagrangeFlow L t z = (γ t, deriv γ t) := by
  obtain ⟨γ, ⟨h1, h2, h3⟩, -⟩ := existsUnique_eulerLagrangeCurve hL z
  exact ⟨γ, h1, h2, h3, eulerLagrangeFlow_eq hL h1 h2 h3⟩

/-- The flow at time `0` is the identity. -/
lemma eulerLagrangeFlow_zero (hL : IsPeriodicTonelli L θ) (z : Euc n × Euc n) :
    eulerLagrangeFlow L 0 z = z := by
  obtain ⟨γ, -, h0, hd0, h⟩ := exists_flow_curve hL z
  rw [h 0, h0, hd0]

/-- The integrand `⟪v, Dφ(x)⟫` of the closedness condition, as a function on `ℝⁿ × ℝⁿ`. -/
def phaseDeriv (φ : Euc n → ℝ) (z : Euc n × Euc n) : ℝ := inner ℝ z.2 (gradient φ z.1)

/-- Along the flow, `φ` has derivative `⟪γ', Dφ(γ)⟫`. -/
lemma hasDerivAt_comp_flow (hL : IsPeriodicTonelli L θ) {φ : Euc n → ℝ} (hφ : ContDiff ℝ 1 φ)
    (z : Euc n × Euc n) (t : ℝ) :
    HasDerivAt (fun s => φ (eulerLagrangeFlow L s z).1)
      (phaseDeriv φ (eulerLagrangeFlow L t z)) t := by
  obtain ⟨γ, hγ, -, -, h⟩ := exists_flow_curve hL z
  simp only [h]
  have h1 : HasDerivAt γ (deriv γ t) t := (hγ.1.differentiable one_ne_zero t).hasDerivAt
  have h2 : HasFDerivAt φ (fderiv ℝ φ (γ t)) (γ t) :=
    ((hφ.differentiable one_ne_zero) (γ t)).hasFDerivAt
  have h3 := h2.comp_hasDerivAt t h1
  have e : inner ℝ (deriv γ t) (gradient φ (γ t)) = fderiv ℝ φ (γ t) (deriv γ t) := by
    rw [real_inner_comm, inner_gradient_left]
  unfold phaseDeriv
  simp only
  rw [e]
  exact h3

/-- `⟪v, Dφ(x)⟫` is continuous for a `C¹` function `φ`. -/
lemma continuous_phaseDeriv {φ : Euc n → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (phaseDeriv φ) :=
  continuous_snd.inner ((continuous_gradient_of hφ).comp continuous_fst)

/-- The flow on the torus, read through `ℝⁿ × ℝⁿ`: the velocity is unchanged and the position
is taken modulo `ℤⁿ`, which `φ` and its gradient do not see. -/
lemma phaseDeriv_torusFlow {φ : Euc n → ℝ} (hφ : IsPeriodic φ) (t : ℝ) (q : TorusPhase n) :
    inner ℝ (torusEulerLagrangeFlow L t q).2
      (gradient φ (torusSection n (torusEulerLagrangeFlow L t q).1)) =
      phaseDeriv φ (eulerLagrangeFlow L t (torusPhaseLift n q)) := by
  unfold torusEulerLagrangeFlow torusPhaseProj phaseDeriv
  simp only
  rw [periodic_section_quotient (isPeriodic_gradient_of hφ)]

/-- Likewise for the value of `φ`. -/
lemma value_torusFlow {φ : Euc n → ℝ} (hφ : IsPeriodic φ) (t : ℝ) (q : TorusPhase n) :
    φ (torusSection n (torusEulerLagrangeFlow L t q).1) =
      φ (eulerLagrangeFlow L t (torusPhaseLift n q)).1 := by
  unfold torusEulerLagrangeFlow torusPhaseProj
  simp only
  rw [periodic_section_quotient hφ]

/-- Invariance of the integral of a measurable function under the flow. -/
lemma integral_comp_flow (hL : IsPeriodicTonelli L θ) {μ : Measure (TorusPhase n)}
    (hμ : IsFlowInvariant L μ) {g : TorusPhase n → ℝ} (hg : Measurable g) (t : ℝ) :
    ∫ q, g (torusEulerLagrangeFlow L t q) ∂μ = ∫ q, g q ∂μ := by
  rw [← integral_map (measurable_torusEulerLagrangeFlow hL t).aemeasurable hg.aestronglyMeasurable,
    (hμ t).map_eq]

/-- A bounded measurable function is integrable for a finite measure. -/
lemma integrable_of_bounded {μ : Measure (TorusPhase n)} [IsFiniteMeasure μ]
    {f : TorusPhase n → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ q, ‖f q‖ ≤ C) :
    Integrable f μ :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable (ae_of_all _ hC)

/-- **Lemma 7.17** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-weakkam.tex`, lines 665–668): for a periodic Tonelli Lagrangian, a flow-invariant
probability measure `μ` on `𝕋ⁿ × ℝⁿ` with `∫ |v| dμ < ∞` is closed. The integrability is not in
the book; its proof differentiates `∫ φ(π Φ_t) dμ` under the integral, which needs it, and an
invariant probability measure need not have it. -/
theorem isClosedMeasure_of_isFlowInvariant {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {μ : MeasureTheory.ProbabilityMeasure (TorusPhase n)}
    (hμ : IsFlowInvariant L (μ : MeasureTheory.Measure (TorusPhase n)))
    (hv : MeasureTheory.Integrable (fun q : TorusPhase n => ‖q.2‖)
      (μ : MeasureTheory.Measure (TorusPhase n))) :
    IsClosedMeasure (μ : MeasureTheory.Measure (TorusPhase n)) := by
  refine ⟨hv, fun φ hφ hper => ?_⟩
  set m : Measure (TorusPhase n) := (μ : Measure (TorusPhase n)) with hm
  have : IsProbabilityMeasure m := μ.prop
  have hgrad := continuous_gradient_of hφ
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_isPeriodic hgrad (isPeriodic_gradient_of hper)
  obtain ⟨B, hB0, hB⟩ := exists_bound_of_isPeriodic hφ.continuous hper
  set g : TorusPhase n → ℝ := fun q => inner ℝ q.2 (gradient φ (torusSection n q.1)) with hg
  have hg_meas : Measurable g :=
    measurable_snd.inner (hgrad.measurable.comp ((torusSection_measurable n).comp measurable_fst))
  have hg_bound : ∀ q, ‖g q‖ ≤ M * ‖q.2‖ := fun q => by
    calc ‖g q‖ ≤ ‖q.2‖ * ‖gradient φ (torusSection n q.1)‖ := norm_inner_le_norm _ _
      _ ≤ ‖q.2‖ * M := by gcongr; exact hM _
      _ = M * ‖q.2‖ := mul_comm _ _
  have hg_int : Integrable g m :=
    Integrable.mono' (hv.const_mul M) hg_meas.aestronglyMeasurable (ae_of_all _ hg_bound)
  have hFlowMeas : Measurable (fun p : ℝ × TorusPhase n =>
      torusEulerLagrangeFlow L p.1 p.2) :=
    (continuous_torusPhaseProj n).measurable.comp (measurable_flow_lift_prod hL)
  set H : ℝ × TorusPhase n → ℝ := fun p => g (torusEulerLagrangeFlow L p.1 p.2) with hH
  have hH_meas : Measurable H := hg_meas.comp hFlowMeas
  have hint : Integrable H ((volume.restrict (Ioc (0 : ℝ) 1)).prod m) := by
    rw [integrable_prod_iff hH_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun s => ?_, ?_⟩
    · exact ((hμ s).integrable_comp hg_meas.aestronglyMeasurable).2 hg_int
    · have : (fun s : ℝ => ∫ q, ‖H (s, q)‖ ∂m) = fun _ => ∫ q, ‖g q‖ ∂m :=
        funext fun s => integral_comp_flow hL hμ hg_meas.norm s
      rw [this]
      exact integrable_const _
  have hswap := integral_integral_swap (f := fun s q => H (s, q)) hint
  have hq : ∀ q, ∫ s in Ioc (0 : ℝ) 1, H (s, q) =
      φ (torusSection n (torusEulerLagrangeFlow L 1 q).1) - φ (torusSection n q.1) := by
    intro q
    have e1 : ∀ s, H (s, q) = phaseDeriv φ (eulerLagrangeFlow L s (torusPhaseLift n q)) :=
      fun s => phaseDeriv_torusFlow hper s q
    simp_rw [e1]
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => φ (eulerLagrangeFlow L s (torusPhaseLift n q)).1)
        (fun s _ => hasDerivAt_comp_flow hL hφ _ s)
        ((continuous_phaseDeriv hφ |>.comp
          ((continuous_eulerLagrangeFlow hL).comp
            (continuous_id.prodMk continuous_const))).intervalIntegrable _ _),
      eulerLagrangeFlow_zero hL, value_torusFlow hper]
    rfl
  have hψ_meas : Measurable (fun q : TorusPhase n => φ (torusSection n q.1)) :=
    hφ.continuous.measurable.comp ((torusSection_measurable n).comp measurable_fst)
  have hψ_int : Integrable (fun q : TorusPhase n => φ (torusSection n q.1)) m :=
    integrable_of_bounded hψ_meas fun q => hB _
  have hψ_int' : Integrable
      (fun q : TorusPhase n => φ (torusSection n (torusEulerLagrangeFlow L 1 q).1)) m :=
    integrable_of_bounded (hψ_meas.comp (measurable_torusEulerLagrangeFlow hL 1))
      fun q => hB _
  have hR : ∫ q, (∫ s in Ioc (0 : ℝ) 1, H (s, q)) ∂m = 0 := by
    simp_rw [hq]
    rw [integral_sub hψ_int' hψ_int,
      integral_comp_flow hL hμ (g := fun q => φ (torusSection n q.1)) hψ_meas 1, sub_self]
  have hLq : ∀ s : ℝ, ∫ q, H (s, q) ∂m = ∫ q, g q ∂m := fun s =>
    integral_comp_flow hL hμ hg_meas s
  simp_rw [hLq] at hswap
  rw [hR] at hswap
  simpa using hswap


/-! ### A bound of the speed along the flow -/

/-- The upper Taylor bound at `v = 0`: `⟪D_vL(y, v), v⟫ - L(y, v) ≤ ‖v‖² / (2θ) - L(y, 0)`. -/
lemma inner_DvL_sub_le (hL : IsPeriodicTonelli L θ) (y v : Euc n) :
    inner ℝ (DvL L y v) v - L y v ≤ θ⁻¹ * ‖v‖ ^ 2 / 2 - L y 0 := by
  have h := hL.taylor_upper y v (-v)
  rw [add_neg_cancel, norm_neg, map_neg] at h
  have hfd : fderiv ℝ (L y) v v = inner ℝ (DvL L y v) v := by
    unfold DvL; rw [inner_gradient_left]
  rw [hfd] at h
  linarith

/-- **The speed along the flow grows at most linearly in the initial speed.** Conservation of
energy, `θ ‖v(x, p)‖² / 2 - L(x, 0) ≤ H(x, p)` and `H(x, D_vL(x, v)) ≤ ‖v‖² / (2θ) - L(x, 0)`
bound the speed at every time by `C (1 + |v|)`, with `C` independent of the initial datum. -/
lemma flow_speed_bound (hL : IsPeriodicTonelli L θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Euc n × Euc n) (t : ℝ),
      ‖(eulerLagrangeFlow L t z).2‖ ≤ C * (1 + ‖z.2‖) := by
  have hθ := hL.theta_pos
  obtain ⟨B, hB0, hB⟩ := exists_bound_of_isPeriodic (E := ℝ) (f := fun y => L y 0)
    (hL.contDiff.continuous.comp (continuous_id.prodMk continuous_const))
    (fun k x => hL.periodic 0 k x)
  set K : ℝ := 1 / θ + 1 + 4 * B / θ with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, hK0, fun z t => ?_⟩
  obtain ⟨γ, hγ, h0, hd0, h⟩ := exists_flow_curve hL z
  rw [h t]
  change ‖deriv γ t‖ ≤ _
  have hz : ∀ s, HasDerivAt (fun r => (γ r, DvL L (γ r) (deriv γ r)))
      ((fun _ : ℝ => (1 : ℝ)) s • elField L (γ s, DvL L (γ s) (deriv γ s))) s := fun s => by
    simp only [one_smul]
    exact hasDerivAt_momentumCurve hL hγ s
  have hE := energy_const_of_hasDerivAt hL hz t
  simp only at hE
  have hlow := coercive_hamOfTonelli hL (γ t) (DvL L (γ t) (deriv γ t))
  rw [velOfMom_DvL' hL] at hlow
  have hup : hamOfTonelli L (γ 0) (DvL L (γ 0) (deriv γ 0)) ≤
      θ⁻¹ * ‖deriv γ 0‖ ^ 2 / 2 - L (γ 0) 0 := by
    unfold hamOfTonelli
    rw [velOfMom_DvL' hL]
    exact inner_DvL_sub_le hL _ _
  rw [← hE] at hup
  have hLt := abs_le.1 (by simpa using hB (γ t) : |L (γ t) 0| ≤ B)
  have hL0 := abs_le.1 (by simpa using hB (γ 0) : |L (γ 0) 0| ≤ B)
  set a := ‖deriv γ t‖ with ha
  set b := ‖z.2‖ with hb
  have hb0 : 0 ≤ b := norm_nonneg _
  have ha0 : 0 ≤ a := norm_nonneg _
  rw [hd0] at hup
  have h1 : θ * a ^ 2 / 2 ≤ 2 * B + θ⁻¹ * b ^ 2 / 2 := by linarith [hLt.2, hL0.1]
  have h2 : a ^ 2 ≤ 4 * B / θ + (1 / θ) ^ 2 * b ^ 2 := by
    rw [← sub_nonneg]
    have : 4 * B / θ + (1 / θ) ^ 2 * b ^ 2 - a ^ 2 =
        (2 / θ) * (2 * B + θ⁻¹ * b ^ 2 / 2 - θ * a ^ 2 / 2) := by
      field_simp
      ring
    rw [this]
    exact mul_nonneg (by positivity) (by linarith)
  have hK1 : 1 / θ ≤ K := by rw [hK]; have : 0 ≤ 4 * B / θ := by positivity
                             linarith
  have hK3 : 1 ≤ K := by rw [hK]; have : 0 ≤ 4 * B / θ := by positivity
                         have : 0 ≤ 1 / θ := by positivity
                         linarith
  have hK2 : 4 * B / θ ≤ K := by rw [hK]; have : 0 ≤ 1 / θ := by positivity
                                 linarith
  have e1 : 4 * B / θ ≤ K ^ 2 := hK2.trans (by nlinarith)
  have e2 : (1 / θ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by positivity) hK1 2
  have e3 : K ^ 2 * (1 + b ^ 2) ≤ (K * (1 + b)) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg K) hb0]
  have e4 : a ^ 2 ≤ (K * (1 + b)) ^ 2 := by
    calc a ^ 2 ≤ 4 * B / θ + (1 / θ) ^ 2 * b ^ 2 := h2
      _ ≤ K ^ 2 + K ^ 2 * b ^ 2 := by
        gcongr
      _ = K ^ 2 * (1 + b ^ 2) := by ring
      _ ≤ _ := e3
  have := abs_le_of_sq_le_sq e4 (by positivity)
  rwa [abs_of_nonneg ha0] at this

/-- **Lemma 7.20, corrected** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`lem: f invariant`, `chapter-weakkam.tex`, lines 773–780, and finding `TRAN-LEM-7-20-CONSTANT`):
for a periodic Tonelli Lagrangian `L`, a closed probability measure `ν` on `𝕋ⁿ × ℝⁿ` and a `C¹`
`ℤⁿ`-periodic `f`, the function `t ↦ ∫ f(π Φ_t(x, v)) dν(x, v)` has derivative `0` at `t = 0`.
The book says that the function is constant, which is false (see the finding); its proof shows
this derivative at `0`. -/
theorem hasDerivAt_integral_flow_closedMeasure {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {ν : MeasureTheory.ProbabilityMeasure (TorusPhase n)}
    (hν : IsClosedMeasure (ν : MeasureTheory.Measure (TorusPhase n)))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) (hf_per : IsPeriodic f) :
    HasDerivAt (fun t : ℝ => ∫ q, f (eulerLagrangeFlow L t (torusPhaseLift n q)).1
      ∂(ν : MeasureTheory.Measure (TorusPhase n))) 0 0 := by
  have : IsProbabilityMeasure (ν : Measure (TorusPhase n)) := ν.prop
  set m : Measure (TorusPhase n) := (ν : Measure (TorusPhase n)) with hm
  obtain ⟨C, hC0, hC⟩ := flow_speed_bound hL
  have hgrad := continuous_gradient_of hf
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_isPeriodic hgrad (isPeriodic_gradient_of hf_per)
  obtain ⟨B, hB0, hB⟩ := exists_bound_of_isPeriodic hf.continuous hf_per
  have hF_meas : ∀ t : ℝ, Measurable (fun q : TorusPhase n =>
      f (eulerLagrangeFlow L t (torusPhaseLift n q)).1) := fun t =>
    hf.continuous.measurable.comp (measurable_fst.comp (measurable_flow_lift hL t))
  have hF'_meas : ∀ t : ℝ, Measurable (fun q : TorusPhase n =>
      phaseDeriv f (eulerLagrangeFlow L t (torusPhaseLift n q))) := fun t =>
    (continuous_phaseDeriv hf).measurable.comp (measurable_flow_lift hL t)
  have hbound : ∀ (t : ℝ) (q : TorusPhase n),
      ‖phaseDeriv f (eulerLagrangeFlow L t (torusPhaseLift n q))‖ ≤ (M * C) * (1 + ‖q.2‖) :=
    fun t q => by
      set w := eulerLagrangeFlow L t (torusPhaseLift n q) with hw
      have h1 := hC (torusPhaseLift n q) t
      have h2 : ‖gradient f w.1‖ ≤ M := hM _
      calc ‖phaseDeriv f w‖ ≤ ‖w.2‖ * ‖gradient f w.1‖ := norm_inner_le_norm _ _
        _ ≤ (C * (1 + ‖q.2‖)) * M :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = (M * C) * (1 + ‖q.2‖) := by ring
  have hbi : Integrable (fun q : TorusPhase n => (M * C) * (1 + ‖q.2‖)) m :=
    ((integrable_const (1 : ℝ)).add hν.1).const_mul _
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := m)
    (F := fun (t : ℝ) (q : TorusPhase n) => f (eulerLagrangeFlow L t (torusPhaseLift n q)).1)
    (F' := fun (t : ℝ) (q : TorusPhase n) =>
      phaseDeriv f (eulerLagrangeFlow L t (torusPhaseLift n q)))
    (x₀ := 0) (s := univ) univ_mem
    (Eventually.of_forall fun t => (hF_meas t).aestronglyMeasurable)
    (integrable_of_bounded (hF_meas 0) fun q => hB _) (hF'_meas 0).aestronglyMeasurable
    (ae_of_all _ fun q t _ => hbound t q) hbi
    (ae_of_all _ fun q t _ => hasDerivAt_comp_flow hL hf _ t)
  have h0 : ∫ q, phaseDeriv f (eulerLagrangeFlow L 0 (torusPhaseLift n q)) ∂m = 0 := by
    have : ∀ q : TorusPhase n, phaseDeriv f (eulerLagrangeFlow L 0 (torusPhaseLift n q)) =
        inner ℝ q.2 (gradient f (torusSection n q.1)) := fun q => by
      rw [eulerLagrangeFlow_zero hL]
      rfl
    simp_rw [this]
    exact hν.2 f hf hf_per
  rw [h0] at key
  exact key.2

/-- **Theorem 7.9, Mather's minimization problem** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `thm: another char of H bar at 0`, `chapter-weakkam.tex`, lines 337–343):
for a periodic Tonelli Lagrangian `L` and `c = H̄(0)`, `-c` is the least value of `∫ L dμ` over the
flow-invariant probability measures `μ` on `𝕋ⁿ × ℝⁿ` for which `L` is integrable. -/
theorem isLeast_integral_flowInvariant {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} (hc : IsCellConstant (hamOfTonelli L) 0 c) :
    IsLeast {r : ℝ | ∃ μ : MeasureTheory.ProbabilityMeasure (TorusPhase n),
      IsFlowInvariant L (μ : MeasureTheory.Measure (TorusPhase n)) ∧
        MeasureTheory.Integrable (torusLagrangian L) (μ : MeasureTheory.Measure (TorusPhase n)) ∧
        r = ∫ q, torusLagrangian L q ∂(μ : MeasureTheory.Measure (TorusPhase n))} (-c) :=
  isLeast_integral_flowInvariant_aux hL hc

/-- **Lemma 7.12** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`lem: invariant of points in Mather set`, `chapter-weakkam.tex`, lines 427–435): for a periodic
Tonelli Lagrangian `L`, a continuous periodic solution `u` of the cell problem `H(x, Du) = c`
(so `c = H̄(0)`), a point `(x, v)` of the Mather set (in the lift) and `t ≤ t'`,
`u(π Φ_{t'}(x, v)) - u(π Φ_t(x, v)) = ∫ₜ^{t'} (L(Φ_s(x, v)) + c) ds`. -/
theorem isCalibrated_matherSet {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : Continuous u) (hu_per : IsPeriodic u)
    (hu : IsCellSolution (hamOfTonelli L) 0 c u)
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hz : z ∈ matherSet L)
    {t t' : ℝ} (htt' : t ≤ t') :
    u (eulerLagrangeFlow L t' z).1 - u (eulerLagrangeFlow L t z).1 =
      ∫ s in t..t', (L (eulerLagrangeFlow L s z).1 (eulerLagrangeFlow L s z).2 + c) :=
  isCalibrated_matherSet_aux hL hu_cont hu_per hu hz htt'

/-- **Lemma 7.13** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-weakkam.tex`, lines 455–461): for a periodic Tonelli Lagrangian `L` and `c = H̄(0)`, the
Mather set lies in the energy level `H(x, D_vL(x, v)) = c`. -/
theorem matherSet_subset_energyLevel {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} (hc : IsCellConstant (hamOfTonelli L) 0 c) :
    matherSet L ⊆
      {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        hamOfTonelli L z.1 (DvL L z.1 z.2) = c} :=
  matherSet_subset_energyLevel_aux hL hc

/-- **Theorem 7.14, the projected Mather set is a uniqueness set** (Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, label `thm: Mather set as uniqueness set`,
`chapter-weakkam.tex`, lines 475–480): for a periodic Tonelli Lagrangian `L`, two continuous
periodic solutions of the cell problem `H(x, Du) = c` that agree on the projected Mather set are
equal. -/
theorem eq_of_eqOn_projectedMatherSet {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁_cont : Continuous u₁) (hu₁_per : IsPeriodic u₁)
    (hu₁ : IsCellSolution (hamOfTonelli L) 0 c u₁)
    (hu₂_cont : Continuous u₂) (hu₂_per : IsPeriodic u₂)
    (hu₂ : IsCellSolution (hamOfTonelli L) 0 c u₂)
    (heq : Set.EqOn u₁ u₂ (projectedMatherSet L)) : u₁ = u₂ :=
  eq_of_eqOn_projectedMatherSet_aux hL hu₁_cont hu₁_per hu₁ hu₂_cont hu₂_per hu₂ heq

/-- **Theorem 7.15** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: Lipschitz graph thm 1`, `chapter-weakkam.tex`, lines 516–523): for a periodic Tonelli
Lagrangian `L` there is `C`, depending only on `L`, such that every continuous periodic solution
`u` of the cell problem `H(x, Du) = c` satisfies `|u(x + h) + u(x - h) - 2u(x)| ≤ C|h|²` for all
`x` in the projected Mather set and all `h`. -/
theorem secondDifference_le_projectedMatherSet {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) :
    ∃ C : ℝ, ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ), Continuous u → IsPeriodic u →
      IsCellSolution (hamOfTonelli L) 0 c u → ∀ x ∈ projectedMatherSet L,
        ∀ h : EuclideanSpace ℝ (Fin n), |u (x + h) + u (x - h) - 2 * u x| ≤ C * ‖h‖ ^ 2 :=
  secondDifference_le_projectedMatherSet_aux hL

/-- **Theorem 7.16, the Lipschitz graph theorem** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `thm: Lipschitz graph thm 2`, `chapter-weakkam.tex`, lines 577–591): for a
periodic Tonelli Lagrangian `L` there is `C`, depending only on `L`, such that every continuous
periodic solution `u` of the cell problem `H(x, Du) = c` is differentiable at every point `x` of
the projected Mather set, with (i) `|u(y) - u(x) - Du(x) · (y - x)| ≤ C|y - x|²` for all `y`, and
(ii) `|Du(x) - Du(y)| ≤ C|x - y|` for all `x, y` in the projected Mather set. -/
theorem lipschitzGraph_projectedMatherSet {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) :
    ∃ C : ℝ, ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ), Continuous u → IsPeriodic u →
      IsCellSolution (hamOfTonelli L) 0 c u →
        (∀ x ∈ projectedMatherSet L, DifferentiableAt ℝ u x ∧
          ∀ y : EuclideanSpace ℝ (Fin n),
            |u y - u x - inner ℝ (gradient u x) (y - x)| ≤ C * ‖y - x‖ ^ 2) ∧
        ∀ x ∈ projectedMatherSet L, ∀ y ∈ projectedMatherSet L,
          ‖gradient u x - gradient u y‖ ≤ C * ‖x - y‖ :=
  lipschitzGraph_projectedMatherSet_aux hL

/-- **Theorem 7.18, the relaxed problem** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `thm: relaxed problem for H bar at 0`, `chapter-weakkam.tex`, lines
692–698): for a periodic Tonelli Lagrangian `L` and `c = H̄(0)`, `-c` is the least value of
`∫ L dν` over the closed probability measures `ν` on `𝕋ⁿ × ℝⁿ` for which `L` is integrable. -/
theorem isLeast_integral_closedMeasure {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} (hc : IsCellConstant (hamOfTonelli L) 0 c) :
    IsLeast {r : ℝ | ∃ ν : MeasureTheory.ProbabilityMeasure (TorusPhase n),
      IsClosedMeasure (ν : MeasureTheory.Measure (TorusPhase n)) ∧
        MeasureTheory.Integrable (torusLagrangian L) (ν : MeasureTheory.Measure (TorusPhase n)) ∧
        r = ∫ q, torusLagrangian L q ∂(ν : MeasureTheory.Measure (TorusPhase n))} (-c) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv_cont, hv_per, hv⟩ := id hc
    obtain ⟨μ, hinv, hv_int, hL_int, heq, -⟩ :=
      exists_timeAverage_matherMeasure hL hv_cont hv_per hv 0
    exact ⟨μ, isClosedMeasure_of_isFlowInvariant hL hinv hv_int, hL_int, heq.symm⟩
  · rintro r ⟨ν, hν, hL_int, rfl⟩
    exact neg_le_integral_of_isClosedMeasure hL hc ν hν hL_int

/-- **Theorem 7.45** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: Mather subset Aubry`, `chapter-weakkam.tex`, lines 1970–1976): for a periodic Tonelli
Lagrangian `L` and `c = H̄(0)`, the projected Mather set is contained in the projected Aubry set
(both in the lift to `ℝⁿ`). -/
theorem projectedMatherSet_subset_projectedAubrySet {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} (hc : IsCellConstant (hamOfTonelli L) 0 c) :
    projectedMatherSet L ⊆ projectedAubrySet (hamOfTonelli L) c :=
  projectedMatherSet_subset_projectedAubrySet_aux hL hc

end PDEBase.Control

end
