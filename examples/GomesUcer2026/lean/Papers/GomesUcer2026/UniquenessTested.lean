/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.UniquenessAdmissible

/-!
# Equation `transport-test-convexity.flip` (`main.tex` 3776-3800)

For a solution `(m,u)` (Assumption 5 via `HighestOrderFree`, and `SeparatedDeviation`) and every
`StrictTest` value `υ`: `∫ m₀ (υ(0) - u(0)) ≤ ∫ m (-υ_t^{ac} + H(Dυ, m))`, with the integrand
integrable.

The proof is the paper's: `υ_n = constTest` is an admissible `C¹` test (`admissible_of_c1Test`),
`transport_tested` gives the transport inequality, convexity of `H(z,·,m)` and
`m(-u_t^{ac} + H(Du,m)) = 0` turn it into `∫ m₀ (υ_n(0) - u(0)) ≤ ∫ stepA(υ_n)`, and
`hjb_no_shift` with the trace convergence (`tendsto_trace_constTest`) passes to the limit.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Tested

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {f : ℝ≥0 → ℝ} {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ} {υ : Q d → ℝ} {gυ : Q d → E d} {τυ : SignedMeasure (Q d)}
  {aυ bυ : UnitAddTorus (Fin d) → ℝ}

/-- **`transport-test-convexity.flip`** (`main.tex` 3776-3800). -/
theorem tested_flip (hR : HighestOrderFree D) {c : ℝ} (hsep : SeparatedDeviation D f c)
    (hsol : IsMFGSolutionCyl D m u gr τ a bT) (h4 : FourBounds T α β m gr τ)
    (h5 : FifthBound T β D.H gr τ) (hυ : StrictTest D υ gυ τυ aυ bυ) :
    Integrable (fun z => m z * (-(τυ.rnDeriv (cylinderMeasure d T) z) +
      D.H z (gυ z) (Real.toNNReal (m z)))) (cylinderMeasure d T) ∧
    (∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d) ≤
      ∫ z, m z * (-(τυ.rnDeriv (cylinderMeasure d T) z) +
        D.H z (gυ z) (Real.toNNReal (m z))) ∂cylinderMeasure d T := by
  have hT := D.hT
  have hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T) := h4.1
  have hm0 := hsol.density_nonneg
  have hm1 := hsol.density_integrable
  have hvi := strong_is_weak_cyl D hsol h4
  obtain ⟨M⟩ := exists_mollifiers d
  obtain ⟨P⟩ := Step2Params.nonempty hT τυ
  set φ : ℕ → C1PeriodicTest d := fun n => constTest D M P hT hυ.bv.2.1 n with hφ
  have hadm := fun n => admissible_of_c1Test D hm0 hm1 (φ n)
    (constTest_terminal_le D M P hT hυ.bv.2.1 n)
  -- the stepA inequality
  have hstep : ∀ n, (∫ x, D.m₀ x * ((φ n).toCylinder (0, x) - a x) ∂torusMeasure d) ≤
      ∫ z, stepA D m m (testGradient (φ n)) (φ n).timeDeriv z ∂cylinderMeasure d T := by
    intro n
    obtain ⟨hint, hineq⟩ := transport_tested D hR hvi h4 h5 (hadm n)
    refine hineq.trans (integral_mono_ae hint (integrable_stepA_seq_m D hm hm0 (φ n)) ?_)
    have hdt : Integrable (φ n).timeDeriv (cylinderMeasure d T) :=
      ((φ n).timeDeriv_memLp_top T).integrable le_top
    filter_upwards [rnDeriv_withDensityᵥ (μ := cylinderMeasure d T) (f := (φ n).timeDeriv) hdt,
      H_tangent D, hsol.hj_eq, hm0] with z hrn htan heq hz
    have h1 := htan (gr z) (testGradient (φ n) z) (Real.toNNReal (m z))
    have e0 : m z * (-(τ.rnDeriv (cylinderMeasure d T) z) +
        D.H z (gr z) (Real.toNNReal (m z))) = 0 := by
      rcases hz.lt_or_eq with h | h
      · rw [heq h, mul_zero]
      · rw [← h, zero_mul]
    simp only [transportIntegrand, stepA]
    rw [hrn]
    have h2 : m z * (inner ℝ (D.G z (gr z) (Real.toNNReal (m z))) (testGradient (φ n) z - gr z)) ≤
        m z * (D.H z (testGradient (φ n) z) (Real.toNNReal (m z)) -
          D.H z (gr z) (Real.toNNReal (m z))) :=
      mul_le_mul_of_nonneg_left (by linarith) hz
    nlinarith [e0, h2]
  -- the traces
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_bound_m₀ D
  have haυ : Integrable aυ (torusMeasure d) := hυ.traces.2.2.1
  have ha : Integrable a (torusMeasure d) := hsol.traces.2.2.1
  have hφ0 : ∀ n, Integrable (fun x => (φ n).toCylinder (0, x)) (torusMeasure d) := fun n =>
    ((φ n).slice_memLp_top 0).integrable le_top
  have htr := tendsto_trace_constTest D M P hT hυ.bv hυ.traces
  have hTn : Tendsto (fun n => ∫ x, D.m₀ x * ((φ n).toCylinder (0, x) - a x) ∂torusMeasure d)
      atTop (𝓝 (∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by simpa using htr.const_mul M₀)
    have e : (∫ x, D.m₀ x * ((φ n).toCylinder (0, x) - a x) ∂torusMeasure d) -
        (∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d) =
        ∫ x, D.m₀ x * ((φ n).toCylinder (0, x) - aυ x) ∂torusMeasure d := by
      have i1 : Integrable (fun x => D.m₀ x * ((φ n).toCylinder (0, x) - a x))
          (torusMeasure d) := integrable_m₀_mul D ((hφ0 n).sub ha)
      have i2 : Integrable (fun x => D.m₀ x * (aυ x - a x)) (torusMeasure d) :=
        integrable_m₀_mul D (haυ.sub ha)
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only; ring
    rw [e]
    have hg : Integrable (fun x => M₀ * |(φ n).toCylinder (0, x) - aυ x|) (torusMeasure d) :=
      (((hφ0 n).sub haυ).abs).const_mul M₀
    calc ‖∫ x, D.m₀ x * ((φ n).toCylinder (0, x) - aυ x) ∂torusMeasure d‖
        ≤ ∫ x, M₀ * |(φ n).toCylinder (0, x) - aυ x| ∂torusMeasure d := by
          refine norm_integral_le_of_norm_le hg (Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hM₀ x) (abs_nonneg _)
      _ = M₀ * ∫ x, |(φ n).toCylinder (0, x) - aυ x| ∂torusMeasure d := integral_const_mul _ _
  -- pass to the limit
  obtain ⟨hJ1, hJ2⟩ := hjb_no_shift D hsep hm hm0 hυ M P
  set Tlim : ℝ := ∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d with hTlim
  have hlow : ∃ c0 : ℝ, ∀ᶠ n in atTop, c0 ≤ ∫ z, stepA D m m
      (testGradient (constTest D M P D.hT hυ.bv.2.1 n))
      (constTest D M P D.hT hυ.bv.2.1 n).timeDeriv z ∂cylinderMeasure d T :=
    ⟨Tlim - 1, (hTn.eventually (Ioi_mem_nhds (by linarith : Tlim - 1 < Tlim))).mono
      fun n hn => hn.le.trans (hstep n)⟩
  obtain ⟨hJint, hlim⟩ := hJ2 hlow
  refine ⟨hJint, le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := ((hlim (ε / 2) (by linarith)).and
    (hTn.eventually (Ioi_mem_nhds (by linarith : Tlim - ε / 2 < Tlim)))).exists
  have := hstep n
  linarith

end Tested

end

end Papers.GomesUcer2026
