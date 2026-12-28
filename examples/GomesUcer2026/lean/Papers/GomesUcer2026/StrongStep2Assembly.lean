/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongStep2Limit

/-!
# Step 2: assembly of Lemma `lem:upsilon-improved` from the approximation `υ_n`

Gomes and Üçer, proof of Lemma `lem:upsilon-improved` (`main.tex` 2564-2585): given the sequence
`υ_n` of smooth test values of `main.tex` 2260-2540 with

* `υ_n(T,·) = u_T`,
* `Dυ_n → Dυ` in `L^α` and `υ_n(0,·) → υ(0,·)` in `L¹` (Proposition `lem:trace-approx`),
* the asymptotic bound for the Hamiltonian term (Proposition `lem:hjb-limsup`),

the inequality `weak-sol-upsilon-improved` holds. The bound of `lem:hjb-limsup` is an inequality
between extended integrals; `Step2Approx.hjb` states it without the extended integral, in the
form that the proof gives (`main.tex` 2436-2455: the positive part of the integrand is
integrable, and if the integrals are bounded below the negative part is integrable too and the
limsup is at most the integral).

* `Step2Approx`: the data of the approximation (the hypotheses on the sequence);
* `tendsto_trace_term`: the convergence of the initial term;
* `upsilon_improved_borel`: the conclusion for a bounded Borel `μ`;
* `upsilon_improved_of_approx`: the predicate `UpsilonImproved`, from a `Step2Approx` for every
  admissible `υ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Assembly

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}

/-- **The approximation of an admissible test value** (`main.tex` 2260-2540): a sequence `υ_n` of
periodic `C¹` functions with the terminal value `u_T`, whose gradients converge in `L^α` and
whose initial values converge in `L¹` to those of `υ`, and for which `lem:hjb-limsup` holds for
every bounded Borel `μ`: the positive part of `m(-υ_t^{ac} + H(Dυ, μ))` is integrable and, when
`∫ m(-(υ_n)_t + H(Dυ_n, μ))` is bounded below along the sequence, `m(-υ_t^{ac} + H(Dυ,μ))` is
integrable and the limsup is at most its integral. -/
structure Step2Approx (m : Q d → ℝ) (gυ : Q d → E d) (τυ : SignedMeasure (Q d))
    (aυ : UnitAddTorus (Fin d) → ℝ) where
  seq : ℕ → C1PeriodicTest d
  terminal : ∀ n x, (seq n).toCylinder (T, x) = terminalValue D x
  grad : Tendsto (fun n => eLpNorm (fun z => testGradient (seq n) z - gυ z)
    (ENNReal.ofReal α) (cylinderMeasure d T)) atTop (𝓝 0)
  trace : Tendsto (fun n => ∫ x, |(seq n).toCylinder (0, x) - aυ x| ∂torusMeasure d) atTop (𝓝 0)
  hjb : ∀ (μt : Q d → ℝ), Measurable μt → ∀ M : ℝ, (∀ z, 0 ≤ μt z ∧ μt z ≤ M) →
    Integrable (fun z => max (m z * (-(τυ.rnDeriv (cylinderMeasure d T) z) +
      D.H z (gυ z) (Real.toNNReal (μt z)))) 0) (cylinderMeasure d T) ∧
    ((∃ c : ℝ, ∀ᶠ n in atTop,
        c ≤ ∫ z, stepA D m μt (testGradient (seq n)) (seq n).timeDeriv z ∂cylinderMeasure d T) →
      Integrable (fun z => m z * (-(τυ.rnDeriv (cylinderMeasure d T) z) +
        D.H z (gυ z) (Real.toNNReal (μt z)))) (cylinderMeasure d T) ∧
      ∀ ε > 0, ∀ᶠ n in atTop,
        (∫ z, stepA D m μt (testGradient (seq n)) (seq n).timeDeriv z ∂cylinderMeasure d T) ≤
          (∫ z, m z * (-(τυ.rnDeriv (cylinderMeasure d T) z) +
            D.H z (gυ z) (Real.toNNReal (μt z))) ∂cylinderMeasure d T) + ε)

/-- **The initial term converges** (`main.tex` 2577-2580). -/
theorem tendsto_trace_term {ψ : ℕ → C1PeriodicTest d} {aυ : UnitAddTorus (Fin d) → ℝ}
    (ha : Integrable a (torusMeasure d)) (haυ : Integrable aυ (torusMeasure d))
    (htr : Tendsto (fun n => ∫ x, |(ψ n).toCylinder (0, x) - aυ x| ∂torusMeasure d) atTop
      (𝓝 0)) :
    Tendsto (fun n => ∫ x, D.m₀ x * ((ψ n).toCylinder (0, x) - a x) ∂torusMeasure d) atTop
      (𝓝 (∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d)) := by
  obtain ⟨M₀, hM₀, hM⟩ := exists_bound_m₀ D
  have hm₀ : AEStronglyMeasurable D.m₀ (torusMeasure d) := D.m₀_continuous.aestronglyMeasurable
  have hint : ∀ n, Integrable (fun x => D.m₀ x * ((ψ n).toCylinder (0, x) - a x))
      (torusMeasure d) := fun n =>
    ((integrable_test_face (ψ n) 0).sub ha).bdd_mul hm₀
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)
  have hint' : Integrable (fun x => D.m₀ x * (aυ x - a x)) (torusMeasure d) :=
    (haυ.sub ha).bdd_mul hm₀ (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hdiff : ∀ n, ‖(∫ x, D.m₀ x * ((ψ n).toCylinder (0, x) - a x) ∂torusMeasure d) -
      ∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d‖ ≤
      M₀ * ∫ x, |(ψ n).toCylinder (0, x) - aυ x| ∂torusMeasure d := by
    intro n
    rw [← integral_sub (hint n) hint']
    have hi : Integrable (fun x => |(ψ n).toCylinder (0, x) - aυ x|) (torusMeasure d) :=
      ((integrable_test_face (ψ n) 0).sub haυ).abs
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
      (hi.const_mul M₀) (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    have : D.m₀ x * ((ψ n).toCylinder (0, x) - a x) - D.m₀ x * (aυ x - a x) =
        D.m₀ x * ((ψ n).toCylinder (0, x) - aυ x) := by ring
    rw [this, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)
  exact squeeze_zero (fun n => norm_nonneg _) hdiff (by simpa using htr.const_mul M₀)

variable {υ : Q d → ℝ} {gυ : Q d → E d} {τυ : SignedMeasure (Q d)}
  {aυ bυ : UnitAddTorus (Fin d) → ℝ}

/-- **Lemma `lem:upsilon-improved` for a bounded Borel `μ`**, from the approximation
(`main.tex` 2564-2585). -/
theorem upsilon_improved_borel (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) (hυ : AdmissibleBV D m υ gυ τυ aυ bυ)
    (hap : Step2Approx D m gυ τυ aυ) {μt : Q d → ℝ} (hμt : Measurable μt) {M : ℝ}
    (hμM : ∀ z, 0 ≤ μt z ∧ μt z ≤ M) :
    Integrable (UpsilonIntegrand D m gr τ μt gυ τυ) (cylinderMeasure d T) ∧
      0 ≤ (∫ z, UpsilonIntegrand D m gr τ μt gυ τυ z ∂cylinderMeasure d T) -
        ∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d := by
  set J : Q d → ℝ := fun z => m z * (-(τυ.rnDeriv (cylinderMeasure d T) z) +
    D.H z (gυ z) (Real.toNNReal (μt z))) with hJ
  set S : ℕ → ℝ := fun n => ∫ z, stepA D m μt (testGradient (hap.seq n)) (hap.seq n).timeDeriv z
    ∂cylinderMeasure d T with hS
  set R : ℕ → ℝ := fun n => ∫ z, stepB D m gr τ μt (testGradient (hap.seq n)) z
    ∂cylinderMeasure d T with hR
  set E : ℕ → ℝ := fun n => ∫ x, D.m₀ x * ((hap.seq n).toCylinder (0, x) - a x)
    ∂torusMeasure d with hE
  set R₀ : ℝ := ∫ z, stepB D m gr τ μt gυ z ∂cylinderMeasure d T with hR₀
  set E₀ : ℝ := ∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d with hE₀
  have hpre : ∀ n, 0 ≤ S n + R n - E n := fun n =>
    step_ineq hvi h4 hμt hμM (hap.seq n) (hap.terminal n)
  have hgradmem : ∀ n, MemLp (testGradient (hap.seq n)) (ENNReal.ofReal α) (cylinderMeasure d T) :=
    fun n => (memLp_top_testGradient (d := d) (T := T) (hap.seq n)).mono_exponent le_top
  have hRlim : Tendsto R atTop (𝓝 R₀) :=
    tendsto_stepB D h4.1 h4.2.1 hμt hμM hgradmem hυ.grad_memLp hap.grad
  have hElim : Tendsto E atTop (𝓝 E₀) :=
    tendsto_trace_term D hvi.2.2.2.1.2.2.1 hυ.traces.2.2.1 hap.trace
  have hlow : ∃ c : ℝ, ∀ᶠ n in atTop, c ≤ S n := by
    refine ⟨E₀ - R₀ - 1, ?_⟩
    have := (hElim.sub hRlim).eventually (Ioi_mem_nhds (by linarith : E₀ - R₀ - 1 < E₀ - R₀))
    filter_upwards [this] with n hn
    have := hpre n
    have hn' : E₀ - R₀ - 1 < E n - R n := hn
    linarith
  obtain ⟨hJp, hJ2⟩ := hap.hjb μt hμt M hμM
  obtain ⟨hJint, hlimsup⟩ := hJ2 hlow
  have hBint : Integrable (stepB D m gr τ μt gυ) (cylinderMeasure d T) :=
    integrable_stepB (D := D) (τ := τ) h4.1 h4.2.1 hμt hμM hυ.grad_memLp
  have hUI : ∀ z, UpsilonIntegrand D m gr τ μt gυ τυ z = J z + stepB D m gr τ μt gυ z := by
    intro z
    simp only [UpsilonIntegrand, stepB, hJ]
    ring
  have hUIint : Integrable (UpsilonIntegrand D m gr τ μt gυ τυ) (cylinderMeasure d T) := by
    have : UpsilonIntegrand D m gr τ μt gυ τυ = fun z => J z + stepB D m gr τ μt gυ z :=
      funext hUI
    rw [this]; exact hJint.add hBint
  refine ⟨hUIint, ?_⟩
  have hsum : (∫ z, UpsilonIntegrand D m gr τ μt gυ τυ z ∂cylinderMeasure d T) =
      (∫ z, J z ∂cylinderMeasure d T) + R₀ := by
    rw [hR₀, ← integral_add hJint hBint]
    exact integral_congr_ae (Eventually.of_forall hUI)
  rw [hsum]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε3 : 0 < ε / 3 := by linarith
  have e1 := hlimsup (ε / 3) hε3
  have e2 : ∀ᶠ n in atTop, R n < R₀ + ε / 3 := hRlim.eventually (Iio_mem_nhds (by linarith))
  have e3 : ∀ᶠ n in atTop, E₀ - ε / 3 < E n := hElim.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨n, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
  have := hpre n
  linarith

/-- **Lemma `lem:upsilon-improved`**, from a `Step2Approx` for each admissible `υ`: the
predicate `UpsilonImproved` of `StrongUpsilon.lean`. The density `μ ∈ L^∞` is replaced by a Borel
representative with values in `[0, M]`. -/
theorem upsilon_improved_of_approx (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ)
    (hap : ∀ (υ : Q d → ℝ) (gυ : Q d → E d) (τυ : SignedMeasure (Q d))
      (aυ bυ : UnitAddTorus (Fin d) → ℝ), AdmissibleBV D m υ gυ τυ aυ bυ →
        Step2Approx D m gυ τυ aυ) :
    UpsilonImproved D m gr τ a := by
  intro μt hμ hμ0 υ gυ τυ aυ bυ hυ
  obtain ⟨M, hM⟩ := exists_ae_bound_of_memLp_top hμ
  set μ' : Q d → ℝ := hμ.aestronglyMeasurable.mk μt with hμ'
  have hμ'm : Measurable μ' := hμ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hμ'ae : μt =ᵐ[cylinderMeasure d T] μ' := hμ.aestronglyMeasurable.ae_eq_mk
  set μB : Q d → ℝ := fun z => max 0 (min (μ' z) (max M 0)) with hμB
  have hμBm : Measurable μB := measurable_const.max (hμ'm.min measurable_const)
  have hμBM : ∀ z, 0 ≤ μB z ∧ μB z ≤ max M 0 := fun z =>
    ⟨le_max_left _ _, max_le (le_max_right _ _) (min_le_right _ _)⟩
  have hμBae : μt =ᵐ[cylinderMeasure d T] μB := by
    filter_upwards [hμ'ae, hM, hμ0] with z h1 h2 h3
    have h2' : μt z ≤ max M 0 := by
      rw [Real.norm_eq_abs, abs_of_nonneg h3] at h2; exact h2.trans (le_max_left _ _)
    simp only [hμB, ← h1]
    rw [min_eq_left h2', max_eq_right h3]
  have key := upsilon_improved_borel D hvi h4 hυ (hap υ gυ τυ aυ bυ hυ) hμBm hμBM
  have hcongr : UpsilonIntegrand D m gr τ μt gυ τυ =ᵐ[cylinderMeasure d T]
      UpsilonIntegrand D m gr τ μB gυ τυ := by
    filter_upwards [hμBae] with z hz
    simp only [UpsilonIntegrand, hz]
  exact ⟨key.1.congr hcongr.symm, by rw [integral_congr_ae hcongr]; exact key.2⟩

/-- **Theorem `weak.is.strong`** from the approximation of every admissible test value: the
unconditional theorem will be this with `hap` proved (Step 2: the construction of `υ_n`,
`lem:trace-approx` and `lem:hjb-limsup`). -/
theorem weak_is_strong_of_approx (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) (h5 : FifthBound T β D.H gr τ)
    (hap : ∀ (υ : Q d → ℝ) (gυ : Q d → E d) (τυ : SignedMeasure (Q d))
      (aυ bυ : UnitAddTorus (Fin d) → ℝ), AdmissibleBV D m υ gυ τυ aυ bυ →
        Step2Approx D m gυ τυ aυ) :
    IsMFGSolutionCyl D m u gr τ a bT :=
  weak_is_strong_of_step2 D (upsilon_improved_of_approx D hvi h4 hap) hvi h4 h5

end Assembly

end

end Papers.GomesUcer2026
