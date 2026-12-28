/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongBVFinal

/-!
# Step 2: the inequality for a smooth test value, split as `m(...) + μ(...)`

Proof of Lemma `lem:upsilon-improved` (`main.tex` 2540-2585), the inequality `weak-sol.upsilon_n`
for a periodic `C¹` function `φ` with terminal value `u_T` and a bounded nonnegative Borel `μ`,
with the integrals split as in the paper:

* `stepA D m μt P τt z = m (-τt + H(z, P, μ))`,
* `stepB D m gr τ μt P z = μ (u_t^{ac} - H(z, P, μ) + D_pH(z, P, μ)·(P - Du))`.

* `step_ineq`: `0 ≤ ∫ stepA + ∫ stepB - ∫ m₀ (φ(0,·) - u(0,·))` for `φ = υ_n`
  (from `mu_improved_Linfty`);
* `integrable_stepA`, `integrable_stepB`: the integrability of the pieces.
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

section Pre

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

/-- `m (-τt + H(z, P, μ))`: the term of `weak-sol.upsilon_n` weighted by `m`
(`τt` is the time derivative: `(υ_n)_t` or `υ_t^{ac}`). -/
def stepA (m μt : Q d → ℝ) (P : Q d → E d) (τt : Q d → ℝ) (z : Q d) : ℝ :=
  m z * (-τt z + D.H z (P z) (Real.toNNReal (μt z)))

/-- `μ (u_t^{ac} - H(z,P,μ) + D_pH(z,P,μ)·(P - Du))`: the term weighted by `μ`. -/
def stepB (m : Q d → ℝ) (gr : Q d → E d) (τ : SignedMeasure (Q d)) (μt : Q d → ℝ)
    (P : Q d → E d) (z : Q d) : ℝ :=
  μt z * (τ.rnDeriv (cylinderMeasure d T) z - D.H z (P z) (Real.toNNReal (μt z)) +
    inner ℝ (D.G z (P z) (Real.toNNReal (μt z))) (P z - gr z))

variable {D}

/-- The sum is the integrand of `weak-sol` plus the two terms `μ u_t^{ac} - μ φ_t`. -/
theorem stepA_add_stepB (m : Q d → ℝ) (gr : Q d → E d) (τ : SignedMeasure (Q d))
    (μt : Q d → ℝ) (φ : C1PeriodicTest d) (z : Q d) :
    stepA D m μt (testGradient φ) φ.timeDeriv z + stepB D m gr τ μt (testGradient φ) z =
      viInt D m gr φ μt z + μt z * τ.rnDeriv (cylinderMeasure d T) z - μt z * φ.timeDeriv z := by
  simp only [stepA, stepB, viInt]
  ring

/-- Measurability of the first integrand of `weak-sol` for a Borel density. -/
theorem aesm_viInt_borel {m : Q d → ℝ} {gr : Q d → E d} {φ : C1PeriodicTest d} {ρ : Q d → ℝ}
    (hρ : Measurable ρ) (hm : AEStronglyMeasurable m (cylinderMeasure d T))
    (hg : AEStronglyMeasurable gr (cylinderMeasure d T)) :
    AEStronglyMeasurable (viInt D m gr φ ρ) (cylinderMeasure d T) := by
  have hρm : AEStronglyMeasurable ρ (cylinderMeasure d T) := hρ.aestronglyMeasurable
  have hnn : AEStronglyMeasurable (fun z => Real.toNNReal (ρ z)) (cylinderMeasure d T) :=
    continuous_real_toNNReal.comp_aestronglyMeasurable hρm
  have hφt : AEStronglyMeasurable φ.timeDeriv (cylinderMeasure d T) :=
    (φ.timeDeriv_memLp_top T).aestronglyMeasurable
  have hDφ := aesm_testGradient (d := d) (T := T) φ
  unfold viInt
  exact ((hρm.sub hm).mul (hφt.sub (aesm_H_comp D hDφ hnn))).add
    (hρm.mul ((aesm_G_comp D hDφ hnn).inner (hDφ.sub hg)))

variable {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}


/-- A bounded Borel density with values in `[0,M]` is in every `L^p`. -/
theorem memLp_of_bounds {μt : Q d → ℝ} (hμt : Measurable μt) {M : ℝ}
    (hμM : ∀ z, 0 ≤ μt z ∧ μt z ≤ M) (p : ℝ≥0∞) : MemLp μt p (cylinderMeasure d T) := by
  refine (memLp_top_of_bound hμt.aestronglyMeasurable M (Eventually.of_forall fun z => ?_)).mono_exponent le_top
  rw [Real.norm_eq_abs, abs_of_nonneg (hμM z).1]; exact (hμM z).2

omit [Fact (1 ≤ b)] [Fact (1 ≤ g)] in
/-- `μ ‖P‖^α` is integrable for `P ∈ L^α` and a bounded density. -/
theorem integrable_mul_norm_rpow {μt : Q d → ℝ} (hμt : Measurable μt) {M : ℝ}
    (hμM : ∀ z, 0 ≤ μt z ∧ μt z ≤ M) {P : Q d → E d}
    (hP : MemLp P (ENNReal.ofReal α) (cylinderMeasure d T)) (hα : 1 < α) :
    Integrable (fun z => μt z * ‖P z‖ ^ α) (cylinderMeasure d T) := by
  have hαfin : (ENNReal.ofReal α).toReal = α := ENNReal.toReal_ofReal (by linarith)
  have h : Integrable (fun z => ‖P z‖ ^ α) (cylinderMeasure d T) := by
    have := hP.integrable_norm_rpow'
    rwa [hαfin] at this
  have := h.mul_bdd hμt.aestronglyMeasurable (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hμM z).1]; exact (hμM z).2)
  exact this.congr (Eventually.of_forall fun z => mul_comm _ _)

/-- **Integrability of the `μ`-weighted term**, for a gradient field `P ∈ L^α`. -/
theorem integrable_stepB (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hgr : MemLp gr (ENNReal.ofReal α) (cylinderMeasure d T))
    {μt : Q d → ℝ} (hμt : Measurable μt) {M : ℝ} (hμM : ∀ z, 0 ≤ μt z ∧ μt z ≤ M)
    {P : Q d → E d} (hP : MemLp P (ENNReal.ofReal α) (cylinderMeasure d T)) :
    Integrable (stepB D m gr τ μt P) (cylinderMeasure d T) := by
  have hμ := memLp_of_bounds (T := T) (d := d) hμt hμM (ENNReal.ofReal β)
  have hμ0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ μt z := Eventually.of_forall fun z => (hμM z).1
  have hmP := integrable_mul_norm_rpow (T := T) (d := d) hμt hμM hP D.hα
  have hmq := integrable_mul_norm_rpow (T := T) (d := d) hμt hμM (hP.sub hgr) D.hα
  have h1 : Integrable (fun z => μt z * τ.rnDeriv (cylinderMeasure d T) z)
      (cylinderMeasure d T) := by
    have := (τ.integrable_rnDeriv (cylinderMeasure d T)).mul_bdd hμt.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hμM z).1]; exact (hμM z).2)
    exact this.congr (Eventually.of_forall fun z => mul_comm _ _)
  have h2 := integrable_m_mul_H D hμ hμ0 hP.aestronglyMeasurable hμ hμ0 hmP
  have h3 := integrable_m_inner_G D hμ hμ0 hP.aestronglyMeasurable
    (hP.sub hgr).aestronglyMeasurable hmP hmq
  refine ((h1.sub h2).add h3).congr (Eventually.of_forall fun z => ?_)
  simp only [stepB, Pi.add_apply, Pi.sub_apply]
  ring

/-- **Integrability of the `m`-weighted term**. -/
theorem integrable_stepA (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z)
    {μt : Q d → ℝ} (hμt : Measurable μt) {M : ℝ} (hμM : ∀ z, 0 ≤ μt z ∧ μt z ≤ M)
    {P : Q d → E d} (hP : AEStronglyMeasurable P (cylinderMeasure d T)) {τt : Q d → ℝ}
    (hmP : Integrable (fun z => m z * ‖P z‖ ^ α) (cylinderMeasure d T))
    (hmτ : Integrable (fun z => m z * τt z) (cylinderMeasure d T)) :
    Integrable (stepA D m μt P τt) (cylinderMeasure d T) := by
  have hμ := memLp_of_bounds (T := T) (d := d) hμt hμM (ENNReal.ofReal β)
  have hμ0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ μt z := Eventually.of_forall fun z => (hμM z).1
  have h2 := integrable_m_mul_H D hm hm0 hP hμ hμ0 hmP
  refine (h2.sub hmτ).congr (Eventually.of_forall fun z => ?_)
  simp only [stepA, Pi.sub_apply]
  ring

omit [Fact (1 ≤ b)] [Fact (1 ≤ g)] in
/-- `m ‖P‖^α` is integrable for a bounded `P`. -/
theorem integrable_m_mul_norm_rpow_of_bdd (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hβ : 1 < β) {P : Q d → E d} {K : ℝ} (hK : ∀ᵐ z ∂cylinderMeasure d T, ‖P z‖ ≤ K)
    (hP : AEStronglyMeasurable P (cylinderMeasure d T)) (hα : 0 < α) :
    Integrable (fun z => m z * ‖P z‖ ^ α) (cylinderMeasure d T) := by
  have hm1 : Integrable m (cylinderMeasure d T) :=
    hm.integrable (by simpa using ENNReal.one_le_ofReal.2 hβ.le)
  have := hm1.mul_bdd (hP.norm.aemeasurable.pow_const α).aestronglyMeasurable
    (by filter_upwards [hK] with z hz
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) hz hα.le)
  exact this

/-- **The inequality `weak-sol.upsilon_n`** (`main.tex` 2547-2562) for a smooth test value `φ`
with terminal value `u_T` and a bounded Borel density: `0 ≤ ∫ A + ∫ B - ∫ m₀ (φ(0,·) - u(0,·))`. -/
theorem step_ineq (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) {μt : Q d → ℝ} (hμt : Measurable μt) {M : ℝ}
    (hμM : ∀ z, 0 ≤ μt z ∧ μt z ≤ M) (φ : C1PeriodicTest d)
    (hφT : ∀ x, φ.toCylinder (T, x) = terminalValue D x) :
    0 ≤ (∫ z, stepA D m μt (testGradient φ) φ.timeDeriv z ∂cylinderMeasure d T) +
      (∫ z, stepB D m gr τ μt (testGradient φ) z ∂cylinderMeasure d T) -
      ∫ x, D.m₀ x * (φ.toCylinder (0, x) - a x) ∂torusMeasure d := by
  have h := mu_improved_Linfty D hvi h4 hμt hμM φ hφT
  have hM0 : 0 ≤ M := (hμM (0, 0)).1.trans (hμM (0, 0)).2
  obtain ⟨Φ, hΦ, hb⟩ := viInt_dominated (φ := φ) D h4.1 h4.2.1 hM0
  have h1 : Integrable (viInt D m gr φ μt) (cylinderMeasure d T) :=
    hΦ.mono' (aesm_viInt_borel hμt h4.1.aestronglyMeasurable h4.2.1.aestronglyMeasurable)
      (hb μt hμM)
  have h2 : Integrable (fun z => μt z * τ.rnDeriv (cylinderMeasure d T) z)
      (cylinderMeasure d T) := by
    have := (τ.integrable_rnDeriv (cylinderMeasure d T)).mul_bdd hμt.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hμM z).1]; exact (hμM z).2)
    exact this.congr (Eventually.of_forall fun z => mul_comm _ _)
  have h3 : Integrable (fun z => μt z * φ.timeDeriv z) (cylinderMeasure d T) := by
    have := ((φ.timeDeriv_memLp_top T).integrable le_top).mul_bdd hμt.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hμM z).1]; exact (hμM z).2)
    exact this.congr (Eventually.of_forall fun z => mul_comm _ _)
  have e : (∫ z, stepA D m μt (testGradient φ) φ.timeDeriv z ∂cylinderMeasure d T) +
      (∫ z, stepB D m gr τ μt (testGradient φ) z ∂cylinderMeasure d T) =
      (∫ z, viInt D m gr φ μt z ∂cylinderMeasure d T) +
        (∫ z, μt z * τ.rnDeriv (cylinderMeasure d T) z ∂cylinderMeasure d T) -
        ∫ z, μt z * φ.timeDeriv z ∂cylinderMeasure d T := by
    obtain ⟨K, hK⟩ := exists_ae_bound_of_memLp_top
      (memLp_top_testGradient (d := d) (T := T) φ).norm
    simp only [norm_norm] at hK
    have hmP := integrable_m_mul_norm_rpow_of_bdd (α := α) h4.1 D.hβ hK
      (aesm_testGradient (d := d) (T := T) φ) (by linarith [D.hα])
    have hm1 : Integrable m (cylinderMeasure d T) :=
      h4.1.integrable (by simpa using ENNReal.one_le_ofReal.2 D.hβ.le)
    obtain ⟨Kt, hKt⟩ := exists_ae_bound_of_memLp_top (φ.timeDeriv_memLp_top T)
    have hmτ : Integrable (fun z => m z * φ.timeDeriv z) (cylinderMeasure d T) :=
      hm1.mul_bdd (φ.timeDeriv_memLp_top T).aestronglyMeasurable hKt
    have hA := integrable_stepA (D := D) h4.1 hvi.2.1 hμt hμM
      (aesm_testGradient (d := d) (T := T) φ) hmP hmτ
    have hB := integrable_stepB (D := D) (τ := τ) h4.1 h4.2.1 hμt hμM
      (((memLp_top_testGradient (d := d) (T := T) φ)).mono_exponent le_top)
    have h12 : Integrable (fun z => viInt D m gr φ μt z +
        μt z * τ.rnDeriv (cylinderMeasure d T) z) (cylinderMeasure d T) := h1.add h2
    rw [← integral_add hA hB, ← integral_add h1 h2, ← integral_sub h12 h3]
    exact integral_congr_ae (Eventually.of_forall fun z => stepA_add_stepB m gr τ μt φ z)
  linarith

end Pre

end

end Papers.GomesUcer2026
