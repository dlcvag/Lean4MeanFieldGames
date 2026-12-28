/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongHJ

/-!
# Lemma `full-test-functions` (`main.tex` 2708-2760), first part

**Conditional on Step 2** (`UpsilonImproved`). In this file:

* `integrable_m_mul_H`: `m H(Dυ, μ) ∈ L¹` for `μ ∈ L^β` and `m |Dυ|^α ∈ L¹`, by `res:H.upper.simple`
  and `eq:assH.lower.simple`, and Hölder's inequality.
* `m_mul_rnDeriv_integrable_of_hjb` (`mutac-L1`, `main.tex` 2748-2758): `m |u_t^ac| ∈ L¹`, from the
  Hamilton-Jacobi equation, `m |u_t^ac| = m (H(Du,m) + 2 (u_t)⁻)`.
* `m_mul_upsilon_t_integrable_of_upsilonImproved` (Remark `rmk:m-upsilon-t-integrable`,
  `main.tex` 2250-2279): `m |υ_t^ac| ∈ L¹` for admissible `υ`, from `UpsilonImproved` with `μ = 0`.
  Since `UpsilonImproved` states that the integrand as a whole is integrable, this is a
  difference of two integrable functions (the paper reaches it through the extended integral).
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

section Full

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}

omit [Fact (1 ≤ b)] [Fact (1 ≤ g)] in
theorem memLp_pow_of_memLp (hβ : 1 < β) {μt : Q d → ℝ}
    (hμ : MemLp μt (ENNReal.ofReal β) (cylinderMeasure d T)) :
    MemLp (fun z => ‖μt z‖ ^ (β - 1)) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := by
  have h := hμ.norm.norm_rpow_div (ENNReal.ofReal (β - 1))
  have hβ0 : 0 < β - 1 := by linarith
  rw [ENNReal.toReal_ofReal hβ0.le, ← ENNReal.ofReal_div_of_pos hβ0] at h
  simpa only [norm_norm, bp] using h

omit [Fact (1 ≤ b)] [Fact (1 ≤ g)] in
/-- Young: `Y^((α-1)/α) w ≤ Y + w^α`. -/
theorem young_theta {Y w : ℝ} (hα : 1 < α) (hY : 0 ≤ Y) (hw : 0 ≤ w) :
    Y ^ ((α - 1) / α) * w ≤ Y + w ^ α := by
  have hpq : α.conjExponent.HolderConjugate α := (Real.HolderConjugate.conjExponent hα).symm
  have h := Real.young_inequality_of_nonneg (Real.rpow_nonneg hY ((α - 1) / α)) hw hpq
  have hq : α.conjExponent = α / (α - 1) := rfl
  have e : (Y ^ ((α - 1) / α)) ^ α.conjExponent = Y := by
    rw [← Real.rpow_mul hY, hq]
    have : (α - 1) / α * (α / (α - 1)) = 1 := by
      have : α - 1 ≠ 0 := by linarith
      field_simp
    rw [this, Real.rpow_one]
  rw [e] at h
  have hp1 : 1 ≤ α.conjExponent := hpq.lt.le
  have hα1 : 1 ≤ α := hα.le
  have h1 : Y / α.conjExponent ≤ Y := div_le_self hY hp1
  have h2 : w ^ α / α ≤ w ^ α := div_le_self (Real.rpow_nonneg hw _) hα1
  linarith

/-- The growth bound of `D_pH` against `|p| + |q|`:
`|D_pH(z,p,s)| (|p| + |q|) ≤ C₂ (|p|^α + |q|^α + s^{β-1} + V)`. -/
theorem G_young : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᵐ z ∂cylinderMeasure d T, ∀ (p q : E d) (s : ℝ≥0),
    ‖D.G z p s‖ * (‖p‖ + ‖q‖) ≤ C₂ * (‖p‖ ^ α + ‖q‖ ^ α + (s : ℝ) ^ (β - 1) + D.V z) := by
  have hα := D.hα
  have hα0 : 0 < α := by linarith
  refine ⟨5 * D.C, by have := D.hC; positivity, ?_⟩
  filter_upwards [D.growth, D.potential_one] with z hgrowth hV p q s
  have h := (hgrowth p s).2.1
  have hC := D.hC
  set θ : ℝ := (α - 1) / α with hθ
  have hna := Real.rpow_nonneg (norm_nonneg p) α
  have hnb := Real.rpow_nonneg (norm_nonneg q) α
  have hsn : 0 ≤ (s : ℝ) ^ (β - 1) := Real.rpow_nonneg (NNReal.coe_nonneg s) _
  have hV0 : 0 ≤ D.V z := by linarith
  -- rewrite the three terms of the bound as `Y^θ`
  have e1 : ‖p‖ ^ (α - 1) = (‖p‖ ^ α) ^ θ := by
    rw [← Real.rpow_mul (norm_nonneg _)]
    congr 1; rw [hθ]; field_simp
  have e2 : (s : ℝ) ^ (θ * (β - 1)) = ((s : ℝ) ^ (β - 1)) ^ θ := by
    rw [← Real.rpow_mul (NNReal.coe_nonneg s), mul_comm]
  have hy1 := young_theta (α := α) (Y := ‖p‖ ^ α) (w := ‖p‖) hα hna (norm_nonneg _)
  have hy2 := young_theta (α := α) (Y := ‖p‖ ^ α) (w := ‖q‖) hα hna (norm_nonneg _)
  have hy3 := young_theta (α := α) (Y := (s : ℝ) ^ (β - 1)) (w := ‖p‖) hα hsn (norm_nonneg _)
  have hy4 := young_theta (α := α) (Y := (s : ℝ) ^ (β - 1)) (w := ‖q‖) hα hsn (norm_nonneg _)
  have hy5 := young_theta (α := α) (Y := D.V z) (w := ‖p‖) hα hV0 (norm_nonneg _)
  have hy6 := young_theta (α := α) (Y := D.V z) (w := ‖q‖) hα hV0 (norm_nonneg _)
  rw [← e1] at hy1 hy2
  rw [← e2] at hy3 hy4
  have hGb : ‖D.G z p s‖ ≤ D.C * (‖p‖ ^ (α - 1) + (s : ℝ) ^ (θ * (β - 1)) + D.V z ^ θ) := h
  have hmul : ‖D.G z p s‖ * (‖p‖ + ‖q‖) ≤
      D.C * (‖p‖ ^ (α - 1) + (s : ℝ) ^ (θ * (β - 1)) + D.V z ^ θ) * (‖p‖ + ‖q‖) :=
    mul_le_mul_of_nonneg_right hGb (by positivity)
  refine hmul.trans ?_
  have hsum : (‖p‖ ^ (α - 1) + (s : ℝ) ^ (θ * (β - 1)) + D.V z ^ θ) * (‖p‖ + ‖q‖) ≤
      5 * (‖p‖ ^ α + ‖q‖ ^ α + (s : ℝ) ^ (β - 1) + D.V z) := by
    have ex : (‖p‖ ^ (α - 1) + (s : ℝ) ^ (θ * (β - 1)) + D.V z ^ θ) * (‖p‖ + ‖q‖) =
        ‖p‖ ^ (α - 1) * ‖p‖ + ‖p‖ ^ (α - 1) * ‖q‖ + (s : ℝ) ^ (θ * (β - 1)) * ‖p‖ +
        (s : ℝ) ^ (θ * (β - 1)) * ‖q‖ + D.V z ^ θ * ‖p‖ + D.V z ^ θ * ‖q‖ := by ring
    rw [ex]
    rw [e1] at *
    rw [e2] at *
    nlinarith
  calc D.C * (‖p‖ ^ (α - 1) + (s : ℝ) ^ (θ * (β - 1)) + D.V z ^ θ) * (‖p‖ + ‖q‖)
      = D.C * ((‖p‖ ^ (α - 1) + (s : ℝ) ^ (θ * (β - 1)) + D.V z ^ θ) * (‖p‖ + ‖q‖)) := by ring
    _ ≤ D.C * (5 * (‖p‖ ^ α + ‖q‖ ^ α + (s : ℝ) ^ (β - 1) + D.V z)) :=
        mul_le_mul_of_nonneg_left hsum hC.le
    _ = 5 * D.C * (‖p‖ ^ α + ‖q‖ ^ α + (s : ℝ) ^ (β - 1) + D.V z) := by ring


/-- `m H(Dυ, μ) ∈ L¹` for `μ ∈ L^β` and `m |Dυ|^α ∈ L¹`. -/
theorem integrable_m_mul_H (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) {gυ : Q d → E d} {μt : Q d → ℝ}
    (hg : AEStronglyMeasurable gυ (cylinderMeasure d T))
    (hμ : MemLp μt (ENNReal.ofReal β) (cylinderMeasure d T))
    (hμ0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ μt z)
    (hmg : Integrable (fun z => m z * ‖gυ z‖ ^ α) (cylinderMeasure d T)) :
    Integrable (fun z => m z * D.H z (gυ z) (Real.toNNReal (μt z))) (cylinderMeasure d T) := by
  obtain ⟨C', hC', hH⟩ := H_abs_le D
  have hβ := D.hβ
  have hbc := holder_bp hβ
  have hmV : Integrable (fun z => m z * D.V z) (cylinderMeasure d T) :=
    hm.integrable_mul D.potential
  have hmμ : Integrable (fun z => m z * ‖μt z‖ ^ (β - 1)) (cylinderMeasure d T) :=
    hm.integrable_mul (memLp_pow_of_memLp hβ hμ)
  have hbound : Integrable (fun z => C' * (m z * ‖gυ z‖ ^ α + m z * ‖μt z‖ ^ (β - 1) +
      m z * D.V z)) (cylinderMeasure d T) := ((hmg.add hmμ).add hmV).const_mul C'
  have hmeas : AEStronglyMeasurable (fun z => m z * D.H z (gυ z) (Real.toNNReal (μt z)))
      (cylinderMeasure d T) :=
    hm.aestronglyMeasurable.mul (aesm_H_comp D hg
      (continuous_real_toNNReal.comp_aestronglyMeasurable hμ.aestronglyMeasurable))
  refine hbound.mono' hmeas ?_
  filter_upwards [hH, hm0, hμ0] with z hz hmz hμz
  rw [norm_mul, Real.norm_of_nonneg hmz, Real.norm_eq_abs]
  have h1 := hz (gυ z) (Real.toNNReal (μt z))
  rw [Real.coe_toNNReal _ hμz] at h1
  have h2 : ‖μt z‖ ^ (β - 1) = μt z ^ (β - 1) := by rw [Real.norm_of_nonneg hμz]
  rw [h2]
  calc m z * |D.H z (gυ z) (Real.toNNReal (μt z))|
      ≤ m z * (C' * (‖gυ z‖ ^ α + μt z ^ (β - 1) + D.V z)) :=
        mul_le_mul_of_nonneg_left h1 hmz
    _ = C' * (m z * ‖gυ z‖ ^ α + m z * μt z ^ (β - 1) + m z * D.V z) := by ring

/-- **`mutac-L1`** (`main.tex` 2748-2758), conditional on `UpsilonImproved` through the
Hamilton-Jacobi equation: `m |u_t^ac| ∈ L¹`. -/
theorem m_mul_rnDeriv_integrable_of_hjb (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z)
    (hg : MemLp gr (ENNReal.ofReal α) (cylinderMeasure d T))
    (hmg : Integrable (fun z => m z * ‖gr z‖ ^ α) (cylinderMeasure d T))
    (hN : MemLp (fun z => max (-(τ.rnDeriv (cylinderMeasure d T) z)) 0)
      (ENNReal.ofReal (bp β)) (cylinderMeasure d T))
    (hhj : ∀ᵐ z ∂cylinderMeasure d T, 0 < m z →
      -(τ.rnDeriv (cylinderMeasure d T) z) + D.H z (gr z) (Real.toNNReal (m z)) = 0) :
    Integrable (fun z => m z * |τ.rnDeriv (cylinderMeasure d T) z|) (cylinderMeasure d T) := by
  have hbc := holder_bp D.hβ
  have h1 := integrable_m_mul_H D hm hm0 hg.aestronglyMeasurable hm hm0 hmg
  have h2 : Integrable (fun z => m z * max (-(τ.rnDeriv (cylinderMeasure d T) z)) 0)
      (cylinderMeasure d T) := hm.integrable_mul hN
  have h3 : Integrable (fun z => m z * D.H z (gr z) (Real.toNNReal (m z)) +
      2 * (m z * max (-(τ.rnDeriv (cylinderMeasure d T) z)) 0)) (cylinderMeasure d T) :=
    h1.add (h2.const_mul 2)
  refine h3.congr ?_
  filter_upwards [hhj, hm0] with z hz hmz
  rcases hmz.eq_or_lt with h0 | hpos
  · simp [← h0]
  · have hrn : τ.rnDeriv (cylinderMeasure d T) z =
        D.H z (gr z) (Real.toNNReal (m z)) := by linarith [hz hpos]
    rw [← hrn]
    rcases le_total 0 (τ.rnDeriv (cylinderMeasure d T) z) with h | h
    · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring

/-- **Remark `rmk:m-upsilon-t-integrable`** (`main.tex` 2250-2279), conditional on
`UpsilonImproved`: `m |υ_t^ac| ∈ L¹` for every admissible `υ`. -/
theorem m_mul_upsilon_t_integrable_of_upsilonImproved (hup : UpsilonImproved D m gr τ a)
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) {υ : Q d → ℝ} {gυ : Q d → E d}
    {τυ : SignedMeasure (Q d)} {aυ bυ : UnitAddTorus (Fin d) → ℝ}
    (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) :
    Integrable (fun z => m z * |τυ.rnDeriv (cylinderMeasure d T) z|) (cylinderMeasure d T) := by
  have hbc := holder_bp D.hβ
  obtain ⟨hI, -⟩ := hup (fun _ => 0) (memLp_const 0) (Eventually.of_forall fun _ => le_rfl)
    υ gυ τυ aυ bυ hυ
  have hmg : Integrable (fun z => m z * ‖gυ z‖ ^ α) (cylinderMeasure d T) := by
    obtain ⟨C, -, hs⟩ := hυ.shift
    have := (hs 0 ⟨le_rfl, D.hT.le⟩ 0).1
    simpa using this
  have hH := integrable_m_mul_H D hm hm0 hυ.grad_memLp.aestronglyMeasurable
    (μt := fun _ => (0 : ℝ)) (memLp_const 0) (Eventually.of_forall fun _ => le_rfl) hmg
  have h1 : Integrable (fun z => m z * τυ.rnDeriv (cylinderMeasure d T) z)
      (cylinderMeasure d T) := by
    refine (hH.sub hI).congr (Eventually.of_forall fun z => ?_)
    simp only [UpsilonIntegrand, Pi.sub_apply, Real.toNNReal_zero]
    ring
  refine h1.norm.congr ?_
  filter_upwards [hm0] with z hz
  rw [norm_mul, Real.norm_of_nonneg hz, Real.norm_eq_abs]

/-- **Lemma `full-test-functions`** (`main.tex` 2708-2760), **conditional on Step 2**
(`UpsilonImproved`, not proved here): `weak-sol-upsilon-improved` for all
`(μ, υ) ∈ L^β × BV` with `ess sup (μ - m) < ∞` and `υ` admissible. Truncation `μ_n = min(μ, n)` and
dominated convergence with the majorant of `main.tex` 2735-2745, after the cancellation of
the terms `μ υ_t^ac` which gives `weak-sol-desired-test-functions-truncated` (`main.tex` 2716-2720).
The finiteness of `m |u_t^ac|` is `m_mul_rnDeriv_integrable_of_hjb` (from Step 3), and that of
`m |υ_t^ac|` is `m_mul_upsilon_t_integrable_of_upsilonImproved`. -/
theorem full_test_functions_of_upsilonImproved (hup : UpsilonImproved D m gr τ a)
    (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) (h5 : FifthBound T β D.H gr τ) {μt : Q d → ℝ}
    (hμ : MemLp μt (ENNReal.ofReal β) (cylinderMeasure d T))
    (hμ0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ μt z)
    (hbd : ∃ M : ℝ, ∀ᵐ z ∂cylinderMeasure d T, μt z - m z ≤ M)
    {υ : Q d → ℝ} {gυ : Q d → E d} {τυ : SignedMeasure (Q d)}
    {aυ bυ : UnitAddTorus (Fin d) → ℝ} (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) :
    Integrable (UpsilonIntegrand D m gr τ μt gυ τυ) (cylinderMeasure d T) ∧
      0 ≤ (∫ z, UpsilonIntegrand D m gr τ μt gυ τυ z ∂cylinderMeasure d T) -
        ∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d := by
  obtain ⟨M, hM⟩ := hbd
  set M0 : ℝ := max M 0 with hM0
  have hM00 : 0 ≤ M0 := le_max_right _ _
  have hβ := D.hβ
  have hβ0 : 0 < β - 1 := by linarith
  have hbc := holder_bp hβ
  have hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T) := h4.1
  have hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z := hvi.2.1
  have hhj := (vi_gives_hjb_of_upsilonImproved hup hvi h4 h5).2
  obtain ⟨C', hC', hHabs⟩ := H_abs_le D
  obtain ⟨C₂, hC₂, hGy⟩ := G_young D
  set K : ℝ := C' + C₂ + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  set Λ : Q d → ℝ := fun z => m z + M0 with hΛ
  -- integrability of the pieces
  have hmg : Integrable (fun z => m z * ‖gr z‖ ^ α) (cylinderMeasure d T) := by
    obtain ⟨C, -, hs⟩ := h4.2.2.2
    have := (hs 0 ⟨le_rfl, D.hT.le⟩ 0).1
    simpa using this
  have hmgυ : Integrable (fun z => m z * ‖gυ z‖ ^ α) (cylinderMeasure d T) := by
    obtain ⟨C, -, hs⟩ := hυ.shift
    have := (hs 0 ⟨le_rfl, D.hT.le⟩ 0).1
    simpa using this
  have hαfin : (ENNReal.ofReal α).toReal = α := ENNReal.toReal_ofReal (by linarith [D.hα])
  have hA : Integrable (fun z => ‖gυ z‖ ^ α) (cylinderMeasure d T) := by
    have := hυ.grad_memLp.integrable_norm_rpow'
    rwa [hαfin] at this
  have hB : Integrable (fun z => ‖gr z‖ ^ α) (cylinderMeasure d T) := by
    have := h4.2.1.integrable_norm_rpow'
    rwa [hαfin] at this
  have hrn : Integrable (τ.rnDeriv (cylinderMeasure d T)) (cylinderMeasure d T) :=
    τ.integrable_rnDeriv _
  have hmrn := m_mul_rnDeriv_integrable_of_hjb D hm hm0 h4.2.1 hmg
    (acPart_of_fourBounds hβ h4) hhj
  have hmrnυ := m_mul_upsilon_t_integrable_of_upsilonImproved D hup hm hm0 hυ
  have hVi : Integrable D.V (cylinderMeasure d T) :=
    D.potential.integrable (one_le_ofReal_bp hβ)
  have hμp : Integrable (fun z => μt z ^ (β - 1)) (cylinderMeasure d T) := by
    refine (integrable_pow_of_memLp hβ hμ).congr ?_
    filter_upwards [hμ0] with z hz
    rw [Real.norm_of_nonneg hz]
  have hmμp : Integrable (fun z => m z * μt z ^ (β - 1)) (cylinderMeasure d T) := by
    refine (hm.integrable_mul (memLp_pow_of_memLp hβ hμ)).congr ?_
    filter_upwards [hμ0] with z hz
    simp only [Pi.mul_apply, Real.norm_of_nonneg hz]
  have hmV : Integrable (fun z => m z * D.V z) (cylinderMeasure d T) :=
    hm.integrable_mul D.potential
  have hΛint : ∀ f : Q d → ℝ, Integrable (fun z => m z * f z) (cylinderMeasure d T) →
      Integrable f (cylinderMeasure d T) → Integrable (fun z => Λ z * f z) (cylinderMeasure d T) :=
    fun f h1 h2 => (h1.add (h2.const_mul M0)).congr (Eventually.of_forall fun z => by
      simp only [hΛ, Pi.add_apply]; ring)
  set Φ : Q d → ℝ := fun z => m z * |τυ.rnDeriv (cylinderMeasure d T) z| +
    K * (m z * ‖gυ z‖ ^ α + m z * μt z ^ (β - 1) + m z * D.V z + Λ z * |τ.rnDeriv
      (cylinderMeasure d T) z| + Λ z * ‖gυ z‖ ^ α + Λ z * ‖gr z‖ ^ α + Λ z * μt z ^ (β - 1) +
      Λ z * D.V z) with hΦ
  have hΦint : Integrable Φ (cylinderMeasure d T) := by
    refine hmrnυ.add (Integrable.const_mul ?_ K)
    exact (((((((hmgυ.add hmμp).add hmV).add (hΛint _ hmrn hrn.abs)).add
      (hΛint _ hmgυ hA)).add (hΛint _ hmg hB)).add (hΛint _ hmμp hμp)).add (hΛint _ hmV hVi))
  -- truncations
  set μn : ℕ → Q d → ℝ := fun n z => min (μt z) n with hμn
  have hμn_mem : ∀ n, MemLp (μn n) ⊤ (cylinderMeasure d T) := fun n => by
    refine memLp_top_of_bound ((hμ.aestronglyMeasurable.aemeasurable.min
      aemeasurable_const).aestronglyMeasurable) (n : ℝ) ?_
    filter_upwards [hμ0] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hz (Nat.cast_nonneg n))]
    exact min_le_right _ _
  have hμn0 : ∀ n, ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ μn n z := fun n => by
    filter_upwards [hμ0] with z hz
    exact le_min hz (Nat.cast_nonneg n)
  have hFn := fun n => hup (μn n) (hμn_mem n) (hμn0 n) υ gυ τυ aυ bυ hυ
  have hlim : ∀ᵐ z ∂cylinderMeasure d T, Tendsto (fun n => UpsilonIntegrand D m gr τ (μn n) gυ τυ z)
      atTop (𝓝 (UpsilonIntegrand D m gr τ μt gυ τυ z)) := by
    refine Eventually.of_forall fun z => ?_
    obtain ⟨N0, hN0⟩ := exists_nat_ge (μt z)
    refine tendsto_atTop_of_eventually_const (i₀ := N0) fun n hn => ?_
    have : μn n z = μt z := min_eq_left (hN0.trans (by exact_mod_cast hn))
    simp only [UpsilonIntegrand, this]
  have hdom : ∀ᵐ z ∂cylinderMeasure d T, ∀ n,
      ‖UpsilonIntegrand D m gr τ (μn n) gυ τυ z‖ ≤ Φ z := by
    filter_upwards [hHabs, hGy, hm0, hμ0, hM, D.potential_one] with z hH hG hmz hμz hMz hV1 n
    set s : ℝ≥0 := Real.toNNReal (μn n z) with hs
    have hμnz : 0 ≤ μn n z := le_min hμz (Nat.cast_nonneg n)
    have hsμ : (s : ℝ) = μn n z := Real.coe_toNNReal _ hμnz
    have hs0 : 0 ≤ (s : ℝ) := NNReal.coe_nonneg s
    have hsle : (s : ℝ) ≤ μt z := by rw [hsμ]; exact min_le_left _ _
    have hsΛ : (s : ℝ) ≤ Λ z := by
      have h1 : μt z ≤ m z + M := by linarith
      have h2 : μt z ≤ m z + M0 := h1.trans (by linarith [le_max_left M 0])
      exact hsle.trans h2
    have hspow : (s : ℝ) ^ (β - 1) ≤ μt z ^ (β - 1) :=
      Real.rpow_le_rpow hs0 hsle hβ0.le
    have hμp0 : 0 ≤ μt z ^ (β - 1) := Real.rpow_nonneg hμz _
    have hA0 : 0 ≤ ‖gυ z‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have hB0 : 0 ≤ ‖gr z‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have hV0 : 0 ≤ D.V z := by linarith
    have hΛ0 : 0 ≤ Λ z := by simp only [hΛ]; linarith
    have hpow0 : 0 ≤ (s : ℝ) ^ (β - 1) := Real.rpow_nonneg hs0 _
    -- bounds on `H` and on the pairing `D_pH · (Dυ - Du)`
    have hHb : |D.H z (gυ z) s| ≤ C' * (‖gυ z‖ ^ α + μt z ^ (β - 1) + D.V z) :=
      (hH (gυ z) s).trans (mul_le_mul_of_nonneg_left (by linarith) hC'.le)
    have hGq : |inner ℝ (D.G z (gυ z) s) (gυ z - gr z)| ≤
        C₂ * (‖gυ z‖ ^ α + ‖gr z‖ ^ α + μt z ^ (β - 1) + D.V z) := by
      have h1 := abs_real_inner_le_norm (D.G z (gυ z) s) (gυ z - gr z)
      have h2 : ‖gυ z - gr z‖ ≤ ‖gυ z‖ + ‖gr z‖ := norm_sub_le _ _
      have h3 := hG (gυ z) (gr z) s
      calc _ ≤ ‖D.G z (gυ z) s‖ * ‖gυ z - gr z‖ := h1
        _ ≤ ‖D.G z (gυ z) s‖ * (‖gυ z‖ + ‖gr z‖) :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ ≤ _ := h3.trans (mul_le_mul_of_nonneg_left (by linarith) hC₂.le)
    -- the integrand
    have hid : UpsilonIntegrand D m gr τ (μn n) gυ τυ z =
        -(m z * τυ.rnDeriv (cylinderMeasure d T) z) + m z * D.H z (gυ z) s +
          (s : ℝ) * (τ.rnDeriv (cylinderMeasure d T) z - D.H z (gυ z) s +
            inner ℝ (D.G z (gυ z) s) (gυ z - gr z)) := by
      simp only [UpsilonIntegrand, hsμ]
      ring
    rw [Real.norm_eq_abs, hid]
    set Hs := D.H z (gυ z) s with hHs
    set Gq := inner ℝ (D.G z (gυ z) s) (gυ z - gr z) with hGq'
    set r := τ.rnDeriv (cylinderMeasure d T) z with hr
    set rυ := τυ.rnDeriv (cylinderMeasure d T) z with hrυ
    have e1 : |m z * rυ| = m z * |rυ| := by rw [abs_mul, abs_of_nonneg hmz]
    have t1 : m z * |Hs| ≤ C' * (m z * ‖gυ z‖ ^ α + m z * μt z ^ (β - 1) + m z * D.V z) := by
      calc m z * |Hs| ≤ m z * (C' * (‖gυ z‖ ^ α + μt z ^ (β - 1) + D.V z)) :=
            mul_le_mul_of_nonneg_left hHb hmz
        _ = _ := by ring
    have t2 : (s : ℝ) * |r| ≤ Λ z * |r| := mul_le_mul_of_nonneg_right hsΛ (abs_nonneg _)
    have t3 : (s : ℝ) * |Hs| ≤ C' * (Λ z * ‖gυ z‖ ^ α + Λ z * μt z ^ (β - 1) + Λ z * D.V z) := by
      calc (s : ℝ) * |Hs| ≤ Λ z * (C' * (‖gυ z‖ ^ α + μt z ^ (β - 1) + D.V z)) :=
            mul_le_mul hsΛ hHb (abs_nonneg _) hΛ0
        _ = _ := by ring
    have t4 : (s : ℝ) * |Gq| ≤ C₂ * (Λ z * ‖gυ z‖ ^ α + Λ z * ‖gr z‖ ^ α +
        Λ z * μt z ^ (β - 1) + Λ z * D.V z) := by
      calc (s : ℝ) * |Gq| ≤ Λ z * (C₂ * (‖gυ z‖ ^ α + ‖gr z‖ ^ α + μt z ^ (β - 1) + D.V z)) :=
            mul_le_mul hsΛ hGq (abs_nonneg _) hΛ0
        _ = _ := by ring
    have hsplit : |-(m z * rυ) + m z * Hs + (s : ℝ) * (r - Hs + Gq)| ≤
        m z * |rυ| + m z * |Hs| + (s : ℝ) * |r| + (s : ℝ) * |Hs| + (s : ℝ) * |Gq| := by
      have h1 : |-(m z * rυ) + m z * Hs + (s : ℝ) * (r - Hs + Gq)| ≤
          |m z * rυ| + |m z * Hs| + |(s : ℝ) * (r - Hs + Gq)| := by
        refine (abs_add_le _ _).trans ?_
        refine add_le_add ((abs_add_le _ _).trans ?_) le_rfl
        rw [abs_neg]
      have h2 : |m z * Hs| = m z * |Hs| := by rw [abs_mul, abs_of_nonneg hmz]
      have h3 : |(s : ℝ) * (r - Hs + Gq)| ≤ (s : ℝ) * |r| + (s : ℝ) * |Hs| + (s : ℝ) * |Gq| := by
        rw [abs_mul, abs_of_nonneg hs0]
        have : |r - Hs + Gq| ≤ |r| + |Hs| + |Gq| := by
          refine (abs_add_le _ _).trans ?_
          have := abs_sub (r) (Hs)
          linarith [abs_sub r Hs]
        nlinarith
      rw [e1] at h1
      linarith
    refine hsplit.trans ?_
    -- compare with `Φ`
    have q1 := mul_nonneg hmz hA0
    have q2 := mul_nonneg hmz hμp0
    have q3 := mul_nonneg hmz hV0
    have q4 := mul_nonneg hΛ0 (abs_nonneg r)
    have q5 := mul_nonneg hΛ0 hA0
    have q6 := mul_nonneg hΛ0 hB0
    have q7 := mul_nonneg hΛ0 hμp0
    have q8 := mul_nonneg hΛ0 hV0
    have hKexp : K = C' + C₂ + 1 := hK
    have hX1 : 0 ≤ m z * ‖gυ z‖ ^ α + m z * μt z ^ (β - 1) + m z * D.V z := by linarith
    have hX3 : 0 ≤ Λ z * ‖gυ z‖ ^ α + Λ z * ‖gr z‖ ^ α + Λ z * μt z ^ (β - 1) + Λ z * D.V z := by
      linarith
    have hΛr : 0 ≤ Λ z * |r| := q4
    have p1 := mul_nonneg (by linarith : 0 ≤ C₂ + 1) hX1
    have p2 := mul_nonneg (by linarith : 0 ≤ C' + C₂) hΛr
    have p3 := mul_nonneg hC'.le q6
    show m z * |rυ| + m z * |Hs| + (s : ℝ) * |r| + (s : ℝ) * |Hs| + (s : ℝ) * |Gq| ≤
      m z * |rυ| + K * (m z * ‖gυ z‖ ^ α +
      m z * μt z ^ (β - 1) + m z * D.V z + Λ z * |r| +
        Λ z * ‖gυ z‖ ^ α + Λ z * ‖gr z‖ ^ α + Λ z * μt z ^ (β - 1) + Λ z * D.V z)
    rw [hKexp]
    linarith
  have hFmeas : AEStronglyMeasurable (UpsilonIntegrand D m gr τ μt gυ τυ) (cylinderMeasure d T) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hFn n).1.aestronglyMeasurable) hlim
  have hFle : ∀ᵐ z ∂cylinderMeasure d T, ‖UpsilonIntegrand D m gr τ μt gυ τυ z‖ ≤ Φ z := by
    filter_upwards [hdom, hlim] with z h1 h2
    exact le_of_tendsto (h2.norm) (Eventually.of_forall h1)
  have hFi : Integrable (UpsilonIntegrand D m gr τ μt gυ τυ) (cylinderMeasure d T) :=
    hΦint.mono' hFmeas hFle
  refine ⟨hFi, ?_⟩
  have hT := tendsto_integral_of_dominated_convergence Φ
    (fun n => (hFn n).1.aestronglyMeasurable) hΦint (fun n => hdom.mono fun z hz => hz n) hlim
  have hT' : Tendsto (fun n => (∫ z, UpsilonIntegrand D m gr τ (μn n) gυ τυ z
      ∂cylinderMeasure d T) - ∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d) atTop
      (𝓝 ((∫ z, UpsilonIntegrand D m gr τ μt gυ τυ z ∂cylinderMeasure d T) -
        ∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d)) := hT.sub tendsto_const_nhds
  exact ge_of_tendsto' hT' fun n => (hFn n).2

end Full

end

end Papers.GomesUcer2026
