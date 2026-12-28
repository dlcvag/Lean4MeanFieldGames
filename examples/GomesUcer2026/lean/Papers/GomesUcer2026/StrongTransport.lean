/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongFull
import AnalysisBase.BoundedVariation.HalfMollifierVitali

/-!
# Lemma `lem:transport-tested-upsilon.minus.u` (`main.tex` 2762-2808)

**Conditional on Step 2** (`UpsilonImproved`) **and on the closure of `AdmissibleBV` under convex
combinations with `u`** (`ConvexAdmissible`, a hypothesis stated in the signature; it is the paper's
sentence "(Dupsilon.Lalpha), (upsilon.jumps.forward) and (mDupsilon-shift-L1) are preserved under
convex combinations, and `λ ℓ` is admissible" (`main.tex` 2788-2796), whose proof needs the linear
structure of `HasAnisotropicBV` and `HasTimeTraces`, absent from the library; see
`docs/proposals/GU-WEAK-IS-STRONG-2.md`).

The rest is the paper's argument: `weak-sol-upsilon-improved` for `μ = m` and the convex
combination `(1-λ)u + λυ` (from `full_test_functions_of_upsilonImproved`), division by `λ > 0`,
and `λ → 0⁺` by dominated convergence (continuity of `p ↦ D_pH(z, p, m(z))` and the majorant of
`main.tex` 2803-2807).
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

section Transport

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}

/-- The closure of `AdmissibleBV` under convex combinations with the solution's own `u`
(`main.tex` 2788-2796). **Not proved here.** -/
def ConvexAdmissible (D : Data d T α β b g) (m u : Q d → ℝ) (gr : Q d → E d)
    (τ : SignedMeasure (Q d)) (a bT : UnitAddTorus (Fin d) → ℝ) : Prop :=
  ∀ (υ : Q d → ℝ) (gυ : Q d → E d) (τυ : SignedMeasure (Q d)) (aυ bυ : UnitAddTorus (Fin d) → ℝ),
    AdmissibleBV D m υ gυ τυ aυ bυ → ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      AdmissibleBV D m (fun z => (1 - lam) * u z + lam * υ z)
        (fun z => (1 - lam) • gr z + lam • gυ z) ((1 - lam) • τ + lam • τυ)
        (fun x => (1 - lam) * a x + lam * aυ x) (fun x => (1 - lam) * bT x + lam * bυ x)

/-- The integrand of `transport-tested-upsilon.minus.u` with `D_pH` evaluated at the gradient
field `p`: `m (-(υ_t^ac - u_t^ac) + D_pH(z, p, m) · D(υ - u))`. -/
def transportIntegrand (m : Q d → ℝ) (gr : Q d → E d) (τ : SignedMeasure (Q d))
    (gυ : Q d → E d) (τυ : SignedMeasure (Q d)) (p : Q d → E d) (z : Q d) : ℝ :=
  m z * (-(τυ.rnDeriv (cylinderMeasure d T) z - τ.rnDeriv (cylinderMeasure d T) z) +
    inner ℝ (D.G z (p z) (Real.toNNReal (m z))) (gυ z - gr z))

/-- **Lemma `lem:transport-tested-upsilon.minus.u`** (`main.tex` 2762-2808), conditional on
`UpsilonImproved` and `ConvexAdmissible`: `∫ m (-(υ - u)_t^ac + D_pH(Du, m) · D(υ - u)) ≥ ∫ m₀
(υ(0,·) - u(0,·))`, the integrand being
integrable. -/
theorem transport_tested_of_upsilonImproved (hup : UpsilonImproved D m gr τ a)
    (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) (h5 : FifthBound T β D.H gr τ)
    (hconv : ConvexAdmissible D m u gr τ a bT)
    {υ : Q d → ℝ} {gυ : Q d → E d} {τυ : SignedMeasure (Q d)}
    {aυ bυ : UnitAddTorus (Fin d) → ℝ} (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) :
    Integrable (transportIntegrand (T := T) D m gr τ gυ τυ gr) (cylinderMeasure d T) ∧
      (∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d) ≤
        ∫ z, transportIntegrand (T := T) D m gr τ gυ τυ gr z ∂cylinderMeasure d T := by
  have hβ := D.hβ
  have hbc := holder_bp hβ
  have hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T) := h4.1
  have hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z := hvi.2.1
  obtain ⟨C₂, hC₂, hGy⟩ := G_young D
  set B : ℝ := ∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d with hB
  -- the intermediate field `(1 - λ) Du + λ Dυ`
  set pf : ℝ → Q d → E d := fun lam z => (1 - lam) • gr z + lam • gυ z with hpf
  -- the conclusion for each `λ ∈ (0, 1]`
  have key : ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      Integrable (transportIntegrand (T := T) D m gr τ gυ τυ (pf lam)) (cylinderMeasure d T) ∧
        B ≤ ∫ z, transportIntegrand (T := T) D m gr τ gυ τυ (pf lam) z ∂cylinderMeasure d T := by
    intro lam hlam0 hlam1
    have hadm := hconv υ gυ τυ aυ bυ hυ lam hlam0 hlam1
    obtain ⟨hI, hnn⟩ := full_test_functions_of_upsilonImproved D hup hvi h4 h5 (μt := m) hm hm0
      ⟨0, Eventually.of_forall fun z => by simp⟩ hadm
    -- the integrand is `λ` times the transport integrand
    have hrn : (((1 - lam) • τ + lam • τυ).rnDeriv (cylinderMeasure d T)) =ᵐ[cylinderMeasure d T]
        fun z => (1 - lam) * τ.rnDeriv (cylinderMeasure d T) z +
          lam * τυ.rnDeriv (cylinderMeasure d T) z := by
      have h1 := SignedMeasure.rnDeriv_add ((1 - lam) • τ) (lam • τυ) (cylinderMeasure d T)
      have h2 := SignedMeasure.rnDeriv_smul τ (cylinderMeasure d T) (1 - lam)
      have h3 := SignedMeasure.rnDeriv_smul τυ (cylinderMeasure d T) lam
      filter_upwards [h1, h2, h3] with z e1 e2 e3
      rw [e1, Pi.add_apply, e2, e3]
      simp
    have hF : UpsilonIntegrand D m gr τ m (pf lam) ((1 - lam) • τ + lam • τυ) =ᵐ[cylinderMeasure d T]
        fun z => lam * transportIntegrand (T := T) D m gr τ gυ τυ (pf lam) z := by
      filter_upwards [hrn] with z hz
      simp only [UpsilonIntegrand, transportIntegrand, hz]
      have e : pf lam z - gr z = lam • (gυ z - gr z) := by
        simp only [hpf]; module
      rw [e, inner_smul_right]
      ring
    have hI' := (hI.congr hF)
    have hΨ : Integrable (transportIntegrand (T := T) D m gr τ gυ τυ (pf lam))
        (cylinderMeasure d T) := by
      have := hI'.const_mul lam⁻¹
      refine this.congr (Eventually.of_forall fun z => ?_)
      simp only
      field_simp
    refine ⟨hΨ, ?_⟩
    have e1 : (∫ z, UpsilonIntegrand D m gr τ m (pf lam) ((1 - lam) • τ + lam • τυ) z
        ∂cylinderMeasure d T) = lam * ∫ z, transportIntegrand (T := T) D m gr τ gυ τυ (pf lam) z
          ∂cylinderMeasure d T := by
      rw [integral_congr_ae hF, integral_const_mul]
    have e2 : (∫ x, D.m₀ x * (((1 - lam) * a x + lam * aυ x) - a x) ∂torusMeasure d) = lam * B := by
      rw [hB, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only; ring
    rw [e1, e2] at hnn
    have : 0 ≤ lam * ((∫ z, transportIntegrand (T := T) D m gr τ gυ τυ (pf lam) z
        ∂cylinderMeasure d T) - B) := by linarith
    have := nonneg_of_mul_nonneg_right this hlam0
    linarith
  -- the majorant (uniform in `λ ∈ [0,1]`)
  set c : ℝ := 2 ^ (α - 1) with hc
  have hc1 : 1 ≤ c := Real.one_le_rpow (by norm_num) (by linarith [D.hα])
  have hmg : Integrable (fun z => m z * ‖gr z‖ ^ α) (cylinderMeasure d T) := by
    obtain ⟨C, -, hs⟩ := h4.2.2.2
    have := (hs 0 ⟨le_rfl, D.hT.le⟩ 0).1
    simpa using this
  have hmgυ : Integrable (fun z => m z * ‖gυ z‖ ^ α) (cylinderMeasure d T) := by
    obtain ⟨C, -, hs⟩ := hυ.shift
    have := (hs 0 ⟨le_rfl, D.hT.le⟩ 0).1
    simpa using this
  have hhj := (vi_gives_hjb_of_upsilonImproved hup hvi h4 h5).2
  have hmrn := m_mul_rnDeriv_integrable_of_hjb D hm hm0 h4.2.1 hmg
    (acPart_of_fourBounds hβ h4) hhj
  have hmrnυ := m_mul_upsilon_t_integrable_of_upsilonImproved D hup hm hm0 hυ
  have hmV : Integrable (fun z => m z * D.V z) (cylinderMeasure d T) :=
    hm.integrable_mul D.potential
  have hmmp : Integrable (fun z => m z * ‖m z‖ ^ (β - 1)) (cylinderMeasure d T) :=
    hm.integrable_mul (memLp_pow_of_memLp hβ hm)
  set Φ : Q d → ℝ := fun z => m z * |τυ.rnDeriv (cylinderMeasure d T) z| +
    m z * |τ.rnDeriv (cylinderMeasure d T) z| + (C₂ * (2 * c)) * (m z * ‖gυ z‖ ^ α +
      m z * ‖gr z‖ ^ α + m z * ‖m z‖ ^ (β - 1) + m z * D.V z) with hΦ
  have hΦint : Integrable Φ (cylinderMeasure d T) :=
    (hmrnυ.add hmrn).add ((((hmgυ.add hmg).add hmmp).add hmV).const_mul _)
  have hdom : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ᵐ z ∂cylinderMeasure d T,
      ‖transportIntegrand (T := T) D m gr τ gυ τυ (pf lam) z‖ ≤ Φ z := by
    intro lam hl0 hl1
    filter_upwards [hGy, hm0, D.potential_one] with z hG hmz hV
    set p : E d := pf lam z with hp
    set q : E d := gυ z - gr z with hq
    set s : ℝ≥0 := Real.toNNReal (m z) with hs
    have hsm : (s : ℝ) = m z := Real.coe_toNNReal _ hmz
    have hA0 : 0 ≤ ‖gυ z‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have hB0 : 0 ≤ ‖gr z‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have hV0 : 0 ≤ D.V z := by linarith
    have hα1 : 1 ≤ α := D.hα.le
    have hp1 : ‖p‖ ≤ ‖gr z‖ + ‖gυ z‖ := by
      calc ‖p‖ ≤ ‖(1 - lam) • gr z‖ + ‖lam • gυ z‖ := norm_add_le _ _
        _ = (1 - lam) * ‖gr z‖ + lam * ‖gυ z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg hl0]
        _ ≤ ‖gr z‖ + ‖gυ z‖ := by
          nlinarith [norm_nonneg (gr z), norm_nonneg (gυ z)]
    have hq1 : ‖q‖ ≤ ‖gr z‖ + ‖gυ z‖ := by
      calc ‖q‖ ≤ ‖gυ z‖ + ‖gr z‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    have hpα : ‖p‖ ^ α ≤ c * (‖gυ z‖ ^ α + ‖gr z‖ ^ α) := by
      calc ‖p‖ ^ α ≤ (‖gr z‖ + ‖gυ z‖) ^ α :=
            Real.rpow_le_rpow (norm_nonneg _) hp1 (by linarith)
        _ ≤ 2 ^ (α - 1) * (‖gr z‖ ^ α + ‖gυ z‖ ^ α) :=
            rpow_add_le_two_pow hα1 (norm_nonneg _) (norm_nonneg _)
        _ = _ := by rw [hc]; ring
    have hqα : ‖q‖ ^ α ≤ c * (‖gυ z‖ ^ α + ‖gr z‖ ^ α) := by
      calc ‖q‖ ^ α ≤ (‖gr z‖ + ‖gυ z‖) ^ α :=
            Real.rpow_le_rpow (norm_nonneg _) hq1 (by linarith)
        _ ≤ 2 ^ (α - 1) * (‖gr z‖ ^ α + ‖gυ z‖ ^ α) :=
            rpow_add_le_two_pow hα1 (norm_nonneg _) (norm_nonneg _)
        _ = _ := by rw [hc]; ring
    have hinner : |inner ℝ (D.G z p s) q| ≤
        (C₂ * (2 * c)) * (‖gυ z‖ ^ α + ‖gr z‖ ^ α + ‖m z‖ ^ (β - 1) + D.V z) := by
      have h1 := abs_real_inner_le_norm (D.G z p s) q
      have h2 := hG p q s
      have h3 : ‖D.G z p s‖ * ‖q‖ ≤ ‖D.G z p s‖ * (‖p‖ + ‖q‖) :=
        mul_le_mul_of_nonneg_left (by linarith [norm_nonneg p]) (norm_nonneg _)
      have h4' : ‖m z‖ ^ (β - 1) = (s : ℝ) ^ (β - 1) := by
        rw [hsm, Real.norm_of_nonneg hmz]
      have hmp0 : 0 ≤ ‖m z‖ ^ (β - 1) := Real.rpow_nonneg (norm_nonneg _) _
      calc |inner ℝ (D.G z p s) q| ≤ ‖D.G z p s‖ * ‖q‖ := h1
        _ ≤ C₂ * (‖p‖ ^ α + ‖q‖ ^ α + (s : ℝ) ^ (β - 1) + D.V z) := h3.trans h2
        _ ≤ _ := by
          rw [← h4']
          have : ‖p‖ ^ α + ‖q‖ ^ α + ‖m z‖ ^ (β - 1) + D.V z ≤
              2 * c * (‖gυ z‖ ^ α + ‖gr z‖ ^ α + ‖m z‖ ^ (β - 1) + D.V z) := by
            nlinarith [mul_nonneg (by linarith : 0 ≤ c - 1) hmp0,
              mul_nonneg (by linarith : 0 ≤ c - 1) hV0]
          calc C₂ * (‖p‖ ^ α + ‖q‖ ^ α + ‖m z‖ ^ (β - 1) + D.V z)
              ≤ C₂ * (2 * c * (‖gυ z‖ ^ α + ‖gr z‖ ^ α + ‖m z‖ ^ (β - 1) + D.V z)) :=
                mul_le_mul_of_nonneg_left this hC₂.le
            _ = _ := by ring
    simp only [transportIntegrand]
    rw [Real.norm_eq_abs]
    set rυ := τυ.rnDeriv (cylinderMeasure d T) z
    set r := τ.rnDeriv (cylinderMeasure d T) z
    set Gq := inner ℝ (D.G z p s) q with hGq
    have e : m z * (-(rυ - r) + Gq) = -(m z * rυ) + m z * r + m z * Gq := by ring
    rw [e]
    have e1 : |m z * rυ| = m z * |rυ| := by rw [abs_mul, abs_of_nonneg hmz]
    have e2 : |m z * r| = m z * |r| := by rw [abs_mul, abs_of_nonneg hmz]
    have e3 : |m z * Gq| = m z * |Gq| := by rw [abs_mul, abs_of_nonneg hmz]
    have tri : |-(m z * rυ) + m z * r + m z * Gq| ≤ |m z * rυ| + |m z * r| + |m z * Gq| := by
      refine (abs_add_le _ _).trans ?_
      refine add_le_add ((abs_add_le _ _).trans ?_) le_rfl
      rw [abs_neg]
    have e4 : m z * |Gq| ≤ m z * ((C₂ * (2 * c)) * (‖gυ z‖ ^ α + ‖gr z‖ ^ α +
        ‖m z‖ ^ (β - 1) + D.V z)) := mul_le_mul_of_nonneg_left hinner hmz
    show _ ≤ m z * |τυ.rnDeriv (cylinderMeasure d T) z| +
      m z * |τ.rnDeriv (cylinderMeasure d T) z| + (C₂ * (2 * c)) * (m z * ‖gυ z‖ ^ α +
      m z * ‖gr z‖ ^ α + m z * ‖m z‖ ^ (β - 1) + m z * D.V z)
    rw [e1, e2, e3] at tri
    have : m z * ((C₂ * (2 * c)) * (‖gυ z‖ ^ α + ‖gr z‖ ^ α + ‖m z‖ ^ (β - 1) + D.V z)) =
        (C₂ * (2 * c)) * (m z * ‖gυ z‖ ^ α + m z * ‖gr z‖ ^ α + m z * ‖m z‖ ^ (β - 1) +
          m z * D.V z) := by ring
    linarith
  -- limit `λ → 0⁺` along `λ_n = 1/(n+1)`
  set lam : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hlam
  have hlam0 : ∀ n, 0 < lam n := fun n => by simp only [hlam]; positivity
  have hlam1 : ∀ n, lam n ≤ 1 := fun n => by
    simp only [hlam]
    rw [div_le_one (by positivity)]
    have := n.cast_nonneg (α := ℝ)
    linarith
  have hlamt : Tendsto lam atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpf0 : pf 0 = gr := by funext z; simp [hpf]
  have hlim : ∀ᵐ z ∂cylinderMeasure d T, Tendsto
      (fun n => transportIntegrand (T := T) D m gr τ gυ τυ (pf (lam n)) z) atTop
      (𝓝 (transportIntegrand (T := T) D m gr τ gυ τυ gr z)) := by
    filter_upwards [D.continuous_HG] with z hcont
    have hp : Tendsto (fun n => pf (lam n) z) atTop (𝓝 (gr z)) := by
      have h1 : Tendsto (fun n => (1 - lam n) • gr z + lam n • gυ z) atTop
          (𝓝 ((1 - 0 : ℝ) • gr z + (0 : ℝ) • gυ z)) :=
        ((tendsto_const_nhds.sub hlamt).smul tendsto_const_nhds).add
          (hlamt.smul tendsto_const_nhds)
      simpa using h1
    have hG : Tendsto (fun n => D.G z (pf (lam n) z) (Real.toNNReal (m z))) atTop
        (𝓝 (D.G z (gr z) (Real.toNNReal (m z)))) :=
      (hcont.2.continuousAt (x := (gr z, Real.toNNReal (m z)))).tendsto.comp
        (hp.prodMk_nhds tendsto_const_nhds)
    simp only [transportIntegrand]
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.add (hG.inner tendsto_const_nhds)))
  have hmeas : AEStronglyMeasurable (transportIntegrand (T := T) D m gr τ gυ τυ gr)
      (cylinderMeasure d T) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (key (lam n) (hlam0 n) (hlam1 n)).1.aestronglyMeasurable) hlim
  have hI0 : Integrable (transportIntegrand (T := T) D m gr τ gυ τυ gr) (cylinderMeasure d T) := by
    refine hΦint.mono' hmeas ?_
    have := hdom 0 le_rfl zero_le_one
    rwa [hpf0] at this
  refine ⟨hI0, ?_⟩
  have hT := tendsto_integral_of_dominated_convergence Φ
    (fun n => (key (lam n) (hlam0 n) (hlam1 n)).1.aestronglyMeasurable) hΦint
    (fun n => hdom (lam n) (hlam0 n).le (hlam1 n)) hlim
  exact ge_of_tendsto' hT fun n => (key (lam n) (hlam0 n) (hlam1 n)).2

end Transport

end

end Papers.GomesUcer2026
