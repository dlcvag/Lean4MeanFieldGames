/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongHJExt
import Papers.GomesUcer2026.StrongConvex

/-!
# Lemma `lem:vi-gives-hjb` (`main.tex` 2587-2706), conditional on Step 2

**Conditional on `UpsilonImproved`** (the conclusion of Lemma `lem:upsilon-improved`, not proved
here): `vi_gives_hjb_of_upsilonImproved` proves the Hamilton-Jacobi conditions
`-u_t^ac + H(Du, m) ≤ 0` a.e. and `= 0` a.e. on `{m > 0}` (`def:hjb-strong`).

The proof is the paper's: the tailored density
`μ = min(m + 1, inf{μ₀ ≥ 0 : u_t^ac - H(Du, μ₀) ≥ (u_t^ac - H(Du, m))/2})`
(`tailoredStar`, `tailored`), its measurability (the paper only says "Lebesgue measurable"; here:
`μ(z) ≤ r ⟺ F(z, r) ≥ F(z, m(z))/2`, a null-measurable set), the three alternatives
(`tailored_spec`), the case analysis (`hj_trichotomy`), and `weak-sol-upsilon-equals-u` for
`μ ∈ L^β` (`hj_Lbeta_of_upsilonImproved`), which gives `∫ (μ - m)(u_t^ac - H(Du, μ)) ≥ 0`
against the pointwise `≤ 0`.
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

section Measurability

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A function into `ℝ≥0` whose sub-level sets are null-measurable is a.e. measurable. -/
theorem aemeasurable_nnreal_of_Iic {f : X → ℝ≥0}
    (h : ∀ r : ℝ≥0, NullMeasurableSet {x | f x ≤ r} μ) : AEMeasurable f μ := by
  have : NullMeasurable f μ := by
    unfold NullMeasurable
    exact measurable_of_Iic fun r => h r
  exact this.aemeasurable

end Measurability

section Tailored

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) (m : Q d → ℝ) (gr : Q d → E d) (τ : SignedMeasure (Q d))

/-- `inf{s ≥ 0 : F(z, m(z))/2 ≤ F(z, s)}` with `F(z, s) = u_t^ac(z) - H(z, Du(z), s)`. -/
def tailoredStar (z : Q d) : ℝ≥0 :=
  sInf {s : ℝ≥0 | (τ.rnDeriv (cylinderMeasure d T) z -
      D.H z (gr z) (Real.toNNReal (m z))) / 2 ≤ τ.rnDeriv (cylinderMeasure d T) z - D.H z (gr z) s}

/-- The tailored density `min(m + 1, inf{...})` of `main.tex` 2650-2656. -/
def tailored (z : Q d) : ℝ :=
  ((min (Real.toNNReal (m z) + 1) (tailoredStar D m gr τ z) : ℝ≥0) : ℝ)

variable {D m gr τ}

/-- Pointwise: for a.e. `z` the tailored density satisfies `(μ - m)(u_t^ac - H(Du, μ)) ≤ 0` and
the case analysis (a), (b), (1), (2) of `main.tex` 2660-2706. -/
theorem tailored_pointwise (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) :
    ∀ᵐ z ∂cylinderMeasure d T, hjIntegrand D m gr τ (tailored D m gr τ) z ≤ 0 ∧
      (hjIntegrand D m gr τ (tailored D m gr τ) z = 0 →
        -(τ.rnDeriv (cylinderMeasure d T) z) + D.H z (gr z) (Real.toNNReal (m z)) ≤ 0 ∧
          (0 < m z →
            -(τ.rnDeriv (cylinderMeasure d T) z) + D.H z (gr z) (Real.toNNReal (m z)) = 0)) := by
  obtain ⟨C₁, hC₁, hHup⟩ := H_upper D
  have hβ := D.hβ
  have hβ0 : 0 < β - 1 := by linarith
  filter_upwards [H_antitone_density D, D.continuous_HG, hHup, hm0, D.potential_one]
    with z hanti hcont hup' hmz hV
  set F : ℝ≥0 → ℝ := fun s => τ.rnDeriv (cylinderMeasure d T) z - D.H z (gr z) s with hF
  have hmono : Monotone F := fun s t hst => by
    simp only [hF]
    linarith [hanti (gr z) t s hst]
  have hFc : Continuous F :=
    continuous_const.sub (hcont.1.comp (continuous_const.prodMk continuous_id))
  set mm : ℝ≥0 := Real.toNNReal (m z) with hmm
  have hmmR : (mm : ℝ) = m z := Real.coe_toNNReal _ hmz
  -- the set in the infimum is nonempty by `res:H.upper.simple`
  have hne : ∃ s, F mm / 2 ≤ F s := by
    set K : ℝ := max (F mm / 2 - τ.rnDeriv (cylinderMeasure d T) z +
      C₁ * (‖gr z‖ ^ α + D.V z)) 0 with hK
    have hK0 : 0 ≤ K := le_max_right _ _
    refine ⟨Real.toNNReal ((C₁ * K) ^ (1 / (β - 1))), ?_⟩
    have hCK : 0 ≤ C₁ * K := by positivity
    have hs : ((Real.toNNReal ((C₁ * K) ^ (1 / (β - 1))) : ℝ≥0) : ℝ) ^ (β - 1) = C₁ * K := by
      rw [Real.coe_toNNReal _ (Real.rpow_nonneg hCK _), ← Real.rpow_mul hCK,
        one_div, inv_mul_cancel₀ hβ0.ne', Real.rpow_one]
    have h1 := hup' (gr z) (Real.toNNReal ((C₁ * K) ^ (1 / (β - 1))))
    have hck : C₁ * K / C₁ = K := by field_simp
    rw [hs, hck] at h1
    have : F mm / 2 - τ.rnDeriv (cylinderMeasure d T) z + C₁ * (‖gr z‖ ^ α + D.V z) ≤ K :=
      le_max_left _ _
    simp only [hF] at this ⊢
    linarith
  have hspec := tailored_spec hmono hFc mm hne
  have htr := hj_trichotomy hmono mm _ hspec
  have e : hjIntegrand D m gr τ (tailored D m gr τ) z =
      (((min (mm + 1) (sInf {s | F mm / 2 ≤ F s}) : ℝ≥0) : ℝ) - mm) *
        F (min (mm + 1) (sInf {s | F mm / 2 ≤ F s})) := by
    simp only [hjIntegrand, tailored, tailoredStar, Real.toNNReal_coe, hmmR]
    rfl
  rw [e]
  refine ⟨htr.1, fun h0 => ?_⟩
  obtain ⟨h1, h2⟩ := htr.2 h0
  refine ⟨by simp only [hF] at h1; linarith, fun hpos => ?_⟩
  have hmmpos : 0 < mm := by
    rw [hmm]; exact Real.toNNReal_pos.2 hpos
  have := h2 hmmpos
  simp only [hF] at this
  linarith

/-- For a.e. `z`, `F(z, ·) = u_t^ac(z) - H(z, Du(z), ·)` is nondecreasing and continuous, and the
set in the infimum is nonempty. -/
theorem good_F (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) :
    ∀ᵐ z ∂cylinderMeasure d T,
      Monotone (fun s : ℝ≥0 => τ.rnDeriv (cylinderMeasure d T) z - D.H z (gr z) s) ∧
      Continuous (fun s : ℝ≥0 => τ.rnDeriv (cylinderMeasure d T) z - D.H z (gr z) s) ∧
      ∃ s : ℝ≥0, (τ.rnDeriv (cylinderMeasure d T) z -
          D.H z (gr z) (Real.toNNReal (m z))) / 2 ≤
        τ.rnDeriv (cylinderMeasure d T) z - D.H z (gr z) s := by
  obtain ⟨C₁, hC₁, hHup⟩ := H_upper D
  have hβ := D.hβ
  have hβ0 : 0 < β - 1 := by linarith
  filter_upwards [H_antitone_density D, D.continuous_HG, hHup, hm0, D.potential_one]
    with z hanti hcont hup' hmz hV
  refine ⟨fun s t hst => ?_, continuous_const.sub (hcont.1.comp
    (continuous_const.prodMk continuous_id)), ?_⟩
  · simp only
    linarith [hanti (gr z) t s hst]
  · set K : ℝ := max ((τ.rnDeriv (cylinderMeasure d T) z -
      D.H z (gr z) (Real.toNNReal (m z))) / 2 - τ.rnDeriv (cylinderMeasure d T) z +
      C₁ * (‖gr z‖ ^ α + D.V z)) 0 with hK
    have hK0 : 0 ≤ K := le_max_right _ _
    refine ⟨Real.toNNReal ((C₁ * K) ^ (1 / (β - 1))), ?_⟩
    have hCK : 0 ≤ C₁ * K := by positivity
    have hs : ((Real.toNNReal ((C₁ * K) ^ (1 / (β - 1))) : ℝ≥0) : ℝ) ^ (β - 1) = C₁ * K := by
      rw [Real.coe_toNNReal _ (Real.rpow_nonneg hCK _), ← Real.rpow_mul hCK,
        one_div, inv_mul_cancel₀ hβ0.ne', Real.rpow_one]
    have h1 := hup' (gr z) (Real.toNNReal ((C₁ * K) ^ (1 / (β - 1))))
    have hck : C₁ * K / C₁ = K := by field_simp
    rw [hs, hck] at h1
    have : (τ.rnDeriv (cylinderMeasure d T) z - D.H z (gr z) (Real.toNNReal (m z))) / 2 -
        τ.rnDeriv (cylinderMeasure d T) z + C₁ * (‖gr z‖ ^ α + D.V z) ≤ K := le_max_left _ _
    linarith

/-- The tailored density is a.e. strongly measurable (`main.tex` 2656: "`μ` is Lebesgue
measurable"): `{μ* ≤ r} = {F(·, m)/2 ≤ F(·, r)}` for a.e. `z`. -/
theorem aestronglyMeasurable_tailored (hm : AEStronglyMeasurable m (cylinderMeasure d T))
    (hg : AEStronglyMeasurable gr (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) :
    AEStronglyMeasurable (tailored D m gr τ) (cylinderMeasure d T) := by
  have hmm : AEStronglyMeasurable (fun z => Real.toNNReal (m z)) (cylinderMeasure d T) :=
    continuous_real_toNNReal.comp_aestronglyMeasurable hm
  have hrn : AEMeasurable (τ.rnDeriv (cylinderMeasure d T)) (cylinderMeasure d T) :=
    (SignedMeasure.measurable_rnDeriv τ _).aemeasurable
  have hc : AEMeasurable (fun z => (τ.rnDeriv (cylinderMeasure d T) z -
      D.H z (gr z) (Real.toNNReal (m z))) / 2) (cylinderMeasure d T) :=
    (hrn.sub (aesm_H_comp D hg hmm).aemeasurable).div_const 2
  have hΦ : ∀ r : ℝ≥0, AEMeasurable (fun z => τ.rnDeriv (cylinderMeasure d T) z -
      D.H z (gr z) r) (cylinderMeasure d T) := fun r =>
    hrn.sub (aesm_H_comp D hg
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Q d => r)
        (cylinderMeasure d T))).aemeasurable
  have hstar : AEMeasurable (tailoredStar D m gr τ) (cylinderMeasure d T) := by
    refine aemeasurable_nnreal_of_Iic fun r => ?_
    have hE := nullMeasurableSet_le hc (hΦ r)
    refine hE.congr ?_
    filter_upwards [good_F (D := D) (gr := gr) (τ := τ) hm0] with z ⟨hmono, hcont, hne⟩
    refine eq_iff_iff.2 ?_
    show (_ ≤ _) ↔ tailoredStar D m gr τ z ≤ r
    set S : Set ℝ≥0 := {s | (τ.rnDeriv (cylinderMeasure d T) z -
      D.H z (gr z) (Real.toNNReal (m z))) / 2 ≤ τ.rnDeriv (cylinderMeasure d T) z -
        D.H z (gr z) s} with hS
    have hSc : IsClosed S := isClosed_le continuous_const hcont
    have hmem : sInf S ∈ S := hSc.csInf_mem hne (OrderBot.bddBelow S)
    constructor
    · intro h
      exact csInf_le (OrderBot.bddBelow S) h
    · intro h
      exact le_trans hmem (hmono h)
  have : AEMeasurable (tailored D m gr τ) (cylinderMeasure d T) :=
    measurable_coe_nnreal_real.comp_aemeasurable ((hmm.aemeasurable.add_const 1).min hstar)
  exact this.aestronglyMeasurable

end Tailored

section Main

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  {D : Data d T α β b g} {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}

/-- **Lemma `lem:vi-gives-hjb`** (`main.tex` 2587-2706), **conditional on Step 2**
(`UpsilonImproved`, the conclusion of Lemma `lem:upsilon-improved`, which is not proved in this
package): the Hamilton-Jacobi conditions `def:hjb-strong`,
`-u_t^ac + H(Du, m) ≤ 0` a.e. and `= 0` a.e. on `{m > 0}`.

The singular part `u_t^s ≥ 0` of `def:hjb-strong` is `mu_improved_singular`. -/
theorem vi_gives_hjb_of_upsilonImproved (hup : UpsilonImproved D m gr τ a)
    (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) (h5 : FifthBound T β D.H gr τ) :
    (∀ᵐ z ∂cylinderMeasure d T,
      -(τ.rnDeriv (cylinderMeasure d T) z) + D.H z (gr z) (Real.toNNReal (m z)) ≤ 0) ∧
    (∀ᵐ z ∂cylinderMeasure d T, 0 < m z →
      -(τ.rnDeriv (cylinderMeasure d T) z) + D.H z (gr z) (Real.toNNReal (m z)) = 0) := by
  have hadm := admissible_of_weak hvi h4 h5
  have hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z := hvi.2.1
  have hmeas : AEStronglyMeasurable (tailored D m gr τ) (cylinderMeasure d T) :=
    aestronglyMeasurable_tailored h4.1.aestronglyMeasurable h4.2.1.aestronglyMeasurable hm0
  have hle : ∀ᵐ z ∂cylinderMeasure d T, tailored D m gr τ z ≤ m z + 1 := by
    filter_upwards [hm0] with z hz
    have h1 : (min (Real.toNNReal (m z) + 1) (tailoredStar D m gr τ z) : ℝ≥0) ≤
        Real.toNNReal (m z) + 1 := min_le_left _ _
    have h2 : ((Real.toNNReal (m z) + 1 : ℝ≥0) : ℝ) = m z + 1 := by
      push_cast; rw [Real.coe_toNNReal _ hz]
    unfold tailored
    exact (NNReal.coe_le_coe.2 h1).trans h2.le
  have hmem : MemLp (tailored D m gr τ) (ENNReal.ofReal β) (cylinderMeasure d T) := by
    refine MemLp.mono' (h4.1.add (memLp_const 1)) hmeas ?_
    filter_upwards [hle] with z hz
    rw [Real.norm_of_nonneg (show 0 ≤ tailored D m gr τ z from NNReal.coe_nonneg _)]
    exact hz
  have hext := hj_Lbeta_of_upsilonImproved D hup hadm h4 hm0 hmem
    (Eventually.of_forall fun z => NNReal.coe_nonneg _)
    ⟨1, by filter_upwards [hle] with z hz; linarith⟩
  obtain ⟨hint, hnn⟩ := hext
  have hpt := tailored_pointwise (D := D) (m := m) (gr := gr) (τ := τ) hm0
  have hnp : 0 ≤ᵐ[cylinderMeasure d T]
      fun z => -(hjIntegrand D m gr τ (tailored D m gr τ) z) := by
    filter_upwards [hpt] with z hz
    simpa using hz.1
  have hzero : (fun z => -(hjIntegrand D m gr τ (tailored D m gr τ) z)) =ᵐ[cylinderMeasure d T] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae hnp hint.neg).1 ?_
    rw [integral_neg]
    have hle0 : ∫ z, hjIntegrand D m gr τ (tailored D m gr τ) z ∂cylinderMeasure d T ≤ 0 :=
      integral_nonpos_of_ae (hpt.mono fun z hz => hz.1)
    exact le_antisymm (by linarith) (by linarith)
  have hz : ∀ᵐ z ∂cylinderMeasure d T, hjIntegrand D m gr τ (tailored D m gr τ) z = 0 := by
    filter_upwards [hzero] with z hz
    simpa using hz
  refine ⟨?_, ?_⟩
  · filter_upwards [hpt, hz] with z h1 h2
    exact (h1.2 h2).1
  · filter_upwards [hpt, hz] with z h1 h2
    exact (h1.2 h2).2

end Main

end

end Papers.GomesUcer2026
