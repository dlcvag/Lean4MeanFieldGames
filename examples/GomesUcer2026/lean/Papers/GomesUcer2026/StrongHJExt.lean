/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongHJAux

/-!
# Lemma `lem:vi-gives-hjb`, first part: `weak-sol-upsilon-equals-u` for `μ ∈ L^β`

**Conditional on Step 2** (`UpsilonImproved`, see `StrongUpsilon.lean`).

* `hjIntegrand`: `(μ - m)(u_t^ac - H(Du, μ))`.
* `hj_Linfty_of_upsilonImproved`: `weak-sol-upsilon-equals-u` for `μ ∈ L^∞` (`main.tex` 2617):
  `υ := u` in `UpsilonImproved`.
* `hj_Lbeta_of_upsilonImproved`: the extension to `μ ∈ L^β` with `ess sup (μ - m) < ∞`
  (`main.tex` 2619-2640): truncation `μ_n = min(μ, n)` and the reverse Fatou lemma, with the
  majorant displayed at `main.tex` 2630-2637.
* `H_upper`: `res:H.upper.simple`.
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

section Ext

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}

/-- The integrand `(μ - m)(u_t^ac - H(Du, μ))` of `weak-sol-upsilon-equals-u`. -/
def hjIntegrand (m : Q d → ℝ) (gr : Q d → E d) (τ : SignedMeasure (Q d)) (μt : Q d → ℝ)
    (z : Q d) : ℝ :=
  (μt z - m z) * (τ.rnDeriv (cylinderMeasure d T) z - D.H z (gr z) (Real.toNNReal (μt z)))

omit [Fact (1 ≤ b)] [Fact (1 ≤ g)] in
theorem upsilonIntegrand_self (μt : Q d → ℝ) :
    UpsilonIntegrand D m gr τ μt gr τ = hjIntegrand D m gr τ μt := by
  funext z
  simp [UpsilonIntegrand, hjIntegrand]

/-- `res:H.upper.simple`: `H(z,p,s) ≤ C₁ (|p|^α + V) - s^{β-1}/C₁`. -/
theorem H_upper : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᵐ z ∂cylinderMeasure d T, ∀ (p : E d) (s : ℝ≥0),
    D.H z p s ≤ C₁ * (‖p‖ ^ α + D.V z) - (s : ℝ) ^ (β - 1) / C₁ := by
  obtain ⟨C₁, hC₁, hup⟩ := upper_from_gradient (F := E d) D.hα D.hC
  refine ⟨C₁, hC₁, ?_⟩
  filter_upwards [D.continuous_HG, D.gradient_H, D.growth, D.potential_one]
    with z hcont hgrad hgrowth hV1 p s
  have hMnn : 0 ≤ (s : ℝ) ^ (β - 1) := Real.rpow_nonneg (NNReal.coe_nonneg s) _
  have hV0 : 0 ≤ D.V z := by linarith
  exact hup (fun q => D.H z q s) (fun q => D.G z q s) ((s : ℝ) ^ (β - 1)) (D.V z)
    hMnn hV0 (fun q => hgrad q s) (hcont.2.comp (continuous_id.prodMk continuous_const))
    (fun q => by
      have h := (hgrowth q s).2.1
      have e : ((s : ℝ) ^ (β - 1)) ^ ((α - 1) / α) = (s : ℝ) ^ ((α - 1) / α * (β - 1)) := by
        rw [← Real.rpow_mul (NNReal.coe_nonneg s), mul_comm]
      rw [e]
      exact h)
    (hgrowth 0 s).1 p

/-- **`weak-sol-upsilon-equals-u` for `μ ∈ L^∞`** (`main.tex` 2615-2617), conditional on
`UpsilonImproved`: `υ := u`. -/
theorem hj_Linfty_of_upsilonImproved (hup : UpsilonImproved D m gr τ a)
    (hadm : AdmissibleBV D m u gr τ a bT) {μt : Q d → ℝ}
    (hμ : MemLp μt ⊤ (cylinderMeasure d T)) (hμ0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ μt z) :
    Integrable (hjIntegrand D m gr τ μt) (cylinderMeasure d T) ∧
      0 ≤ ∫ z, hjIntegrand D m gr τ μt z ∂cylinderMeasure d T := by
  obtain ⟨h1, h2⟩ := hup μt hμ hμ0 u gr τ a bT hadm
  rw [upsilonIntegrand_self] at h1 h2
  refine ⟨h1, ?_⟩
  simpa using h2

/-- Real arithmetic behind the majorant of `main.tex` 2630-2637. -/
theorem key_majorant {x r h L U P N M0 mm : ℝ} (hx1 : x ≤ M0) (hx2 : -x ≤ mm) (hmm : 0 ≤ mm)
    (hM0 : 0 ≤ M0) (hr : r ≤ P) (hr' : -r ≤ N) (hh1 : -L ≤ h) (hh2 : h ≤ U) (hL : 0 ≤ L)
    (hU : 0 ≤ U) (hP : 0 ≤ P) (hN : 0 ≤ N) :
    x * (r - h) ≤ M0 * (P + L) + mm * (U + N) := by
  have h1 : 0 ≤ M0 * (P + L) := by positivity
  have h2 : 0 ≤ mm * (U + N) := by positivity
  rcases le_total 0 x with hx | hx
  · have : x * (r - h) ≤ x * (P + L) := mul_le_mul_of_nonneg_left (by linarith) hx
    have : x * (P + L) ≤ M0 * (P + L) := mul_le_mul_of_nonneg_right hx1 (by linarith)
    nlinarith
  · have e : x * (r - h) = (-x) * (h - r) := by ring
    have : (-x) * (h - r) ≤ (-x) * (U + N) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have : (-x) * (U + N) ≤ mm * (U + N) := mul_le_mul_of_nonneg_right hx2 (by linarith)
    nlinarith

omit [Fact (1 ≤ b)] [Fact (1 ≤ g)] in
theorem integrable_pow_of_memLp (hβ : 1 < β) {μt : Q d → ℝ}
    (hμ : MemLp μt (ENNReal.ofReal β) (cylinderMeasure d T)) :
    Integrable (fun z => ‖μt z‖ ^ (β - 1)) (cylinderMeasure d T) := by
  have h := hμ.norm.norm_rpow_div (ENNReal.ofReal (β - 1))
  have hβ0 : 0 < β - 1 := by linarith
  rw [ENNReal.toReal_ofReal hβ0.le, ← ENNReal.ofReal_div_of_pos hβ0] at h
  have h' : MemLp (fun z => ‖μt z‖ ^ (β - 1)) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := by
    simpa only [norm_norm, bp] using h
  exact h'.integrable (one_le_ofReal_bp hβ)

/-- **`weak-sol-upsilon-equals-u` for `μ ∈ L^β` with `ess sup (μ - m) < ∞`**
(`main.tex` 2619-2640), conditional on `UpsilonImproved`: truncate `μ_n = min(μ, n)` and use the
reverse Fatou lemma with the majorant of `main.tex` 2630-2637. -/
theorem hj_Lbeta_of_upsilonImproved (hup : UpsilonImproved D m gr τ a)
    (hadm : AdmissibleBV D m u gr τ a bT) (h4 : FourBounds T α β m gr τ)
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) {μt : Q d → ℝ}
    (hμ : MemLp μt (ENNReal.ofReal β) (cylinderMeasure d T))
    (hμ0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ μt z)
    (hbd : ∃ M : ℝ, ∀ᵐ z ∂cylinderMeasure d T, μt z - m z ≤ M) :
    Integrable (hjIntegrand D m gr τ μt) (cylinderMeasure d T) ∧
      0 ≤ ∫ z, hjIntegrand D m gr τ μt z ∂cylinderMeasure d T := by
  obtain ⟨M, hM⟩ := hbd
  set M0 : ℝ := max M 0 with hM0
  have hM00 : 0 ≤ M0 := le_max_right _ _
  obtain ⟨C₁, hC₁, hHup⟩ := H_upper D
  have hβ := D.hβ
  have hβ0 : 0 < β - 1 := by linarith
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
  have hFn := fun n => hj_Linfty_of_upsilonImproved D hup hadm (hμn_mem n) (hμn0 n)
  -- the majorant
  have hP : Integrable (fun z => max (τ.rnDeriv (cylinderMeasure d T) z) 0)
      (cylinderMeasure d T) := (τ.integrable_rnDeriv _).pos_part
  have hNmem := acPart_of_fourBounds hβ h4
  have hN : Integrable (fun z => max (-(τ.rnDeriv (cylinderMeasure d T) z)) 0)
      (cylinderMeasure d T) := hNmem.integrable (one_le_ofReal_bp hβ)
  have hVi : Integrable D.V (cylinderMeasure d T) :=
    D.potential.integrable (one_le_ofReal_bp hβ)
  have hμpow : Integrable (fun z => μt z ^ (β - 1)) (cylinderMeasure d T) := by
    refine (integrable_pow_of_memLp hβ hμ).congr ?_
    filter_upwards [hμ0] with z hz
    rw [Real.norm_of_nonneg hz]
  have hmg : Integrable (fun z => m z * ‖gr z‖ ^ α) (cylinderMeasure d T) := by
    obtain ⟨C, -, hs⟩ := h4.2.2.2
    have := (hs 0 ⟨le_rfl, D.hT.le⟩ 0).1
    simpa using this
  have hbc := holder_bp hβ
  have hmV : Integrable (fun z => m z * D.V z) (cylinderMeasure d T) :=
    h4.1.integrable_mul D.potential
  have hmN : Integrable (fun z => m z * max (-(τ.rnDeriv (cylinderMeasure d T) z)) 0)
      (cylinderMeasure d T) := h4.1.integrable_mul hNmem
  set gg : Q d → ℝ := fun z =>
    M0 * (max (τ.rnDeriv (cylinderMeasure d T) z) 0 + D.C * (μt z ^ (β - 1) + D.V z)) +
      m z * (C₁ * (‖gr z‖ ^ α + D.V z) + max (-(τ.rnDeriv (cylinderMeasure d T) z)) 0)
    with hgg
  have hgi : Integrable gg (cylinderMeasure d T) := by
    have e : gg = fun z =>
        M0 * max (τ.rnDeriv (cylinderMeasure d T) z) 0 + (M0 * D.C) * (μt z ^ (β - 1)) +
          (M0 * D.C) * D.V z + C₁ * (m z * ‖gr z‖ ^ α) + C₁ * (m z * D.V z) +
          m z * max (-(τ.rnDeriv (cylinderMeasure d T) z)) 0 := by
      funext z; simp only [hgg]; ring
    rw [e]
    exact (((((hP.const_mul M0).add (hμpow.const_mul _)).add (hVi.const_mul _)).add
      (hmg.const_mul _)).add (hmV.const_mul _)).add hmN
  refine integrable_and_nonneg_of_limsup (fun n => hjIntegrand D m gr τ (μn n))
    (hjIntegrand D m gr τ μt) gg (fun n => (hFn n).1) (fun n => (hFn n).2) hgi ?_ ?_
  · filter_upwards [hHup, D.growth, D.potential_one, hμ0, hM, hm0]
      with z hup' hgrowth hV hμz hMz hmz n
    set s : ℝ≥0 := Real.toNNReal (μn n z) with hs
    have hμnz : 0 ≤ μn n z := le_min hμz (Nat.cast_nonneg n)
    have hsμ : (s : ℝ) = μn n z := Real.coe_toNNReal _ hμnz
    have hsle : (s : ℝ) ≤ μt z := by rw [hsμ]; exact min_le_left _ _
    have hspow : (s : ℝ) ^ (β - 1) ≤ μt z ^ (β - 1) :=
      Real.rpow_le_rpow (NNReal.coe_nonneg s) hsle hβ0.le
    have hspow0 : 0 ≤ (s : ℝ) ^ (β - 1) := Real.rpow_nonneg (NNReal.coe_nonneg s) _
    have hlow := (hgrowth (gr z) s).2.2
    have hup2 := hup' (gr z) s
    have hnα : 0 ≤ ‖gr z‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have hVz : 0 ≤ D.V z := by linarith
    have hC := D.hC
    have hμpow0 : 0 ≤ μt z ^ (β - 1) := Real.rpow_nonneg hμz _
    show (μn n z - m z) * (τ.rnDeriv (cylinderMeasure d T) z -
      D.H z (gr z) (Real.toNNReal (μn n z))) ≤ gg z
    refine key_majorant (L := D.C * (μt z ^ (β - 1) + D.V z))
      (U := C₁ * (‖gr z‖ ^ α + D.V z)) (P := max (τ.rnDeriv (cylinderMeasure d T) z) 0)
      (N := max (-(τ.rnDeriv (cylinderMeasure d T) z)) 0) (M0 := M0) (mm := m z) ?_ ?_ hmz hM00
      (le_max_left _ _) (le_max_left _ _) ?_ ?_ (by positivity) (by positivity)
      (le_max_right _ _) (le_max_right _ _)
    · exact (sub_le_sub_right (min_le_left _ _) _).trans (hMz.trans (le_max_left _ _))
    · linarith
    · have : ‖gr z‖ ^ α / D.C ≥ 0 := div_nonneg hnα hC.le
      have : D.C * ((s : ℝ) ^ (β - 1) + D.V z) ≤ D.C * (μt z ^ (β - 1) + D.V z) :=
        mul_le_mul_of_nonneg_left (by linarith) hC.le
      linarith
    · have : (s : ℝ) ^ (β - 1) / C₁ ≥ 0 := div_nonneg hspow0 hC₁.le
      linarith
  · refine Eventually.of_forall fun z => ?_
    obtain ⟨N0, hN0⟩ := exists_nat_ge (μt z)
    refine tendsto_atTop_of_eventually_const (i₀ := N0) fun n hn => ?_
    have : μn n z = μt z := min_eq_left (hN0.trans (by exact_mod_cast hn))
    simp only [hjIntegrand, this]

end Ext

end

end Papers.GomesUcer2026
