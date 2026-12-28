/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongBorel
import Papers.GomesUcer2026.StrongBridge
import AnalysisBase.BoundedVariation.WithDensityIntegral
import AnalysisBase.BoundedVariation.CylinderBVProduct

/-!
# Lemma `lem:mu-improved` (`main.tex` 2166-2236)

The consequences of `vi_borel`:

* `integral_eq_ac`: for a bounded Borel `f` vanishing `|τ^s|`-a.e., `∫ f dτ = ∫ f τ^{ac} dz`;
* `mu_improved_Linfty`: the inequality `weak-sol-mu-improved-Linfty` for `μ ∈ L^∞` (in the form
  `0 ≤ ∫ viInt + ∫ μ τ^{ac} - ∫ μ φ_t - ∫ m₀ (φ(0) - u(0))`, the paper's `u_t^ac` being
  `τ.rnDeriv`);
* `mu_improved_terminal`: `u(T,·) ≤ u_T` a.e. (`u.jumps.forward`, second half). The first half
  `u_t^s ≥ 0` is `mu_improved_singular` (`StrongSingular`), derived from the variational
  inequality as in the paper.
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

section Singular

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A Borel set carrying the singular part: `|τ^s|(s) = 0` and `μ sᶜ = 0`. -/
theorem exists_good_set (τ : SignedMeasure Ω) (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃ s : Set Ω, MeasurableSet s ∧ (τ.singularPart μ).variation s = 0 ∧ μ sᶜ = 0 := by
  have h : (τ.singularPart μ).variation ⟂ₘ μ := by
    rw [← SignedMeasure.totalVariation_eq_variation, SignedMeasure.singularPart_totalVariation]
    exact (Measure.mutuallySingular_singularPart _ _).add_left
      (Measure.mutuallySingular_singularPart _ _)
  obtain ⟨s, hs, h1, h2⟩ := h
  exact ⟨s, hs, h1, h2⟩

/-- `∫ f dτ = ∫ f τ^{ac} dμ` for bounded `f` vanishing `|τ^s|`-a.e. -/
theorem integral_eq_ac (τ : SignedMeasure Ω) (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ z, |f z| ≤ M)
    (h0 : f =ᵐ[(τ.singularPart μ).variation] 0) :
    ∫ᵛ z, f z ∂•τ = ∫ z, f z * τ.rnDeriv μ z ∂μ := by
  haveI : IsFiniteMeasure (τ.singularPart μ).variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
  have hτ : τ = τ.singularPart μ + μ.withDensityᵥ (τ.rnDeriv μ) :=
    (τ.singularPart_add_withDensity_rnDeriv_eq (μ := μ)).symm
  have hI1 : (τ.singularPart μ).Integrable f :=
    Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hM z)
  have hI2 : (μ.withDensityᵥ (τ.rnDeriv μ)).Integrable f :=
    integrable_withDensityᵥ_bounded (τ.integrable_rnDeriv μ) hf.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hM z)
  conv_lhs => rw [hτ]
  rw [VectorMeasure.integral_add_vectorMeasure hI1 hI2, VectorMeasure.integral_eq_zero_of_ae h0,
    zero_add,
    integral_withDensityᵥ_bounded (τ.integrable_rnDeriv μ) hf.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hM z)]

end Singular

section MuImproved

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}

/-- **Lemma `lem:mu-improved`, `weak-sol-mu-improved-Linfty`** (`main.tex` 2208-2236): the
variational inequality for a bounded nonnegative Borel density `μ`, in which the singular part of
`u_t` and the terminal slice no longer appear. -/
theorem mu_improved_Linfty (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) {μt : Q d → ℝ} (hμt : Measurable μt) {M : ℝ}
    (hμM : ∀ z, 0 ≤ μt z ∧ μt z ≤ M) (φ : C1PeriodicTest d)
    (hφT : ∀ x, φ.toCylinder (T, x) = terminalValue D x) :
    0 ≤ (∫ z, viInt D m gr φ μt z ∂cylinderMeasure d T) +
      (∫ z, μt z * τ.rnDeriv (cylinderMeasure d T) z ∂cylinderMeasure d T) -
      (∫ z, μt z * φ.timeDeriv z ∂cylinderMeasure d T) -
      ∫ x, D.m₀ x * (φ.toCylinder (0, x) - a x) ∂torusMeasure d := by
  obtain ⟨s, hs, hs0, hsμ⟩ := exists_good_set τ (cylinderMeasure d T)
  classical
  let μ' : Q d → ℝ := fun z => if z ∈ s ∧ z.1 ≠ T then μt z else 0
  have hmeas : Measurable μ' :=
    Measurable.ite (hs.inter (measurableSet_eq_fun measurable_fst measurable_const).compl)
      hμt measurable_const
  have hμ'M : ∀ z, 0 ≤ μ' z ∧ μ' z ≤ M := fun z => by
    by_cases h : z ∈ s ∧ z.1 ≠ T
    · simp only [μ', if_pos h]; exact hμM z
    · simp only [μ', if_neg h]; exact ⟨le_rfl, (hμM z).1.trans (hμM z).2⟩
  have h1 := vi_borel D hvi h4 hmeas hμ'M φ hφT
  -- `μ'` agrees with `μt` almost everywhere on the cylinder
  have hae : μ' =ᵐ[cylinderMeasure d T] μt := by
    filter_upwards [ae_mem_Ioo_cyl d T, compl_mem_ae_iff.2 hsμ] with z hz hzs
    have : z ∈ s ∧ z.1 ≠ T := ⟨by simpa using hzs, hz.2.ne⟩
    simp only [μ', if_pos this]
  have hT0 : ∀ x, μ' (T, x) = 0 := fun x => by simp [μ']
  have e1 : (∫ z, viInt D m gr φ μ' z ∂cylinderMeasure d T) =
      ∫ z, viInt D m gr φ μt z ∂cylinderMeasure d T := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    simp only [viInt, hz]
  have e2 : (∫ z, μ' z * φ.timeDeriv z ∂cylinderMeasure d T) =
      ∫ z, μt z * φ.timeDeriv z ∂cylinderMeasure d T := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hz]
  have e3 : (∫ᵛ z, μ' z ∂•τ) =
      ∫ z, μt z * τ.rnDeriv (cylinderMeasure d T) z ∂cylinderMeasure d T := by
    have hzero : μ' =ᵐ[(τ.singularPart (cylinderMeasure d T)).variation] 0 := by
      have : ∀ᵐ z ∂(τ.singularPart (cylinderMeasure d T)).variation, z ∉ s :=
        compl_mem_ae_iff.2 hs0
      filter_upwards [this] with z hz
      have : ¬ (z ∈ s ∧ z.1 ≠ T) := fun h => hz h.1
      simp only [μ', if_neg this, Pi.zero_apply]
    rw [integral_eq_ac τ (cylinderMeasure d T) hmeas (M := max M 0) (fun z => by
      rw [abs_of_nonneg (hμ'M z).1]; exact (hμ'M z).2.trans (le_max_left _ _)) hzero]
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hz]
  have e4 : (∫ x, μ' (T, x) * (terminalValue D x - bT x) ∂torusMeasure d) = 0 := by
    simp [hT0]
  unfold viExpr at h1
  rw [e1, e2, e3, e4] at h1
  linarith

/-- **Lemma `lem:mu-improved`, `u(T,·) ≤ u_T`** (`main.tex` 2234-2236): test with
`μ̃ = λ · 1_{{T} × A}` and let `λ → ∞`. -/
theorem mu_improved_terminal (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) : ∀ᵐ x ∂torusMeasure d, bT x ≤ terminalValue D x := by
  obtain ⟨hmi, hmn, hBV, htr, hall⟩ := hvi
  have hvi' : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT :=
    ⟨hmi, hmn, hBV, htr, hall⟩
  have hw : Integrable (fun x => terminalValue D x - bT x) (torusMeasure d) :=
    (integrable_test_face D.uT T).sub htr.2.2.2.1
  have hnn : 0 ≤ᵐ[torusMeasure d] fun x => terminalValue D x - bT x := by
    refine ae_nonneg_of_forall_setIntegral_nonneg hw fun A hA _ => ?_
    classical
    by_contra hneg
    push_neg at hneg
    set sA := ∫ x in A, (terminalValue D x - bT x) ∂torusMeasure d with hsA
    set c0 := viExpr D m gr τ a bT D.uT (fun _ => 0) with hc0
    have key : ∀ lam : ℝ, 0 ≤ lam → 0 ≤ c0 + lam * sA := fun lam hlam => by
      let μ' : Q d → ℝ := fun z => if z.1 = T ∧ z.2 ∈ A then lam else 0
      have hmeas : Measurable μ' :=
        Measurable.ite ((measurableSet_eq_fun measurable_fst measurable_const).inter
          (measurable_snd hA)) measurable_const measurable_const
      have hμ'M : ∀ z, 0 ≤ μ' z ∧ μ' z ≤ lam := fun z => by
        by_cases h : z.1 = T ∧ z.2 ∈ A
        · simp only [μ', if_pos h]; exact ⟨hlam, le_rfl⟩
        · simp only [μ', if_neg h]; exact ⟨le_rfl, hlam⟩
      have h1 := vi_borel D hvi' h4 hmeas hμ'M D.uT (fun x => rfl)
      have hcyl : ∀ᵐ z ∂cylinderMeasure d T, μ' z = 0 := by
        filter_upwards [ae_mem_Ioo_cyl d T] with z hz
        have : ¬ (z.1 = T ∧ z.2 ∈ A) := fun h => hz.2.ne h.1
        simp only [μ', if_neg this]
      have e1 : (∫ z, viInt D m gr D.uT μ' z ∂cylinderMeasure d T) =
          ∫ z, viInt D m gr D.uT (fun _ => 0) z ∂cylinderMeasure d T := by
        refine integral_congr_ae ?_
        filter_upwards [hcyl] with z hz
        simp only [viInt, hz]
      have e2 : (∫ z, μ' z * D.uT.timeDeriv z ∂cylinderMeasure d T) =
          ∫ z, (0 : ℝ) * D.uT.timeDeriv z ∂cylinderMeasure d T := by
        refine integral_congr_ae ?_
        filter_upwards [hcyl] with z hz
        rw [hz]
      have e3 : (∫ᵛ z, μ' z ∂•τ) = ∫ᵛ z, (0 : ℝ) ∂•τ := by
        refine VectorMeasure.integral_congr_ae ?_
        have h0 : ∀ᵐ z ∂τ.variation, z ∈ openCylinder d T := by
          rw [ae_iff]; exact hBV.2.2.2.1
        filter_upwards [h0] with z hz
        have hz1 : z.1 ≠ T := (mem_prod.1 hz).1.2.ne
        have : ¬ (z.1 = T ∧ z.2 ∈ A) := fun h => hz1 h.1
        simp only [μ', if_neg this]
      have e4 : (∫ x, μ' (T, x) * (terminalValue D x - bT x) ∂torusMeasure d) = lam * sA := by
        have : ∀ x, μ' (T, x) * (terminalValue D x - bT x) =
            A.indicator (fun x => lam * (terminalValue D x - bT x)) x := fun x => by
          by_cases hx : x ∈ A
          · simp [μ', hx]
          · simp [μ', hx]
        simp_rw [this]
        rw [integral_indicator hA, integral_const_mul]
      have h2 : viExpr D m gr τ a bT D.uT (fun _ => 0) =
          (∫ z, viInt D m gr D.uT (fun _ => 0) z ∂cylinderMeasure d T) + 0 -
            (∫ z, (0 : ℝ) * D.uT.timeDeriv z ∂cylinderMeasure d T) -
            (∫ x, D.m₀ x * (D.uT.toCylinder (0, x) - a x) ∂torusMeasure d) + 0 := by
        unfold viExpr
        simp
      unfold viExpr at h1
      rw [e1, e2, e3, e4] at h1
      rw [hc0, h2]
      simp only [integral_zero, VectorMeasure.integral_zero] at h1 ⊢
      linarith
    have hs : sA < 0 := hneg
    have hpos : 0 < -sA := by linarith
    have := key (|c0| / (-sA) + 1) (by positivity)
    have h3 : (|c0| / (-sA) + 1) * sA = -|c0| + sA := by
      have h4 : |c0| / (-sA) * sA = -|c0| := by
        rw [div_mul_eq_mul_div, div_eq_iff hpos.ne']
        ring
      rw [add_mul, h4, one_mul]
    rw [h3] at this
    linarith [le_abs_self c0]
  filter_upwards [hnn] with x hx
  simpa using hx

end MuImproved

end

end Papers.GomesUcer2026
