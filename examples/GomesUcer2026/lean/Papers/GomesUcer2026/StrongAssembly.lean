/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongTransport

/-!
# Theorem `weak.is.strong`, assembly (`main.tex` 2810-2860)

**Conditional on Step 2** (`UpsilonImproved`, the conclusion of Lemma `lem:upsilon-improved`,
not proved) **and on `BVAlgebra`** (the BV-calculus facts the assembly needs and the library does
not have, see below).

`weak_is_strong_of_upsilonImproved` checks the requirements of `IsMFGSolutionCyl`
(Definition `def.strong.sol`) one by one, as the paper does:

* `basic-integrability`: `Du ∈ L¹` (`FourBounds`), `m D_pH(Du,m) ∈ L¹`,
  `m (u_t^ac - D_pH · Du) ∈ L¹` (`mutac-L1`, Step 3 and 4);
* `def:hjb-strong`: `vi_gives_hjb_of_upsilonImproved` and `mu_improved_singular`;
  `u(T,·) ≤ u_T`: `mu_improved_terminal`;
* `def:transport-strong`: `υ = u ± φ` in `transport_tested_of_upsilonImproved`;
* `def:singular-and-terminal`: `υ = u_T` in `transport_tested_of_upsilonImproved`.

`BVAlgebra D m u gr τ a bT` collects three facts about `AdmissibleBV` that the paper uses in one
sentence each and that need the linear structure of `HasAnisotropicBV` / `HasTimeTraces`
(the library has none):

* `conv`: closure under `(1-λ)u + λυ` (`main.tex` 2788-2796);
* `add_test`: `u ± φ` is admissible for `φ ∈ C¹`, `φ(T) = 0`, with `ℓ = ∓Dφ` (`main.tex` 2823-2836);
* `uT`: the time-independent `u_T` is admissible (`main.tex` 2843-2852).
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

/-- The BV-calculus facts used by the assembly (`main.tex` 2788-2796, 2823-2836, 2843-2852).
**Not proved here.** -/
structure BVAlgebra (D : Data d T α β b g) (m u : Q d → ℝ) (gr : Q d → E d)
    (τ : SignedMeasure (Q d)) (a bT : UnitAddTorus (Fin d) → ℝ) : Prop where
  conv : ConvexAdmissible D m u gr τ a bT
  add_test : ∀ φ : C1PeriodicTest d, (∀ x, φ.toCylinder (T, x) = 0) → ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
    AdmissibleBV D m (fun z => u z + ε * φ.toCylinder z) (fun z => gr z + ε • testGradient φ z)
      (τ + ε • (cylinderMeasure d T).withDensityᵥ φ.timeDeriv)
      (fun x => a x + ε * φ.toCylinder (0, x)) bT
  uT : AdmissibleBV D m D.uT.toCylinder (testGradient D.uT) 0
    (fun x => D.uT.toCylinder (0, x)) (terminalValue D)

omit [Fact (1 ≤ b)] [Fact (1 ≤ g)] in
theorem rpow_le_one_add {x θ : ℝ} (hx : 0 ≤ x) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    x ^ θ ≤ 1 + x := by
  by_cases h : x ≤ 1
  · linarith [Real.rpow_le_one hx h hθ0]
  · rw [not_le] at h
    have := Real.rpow_le_rpow_of_exponent_le h.le hθ1
    rw [Real.rpow_one] at this
    linarith

/-- A simple growth bound `‖D_pH(z,p,s)‖ ≤ C₃ (1 + |p|^α + s^{β-1} + V)`. -/
theorem G_le_simple : ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ᵐ z ∂cylinderMeasure d T, ∀ (p : E d) (s : ℝ≥0),
    ‖D.G z p s‖ ≤ C₃ * (1 + ‖p‖ ^ α + (s : ℝ) ^ (β - 1) + D.V z) := by
  have hα := D.hα
  have hα0 : 0 < α := by linarith
  refine ⟨3 * D.C, by have := D.hC; positivity, ?_⟩
  filter_upwards [D.growth, D.potential_one] with z hgrowth hV p s
  have h := (hgrowth p s).2.1
  set θ : ℝ := (α - 1) / α with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hα0.le
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hα0]; linarith
  have hna := Real.rpow_nonneg (norm_nonneg p) α
  have hsn : 0 ≤ (s : ℝ) ^ (β - 1) := Real.rpow_nonneg (NNReal.coe_nonneg s) _
  have hV0 : 0 ≤ D.V z := by linarith
  have e1 : ‖p‖ ^ (α - 1) = (‖p‖ ^ α) ^ θ := by
    rw [← Real.rpow_mul (norm_nonneg _)]
    congr 1; rw [hθ]; field_simp
  have e2 : (s : ℝ) ^ (θ * (β - 1)) = ((s : ℝ) ^ (β - 1)) ^ θ := by
    rw [← Real.rpow_mul (NNReal.coe_nonneg s), mul_comm]
  have b1 := rpow_le_one_add hna hθ0 hθ1
  have b2 := rpow_le_one_add hsn hθ0 hθ1
  have b3 := rpow_le_one_add hV0 hθ0 hθ1
  rw [← e1] at b1
  rw [← e2] at b2
  have hC := D.hC
  calc ‖D.G z p s‖ ≤ D.C * (‖p‖ ^ (α - 1) + (s : ℝ) ^ (θ * (β - 1)) + D.V z ^ θ) := h
    _ ≤ D.C * (3 * (1 + ‖p‖ ^ α + (s : ℝ) ^ (β - 1) + D.V z)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC.le
    _ = 3 * D.C * (1 + ‖p‖ ^ α + (s : ℝ) ^ (β - 1) + D.V z) := by ring

omit [Fact (1 ≤ b)] [Fact (1 ≤ g)] in
theorem rnDeriv_add_test (τ : SignedMeasure (Q d)) (ε : ℝ) {f : Q d → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) :
    (τ + ε • (cylinderMeasure d T).withDensityᵥ f).rnDeriv (cylinderMeasure d T) =ᵐ[cylinderMeasure d T]
      fun z => τ.rnDeriv (cylinderMeasure d T) z + ε * f z := by
  have h1 := SignedMeasure.rnDeriv_add τ (ε • (cylinderMeasure d T).withDensityᵥ f)
    (cylinderMeasure d T)
  have h2 := SignedMeasure.rnDeriv_smul ((cylinderMeasure d T).withDensityᵥ f)
    (cylinderMeasure d T) ε
  have h3 := rnDeriv_withDensityᵥ (μ := cylinderMeasure d T) hf
  filter_upwards [h1, h2, h3] with z e1 e2 e3
  rw [e1, Pi.add_apply, e2, Pi.smul_apply, e3]
  simp

/-- `m D_pH(Dp, m) · q ∈ L¹` when `m |p|^α, m |q|^α ∈ L¹` (from `G_young`). -/
theorem integrable_m_inner_G (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) {p q : Q d → E d}
    (hp : AEStronglyMeasurable p (cylinderMeasure d T))
    (hq : AEStronglyMeasurable q (cylinderMeasure d T))
    (hmp : Integrable (fun z => m z * ‖p z‖ ^ α) (cylinderMeasure d T))
    (hmq : Integrable (fun z => m z * ‖q z‖ ^ α) (cylinderMeasure d T)) :
    Integrable (fun z => m z * inner ℝ (D.G z (p z) (Real.toNNReal (m z))) (q z))
      (cylinderMeasure d T) := by
  obtain ⟨C₂, hC₂, hGy⟩ := G_young D
  have hβ := D.hβ
  have hbc := holder_bp hβ
  have hmV : Integrable (fun z => m z * D.V z) (cylinderMeasure d T) :=
    hm.integrable_mul D.potential
  have hmmp : Integrable (fun z => m z * ‖m z‖ ^ (β - 1)) (cylinderMeasure d T) :=
    hm.integrable_mul (memLp_pow_of_memLp hβ hm)
  have hmeas : AEStronglyMeasurable (fun z => m z * inner ℝ (D.G z (p z)
      (Real.toNNReal (m z))) (q z)) (cylinderMeasure d T) :=
    hm.aestronglyMeasurable.mul ((aesm_G_comp D hp
      (continuous_real_toNNReal.comp_aestronglyMeasurable hm.aestronglyMeasurable)).inner hq)
  refine (((hmp.add hmq).add hmmp).add hmV).const_mul C₂ |>.mono' hmeas ?_
  filter_upwards [hGy, hm0] with z hG hmz
  rw [norm_mul, Real.norm_of_nonneg hmz, Real.norm_eq_abs]
  have h1 := abs_real_inner_le_norm (D.G z (p z) (Real.toNNReal (m z))) (q z)
  have h2 := hG (p z) (q z) (Real.toNNReal (m z))
  have h3 : ‖D.G z (p z) (Real.toNNReal (m z))‖ * ‖q z‖ ≤
      ‖D.G z (p z) (Real.toNNReal (m z))‖ * (‖p z‖ + ‖q z‖) :=
    mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (p z)]) (norm_nonneg _)
  have hsm : ((Real.toNNReal (m z) : ℝ≥0) : ℝ) = m z := Real.coe_toNNReal _ hmz
  rw [hsm] at h2
  have h4 : ‖m z‖ ^ (β - 1) = m z ^ (β - 1) := by rw [Real.norm_of_nonneg hmz]
  calc m z * |inner ℝ (D.G z (p z) (Real.toNNReal (m z))) (q z)|
      ≤ m z * (C₂ * (‖p z‖ ^ α + ‖q z‖ ^ α + m z ^ (β - 1) + D.V z)) :=
        mul_le_mul_of_nonneg_left (h1.trans (h3.trans h2)) hmz
    _ = C₂ * (m z * ‖p z‖ ^ α + m z * ‖q z‖ ^ α + m z * ‖m z‖ ^ (β - 1) + m z * D.V z) := by
        rw [h4]; ring

/-- **Theorem `weak.is.strong`** on the cylinder model (`main.tex` 2810-2860), **conditional on
Step 2** (`UpsilonImproved`, the conclusion of Lemma `lem:upsilon-improved`) **and on
`BVAlgebra`** (three facts of BV calculus, see the module docstring). Nothing else is assumed: the
weak-solution data are `FiniteVI`, `FourBounds`, `FifthBound` as produced by `weak_exists`.

Assumption 5 (`HighestOrderFree`) enters only through Step 2 (`lem:deviation-bound` is used in
`lem:hjb-limsup`), hence not in the signature. -/
theorem weak_is_strong_of_upsilonImproved (hup : UpsilonImproved D m gr τ a)
    (hbv : BVAlgebra D m u gr τ a bT)
    (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) (h5 : FifthBound T β D.H gr τ) :
    IsMFGSolutionCyl D m u gr τ a bT := by
  have hβ := D.hβ
  have hbc := holder_bp hβ
  have hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T) := h4.1
  have hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z := hvi.2.1
  have hhj := vi_gives_hjb_of_upsilonImproved hup hvi h4 h5
  obtain ⟨C₃, hC₃, hG3⟩ := G_le_simple D
  have hmg : Integrable (fun z => m z * ‖gr z‖ ^ α) (cylinderMeasure d T) := by
    obtain ⟨C, -, hs⟩ := h4.2.2.2
    have := (hs 0 ⟨le_rfl, D.hT.le⟩ 0).1
    simpa using this
  have hmrn := m_mul_rnDeriv_integrable_of_hjb D hm hm0 h4.2.1 hmg
    (acPart_of_fourBounds hβ h4) hhj.2
  have hmV : Integrable (fun z => m z * D.V z) (cylinderMeasure d T) :=
    hm.integrable_mul D.potential
  have hmmp : Integrable (fun z => m z * ‖m z‖ ^ (β - 1)) (cylinderMeasure d T) :=
    hm.integrable_mul (memLp_pow_of_memLp hβ hm)
  have hmint : Integrable m (cylinderMeasure d T) := hvi.1
  have hmm : AEStronglyMeasurable (fun z => Real.toNNReal (m z)) (cylinderMeasure d T) :=
    continuous_real_toNNReal.comp_aestronglyMeasurable hm.aestronglyMeasurable
  refine ⟨hvi.1, hm0, hvi.2.2.1, hvi.2.2.2.1, ?_, ?_, mu_improved_singular D hvi h4, hhj.1,
    hhj.2, ?_, mu_improved_terminal D hvi h4, ?_⟩
  · -- `m D_pH(Du, m) ∈ L¹`
    have hmeas : AEStronglyMeasurable (fun z => m z • D.G z (gr z) (Real.toNNReal (m z)))
        (cylinderMeasure d T) :=
      hm.aestronglyMeasurable.smul (aesm_G_comp D h4.2.1.aestronglyMeasurable hmm)
    refine ((((hmint.add hmg).add hmmp).add hmV).const_mul C₃).mono' hmeas ?_
    filter_upwards [hG3, hm0] with z hG hmz
    rw [norm_smul, Real.norm_of_nonneg hmz]
    have h := hG (gr z) (Real.toNNReal (m z))
    rw [Real.coe_toNNReal _ hmz] at h
    have h4' : ‖m z‖ ^ (β - 1) = m z ^ (β - 1) := by rw [Real.norm_of_nonneg hmz]
    calc m z * ‖D.G z (gr z) (Real.toNNReal (m z))‖
        ≤ m z * (C₃ * (1 + ‖gr z‖ ^ α + m z ^ (β - 1) + D.V z)) :=
          mul_le_mul_of_nonneg_left h hmz
      _ = C₃ * (m z + m z * ‖gr z‖ ^ α + m z * ‖m z‖ ^ (β - 1) + m z * D.V z) := by
          rw [h4']; ring
  · -- `m (u_t^ac - D_pH · Du) ∈ L¹`
    have h1 := integrable_m_inner_G D hm hm0 h4.2.1.aestronglyMeasurable
      h4.2.1.aestronglyMeasurable hmg hmg
    have h2 : Integrable (fun z => m z * τ.rnDeriv (cylinderMeasure d T) z)
        (cylinderMeasure d T) := by
      refine hmrn.mono' (hm.aestronglyMeasurable.mul
        (SignedMeasure.measurable_rnDeriv τ _).aestronglyMeasurable) ?_
      filter_upwards [hm0] with z hz
      rw [norm_mul, Real.norm_of_nonneg hz, Real.norm_eq_abs]
    refine (h2.sub h1).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]
    ring
  · -- the transport equation
    intro φ hφT
    have hφt : Integrable φ.timeDeriv (cylinderMeasure d T) :=
      (φ.timeDeriv_memLp_top T).integrable le_top
    set J : ℝ := ∫ z, m z * (-φ.timeDeriv z + inner ℝ (D.G z (gr z) (Real.toNNReal (m z)))
      (testGradient φ z)) ∂cylinderMeasure d T with hJ
    set B0 : ℝ := ∫ x, D.m₀ x * φ.toCylinder (0, x) ∂torusMeasure d with hB0
    have hε : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ε * B0 ≤ ε * J := by
      intro ε hε
      obtain ⟨-, hle⟩ := transport_tested_of_upsilonImproved D hup hvi h4 h5 hbv.conv
        (hbv.add_test φ hφT ε hε)
      have e1 : (∫ x, D.m₀ x * ((a x + ε * φ.toCylinder (0, x)) - a x) ∂torusMeasure d) =
          ε * B0 := by
        rw [hB0, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only; ring
      have hae : (fun z => transportIntegrand (T := T) D m gr τ (fun z => gr z + ε • testGradient φ z)
          (τ + ε • (cylinderMeasure d T).withDensityᵥ φ.timeDeriv) gr z) =ᵐ[cylinderMeasure d T]
          fun z => ε * (m z * (-φ.timeDeriv z + inner ℝ (D.G z (gr z) (Real.toNNReal (m z)))
            (testGradient φ z))) := by
        filter_upwards [rnDeriv_add_test τ ε hφt] with z hz
        simp only [transportIntegrand]
        rw [hz]
        have e : gr z + ε • testGradient φ z - gr z = ε • testGradient φ z := by abel
        rw [e, inner_smul_right]
        ring
      have e2 := integral_congr_ae hae
      rw [integral_const_mul] at e2
      rw [e1, e2] at hle
      exact hle
    have h1 := hε 1 (Or.inl rfl)
    have h2 := hε (-1) (Or.inr rfl)
    linarith
  · -- the energy inequality
    obtain ⟨-, hle⟩ := transport_tested_of_upsilonImproved D hup hvi h4 h5 hbv.conv hbv.uT
    have hTI : ∀ x, terminalValue D x = D.uT.toCylinder (0, x) := fun x => by
      simp [terminalValue, C1PeriodicTest.toCylinder, cylinderSection, D.uT_timeIndependent]
    have h0 : (0 : SignedMeasure (Q d)).rnDeriv (cylinderMeasure d T) =ᵐ[cylinderMeasure d T] 0 := by
      have := rnDeriv_withDensityᵥ (μ := cylinderMeasure d T) (f := fun _ : Q d => (0 : ℝ))
        (integrable_zero _ _ _)
      rwa [show (cylinderMeasure d T).withDensityᵥ (fun _ : Q d => (0 : ℝ)) = 0 from
        withDensityᵥ_zero] at this
    have hae : (fun z => transportIntegrand (T := T) D m gr τ (testGradient D.uT) 0 gr z)
        =ᵐ[cylinderMeasure d T] fun z => m z * (τ.rnDeriv (cylinderMeasure d T) z +
          inner ℝ (D.G z (gr z) (Real.toNNReal (m z))) (testGradient D.uT z - gr z)) := by
      filter_upwards [h0] with z hz
      simp only [transportIntegrand]
      rw [hz]
      simp
    have e2 := integral_congr_ae hae
    simp only [hTI]
    rw [e2] at hle
    exact hle

end Assembly

end

end Papers.GomesUcer2026
