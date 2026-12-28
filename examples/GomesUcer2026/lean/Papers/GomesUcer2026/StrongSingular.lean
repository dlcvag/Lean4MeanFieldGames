/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongMuImproved

/-!
# `u_t^s ≥ 0` from the variational inequality (`main.tex` 2218-2234)

The paper's own derivation of the first half of `u.jumps.forward` in Lemma `lem:mu-improved`:
test the Borel inequality `weak-sol-mu-borel` (`vi_borel`) with a density `μ̃` equal to `λ 1_A` on
a subset `A` of the concentration set `S` of `u_t^s` (a null set for `dz`), and `0` elsewhere, in
particular `0` on the terminal slice; multiplying `λ` by an arbitrarily large constant gives
`u_t^s(A) ≥ 0`.

* `mu_improved_singular`: `∀ A measurable, 0 ≤ τ^s(A)` from `FiniteVI` (and `FourBounds`, which
  `vi_borel` uses for the integrability of the bounds).

This is the only proof of `u_t^s ≥ 0` in the package; it is the paper's. (An earlier shortcut,
which took it from the Jordan-part form of the hypothesis `(u_t)⁻ ∈ L^β'`, was removed.)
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

section Aux

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A signed measure vanishing on every measurable subset of `N` ignores `N`. -/
theorem apply_eq_of_null (ν : SignedMeasure Ω) {C N : Set Ω} (hC : MeasurableSet C)
    (hN : MeasurableSet N) (h : ∀ D : Set Ω, MeasurableSet D → D ⊆ N → ν D = 0) :
    ν C = ν (C ∩ Nᶜ) := by
  have hu : C = (C ∩ N) ∪ (C ∩ Nᶜ) := by
    rw [← inter_union_distrib_left, union_compl_self, inter_univ]
  have hd : Disjoint (C ∩ N) (C ∩ Nᶜ) :=
    disjoint_compl_right.mono inter_subset_right inter_subset_right
  conv_lhs => rw [hu]
  rw [VectorMeasure.of_union hd (hC.inter hN) (hC.inter hN.compl),
    h _ (hC.inter hN) inter_subset_right, zero_add]

/-- A signed measure vanishes on measurable subsets of a set of zero variation. -/
theorem apply_eq_zero_of_variation (ν : SignedMeasure Ω) {N C : Set Ω}
    (hN : ν.variation N = 0) (hCN : C ⊆ N) : ν C = 0 := by
  have h0 : ν.totalVariation C = 0 := by
    rw [SignedMeasure.totalVariation_eq_variation]
    exact le_antisymm (hN ▸ measure_mono hCN) bot_le
  have h1 := SignedMeasure.norm_le_totalVariation ν C
  rw [measureReal_def, h0, ENNReal.toReal_zero] at h1
  exact norm_eq_zero.1 (le_antisymm h1 (norm_nonneg _))

/-- The singular part of `τ` does not charge sets where `τ` has no variation. -/
theorem singularPart_apply_eq_zero (τ : SignedMeasure Ω) (μ : Measure Ω) [IsFiniteMeasure μ]
    {N C : Set Ω} (hN : τ.variation N = 0) (hCN : C ⊆ N) : τ.singularPart μ C = 0 := by
  have h2 : (τ.singularPart μ).totalVariation ≤ τ.totalVariation := by
    rw [SignedMeasure.singularPart_totalVariation]
    exact add_le_add (Measure.singularPart_le _ _) (Measure.singularPart_le _ _)
  have h0 : (τ.singularPart μ).totalVariation C = 0 := by
    refine le_antisymm ?_ bot_le
    calc (τ.singularPart μ).totalVariation C ≤ τ.totalVariation C := Measure.le_iff'.1 h2 C
      _ = τ.variation C := by rw [SignedMeasure.totalVariation_eq_variation]
      _ ≤ τ.variation N := measure_mono hCN
      _ = 0 := hN
  have h1 := SignedMeasure.norm_le_totalVariation (τ.singularPart μ) C
  rw [measureReal_def, h0, ENNReal.toReal_zero] at h1
  exact norm_eq_zero.1 (le_antisymm h1 (norm_nonneg _))

end Aux

section Singular

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}

/-- **Lemma `lem:mu-improved`, `u_t^s ≥ 0`** (`main.tex` 2218-2234), by the paper's route: test
`weak-sol-mu-borel` with `μ̃ = λ 1_A`, `A` a measurable subset of the concentration set of `τ^s`
away from the terminal slice, and let `λ → ∞`. -/
theorem mu_improved_singular (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) :
    ∀ A : Set (Q d), MeasurableSet A → 0 ≤ τ.singularPart (cylinderMeasure d T) A := by
  intro A hA
  obtain ⟨s, hs, hs0, hsμ⟩ := exists_good_set τ (cylinderMeasure d T)
  obtain ⟨hmi, hmn, hBV, htr, hall⟩ := hvi
  have hvi' : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT :=
    ⟨hmi, hmn, hBV, htr, hall⟩
  have hTT : MeasurableSet {z : Q d | z.1 = T} :=
    measurableSet_eq_fun measurable_fst measurable_const
  set B : Set (Q d) := A ∩ sᶜ ∩ {z | z.1 ≠ T} with hBdef
  have hB : MeasurableSet B := (hA.inter hs.compl).inter hTT.compl
  -- reduce `τ^s A` to `τ^s B`
  have hvarT : τ.variation {z : Q d | z.1 = T} = 0 := by
    refine measure_mono_null ?_ hBV.2.2.2.1
    intro z hz hz'
    have := (mem_prod.1 hz').1.2
    exact this.ne hz
  have hA1 : τ.singularPart (cylinderMeasure d T) A =
      τ.singularPart (cylinderMeasure d T) (A ∩ sᶜ) :=
    apply_eq_of_null _ hA hs fun D' _ hD' =>
      apply_eq_zero_of_variation _ hs0 hD'
  have hA2 : τ.singularPart (cylinderMeasure d T) (A ∩ sᶜ) =
      τ.singularPart (cylinderMeasure d T) B := by
    have := apply_eq_of_null (τ.singularPart (cylinderMeasure d T)) (hA.inter hs.compl) hTT
      fun D' _ hD' => singularPart_apply_eq_zero τ _ hvarT hD'
    rw [this, hBdef]
    congr 1
  rw [hA1, hA2]
  -- the quantity `X`, independent of `λ`
  set X : ℝ := (∫ z, viInt D m gr D.uT (fun _ => (0 : ℝ)) z ∂cylinderMeasure d T) -
      (∫ z, (0 : ℝ) * D.uT.timeDeriv z ∂cylinderMeasure d T) -
      (∫ x, D.m₀ x * (D.uT.toCylinder (0, x) - a x) ∂torusMeasure d) with hX
  set sA : ℝ := τ.singularPart (cylinderMeasure d T) B with hsA
  have hBnull : cylinderMeasure d T B = 0 := measure_mono_null
    (fun z hz => hz.1.2) hsμ
  have key : ∀ lam : ℝ, 0 ≤ lam → 0 ≤ X + lam * sA := fun lam hlam => by
    classical
    let μ' : Q d → ℝ := B.indicator (fun _ => lam)
    have hmeas : Measurable μ' := measurable_const.indicator hB
    have hμ'M : ∀ z, 0 ≤ μ' z ∧ μ' z ≤ lam := fun z => by
      by_cases h : z ∈ B
      · simp only [μ', indicator_of_mem h]; exact ⟨hlam, le_rfl⟩
      · simp only [μ', indicator_of_notMem h]; exact ⟨le_rfl, hlam⟩
    have h1 := vi_borel D hvi' h4 hmeas hμ'M D.uT (fun x => rfl)
    have hcyl : ∀ᵐ z ∂cylinderMeasure d T, μ' z = 0 := by
      filter_upwards [compl_mem_ae_iff.2 hBnull] with z hz
      simp only [μ', indicator_of_notMem (show z ∉ B from hz)]
    have e1 : (∫ z, viInt D m gr D.uT μ' z ∂cylinderMeasure d T) =
        ∫ z, viInt D m gr D.uT (fun _ => (0 : ℝ)) z ∂cylinderMeasure d T := by
      refine integral_congr_ae ?_
      filter_upwards [hcyl] with z hz
      simp only [viInt, hz]
    have e2 : (∫ z, μ' z * D.uT.timeDeriv z ∂cylinderMeasure d T) =
        ∫ z, (0 : ℝ) * D.uT.timeDeriv z ∂cylinderMeasure d T := by
      refine integral_congr_ae ?_
      filter_upwards [hcyl] with z hz
      rw [hz]
    have e3 : (∫ᵛ z, μ' z ∂•τ) = lam * sA := by
      have : IsFiniteMeasure (τ.restrict B).variation := by
        rw [VectorMeasure.variation_restrict hB]
        have : IsFiniteMeasure τ.variation := by
          rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
        infer_instance
      have hint : (∫ᵛ z, μ' z ∂•τ) = lam * τ B := by
        simp only [μ']
        rw [VectorMeasure.integral_indicator hB]
        simp only [VectorMeasure.integral_const]
        rw [VectorMeasure.restrict_apply _ hB MeasurableSet.univ, univ_inter]
        simp
      rw [hint, apply_eq_singularPart_add_integral (μ := cylinderMeasure d T) τ hB,
        Measure.restrict_eq_zero.2 hBnull, integral_zero_measure, add_zero]
    have e4 : (∫ x, μ' (T, x) * (terminalValue D x - bT x) ∂torusMeasure d) = 0 := by
      have : ∀ x, μ' (T, x) = 0 := fun x => by
        simp only [μ']
        exact indicator_of_notMem
          (fun h => (show (T, x) ∈ A ∩ sᶜ ∩ {z : Q d | z.1 ≠ T} from h).2 rfl) _
      simp [this]
    unfold viExpr at h1
    rw [e1, e2, e3, e4] at h1
    rw [hX]
    linarith
  by_contra hneg
  rw [not_le] at hneg
  have hpos : 0 < -sA := by linarith
  have := key (|X| / (-sA) + 1) (by positivity)
  have h3 : (|X| / (-sA) + 1) * sA = -|X| + sA := by
    have h4 : |X| / (-sA) * sA = -|X| := by
      rw [div_mul_eq_mul_div, div_eq_iff hpos.ne']
      ring
    rw [add_mul, h4, one_mul]
  rw [h3] at this
  linarith [le_abs_self X]

end Singular

end

end Papers.GomesUcer2026
