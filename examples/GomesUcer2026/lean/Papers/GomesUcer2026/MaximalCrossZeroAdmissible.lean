/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalAdmissible

/-!
# The spatially translated value function is an admissible test value (the case `s = 0`)

`main.tex` 2985-3040 for `s = 0`: no seam. For a solution `(m, u)` with the four bounds and the
fifth bound, `y ∈ 𝕋ᵈ` and `K ≥ ‖u_T‖_∞`,

`υ(t,x) = u(t,x+y) - 2K`

is an `AdmissibleBV` test value of Lemma `lem:upsilon-improved` with `ℓ = 0`, with gradient
`Du(t,x+y)`, time measure `τ` translated by `-y`, and traces `u(0,x+y) - 2K` and `u(T,x+y) - 2K`.
It is `translate_space` followed by `sub_const`; the singular part is the translated one, and
`b - 2K ≤ -K ≤ u_T` is the terminal condition. The HJB-upper condition is the one of
`hjbUpper_glue` with no glue and no seam: Assumption `onH.remedy-bound`, in the form of
`remedy_pointwise`, bounds `H(z,p,0)` by `H(z + (0,y),p,0)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Sobolev.CylinderGluing
open AnalysisBase.Sobolev.CylinderTranslation
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Zero

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}

/-- The density of the translated time measure is the translated density. -/
theorem translate_rnDeriv (y : UnitAddTorus (Fin d)) :
    SignedMeasure.rnDeriv (τ.map (fun z : Q d => (z.1, z.2 + -y))) (cylinderMeasure d T)
      =ᵐ[cylinderMeasure d T] fun z => τ.rnDeriv (cylinderMeasure d T) (z.1, z.2 + y) := by
  have := rnDeriv_map_equiv (spaceShiftEquiv d (-y)) (measurePreserving_spaceShift T (-y)) τ
  refine this.trans (Eventually.of_forall fun z => ?_)
  simp [spaceShiftEquiv, MeasurableEquiv.prodCongr]
  rfl

/-- The translated time measure has a nonnegative singular part if `τ` has. -/
theorem translate_singularPart_nonneg (y : UnitAddTorus (Fin d))
    (hsing : ∀ A : Set (Q d), MeasurableSet A → 0 ≤ τ.singularPart (cylinderMeasure d T) A)
    {A : Set (Q d)} (hA : MeasurableSet A) :
    0 ≤ SignedMeasure.singularPart (τ.map (fun z : Q d => (z.1, z.2 + -y)))
      (cylinderMeasure d T) A := by
  have hmp := measurePreserving_spaceShift (d := d) T (-y)
  have := singularPart_map_equiv (spaceShiftEquiv d (-y)) hmp τ
  have e : (τ.map (fun z : Q d => (z.1, z.2 + -y))) = τ.map (spaceShiftEquiv d (-y)) := rfl
  rw [e, this, VectorMeasure.map_apply _ (spaceShiftEquiv d (-y)).measurable hA]
  exact hsing _ ((spaceShiftEquiv d (-y)).measurable hA)

include D in
/-- **`upsilon-HJB-upper`** (`main.tex` 3005-3010) for the translated function with `ℓ = 0`. -/
theorem hjbUpper_translate (hgr : MemLp gr (ENNReal.ofReal α) (cylinderMeasure d T))
    (h5 : FifthBound T β D.H gr τ) (hR : RemedyBound D) (y : UnitAddTorus (Fin d)) :
    ∃ ℓ : Q d → E d, MemLp ℓ ⊤ (cylinderMeasure d T) ∧
      MemLp (fun z => max (-(SignedMeasure.rnDeriv (τ.map (fun z : Q d => (z.1, z.2 + -y)))
        (cylinderMeasure d T) z) + D.H z ((fun z : Q d => gr (z.1, z.2 + y)) z + ℓ z) 0) 0)
        (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := by
  have hβ := D.hβ
  obtain ⟨C', hC', G, hG, hGpair⟩ := remedy_pointwise D hR
  refine ⟨fun _ => 0, memLp_const 0, ?_⟩
  set μ := cylinderMeasure d T with hμ
  have hmax : MemLp (fun z => max (-(τ.rnDeriv μ z) + D.H z (gr z) 0) 0)
      (ENNReal.ofReal (bp β)) μ := (acPart_of_fifthBound hβ h5).2
  have hN := memLp_normPow_grad D hgr
  have sp : ∀ {f : Q d → ℝ}, MemLp f (ENNReal.ofReal (bp β)) μ →
      MemLp (fun z => f (z.1, z.2 + y)) (ENNReal.ofReal (bp β)) μ := fun hf =>
    hf.comp_measurePreserving (measurePreserving_spaceShift T y)
  set Gd : Q d → ℝ := fun z =>
    max (-(τ.rnDeriv μ (z.1, z.2 + y)) + D.H (z.1, z.2 + y) (gr (z.1, z.2 + y)) 0) 0 +
    C' * (‖gr (z.1, z.2 + y)‖ ^ (α * (β - 1) / β) + D.V z + D.V (z.1, z.2 + y)) with hGd
  have hGdmem : MemLp Gd (ENNReal.ofReal (bp β)) μ :=
    (sp hmax).add ((((sp hN).add D.potential).add (sp D.potential)).const_mul C')
  have hn := translate_rnDeriv (τ := τ) (T := T) y
  have hshiftG : ∀ᵐ z ∂μ, (z.1, z.2 + y) ∈ G :=
    (measurePreserving_spaceShift T y).quasiMeasurePreserving.ae hG
  have hgυ : MemLp (fun z : Q d => gr (z.1, z.2 + y)) (ENNReal.ofReal α) μ :=
    hgr.comp_measurePreserving (measurePreserving_spaceShift T y)
  have hmeas : AEStronglyMeasurable (fun z => max (-(SignedMeasure.rnDeriv
      (τ.map (fun z : Q d => (z.1, z.2 + -y))) μ z) +
        D.H z ((fun z : Q d => gr (z.1, z.2 + y)) z + (fun _ => (0 : E d)) z) 0) 0) μ := by
    refine (continuous_id.max continuous_const).comp_aestronglyMeasurable ?_
    refine (SignedMeasure.measurable_rnDeriv _ _).neg.aestronglyMeasurable.add ?_
    have := aesm_H_comp D (p := fun z => (fun z : Q d => gr (z.1, z.2 + y)) z + 0)
      (m := fun _ => (0 : ℝ≥0)) (by simpa using hgυ.aestronglyMeasurable)
      aestronglyMeasurable_const
    exact this
  refine hGdmem.mono' hmeas ?_
  filter_upwards [hn, hG, D.potential_one, hshiftG] with z hnz hzG hV1 hwG
  have hV0 : 0 ≤ D.V z := by linarith
  have hw := hGpair z hzG _ hwG (gr (z.1, z.2 + y))
  have e : -(τ.rnDeriv μ (z.1, z.2 + y)) + D.H z (gr (z.1, z.2 + y)) 0 =
      (-(τ.rnDeriv μ (z.1, z.2 + y)) + D.H (z.1, z.2 + y) (gr (z.1, z.2 + y)) 0) +
      (D.H z (gr (z.1, z.2 + y)) 0 - D.H (z.1, z.2 + y) (gr (z.1, z.2 + y)) 0) := by ring
  simp only [add_zero]
  rw [hnz]
  rw [Real.norm_of_nonneg (le_max_right _ _), e]
  refine (max_add_le_max_add_abs _ _).trans ?_
  simp only [hGd]
  linarith [hw]

include D in
/-- **The translated value function is admissible** (`main.tex` 2985-3040, case `s = 0`), for
`K ≥ ‖u_T‖_∞`: `υ(t,x) = u(t,x+y) - 2K` with traces `u(0,x+y) - 2K` and `u(T,x+y) - 2K`. -/
theorem admissible_translate (hsol : IsMFGSolutionCyl D m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) (h5 : FifthBound T β D.H gr τ) (hR : RemedyBound D)
    {K : ℝ} (hK : ∀ x, |terminalValue D x| ≤ K) (y : UnitAddTorus (Fin d)) :
    AdmissibleBV D m (fun z => u (z.1, z.2 + y) - 2 * K) (fun z => gr (z.1, z.2 + y))
      (τ.map (fun z : Q d => (z.1, z.2 + -y)))
      (fun x => a (x + y) - 2 * K) (fun x => bT (x + y) - 2 * K) := by
  have hmpa := measurePreserving_add_right (torusMeasure d) y
  refine ⟨(hsol.value_bv.translate_space y).sub_const (2 * K),
    (hsol.traces.translate_space y).sub_const (2 * K),
    h4.2.1.comp_measurePreserving (measurePreserving_spaceShift T y),
    fun A hA => translate_singularPart_nonneg y hsol.hj_singular_nonneg hA, ?_,
    hjbUpper_translate D h4.2.1 h5 hR y, ?_⟩
  · filter_upwards [hmpa.quasiMeasurePreserving.ae hsol.terminal_le] with x hx
    have h1 := (le_abs_self _).trans (hK (x + y))
    have h2 := (abs_le.1 (hK x)).1
    linarith
  · obtain ⟨C, hC0, hC⟩ := h4.2.2.2
    refine ⟨C, hC0, fun s hs y' => ?_⟩
    have e : ∀ z : Q d, (z.1 + s, z.2 + y' + y) = (z.1 + s, z.2 + (y + y')) := fun z => by
      simp only [Prod.mk.injEq, true_and]; abel
    simp only [e]
    exact hC s hs (y + y')

end Zero

end

end Papers.GomesUcer2026
