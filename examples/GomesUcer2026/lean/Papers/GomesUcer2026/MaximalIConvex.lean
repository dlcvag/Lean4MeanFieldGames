/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongFinal
import Papers.GomesUcer2026.MaximalTraces
import AnalysisBase.BoundedVariation.CylinderBVProduct
import AnalysisBase.BoundedVariation.CylinderBVTraceProduct

/-!
# `hjb-sub-under-value`, step 1: the test value `υ = (1-λ(t)) u + λ(t) ũ` is admissible

Gomes and Üçer, Lemma `lem:hjb-sub-under-value` (`main.tex` 3113-3140). For `u₁ ≤ u₂` with
admissible data, and a smooth nondecreasing time profile `λ : ℝ → [0,1]`, the function
`υ = (1-λ) u₁ + λ u₂` satisfies `AdmissibleBV` (`Dυ ∈ L^α`, `υ_t^s ≥ 0`, `υ(T) ≤ u_T`,
`(upsilon-HJB-upper)`, `(mDupsilon-shift-L1)`), with

* `Dυ = (1-λ) Du₁ + λ Du₂`,
* `υ_t = (1-λ) (u₁)_t + λ (u₂)_t + λ' (u₂ - u₁) dz` (product rule `timeProductMeasure`),
* traces `(1-λ(0)) a₁ + λ(0) a₂` and `(1-λ(T)) b₁ + λ(T) b₂`.

The paper takes `λ(t) = (t+1)/(T+1)`. Here `λ(t) = 1/2 + arctan(t)/π` is used instead: it is smooth,
nondecreasing, `0 < λ < 1` on all of `ℝ` (so the pointwise shift estimate needs no restriction on
the time variable), `λ' > 0` and `λ(0) > 0`, which is all the proof uses. This is a (harmless)
departure from the paper's choice.

New definition: `lamStep` (the profile `λ`); needs the owner's approval.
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

section Profile

/-- The time profile `λ(t) = 1/2 + arctan(t)/π`: smooth, `0 < λ < 1`, `λ' > 0`. -/
def lamStep (t : ℝ) : ℝ := 1 / 2 + Real.arctan t / Real.pi

theorem lamStep_contDiff : ContDiff ℝ 1 lamStep := by
  unfold lamStep
  exact contDiff_const.add (Real.contDiff_arctan.div_const _)

theorem lamStep_pos (t : ℝ) : 0 < lamStep t := by
  unfold lamStep
  have h := Real.neg_pi_div_two_lt_arctan t
  have hp := Real.pi_pos
  have : -(1 / 2 : ℝ) < Real.arctan t / Real.pi := by
    rw [lt_div_iff₀ hp]; linarith
  linarith

theorem lamStep_lt_one (t : ℝ) : lamStep t < 1 := by
  unfold lamStep
  have h := Real.arctan_lt_pi_div_two t
  have hp := Real.pi_pos
  have : Real.arctan t / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ hp]; linarith
  linarith

theorem deriv_lamStep (t : ℝ) : deriv lamStep t = (1 / (1 + t ^ 2)) / Real.pi := by
  unfold lamStep
  have := ((Real.hasDerivAt_arctan t).div_const Real.pi).const_add (1 / 2 : ℝ)
  exact this.deriv

theorem deriv_lamStep_pos (t : ℝ) : 0 < deriv lamStep t := by
  rw [deriv_lamStep]
  have := Real.pi_pos
  positivity

end Profile

section Convex

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ}

omit [Fact (1 ≤ b)] [Fact (1 ≤ g)] in
theorem norm_convex_le {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (x y : E d) :
    ‖(1 - c) • x + c • y‖ ≤ ‖x‖ + ‖y‖ := by
  have hl : 0 ≤ 1 - c := sub_nonneg.2 h1
  calc ‖(1 - c) • x + c • y‖ ≤ ‖(1 - c) • x‖ + ‖c • y‖ := norm_add_le _ _
    _ = (1 - c) * ‖x‖ + c * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hl, Real.norm_of_nonneg h0]
    _ ≤ ‖x‖ + ‖y‖ := by nlinarith [norm_nonneg x, norm_nonneg y]

include D in
/-- `(upsilon-HJB-upper)` for the time-dependent convex combination (`main.tex` 3130-3140): the
slack is `(1-λ) ℓ₁ + λ ℓ₂`, by the convexity of `H(z,·,0)` and `λ' (u₂ - u₁) ≥ 0`. -/
theorem HJBUpper.timeConvex {τ₁ τ₂ : SignedMeasure (Q d)} {g₁ g₂ : Q d → E d}
    {u₁ u₂ : Q d → ℝ} (hu₁ : Integrable u₁ (cylinderMeasure d T))
    (hu₂ : Integrable u₂ (cylinderMeasure d T))
    (hg₁ : AEStronglyMeasurable g₁ (cylinderMeasure d T))
    (hg₂ : AEStronglyMeasurable g₂ (cylinderMeasure d T))
    (h₁ : HJBUpper D τ₁ g₁) (h₂ : HJBUpper D τ₂ g₂) {lam : ℝ → ℝ} (hlam : ContDiff ℝ 1 lam)
    (h0 : ∀ t, 0 ≤ lam t) (h1 : ∀ t, lam t ≤ 1) (hmono : ∀ t, 0 ≤ deriv lam t)
    (hord : ∀ᵐ z ∂cylinderMeasure d T, u₁ z ≤ u₂ z) :
    HJBUpper D (timeProductMeasure T (fun t => 1 - lam t) u₁ τ₁ + timeProductMeasure T lam u₂ τ₂)
      (fun z => (1 - lam z.1) • g₁ z + lam z.1 • g₂ z) := by
  obtain ⟨ℓ₁, hℓ₁, hm₁⟩ := h₁
  obtain ⟨ℓ₂, hℓ₂, hm₂⟩ := h₂
  have hlc : Continuous lam := hlam.continuous
  have hlm : AEStronglyMeasurable (fun z : Q d => lam z.1) (cylinderMeasure d T) :=
    (hlc.comp continuous_fst).aestronglyMeasurable
  have hl1m : AEStronglyMeasurable (fun z : Q d => 1 - lam z.1) (cylinderMeasure d T) :=
    (continuous_const.sub (hlc.comp continuous_fst)).aestronglyMeasurable
  have hχ1 : ContDiff ℝ 1 (fun t => 1 - lam t) := contDiff_const.sub hlam
  refine ⟨fun z => (1 - lam z.1) • ℓ₁ z + lam z.1 • ℓ₂ z, ?_, ?_⟩
  · refine MemLp.mono' (hℓ₁.norm.add hℓ₂.norm)
      ((hl1m.smul hℓ₁.aestronglyMeasurable).add (hlm.smul hℓ₂.aestronglyMeasurable)) ?_
    exact Eventually.of_forall fun z => by
      simpa using norm_convex_le (h0 z.1) (h1 z.1) (ℓ₁ z) (ℓ₂ z)
  have hgm : AEStronglyMeasurable (fun z : Q d => ((1 - lam z.1) • g₁ z + lam z.1 • g₂ z) +
      ((1 - lam z.1) • ℓ₁ z + lam z.1 • ℓ₂ z)) (cylinderMeasure d T) :=
    ((hl1m.smul hg₁).add (hlm.smul hg₂)).add
      ((hl1m.smul hℓ₁.aestronglyMeasurable).add (hlm.smul hℓ₂.aestronglyMeasurable))
  refine MemLp.mono' (hm₁.add hm₂) (aesm_hjb D hgm) ?_
  have hrn := SignedMeasure.rnDeriv_add (timeProductMeasure T (fun t => 1 - lam t) u₁ τ₁)
    (timeProductMeasure T lam u₂ τ₂) (cylinderMeasure d T)
  filter_upwards [hrn, timeProductMeasure_rnDeriv (τ := τ₁) D.hT hχ1 hu₁,
    timeProductMeasure_rnDeriv (τ := τ₂) D.hT hlam hu₂, H_convexOn D, hord] with z e0 e1 e2 hc hz
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  have hl0 := h0 z.1
  have hl1' := h1 z.1
  have hl1 : 0 ≤ 1 - lam z.1 := sub_nonneg.2 hl1'
  have hconv := (hc 0).2 (mem_univ (g₁ z + ℓ₁ z)) (mem_univ (g₂ z + ℓ₂ z)) hl1 hl0 (by ring)
  have e : ((1 - lam z.1) • g₁ z + lam z.1 • g₂ z) + ((1 - lam z.1) • ℓ₁ z + lam z.1 • ℓ₂ z) =
      (1 - lam z.1) • (g₁ z + ℓ₁ z) + lam z.1 • (g₂ z + ℓ₂ z) := by module
  rw [e, e0, Pi.add_apply, e1, e2, deriv_const_sub]
  simp only [smul_eq_mul] at hconv
  set A₁ := -(τ₁.rnDeriv (cylinderMeasure d T) z) + D.H z (g₁ z + ℓ₁ z) 0
  set A₂ := -(τ₂.rnDeriv (cylinderMeasure d T) z) + D.H z (g₂ z + ℓ₂ z) 0
  have hd := mul_nonneg (hmono z.1) (sub_nonneg.2 hz)
  have m1 := mul_le_mul_of_nonneg_left (le_max_left A₁ 0) hl1
  have m2 := mul_le_mul_of_nonneg_left (le_max_left A₂ 0) hl0
  have m3 := mul_le_mul_of_nonneg_left (le_max_right A₁ 0 |>.trans (le_refl _)) hl1
  have a1 := le_max_right A₁ 0
  have a2 := le_max_right A₂ 0
  have b1 : (1 - lam z.1) * max A₁ 0 ≤ max A₁ 0 := by nlinarith
  have b2 : lam z.1 * max A₂ 0 ≤ max A₂ 0 := by nlinarith
  simp only [Pi.add_apply]
  refine max_le ?_ (by linarith)
  have : -((1 - lam z.1) * τ₁.rnDeriv (cylinderMeasure d T) z + -deriv lam z.1 * u₁ z +
      (lam z.1 * τ₂.rnDeriv (cylinderMeasure d T) z + deriv lam z.1 * u₂ z)) +
      D.H z ((1 - lam z.1) • (g₁ z + ℓ₁ z) + lam z.1 • (g₂ z + ℓ₂ z)) 0 ≤
      (1 - lam z.1) * A₁ + lam z.1 * A₂ := by
    simp only [A₁, A₂]
    nlinarith
  linarith

include D in
/-- **The convex combination `(1-λ(t)) u₁ + λ(t) u₂` of two admissible values with `u₁ ≤ u₂`
is admissible** (`main.tex` 3122-3140), for a `C¹` nondecreasing profile with values in `[0,1]`. -/
theorem admissible_timeConvex {u₁ u₂ : Q d → ℝ} {g₁ g₂ : Q d → E d}
    {τ₁ τ₂ : SignedMeasure (Q d)} {a₁ a₂ b₁ b₂ : UnitAddTorus (Fin d) → ℝ}
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) (hmint : Integrable m (cylinderMeasure d T))
    (h₁ : AdmissibleBV D m u₁ g₁ τ₁ a₁ b₁) (h₂ : AdmissibleBV D m u₂ g₂ τ₂ a₂ b₂)
    {lam : ℝ → ℝ} (hlam : ContDiff ℝ 1 lam) (h0 : ∀ t, 0 ≤ lam t) (h1 : ∀ t, lam t ≤ 1)
    (hmono : ∀ t, 0 ≤ deriv lam t) (hord : ∀ᵐ z ∂cylinderMeasure d T, u₁ z ≤ u₂ z) :
    AdmissibleBV D m (fun z => (1 - lam z.1) * u₁ z + lam z.1 * u₂ z)
      (fun z => (1 - lam z.1) • g₁ z + lam z.1 • g₂ z)
      (timeProductMeasure T (fun t => 1 - lam t) u₁ τ₁ + timeProductMeasure T lam u₂ τ₂)
      (fun x => (1 - lam 0) * a₁ x + lam 0 * a₂ x)
      (fun x => (1 - lam T) * b₁ x + lam T * b₂ x) := by
  have hα := D.hα
  have hlc : Continuous lam := hlam.continuous
  have hχ1 : ContDiff ℝ 1 (fun t => 1 - lam t) := contDiff_const.sub hlam
  have hu₁ := h₁.bv.2.1
  have hu₂ := h₂.bv.2.1
  have hg₁ := h₁.grad_memLp.aestronglyMeasurable
  have hg₂ := h₂.grad_memLp.aestronglyMeasurable
  have hlm : AEStronglyMeasurable (fun z : Q d => lam z.1) (cylinderMeasure d T) :=
    (hlc.comp continuous_fst).aestronglyMeasurable
  have hl1m : AEStronglyMeasurable (fun z : Q d => 1 - lam z.1) (cylinderMeasure d T) :=
    (continuous_const.sub (hlc.comp continuous_fst)).aestronglyMeasurable
  have hgm : AEStronglyMeasurable (fun z : Q d => (1 - lam z.1) • g₁ z + lam z.1 • g₂ z)
      (cylinderMeasure d T) := (hl1m.smul hg₁).add (hlm.smul hg₂)
  refine ⟨(h₁.bv.mulTime hχ1).add (h₂.bv.mulTime hlam),
    (h₁.traces.mulTime hχ1.continuous).add (h₂.traces.mulTime hlc), ?_, ?_, ?_,
    HJBUpper.timeConvex D hu₁ hu₂ hg₁ hg₂ h₁.hjb_upper h₂.hjb_upper hlam h0 h1 hmono hord, ?_⟩
  · refine MemLp.mono' (h₁.grad_memLp.norm.add h₂.grad_memLp.norm) hgm ?_
    exact Eventually.of_forall fun z => by
      simpa using norm_convex_le (h0 z.1) (h1 z.1) (g₁ z) (g₂ z)
  · intro A hA
    rw [SignedMeasure.singularPart_add, add_apply]
    refine add_nonneg ?_ ?_
    · exact timeProductMeasure_singularPart_nonneg D.hT hχ1 hu₁ h₁.bv.2.2.2.1
        (fun t _ => sub_nonneg.2 (h1 t)) h₁.sing_nonneg hA
    · exact timeProductMeasure_singularPart_nonneg D.hT hlam hu₂ h₂.bv.2.2.2.1
        (fun t _ => h0 t) h₂.sing_nonneg hA
  · filter_upwards [h₁.terminal_le, h₂.terminal_le] with x hx1 hx2
    have e1 := mul_le_mul_of_nonneg_left hx1 (sub_nonneg.2 (h1 T))
    have e2 := mul_le_mul_of_nonneg_left hx2 (h0 T)
    have : (1 - lam T) * terminalValue D x + lam T * terminalValue D x = terminalValue D x := by
      ring
    linarith
  · change ShiftBound m (fun z => (1 - lam z.1) • g₁ z + lam z.1 • g₂ z) α T
    refine ShiftBound.of_dom (p := g₁) (q := g₂) hm0 hmint.aestronglyMeasurable hgm
      (A := 2 ^ (α - 1) * 1 ^ α) (B := 2 ^ (α - 1) * 1 ^ α)
      (by positivity) (by positivity) (fun w => ?_) h₁.shift h₂.shift
    refine rpow_norm_le hα.le zero_le_one zero_le_one ?_
    simpa using norm_convex_le (h0 w.1) (h1 w.1) (g₁ w) (g₂ w)

end Convex

end

end Papers.GomesUcer2026
