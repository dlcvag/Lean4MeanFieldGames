/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityLipschitz

/-!
# `dualityA`, assembled, conditionally (paper 1124–1265)

Record: `docs/proposals/GR-DUALITY-2.md`. Everything of `dualityA` that was proved at that stage is
assembled here, with **two named conditions** for the two steps of the paper that were not yet
proved. Both are now discharged (`lipschitzExtension_of_data` in `DualityMain.lean`,
`exists_competitor` in `DualityCompetitor.lean`), and `dualityA` in `DualityTheorem.lean` has
neither as a hypothesis:

* `competitor` (`gap:properness`): a finite-action pair `(m̄,w̄)` satisfying the continuity equation
  against the `C¹` tests vanishing at `T`. It gives the finite lower bound of the primal value
  (`bot_lt_primalValue_of_competitor`, by weak duality). The paper does not construct it
  (1119–1120, 1183–1186). Proved by `exists_competitor`.
* `LipschitzExtension` (`gap:affine-tests`, second half): the continuity equation against the `C¹`
  tests implies it against the `W^{1,∞}` tests. Proved by `lipschitzExtension_of_data`.

With them: `dualityA_conditional` — the dual maximizer is an element of `𝓜`, minimizes `𝓜` over `𝓜`
(by weak duality against the `C¹` tests, which are Lipschitz tests: `DualityLipschitz`), and
`inf_{v ∈ 𝓘} 𝓘(v) = -𝓜(m,w)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- **Condition `LipschitzExtension`** (`gap:affine-tests`, second half; proved by
`lipschitzExtension_of_data`): for integrable `(m,w)`, the continuity equation against `C¹` pairs
vanishing at `T` implies it against every `W^{1,∞}` test vanishing at `T`. (The paper's proof of
`dualityA` uses the `W^{1,∞}` tests, 1224–1229, and gives no argument.) -/
def LipschitzExtension (a b : Point N) (T : ℝ) (m0 : Point N → ℝ) (j : SpaceTime N → ℝ) : Prop :=
  ∀ (m : SpaceTime N → ℝ) (w : SpaceTime N → Point N),
    Integrable m (cylMeasure a b T) → (∀ i, Integrable (fun z => w z i) (cylMeasure a b T)) →
    (∀ ξ : C1Cyl a b T, ξ ∈ topVanish a b T →
      (∫ z, (m z * ξ.dt z + w z ⬝ ξ.grad z) ∂(cylMeasure a b T)) + lamFun a b T m0 j ξ = 0) →
    ∀ ξ : TestLip N a b T,
      (∫ z, (m z * ξ.timeDeriv z + w z ⬝ ξ.spaceGrad z) ∂(cylMeasure a b T))
        + (∫ x, ξ.toFun (0, x) * m0 x ∂(boxMeasure a b))
        + ∫ z, j z * ξ.toFun z ∂(lateralMeasure a b T) = 0

theorem isAdmissible_congr {m m' : SpaceTime N → ℝ} {w w' : SpaceTime N → Point N}
    (h : IsAdmissible a b T m0 j m w) (hm : m =ᵐ[cylMeasure a b T] m')
    (hw : ∀ᵐ z ∂(cylMeasure a b T), w z = w' z) : IsAdmissible a b T m0 j m' w' := by
  refine ⟨h.integrable_m.congr hm, fun i => (h.integrable_w i).congr
    (hw.mono fun z hz => by change w z i = w' z i; rw [hz]), ?_, fun ξ => ?_⟩
  · filter_upwards [h.nonneg_m, hm] with z h1 h2
    rw [← h2]; exact h1
  · have e : (∫ z, (m' z * ξ.timeDeriv z + w' z ⬝ ξ.spaceGrad z) ∂(cylMeasure a b T)) =
        ∫ z, (m z * ξ.timeDeriv z + w z ⬝ ξ.spaceGrad z) ∂(cylMeasure a b T) := by
      refine integral_congr_ae ?_
      filter_upwards [hm, hw] with z h1 h2
      rw [← h1, ← h2]
    rw [e]
    exact h.equation ξ

theorem actionM_congr {m m' : SpaceTime N → ℝ} {w w' : SpaceTime N → Point N}
    (hm : m =ᵐ[cylMeasure a b T] m') (hw : ∀ᵐ z ∂(cylMeasure a b T), w z = w' z) :
    actionM a b T f H m0 j uT m w = actionM a b T f H m0 j uT m' w' := by
  have e1 : erealIntegral (cylMeasure a b T) (fun z => actionDens f H z (m z) (w z)) =
      erealIntegral (cylMeasure a b T) (fun z => actionDens f H z (m' z) (w' z)) :=
    erealIntegral_congr_ae (by filter_upwards [hm, hw] with z h1 h2; rw [h1, h2])
  have e2 : (∫ z, w z ⬝ gradField uT z.2 ∂(cylMeasure a b T)) =
      ∫ z, w' z ⬝ gradField uT z.2 ∂(cylMeasure a b T) :=
    integral_congr_ae (by filter_upwards [hw] with z h; rw [h])
  simp only [actionM, terminalPairing, e1, e2]

section Assemble

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)

include hp

theorem actionM_ne_bot {m : SpaceTime N → ℝ} {w : SpaceTime N → Point N}
    (hm0 : ∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z) :
    actionM a b T f H m0 j uT m w ≠ ⊥ := by
  obtain ⟨K, hK⟩ := action_lower_bound hp (T := T)
  have hle : erealIntegral (cylMeasure a b T) (fun _ => ((-K : ℝ) : EReal)) ≤
      erealIntegral (cylMeasure a b T) (fun z => actionDens f H z (m z) (w z)) := by
    rw [erealIntegral_actionDens_eq_cut hp hm0]
    exact erealIntegral_mono_ae (hK.mono fun z hz => hz (m z, toE (w z)))
  rw [erealIntegral_coe_eq _ (integrable_const _)] at hle
  have h1 := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle
  unfold actionM
  intro h
  rcases EReal.add_eq_bot_iff.mp h with h | h
  · exact h1 h
  · exact EReal.coe_ne_bot _ h

include hpos

/-- **A finite-action competitor gives the finite lower bound of the primal value**
(`gap:properness`, by weak duality). -/
theorem bot_lt_primalValue_of_competitor {x₀ : C1Cyl a b T}
    (hx0v : ∀ z ∈ closedCylinder a b T, x₀.val z = uT z.2)
    (hx0t : ∀ z ∈ closedCylinder a b T, x₀.dt z = 0)
    (hx0g : ∀ z ∈ cylinder a b T, x₀.grad z = gradField uT z.2)
    {m : SpaceTime N → ℝ} {w : SpaceTime N → Point N}
    (hmm : Measurable m) (hwm : Measurable w)
    (hmI : Integrable m (cylMeasure a b T))
    (hwI : ∀ i, Integrable (fun z => w z i) (cylMeasure a b T))
    (hm0 : ∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z)
    (heq : ∀ ξ ∈ topVanish a b T,
      (∫ z, (m z * ξ.dt z + w z ⬝ ξ.grad z) ∂(cylMeasure a b T)) + lamFun a b T m0 j ξ = 0)
    (hfin : actionM a b T f H m0 j uT m w < ⊤) :
    (⊥ : EReal) < primalValue a b T f H m0 j uT := by
  classical
  have hle : -(actionM a b T f H m0 j uT m w) ≤ primalValue a b T f H m0 j uT := by
    unfold primalValue
    refine le_iInf fun v => ?_
    by_cases hv : v ∈ termSet a b T uT
    · simp only [hv, ite_true]
      exact weak_duality hp hpos hx0v hx0t hx0g hmm hwm hmI hwI hm0 heq hfin hv
    · simp only [hv, ite_false]
      exact le_top
  refine lt_of_lt_of_le ?_ hle
  have := EReal.neg_lt_neg_iff.mpr hfin
  simpa using this

/-- **`dualityA`, conditional on the two named conditions** (paper 1124–1265): given a finite-action
competitor (`gap:properness`) and the Lipschitz extension of the dual constraint
(`gap:affine-tests`), there is a pair `(m,w) ∈ 𝓜` of finite action which minimizes `𝓜` over `𝓜`
and `inf_{v ∈ 𝓘} 𝓘(v) = -𝓜(m,w)`. -/
theorem dualityA_conditional (hext : LipschitzExtension a b T m0 j)
    (hcomp : ∃ (m : SpaceTime N → ℝ) (w : SpaceTime N → Point N),
      Measurable m ∧ Measurable w ∧ Integrable m (cylMeasure a b T) ∧
      (∀ i, Integrable (fun z => w z i) (cylMeasure a b T)) ∧
      (∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z) ∧
      (∀ ξ ∈ topVanish a b T,
        (∫ z, (m z * ξ.dt z + w z ⬝ ξ.grad z) ∂(cylMeasure a b T)) + lamFun a b T m0 j ξ = 0) ∧
      actionM a b T f H m0 j uT m w < ⊤) :
    ∃ (m : SpaceTime N → ℝ) (w : SpaceTime N → Point N),
      IsAdmissible a b T m0 j m w ∧ actionM a b T f H m0 j uT m w < ⊤ ∧
      (∀ m' w', IsAdmissible a b T m0 j m' w' →
        actionM a b T f H m0 j uT m w ≤ actionM a b T f H m0 j uT m' w') ∧
      primalValue a b T f H m0 j uT = -(actionM a b T f H m0 j uT m w) := by
  classical
  obtain ⟨x₀, hx0v, hx0t, hx0g⟩ := exists_terminalDatum hp
  obtain ⟨mc, wc, hmm, hwm, hmI, hwI, hm0, heq, hfin⟩ := hcomp
  have hP := bot_lt_primalValue_of_competitor hp hpos hx0v hx0t hx0g hmm hwm hmI hwI hm0 heq hfin
  obtain ⟨m, w, hmm, hwm, hmI, hwI, hm0, -, -, heq, hfin, hval⟩ :=
    dual_pair hp hpos hx0v hx0t hx0g hP
  have hadm : IsAdmissible a b T m0 j m w := ⟨hmI, hwI, hm0, hext m w hmI hwI heq⟩
  refine ⟨m, w, hadm, hfin, fun m' w' hadm' => ?_, hval⟩
  by_cases hfin' : actionM a b T f H m0 j uT m' w' < ⊤
  swap
  · rw [not_lt_top_iff.mp hfin']; exact le_top
  have hm'm := hadm'.integrable_m.aestronglyMeasurable
  have hw'm : AEMeasurable w' (cylMeasure a b T) :=
    aemeasurable_pi_iff.mpr fun i => (hadm'.integrable_w i).aemeasurable
  have hadm'' := isAdmissible_congr hadm' hm'm.ae_eq_mk hw'm.ae_eq_mk
  have hcongr := actionM_congr (f := f) (H := H) (m0 := m0) (j := j) (uT := uT)
    hm'm.ae_eq_mk hw'm.ae_eq_mk
  have hle : -(actionM a b T f H m0 j uT (hm'm.mk m') (hw'm.mk w')) ≤
      primalValue a b T f H m0 j uT := by
    unfold primalValue
    refine le_iInf fun v => ?_
    by_cases hv : v ∈ termSet a b T uT
    · simp only [hv, ite_true]
      exact weak_duality hp hpos hx0v hx0t hx0g hm'm.stronglyMeasurable_mk.measurable
        hw'm.measurable_mk hadm''.integrable_m hadm''.integrable_w hadm''.nonneg_m
        (fun ξ hξ => c1_equation_of_admissible hp hadm'' ξ hξ) (hcongr ▸ hfin') hv
    · simp only [hv, ite_false]
      exact le_top
  rw [hval, EReal.neg_le_neg_iff, ← hcongr] at hle
  exact hle

end Assemble

end GomesRicciardiChallenge
end
