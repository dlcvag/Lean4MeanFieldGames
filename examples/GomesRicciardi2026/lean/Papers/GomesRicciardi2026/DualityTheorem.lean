/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityCompetitor

/-!
# The duality theorem (paper `theorem duality`, 1100–1121), without open hypotheses

Record: `docs/proposals/GR-DUALITY-3.md`. Under `Hypothesis` and `HypothesisPositive`:

* `dualityA`: there is `(m,w) ∈ 𝓜` of finite action minimizing `𝓜` over `𝓜`, and
  `inf_{v ∈ 𝓘} 𝓘(v) = -𝓜(m,w)`;
* `duality`: in addition `m ∈ L^q`, `w ∈ L^β` (`β = fluxExp q r`), and the minimizer is unique
  (`dualityB`), almost everywhere.

The finite-action competitor is `exists_competitor` (`DualityCompetitor.lean`), the Lipschitz
extension of the continuity equation is `lipschitzExtension_of_data`. No hypothesis beyond the
standing structures is assumed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- **`dualityA`** (paper 1124–1265), unconditional under `Hypothesis` and `HypothesisPositive`. -/
theorem dualityA (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) :
    ∃ (m : SpaceTime N → ℝ) (w : SpaceTime N → Point N),
      IsAdmissible a b T m0 j m w ∧ actionM a b T f H m0 j uT m w < ⊤ ∧
      (∀ m' w', IsAdmissible a b T m0 j m' w' →
        actionM a b T f H m0 j uT m w ≤ actionM a b T f H m0 j uT m' w') ∧
      primalValue a b T f H m0 j uT = -(actionM a b T f H m0 j uT m w) :=
  dualityA_of_competitor hp hpos (exists_competitor hp hpos)

/-- **The duality theorem** (paper 1100–1121): equality of the two values, existence of a minimizer
`(m,w)` of `𝓜` over `𝓜`, `m ∈ L^q`, `w ∈ L^β`, and uniqueness of the minimizer almost everywhere. -/
theorem duality (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) :
    ∃ (m : SpaceTime N → ℝ) (w : SpaceTime N → Point N),
      IsAdmissible a b T m0 j m w ∧
      MemLp m (ENNReal.ofReal q) (cylMeasure a b T) ∧
      MemLp (fun z => toE (w z)) (ENNReal.ofReal (fluxExp q r)) (cylMeasure a b T) ∧
      actionM a b T f H m0 j uT m w < ⊤ ∧
      (∀ m' w', IsAdmissible a b T m0 j m' w' →
        actionM a b T f H m0 j uT m w ≤ actionM a b T f H m0 j uT m' w') ∧
      primalValue a b T f H m0 j uT = -(actionM a b T f H m0 j uT m w) ∧
      ∀ (m' : SpaceTime N → ℝ) (w' : SpaceTime N → Point N), IsAdmissible a b T m0 j m' w' →
        (∀ m'' w'', IsAdmissible a b T m0 j m'' w'' →
          actionM a b T f H m0 j uT m' w' ≤ actionM a b T f H m0 j uT m'' w'') →
        m' =ᵐ[cylMeasure a b T] m ∧ ∀ᵐ z ∂(cylMeasure a b T), w' z = w z := by
  classical
  obtain ⟨x₀, hx0v, hx0t, hx0g⟩ := exists_terminalDatum hp
  obtain ⟨mc, wc, hmm, hwm, hmI, hwI, hm0, heq, hfin⟩ := exists_competitor hp hpos
  have hP := bot_lt_primalValue_of_competitor hp hpos hx0v hx0t hx0g hmm hwm hmI hwI hm0 heq hfin
  obtain ⟨m, w, hmm, hwm, hmI, hwI, hm0, hmL, hwL, heq, hfin, hval⟩ :=
    dual_pair hp hpos hx0v hx0t hx0g hP
  have hadm : IsAdmissible a b T m0 j m w :=
    ⟨hmI, hwI, hm0, lipschitzExtension_of_data hp hpos m w hmI hwI heq⟩
  have hminim : ∀ m' w', IsAdmissible a b T m0 j m' w' →
      actionM a b T f H m0 j uT m w ≤ actionM a b T f H m0 j uT m' w' := by
    intro m' w' hadm'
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
  refine ⟨m, w, hadm, hmL, hwL, hfin, hminim, hval, fun m' w' hadm' hmin' => ?_⟩
  exact dualityB hp hadm' hadm hmin' hminim (lt_of_le_of_lt (hmin' m w hadm) hfin)

end GomesRicciardiChallenge
end
