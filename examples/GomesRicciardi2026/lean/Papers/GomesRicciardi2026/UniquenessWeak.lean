/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.UniquenessMain
import Papers.GomesRicciardi2026.JoinedReverse

/-!
# Uniqueness for weak solutions (packet P17): the statement with two extra hypotheses

Record: `docs/proposals/GR-UNIQUENESS.md`.

`uniqueness_of_boundaryHolder` is the uniqueness half of the rectangular theorem `thm:mainalt`
(2410–2417) for two weak solutions in the sense of the challenge: `m₁ = m₂` a.e. and
`u₁ = u₂` a.e. on `{m₁ > 0}`, from the challenge's hypotheses **and two more**:

* `BoundaryHolder`, the Hölder estimate up to the boundary (proved by `boundaryHolder`);
* `LateralTraceOrder`, a standard fact about the lateral trace of a function of the class
  (nonnegative function, nonnegative trace), proved by `lateralTraceOrder` (`UniquenessLateral`;
  see `UniquenessMaxData`).

So this is **not** the challenge's `thm_mainalt_uniqueness`, which has neither; the statement
without them is `uniqueness_weak_unconditional` (`BoundaryHolderCorollaries.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

section Weak

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- **Uniqueness of the density and of the value function on `{m > 0}`** (2410–2417), from
`BoundaryHolder` and `LateralTraceOrder` besides the challenge's hypotheses. -/
theorem uniqueness_of_boundaryHolder (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hHe : HypothesisEven a b H)
    (hHold : HypothesisHolder a b H q r) (huniq : HypothesisUniqueness N q r)
    (hBH : BoundaryHolder a b T H uT q r) (hLTO : LateralTraceOrder N a b T)
    {u₁ m₁ u₂ m₂ : SpaceTime N → ℝ} {g₁ g₂ : SpaceTime N → Point N}
    {τ₁ τ₂ : SignedMeasure (SpaceTime N)} {u0₁ uEnd₁ u0₂ uEnd₂ : Point N → ℝ}
    {uLat₁ uLat₂ : SpaceTime N → ℝ}
    (h₁ : IsWeakSolution a b T H Hp f m0 j uT q r u₁ m₁ g₁ τ₁ u0₁ uEnd₁ uLat₁)
    (h₂ : IsWeakSolution a b T H Hp f m0 j uT q r u₂ m₂ g₂ τ₂ u0₂ uEnd₂ uLat₂) :
    m₁ =ᵐ[cylMeasure a b T] m₂ ∧
      ∀ᵐ z ∂(cylMeasure a b T), 0 < m₁ z → u₁ z = u₂ z := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := hp.dim_pos; omega⟩
  obtain ⟨hdens, -⟩ := weak_density_unique_of_boundaryHolder hp hpos hHe hHold hBH h₁ h₂
  refine ⟨hdens, ?_⟩
  obtain ⟨hd₁, hadm₁, hfin₁, -, -, hrel₁, hprim₁⟩ :=
    reverse_of_boundaryHolder hp hpos hHe hHold hBH h₁
  obtain ⟨hd₂, -, -, -, -, hrel₂, -⟩ := reverse_of_boundaryHolder hp hpos hHe hHold hBH h₂
  have hheq := relaxedValue_eq_primalValue_of_boundaryHolder hp hpos hHe hHold hBH
  have hval₁ : relaxedValue a b T f H m0 j uT q r =
      -(actionM a b T f H m0 j uT m₁ (weakFlux Hp m₁ g₁)) := hheq.trans hprim₁
  -- measurable representatives of `(m₁, w₁)`
  have hmm : AEStronglyMeasurable m₁ (cylMeasure a b T) :=
    h₁.density_lq.aestronglyMeasurable
  have hwm : AEMeasurable (weakFlux Hp m₁ g₁) (cylMeasure a b T) :=
    aemeasurable_pi_iff.mpr fun i => (hadm₁.integrable_w i).aemeasurable
  have hmeas : Measurable (hmm.mk m₁) := hmm.stronglyMeasurable_mk.measurable
  have hwmeas : Measurable (hwm.mk (weakFlux Hp m₁ g₁)) := hwm.measurable_mk
  have hadm := isAdmissible_congr hadm₁ hmm.ae_eq_mk hwm.ae_eq_mk
  have hcongr := actionM_congr (f := f) (H := H) (m0 := m0) (j := j) (uT := uT)
    hmm.ae_eq_mk hwm.ae_eq_mk
  have hfin : actionM a b T f H m0 j uT (hmm.mk m₁) (hwm.mk (weakFlux Hp m₁ g₁)) < ⊤ :=
    hcongr ▸ hfin₁
  have hval : relaxedValue a b T f H m0 j uT q r =
      -(actionM a b T f H m0 j uT (hmm.mk m₁) (hwm.mk (weakFlux Hp m₁ g₁))) := by
    rw [← hcongr]; exact hval₁
  have hα : (weakData f u₁ m₁ g₁ τ₁ u0₁ uEnd₁ uLat₁).α =ᵐ[cylMeasure a b T]
      (weakData f u₂ m₂ g₂ τ₂ u0₂ uEnd₂ uLat₂).α := by
    filter_upwards [hdens] with z hz
    simp only [weakData, hz]
  have hag := minimizers_agree hp hpos hHe hHold hBH huniq hLTO hd₁ hd₂ hα hmeas hwmeas hadm
    hfin hval hrel₁ hrel₂
  filter_upwards [hag, hmm.ae_eq_mk] with z hz hzm hpos
  exact hz (by rw [← hzm]; exact hpos)

end Weak

end GomesRicciardiChallenge
end
