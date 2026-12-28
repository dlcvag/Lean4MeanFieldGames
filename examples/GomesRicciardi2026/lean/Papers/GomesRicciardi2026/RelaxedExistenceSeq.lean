/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedExistenceGrad
import Papers.GomesRicciardi2026.RelaxationDuality

/-!
# The minimizing sequence of smooth pairs (packet P9, paper 1851–1854)

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. No new definition.

`exists_minimizing_smooth`: by the relaxation theorem (conditional on `BoundaryHolder`, proved
by `boundaryHolder`) the value `inf 𝒦 = inf 𝓘` is a real number `V`, and there are `v_k ∈ 𝓘` with
`V ≤ 𝓘(v_k) ≤ V + 1/(k+1)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

section Seq

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- **The minimizing sequence** (1851–1854), conditional on `BoundaryHolder` (proved by
`boundaryHolder`). -/
theorem exists_minimizing_smooth (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hHe : HypothesisEven a b H)
    (hHold : HypothesisHolder a b H q r) (hBH : BoundaryHolder a b T H uT q r) :
    ∃ V : ℝ, relaxedValue a b T f H m0 j uT q r = (V : EReal) ∧
      primalValue a b T f H m0 j uT = (V : EReal) ∧
      (∀ v : C1Cyl a b T, v ∈ termSet a b T uT → V ≤ primalI f H m0 j v) ∧
      ∃ v : ℕ → C1Cyl a b T, (∀ k, v k ∈ termSet a b T uT) ∧
        ∀ k : ℕ, primalI f H m0 j (v k) ≤ V + 1 / ((k : ℝ) + 1) := by
  classical
  obtain ⟨m, w, -, hfin, -, heq, hval, -⟩ := thm_duality_of_boundaryHolder hp hpos hHe hHold hBH
  obtain ⟨x₀, hx0v, -, -⟩ := exists_terminalDatum hp
  have hx0 : x₀ ∈ termSet a b T uT := fun x hx => hx0v (T, x) ⟨⟨hp.time_pos.le, le_rfl⟩, hx⟩
  have hle : ∀ v : C1Cyl a b T, v ∈ termSet a b T uT →
      primalValue a b T f H m0 j uT ≤ ((primalI f H m0 j v : ℝ) : EReal) := by
    intro v hv
    unfold primalValue
    refine (iInf_le _ v).trans ?_
    rw [ite_eq_left hv]
  have hne_top : primalValue a b T f H m0 j uT ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hle x₀ hx0)
  have hne_bot : primalValue a b T f H m0 j uT ≠ ⊥ := by
    rw [hval]
    intro h
    rw [EReal.neg_eq_bot_iff] at h
    exact hfin.ne h
  set V : ℝ := (primalValue a b T f H m0 j uT).toReal with hV
  have hVe : primalValue a b T f H m0 j uT = (V : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
  refine ⟨V, heq.trans hVe, hVe, fun v hv => ?_, ?_⟩
  · have := hle v hv
    rw [hVe] at this
    exact_mod_cast this
  · have key : ∀ k : ℕ, ∃ v : C1Cyl a b T, v ∈ termSet a b T uT ∧
        primalI f H m0 j v ≤ V + 1 / ((k : ℝ) + 1) := by
      intro k
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hlt : primalValue a b T f H m0 j uT < ((V + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
        rw [hVe]; exact_mod_cast (by linarith : V < V + 1 / ((k : ℝ) + 1))
      unfold primalValue at hlt
      obtain ⟨v, hv⟩ := iInf_lt_iff.mp hlt
      by_cases hvm : v ∈ termSet a b T uT
      · rw [ite_eq_left hvm] at hv
        exact ⟨v, hvm, by exact_mod_cast hv.le⟩
      · rw [ite_eq_right hvm] at hv
        exact absurd hv (not_lt_of_ge le_top)
    choose v hv1 hv2 using key
    exact ⟨v, hv1, hv2⟩

end Seq

end GomesRicciardiChallenge
end
