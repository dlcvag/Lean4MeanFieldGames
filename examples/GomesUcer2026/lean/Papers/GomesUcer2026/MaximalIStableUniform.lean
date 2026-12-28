/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalIStableSeq
import Papers.GomesUcer2026.TimeLines
import Papers.GomesUcer2026.MaximalIBound

/-!
# Uniform bounds for monotone sequences in `𝒰(m)`

Gomes and Üçer, Lemma `strong-ae-stable` (`main.tex` 3080-3095), first paragraph:

* `StableSeq.upper`: the integrable upper bound `u_n ≤ B` (the bound of `𝒮(m)`,
  `exists_bound_subsolutionClass`, with its integrability);
* `StableSeq.uniform`: `∫ |u_n|`, `∫ |Du_n|^α`, `|(u_n)_t|(Q)`, `∫ |u_n(0)|`, `∫ |u_n(T)|` are
  bounded by a constant independent of `n`. The negative part of the initial trace is bounded by
  that of `u_0` (`un-trivial-lowerbound`); the positive part by `uplus-initial:mfgsolution`
  (here in the form `u(0)⁺ ≤ K + W`, `W = ∫₀ᵀ C (m^{β-1} + V) dt`, `initial_sub_terminal_le`);
  `L¹` boundedness of `u_n` comes from `u_0 ≤ u_n ≤ B`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Uniform

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  {D : Data d T α β b g} {m : Q d → ℝ} (S : StableSeq D m)

include S in
/-- The sequence is bounded above by one integrable function. -/
theorem StableSeq.upper : ∃ B : Q d → ℝ, Integrable B (cylinderMeasure d T) ∧
    ∀ n, ∀ᵐ z ∂cylinderMeasure d T, S.v n z ≤ B z := by
  obtain ⟨K, -, hK⟩ := exists_bound_uT D
  refine ⟨fun z => subsolutionBound D m K z.2,
    (integrable_subsolutionBound (D := D) S.hm K).comp_snd _, fun n => ?_⟩
  have hsol := S.sol n
  exact upper_bound_of_subsolution S.hm S.hm0 (fun x => (le_abs_self _).trans (hK x))
    hsol.value_bv hsol.traces hsol.hj_singular_nonneg hsol.hj_le hsol.terminal_le

theorem abs_eq_max_add (x : ℝ) : |x| = max x 0 + max (-x) 0 := by
  rcases le_total 0 x with h | h
  · simp [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

include S in
/-- **The uniform bounds** of the first paragraph of the proof of `strong-ae-stable`. -/
theorem StableSeq.uniform : ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
    (∫ z, |S.v n z| ∂cylinderMeasure d T) ≤ C ∧
    (∫ z, ‖S.gr n z‖ ^ α ∂cylinderMeasure d T) ≤ C ∧
    ((S.τ n).variation univ).toReal ≤ C ∧
    (∫ x, |S.a n x| ∂torusMeasure d) ≤ C ∧ (∫ x, |S.bT n x| ∂torusMeasure d) ≤ C := by
  set μ := cylinderMeasure d T with hμ
  obtain ⟨K, hK0, hK⟩ := exists_bound_uT D
  have hK' : ∀ x, terminalValue D x ≤ K := fun x => (le_abs_self _).trans (hK x)
  obtain ⟨B, hBi, hB⟩ := S.upper
  set A0 : ℝ := ∫ x, max (-(S.a 0 x)) 0 ∂torusMeasure d with hA0
  set Wc : ℝ := ∫ z, D.C * (‖m z‖ ^ (β - 1) + D.V z) ∂μ with hWc
  set vol : ℝ := (torusMeasure d).real univ with hvol
  have hvol0 : 0 ≤ vol := measureReal_nonneg
  have hC := D.hC
  have hWc0 : 0 ≤ Wc := integral_nonneg_of_ae (majorant_integrable D S.hm S.hm0).2
  have hA00 : 0 ≤ A0 := integral_nonneg fun x => le_max_right _ _
  -- the negative part of the initial traces
  have hneg : ∀ n, (∫ x, max (-(S.a n x)) 0 ∂torusMeasure d) ≤ A0 := fun n =>
    integral_negPart_mono (S.sol 0).traces (S.sol n).traces
      (Eventually.of_forall fun z => S.mono z (Nat.zero_le n))
  -- the positive part
  obtain ⟨hWxi, -⟩ := initial_sub_terminal_le D (S.sol 0) S.hm
  set Wx : ℝ := ∫ x, (∫ t in Ioo 0 T, D.C * (‖m (t, x)‖ ^ (β - 1) + D.V (t, x)))
    ∂torusMeasure d with hWx
  have hw0 : ∀ᵐ z ∂μ, 0 ≤ D.C * (‖m z‖ ^ (β - 1) + D.V z) :=
    (majorant_integrable D S.hm S.hm0).2
  have hrefl : ∀ᵐ x ∂torusMeasure d,
      0 ≤ ∫ t in Ioo 0 T, D.C * (‖m (t, x)‖ ^ (β - 1) + D.V (t, x)) := by
    filter_upwards [ae_ae_time hw0] with x hx
    exact integral_nonneg_of_ae hx
  have hWx0 : 0 ≤ Wx := integral_nonneg_of_ae hrefl
  have hpos : ∀ n, (∫ x, max (S.a n x) 0 ∂torusMeasure d) ≤ K * vol + Wx := fun n => by
    obtain ⟨-, hmain⟩ := initial_sub_terminal_le D (S.sol n) S.hm
    have hint : Integrable (fun x => K + ∫ t in Ioo 0 T,
        D.C * (‖m (t, x)‖ ^ (β - 1) + D.V (t, x))) (torusMeasure d) :=
      (integrable_const K).add hWxi
    have := integral_mono_ae (S.sol n).traces.2.2.1.pos_part hint (by
      filter_upwards [hmain, (S.sol n).terminal_le, hrefl] with x h1 h2 h3
      refine max_le ?_ ?_
      · have := hK' x
        linarith
      · linarith)
    rw [integral_add (integrable_const K) hWxi, integral_const] at this
    simpa [hvol, hWx, mul_comm] using this
  -- the constants
  have hgrad : ∀ n, (∫ z, ‖S.gr n z‖ ^ α ∂μ) ≤ D.C * (Wc + K * vol + A0) := fun n => by
    have := integral_rpow_grad_le D S.hm S.hm0 hK' (S.sol n).value_bv (S.sol n).traces
      (S.four n).2.1 (S.sol n).hj_singular_nonneg (S.sol n).hj_le (S.sol n).terminal_le
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    linarith [hneg n]
  have hvar : ∀ n, ((S.τ n).variation univ).toReal ≤ K * vol + A0 + 2 * Wc := fun n => by
    have := variation_le_of_solution D S.hm S.hm0 hK' (S.sol n).value_bv (S.sol n).traces
      (S.sol n).hj_singular_nonneg (S.sol n).hj_le (S.sol n).terminal_le
    linarith [hneg n]
  have habs : ∀ n, (∫ x, |S.a n x| ∂torusMeasure d) ≤ K * vol + Wx + A0 := fun n => by
    have hai := (S.sol n).traces.2.2.1
    have : (∫ x, |S.a n x| ∂torusMeasure d) =
        (∫ x, max (S.a n x) 0 ∂torusMeasure d) + ∫ x, max (-(S.a n x)) 0 ∂torusMeasure d := by
      rw [← integral_add (f := fun x => max (S.a n x) 0) (g := fun x => max (-(S.a n x)) 0)
        hai.pos_part hai.neg.pos_part]
      exact integral_congr_ae (Eventually.of_forall fun x => abs_eq_max_add _)
    rw [this]
    linarith [hpos n, hneg n]
  -- the terminal traces and the functions themselves
  have hbb : ∀ n, (∫ x, |S.bT n x| ∂torusMeasure d) ≤ (∫ x, |S.bT 0 x| ∂torusMeasure d) +
      |K| * vol := fun n => by
    have h1 : ∫ x, |S.bT n x| ∂torusMeasure d ≤
        ∫ x, (|S.bT 0 x| + |K|) ∂torusMeasure d := by
      refine integral_mono_ae (S.sol n).traces.2.2.2.1.abs
        ((S.sol 0).traces.2.2.2.1.abs.add (integrable_const _)) ?_
      filter_upwards [(S.traces_le n).2, (S.sol n).terminal_le] with x h1 h2
      have := hK' x
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (S.bT 0 x), le_abs_self K, le_abs_self (S.bT 0 x)]
    rw [integral_add (S.sol 0).traces.2.2.2.1.abs (integrable_const _), integral_const] at h1
    simpa [hvol, mul_comm] using h1
  have hvv : ∀ n, (∫ z, |S.v n z| ∂μ) ≤ (∫ z, |S.v 0 z| ∂μ) + ∫ z, |B z| ∂μ := fun n => by
    have h1 : ∫ z, |S.v n z| ∂μ ≤ ∫ z, (|S.v 0 z| + |B z|) ∂μ := by
      refine integral_mono_ae (S.sol n).value_bv.2.1.abs
        ((S.sol 0).value_bv.2.1.abs.add hBi.abs) ?_
      filter_upwards [hB n] with z h2
      have h1 := S.mono z (Nat.zero_le n)
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (S.v 0 z), le_abs_self (B z), le_abs_self (S.v 0 z),
        neg_abs_le (B z)]
    rwa [integral_add (S.sol 0).value_bv.2.1.abs hBi.abs] at h1
  set C0 : ℝ := (∫ z, |S.v 0 z| ∂μ) + (∫ z, |B z| ∂μ) + D.C * (Wc + K * vol + A0) +
    (K * vol + A0 + 2 * Wc) + (K * vol + Wx + A0) + ((∫ x, |S.bT 0 x| ∂torusMeasure d) +
      |K| * vol) with hC0
  have key : ∀ n, (∫ z, |S.v n z| ∂μ) ≤ C0 ∧ (∫ z, ‖S.gr n z‖ ^ α ∂μ) ≤ C0 ∧
      ((S.τ n).variation univ).toReal ≤ C0 ∧ (∫ x, |S.a n x| ∂torusMeasure d) ≤ C0 ∧
      (∫ x, |S.bT n x| ∂torusMeasure d) ≤ C0 := fun n => by
    have e1 := hvv n
    have e2 := hgrad n
    have e3 := hvar n
    have e4 := habs n
    have e5 := hbb n
    have n1 : 0 ≤ ∫ z, |S.v n z| ∂μ := integral_nonneg fun _ => abs_nonneg _
    have n2 : 0 ≤ ∫ z, ‖S.gr n z‖ ^ α ∂μ := integral_nonneg fun _ => by positivity
    have n3 : 0 ≤ ((S.τ n).variation univ).toReal := ENNReal.toReal_nonneg
    have n4 : 0 ≤ ∫ x, |S.a n x| ∂torusMeasure d := integral_nonneg fun _ => abs_nonneg _
    have n5 : 0 ≤ ∫ x, |S.bT n x| ∂torusMeasure d := integral_nonneg fun _ => abs_nonneg _
    have n6 : 0 ≤ ∫ z, |S.v 0 z| ∂μ := integral_nonneg fun _ => abs_nonneg _
    have n7 : 0 ≤ ∫ z, |B z| ∂μ := integral_nonneg fun _ => abs_nonneg _
    have n8 : 0 ≤ ∫ x, |S.bT 0 x| ∂torusMeasure d := integral_nonneg fun _ => abs_nonneg _
    have n9 : 0 ≤ D.C * (Wc + K * vol + A0) := by
      have := hgrad n
      linarith
    have n10 : 0 ≤ K * vol := mul_nonneg hK0 hvol0
    have n11 : 0 ≤ Wx := hWx0
    have n12 : 0 ≤ |K| * vol := mul_nonneg (abs_nonneg _) hvol0
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  exact ⟨C0, (integral_nonneg fun _ => abs_nonneg _).trans (key 0).1, key⟩

end Uniform

end

end Papers.GomesUcer2026
