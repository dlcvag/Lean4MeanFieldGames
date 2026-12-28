/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalDeviation
import Papers.GomesUcer2026.MintyBounds

/-!
# Lemma `lem:highest-order-m.separated` (`main.tex` 725-757)

Assumption 6 (`TripleDeviation D`) gives a *single* continuous function `f(m) = -H(t̃,x̃,0,m)` with
`|f m| ≤ c (m^{β-1} + 1)` and the pair bound
`|H(z,p,m₁) + f m₁ - H(z',p,m₂) - f m₂|
  ≤ c (|p|^{α(β-1)/β} + m₁^{β-1} + m₂^{β-1} + V z + V z')^{1-1/c}`
for a.e. `z`, a.e. `z'`, and all `(p, m₁, m₂)`.

## A repair of the paper's quantifiers

Assumption 6 holds "for a.e. `(t,x)`, a.e. `(t̄,x̄)`, a.e. `(t̃,x̃)`", i.e.
`∀ᵐ z, ∀ᵐ zb, ∀ᵐ zt, …`. The proof fixes `(t̄,x̄)` and `(t̃,x̃)` *first* and then lets `(t,x)`,
`(t',x')` vary almost everywhere: `∃ zb zt, ∀ᵐ z, …`. This swaps the order of an iterated
almost-everywhere quantifier, which is not a logical consequence (it is a Fubini argument and needs
measurability of the exceptional set). Here:

* `ae_ae_ae_swap`: for a measurable set of triples, `∀ᵐ z, ∀ᵐ zb, ∀ᵐ zt, P` implies
  `∀ᵐ zb, ∀ᵐ zt, ∀ᵐ z, P` (Mathlib's `Measure.ae_ae_comm` twice);
* the exceptional set is measurable after the reduction of "for all `(p,m)`" to a countable dense
  sequence of `(p,m)`: all three Hamiltonian terms are continuous in `(p,m)` for a.e. point and
  every section `z ↦ H(z,p,m)` is a.e. measurable (`aesm_H_section`, Carathéodory property);
  the bound is passed from the dense sequence to all `(p,m)` by closedness of `{Φ ≤ Ψ}`;
* the constants `V(t̄,x̄)`, `V(t̃,x̃)` are then finite fixed numbers, absorbed into `c`
  (this is the paper's "absorbing", replacing its "essential infimum over `(t̄,x̄)`").

So the argument is the paper's one, plus the measurable Fubini swap that the paper leaves
implicit. The hypothesis `1 ≤ D.C` is the one of `MaximalDeviation.lean`.

New definition: `SeparatedDeviation`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace Papers.GomesUcer2026

noncomputable section

section Fubini

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- Swapping the almost-everywhere quantifiers: for a measurable set of triples,
`∀ᵐ z, ∀ᵐ zb, ∀ᵐ zt, P` implies `∀ᵐ zb, ∀ᵐ zt, ∀ᵐ z, P`. -/
theorem ae_ae_ae_swap {P : X → X → X → Prop}
    (hP : MeasurableSet {w : (X × X) × X | P w.1.1 w.1.2 w.2})
    (h : ∀ᵐ z ∂μ, ∀ᵐ zb ∂μ, ∀ᵐ zt ∂μ, P z zb zt) :
    ∀ᵐ zb ∂μ, ∀ᵐ zt ∂μ, ∀ᵐ z ∂μ, P z zb zt := by
  have hQ : MeasurableSet {x : X × X | ∀ᵐ zt ∂μ, P x.1 x.2 zt} := by
    have e : {x : X × X | ∀ᵐ zt ∂μ, P x.1 x.2 zt} =
        (fun x : X × X => μ (Prod.mk x ⁻¹' {w : (X × X) × X | ¬ P w.1.1 w.1.2 w.2})) ⁻¹' {0} := by
      ext x
      simp [ae_iff]
    rw [e]
    exact (measurable_measure_prodMk_left hP.compl) (measurableSet_singleton 0)
  have h1 : ∀ᵐ zb ∂μ, ∀ᵐ z ∂μ, ∀ᵐ zt ∂μ, P z zb zt :=
    (Measure.ae_ae_comm hQ).1 h
  filter_upwards [h1] with zb hzb
  have hS : MeasurableSet {x : X × X | P x.1 zb x.2} :=
    hP.preimage (by fun_prop : Measurable fun x : X × X => ((x.1, zb), x.2))
  exact (Measure.ae_ae_comm hS).1 hzb

end Fubini

section Separated

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D in
/-- The exponent `α (β-1)/β` of `|p|` in Assumption 6 is nonnegative. -/
theorem exponent_p_nonneg : 0 ≤ α * (β - 1) / β := by
  have hα := D.hα
  have hβ := D.hβ
  have : 0 < β := by linarith
  have : 0 < β - 1 := by linarith
  have : 0 < α := by linarith
  positivity

/-- The conclusion of Lemma `lem:highest-order-m.separated`: a fixed continuous `f` with the
growth bound, and the pair bound for a.e. `z`, a.e. `z'`, with one constant `c > 1` (used both as
the multiplier and in the exponent `1 - 1/c`). -/
def SeparatedDeviation (f : ℝ≥0 → ℝ) (c : ℝ) : Prop :=
  1 < c ∧ Continuous f ∧ (∀ m : ℝ≥0, |f m| ≤ c * ((m : ℝ) ^ (β - 1) + 1)) ∧
  ∀ᵐ z ∂cylinderMeasure d T, ∀ᵐ z' ∂cylinderMeasure d T, ∀ (p : E d) (m₁ m₂ : ℝ≥0),
    |D.H z p m₁ + f m₁ - D.H z' p m₂ - f m₂| ≤
      c * (‖p‖ ^ (α * (β - 1) / β) + (m₁ : ℝ) ^ (β - 1) + (m₂ : ℝ) ^ (β - 1) +
        D.V z + D.V z') ^ (1 - 1 / c)

/-- Passing `|F| ≤ G` from a dense sequence to the whole space, for continuous `F`, `G`. -/
theorem le_of_dense {Y : Type*} [TopologicalSpace Y] [TopologicalSpace.SeparableSpace Y]
    [Nonempty Y]
    {F G : Y → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ n, F (TopologicalSpace.denseSeq Y n) ≤ G (TopologicalSpace.denseSeq Y n)) (y : Y) :
    F y ≤ G y :=
  (TopologicalSpace.denseRange_denseSeq Y).induction_on y (isClosed_le hF hG) h

/-- Absorbing a constant: if `Y ≤ K X` with `1 ≤ X`, `1 ≤ K` and exponents `0 ≤ e ≤ e'`, `e ≤ 1`,
then `Y^e ≤ K X^{e'}`. -/
theorem rpow_absorb {X Y K e e' : ℝ} (hX : 1 ≤ X) (hK : 1 ≤ K) (he0 : 0 ≤ e) (hee : e ≤ e')
    (he1 : e ≤ 1) (hY0 : 0 ≤ Y) (hY : Y ≤ K * X) : Y ^ e ≤ K * X ^ e' := by
  calc Y ^ e ≤ (K * X) ^ e := Real.rpow_le_rpow hY0 hY he0
    _ = K ^ e * X ^ e := Real.mul_rpow (by linarith) (by linarith)
    _ ≤ K * X ^ e' :=
      mul_le_mul (Real.rpow_le_self_of_one_le hK he1) (Real.rpow_le_rpow_of_exponent_le hX hee)
        (Real.rpow_nonneg (by linarith) _) (by linarith)

/-- **The fixed base points** of `main.tex` 749-757, with the repaired order of quantifiers:
there are `zb`, `zt` (fixed, with `V ≥ 1` at both) such that the triple bound holds for a.e. `z`
and all `(p,m)`; `H(zt,·,·)` is continuous and `|H(zt,0,m)| ≤ C (m^{β-1} + V zt)`. -/
theorem exists_fixed_base (hA6 : TripleDeviation D) (hC1 : 1 ≤ D.C) :
    ∃ zb zt : Q d, 1 ≤ D.V zb ∧ 1 ≤ D.V zt ∧
      Continuous (fun v : E d × ℝ≥0 => D.H zt v.1 v.2) ∧
      (∀ m : ℝ≥0, |D.H zt 0 m| ≤ D.C * ((m : ℝ) ^ (β - 1) + D.V zt)) ∧
      ∀ᵐ z ∂cylinderMeasure d T, 1 ≤ D.V z ∧ ∀ (p : E d) (m : ℝ≥0),
        |D.H z p m - D.H zb p 0 - D.H zt 0 m| ≤
          D.C * (‖p‖ ^ (α * (β - 1) / β) + (m : ℝ) ^ (β - 1) + D.V z + D.V zb + D.V zt) ^
            (1 - 1 / D.C) := by
  set μ := cylinderMeasure d T with hμ
  let ι : ℕ → E d × ℝ≥0 := TopologicalSpace.denseSeq (E d × ℝ≥0)
  have hF : ∀ n, AEStronglyMeasurable (fun z => D.H z (ι n).1 (ι n).2) μ :=
    fun n => aesm_H_section D (ι n)
  have hGb : ∀ n, AEStronglyMeasurable (fun z => D.H z (ι n).1 0) μ :=
    fun n => aesm_H_section D ((ι n).1, 0)
  have hHt : ∀ n, AEStronglyMeasurable (fun z => D.H z 0 (ι n).2) μ :=
    fun n => aesm_H_section D (0, (ι n).2)
  obtain ⟨F, hFm, hFe⟩ : ∃ F : ℕ → Q d → ℝ, (∀ n, Measurable (F n)) ∧
      ∀ᵐ z ∂μ, ∀ n, F n z = D.H z (ι n).1 (ι n).2 :=
    ⟨fun n => (hF n).mk _, fun n => (hF n).stronglyMeasurable_mk.measurable,
      ae_all_iff.2 fun n => (hF n).ae_eq_mk.symm⟩
  obtain ⟨Gb, hGm, hGe⟩ : ∃ F : ℕ → Q d → ℝ, (∀ n, Measurable (F n)) ∧
      ∀ᵐ z ∂μ, ∀ n, F n z = D.H z (ι n).1 0 :=
    ⟨fun n => (hGb n).mk _, fun n => (hGb n).stronglyMeasurable_mk.measurable,
      ae_all_iff.2 fun n => (hGb n).ae_eq_mk.symm⟩
  obtain ⟨Ht, hHm, hHe⟩ : ∃ F : ℕ → Q d → ℝ, (∀ n, Measurable (F n)) ∧
      ∀ᵐ z ∂μ, ∀ n, F n z = D.H z 0 (ι n).2 :=
    ⟨fun n => (hHt n).mk _, fun n => (hHt n).stronglyMeasurable_mk.measurable,
      ae_all_iff.2 fun n => (hHt n).ae_eq_mk.symm⟩
  obtain ⟨W, hWm, hWe⟩ : ∃ W : Q d → ℝ, Measurable W ∧ ∀ᵐ z ∂μ, W z = D.V z :=
    ⟨D.potential.aestronglyMeasurable.mk _,
      D.potential.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      D.potential.aestronglyMeasurable.ae_eq_mk.symm⟩
  let P : Q d → Q d → Q d → Prop := fun z zb zt => ∀ n : ℕ,
    |F n z - Gb n zb - Ht n zt| ≤ D.C * (‖(ι n).1‖ ^ (α * (β - 1) / β) +
      ((ι n).2 : ℝ) ^ (β - 1) + W z + W zb + W zt) ^ (1 - 1 / D.C)
  have hmeas : MeasurableSet {w : (Q d × Q d) × Q d | P w.1.1 w.1.2 w.2} := by
    have e : {w : (Q d × Q d) × Q d | P w.1.1 w.1.2 w.2} = ⋂ n : ℕ,
        {w : (Q d × Q d) × Q d | |F n w.1.1 - Gb n w.1.2 - Ht n w.2| ≤
          D.C * (‖(ι n).1‖ ^ (α * (β - 1) / β) + ((ι n).2 : ℝ) ^ (β - 1) + W w.1.1 + W w.1.2 +
            W w.2) ^ (1 - 1 / D.C)} := by
      ext w; simp [P]
    rw [e]
    refine MeasurableSet.iInter fun n => measurableSet_le ?_ ?_
    · have h1 := hFm n
      have h2 := hGm n
      have h3 := hHm n
      fun_prop
    · have h1 := hWm
      fun_prop
  have hiter : ∀ᵐ z ∂μ, ∀ᵐ zb ∂μ, ∀ᵐ zt ∂μ, P z zb zt := by
    filter_upwards [hA6, hFe, hWe] with z hz hFz hWz
    filter_upwards [hz, hGe, hWe] with zb hzb hGz hWb
    filter_upwards [hzb, hHe, hWe] with zt hzt hHz hWt n
    rw [hFz n, hGz n, hHz n, hWz, hWb, hWt]
    exact hzt _ _
  have hswap := ae_ae_ae_swap hmeas hiter
  haveI : (ae μ).NeBot := ae_neBot.2 (cylinderMeasure_ne_zero_of_pos D.hT)
  obtain ⟨zb, hzbS, hV1b, hGb', hWb', hcb⟩ := (hswap.and (D.potential_one.and (hGe.and
    (hWe.and D.continuous_HG)))).exists
  obtain ⟨zt, hztS, hV1t, hHt', hWt', hct, hgrow⟩ := (hzbS.and (D.potential_one.and (hHe.and
    (hWe.and (D.continuous_HG.and D.growth))))).exists
  refine ⟨zb, zt, hV1b, hV1t, hct.1, fun m => abs_H_zero_le D D.hα hgrow hV1t m, ?_⟩
  filter_upwards [hztS, hFe, hWe, D.potential_one, D.continuous_HG] with z hPz hFz hWz hV1 hcz
  refine ⟨hV1, fun p m => ?_⟩
  have c1 : Continuous fun v : E d × ℝ≥0 => D.H zb v.1 0 :=
    hcb.1.comp (continuous_fst.prodMk continuous_const)
  have c2 : Continuous fun v : E d × ℝ≥0 => D.H zt 0 v.2 :=
    hct.1.comp (continuous_const.prodMk continuous_snd)
  have hP : Continuous fun v : E d × ℝ≥0 => ‖v.1‖ ^ (α * (β - 1) / β) :=
    (continuous_norm.comp continuous_fst).rpow_const (fun _ => Or.inr (exponent_p_nonneg D))
  have hM : Continuous fun v : E d × ℝ≥0 => ((v.2 : ℝ)) ^ (β - 1) :=
    (NNReal.continuous_coe.comp continuous_snd).rpow_const
      (fun _ => Or.inr (by linarith [D.hβ]))
  have hG : Continuous fun v : E d × ℝ≥0 =>
      D.C * (‖v.1‖ ^ (α * (β - 1) / β) + ((v.2 : ℝ)) ^ (β - 1) + D.V z + D.V zb + D.V zt) ^
        (1 - 1 / D.C) :=
    continuous_const.mul ((((((hP.add hM).add continuous_const).add continuous_const).add
      continuous_const)).rpow_const (fun _ => Or.inr (exp_nonneg D hC1)))
  exact le_of_dense (F := fun v : E d × ℝ≥0 => |D.H z v.1 v.2 - D.H zb v.1 0 - D.H zt 0 v.2|)
    (G := fun v : E d × ℝ≥0 => D.C * (‖v.1‖ ^ (α * (β - 1) / β) + ((v.2 : ℝ)) ^ (β - 1) +
      D.V z + D.V zb + D.V zt) ^ (1 - 1 / D.C))
    (((hcz.1.sub c1).sub c2).abs) hG
    (fun n => by
      have := hPz n
      rw [hFz n, hGb' n, hHt' n, hWz, hWb', hWt'] at this
      exact this) (p, m)

/-- **Lemma `lem:highest-order-m.separated`** (`main.tex` 725-757), from Assumption 6, with the
order of the almost-everywhere quantifiers repaired (see the module docstring). -/
theorem exists_separated_f (hA6 : TripleDeviation D) (hC1 : 1 ≤ D.C) :
    ∃ (f : ℝ≥0 → ℝ) (c : ℝ), SeparatedDeviation D f c := by
  obtain ⟨zb, zt, hb1, ht1, hct, hgr, hz⟩ := exists_fixed_base D hA6 hC1
  have hC := D.hC
  set a : ℝ := D.V zb + D.V zt with ha
  have ha2 : 2 ≤ a := by linarith
  set c : ℝ := 2 * D.C * (1 + a) with hc
  have hc1 : 1 < c := by rw [hc]; nlinarith
  have hCc : D.C ≤ c := by rw [hc]; nlinarith
  have he0 := exp_nonneg D hC1
  have he1 := exp_le_one D hC1
  have hee : 1 - 1 / D.C ≤ 1 - 1 / c := by
    have : 1 / c ≤ 1 / D.C := one_div_le_one_div_of_le hC hCc
    linarith
  refine ⟨fun m => -D.H zt 0 m, c, hc1,
    (hct.comp (continuous_const.prodMk continuous_id)).neg, ?_, ?_⟩
  · intro m
    have hM0 : 0 ≤ (m : ℝ) ^ (β - 1) := Real.rpow_nonneg (NNReal.coe_nonneg m) _
    rw [abs_neg]
    refine (hgr m).trans ?_
    have h1 : (m : ℝ) ^ (β - 1) + D.V zt ≤ 2 * (1 + a) * ((m : ℝ) ^ (β - 1) + 1) := by
      nlinarith [mul_nonneg hM0 (by linarith : (0 : ℝ) ≤ a)]
    have : D.C * ((m : ℝ) ^ (β - 1) + D.V zt) ≤ c * ((m : ℝ) ^ (β - 1) + 1) := by
      have := mul_le_mul_of_nonneg_left h1 hC.le
      rw [hc]; linarith
    exact this
  · filter_upwards [hz] with z hz1
    filter_upwards [hz] with z' hz2 p m₁ m₂
    have b1 := hz1.2 p m₁
    have b2 := hz2.2 p m₂
    set P : ℝ := ‖p‖ ^ (α * (β - 1) / β) with hP
    set M₁ : ℝ := (m₁ : ℝ) ^ (β - 1) with hM₁
    set M₂ : ℝ := (m₂ : ℝ) ^ (β - 1) with hM₂
    have hP0 : 0 ≤ P := Real.rpow_nonneg (norm_nonneg _) _
    have hM₁0 : 0 ≤ M₁ := Real.rpow_nonneg (NNReal.coe_nonneg m₁) _
    have hM₂0 : 0 ≤ M₂ := Real.rpow_nonneg (NNReal.coe_nonneg m₂) _
    have hX1 : 1 ≤ P + M₁ + M₂ + D.V z + D.V z' := by linarith [hz1.1, hz2.1]
    have hK : 1 ≤ 1 + a := by linarith
    have hY1 : P + M₁ + D.V z + D.V zb + D.V zt ≤ (1 + a) * (P + M₁ + M₂ + D.V z + D.V z') := by
      nlinarith [hz1.1, hz2.1]
    have hY2 : P + M₂ + D.V z' + D.V zb + D.V zt ≤ (1 + a) * (P + M₁ + M₂ + D.V z + D.V z') := by
      nlinarith [hz1.1, hz2.1]
    have r1 := rpow_absorb hX1 hK he0 hee he1 (by linarith [hz1.1]) hY1
    have r2 := rpow_absorb hX1 hK he0 hee he1 (by linarith [hz2.1]) hY2
    have hsplit : D.H z p m₁ + (fun m : ℝ≥0 => -D.H zt 0 m) m₁ - D.H z' p m₂ -
        (fun m : ℝ≥0 => -D.H zt 0 m) m₂ = (D.H z p m₁ - D.H zb p 0 - D.H zt 0 m₁) -
        (D.H z' p m₂ - D.H zb p 0 - D.H zt 0 m₂) := by ring
    rw [hsplit]
    refine (abs_sub _ _).trans ?_
    have e1 := mul_le_mul_of_nonneg_left r1 hC.le
    have e2 := mul_le_mul_of_nonneg_left r2 hC.le
    have : c * (P + M₁ + M₂ + D.V z + D.V z') ^ (1 - 1 / c) =
        D.C * ((1 + a) * (P + M₁ + M₂ + D.V z + D.V z') ^ (1 - 1 / c)) +
        D.C * ((1 + a) * (P + M₁ + M₂ + D.V z + D.V z') ^ (1 - 1 / c)) := by
      rw [hc]; ring
    rw [this]
    exact add_le_add (b1.trans e1) (b2.trans e2)

end Separated

end

end Papers.GomesUcer2026
