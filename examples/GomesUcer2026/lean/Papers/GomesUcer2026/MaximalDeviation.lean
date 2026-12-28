/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalBounds

/-!
# Assumption 6 implies Assumptions 3, 4 and 5

Gomes and Üçer, Remark `rmk:last-deviation-implies-the-earlier-two` (`main.tex` 758-845), with
Lemma `lem:highest-order-m.separated` (`main.tex` 725-757).

New definitions (for the owner's approval):

* `TripleDeviation D`: Assumption 6 (`onH.high-order-pm.has-no-tx`), the triple-difference bound
  (`eq:H.triple-deviation`), mirroring `HypothesisJointHighOrderFree` of the challenge, with the
  structural constant `D.C` of `Data` and with `m : ℝ≥0`, as in `DensityDeviation`.
* `RemedyBound D`: Assumption 4 (`onH.remedy-bound`), with an **existential constant**.
* `DensityDeviationWith D C'`: Assumption 3 (`eq:high-order-p.has-no-m`) with the constant `C'`;
  `DensityDeviation D` is `DensityDeviationWith D D.C`.

Difference from the plan: the plan took `RemedyBound D` and `DensityDeviation D` with the
constant `D.C`. They cannot be derived from `TripleDeviation D` with the same constant: the paper
says "with possibly redefined `C`" (`main.tex` 762), and the triangle inequality doubles the
constant. So the derived statements carry their own constant (`RemedyBound`,
`DensityDeviationWith`); for Assumption 5 (`HighestOrderFree D`, with the constant `D.C` both
as factor and in the exponent `1 - 1/D.C`) no change is needed because `R` absorbs the
constant. All three need `1 ≤ D.C`, tacit in the paper (for `D.C < 1` the exponent `1 - 1/D.C` is
negative, the powers cannot be dropped, and the implication fails).

* `exists_base_points`: the choice of the base points `(t̄,x̄)`, `(t̃,x̃)` of the paper, uniformly:
  the "essential infimum" of `V(t̄,x̄) + V(t̃,x̃)` is replaced by an explicit bound `M₀`.
* `remedyBound_of_tripleDeviation`, `densityDeviationWith_of_tripleDeviation`,
  `highestOrderFree_of_tripleDeviation`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace Papers.GomesUcer2026

noncomputable section

section Defs

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞}

/-- **Assumption 6** (`onH.high-order-pm.has-no-tx`, `eq:H.triple-deviation`): the triple
difference bound. -/
def TripleDeviation (D : Data d T α β b g) : Prop :=
  ∀ᵐ z ∂cylinderMeasure d T, ∀ᵐ zb ∂cylinderMeasure d T, ∀ᵐ zt ∂cylinderMeasure d T,
    ∀ (p : E d) (m : ℝ≥0),
    |D.H z p m - D.H zb p 0 - D.H zt 0 m| ≤
      D.C * (‖p‖ ^ (α * (β - 1) / β) + (m : ℝ) ^ (β - 1) + D.V z + D.V zb + D.V zt) ^
        (1 - 1 / D.C)

/-- **Assumption 4** (`onH.remedy-bound`, `remedy-bound`), with some constant. -/
def RemedyBound (D : Data d T α β b g) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᵐ z ∂cylinderMeasure d T, ∀ᵐ z' ∂cylinderMeasure d T, ∀ p : E d,
    |D.H z p 0 - D.H z' p 0| ≤ C * (‖p‖ ^ (α * (β - 1) / β) + D.V z + D.V z')

/-- **Assumption 3** (`eq:high-order-p.has-no-m`) with the constant `C`. -/
def DensityDeviationWith (D : Data d T α β b g) (C : ℝ) : Prop :=
  ∀ᵐ z ∂cylinderMeasure d T, ∀ (p : E d) (m : ℝ≥0),
    |D.H z p m - D.H z p 0| ≤ C * (‖p‖ ^ (α * ((β - 1) / β)) + (m : ℝ) ^ (β - 1) + D.V z)

end Defs

section Core

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} (D : Data d T α β b g)

theorem cylinderMeasure_ne_zero_of_pos (hT : 0 < T) : cylinderMeasure d T ≠ 0 := by
  intro h
  have := cylinderMeasure_univ d T
  rw [h] at this
  simp [Measure.coe_zero] at this
  linarith

/-- `V` is real-valued, so some sublevel set `{V ≤ M₀}` has positive measure. -/
theorem exists_sublevel_pos (hT : 0 < T) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ cylinderMeasure d T {z | D.V z ≤ M₀} ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have h : cylinderMeasure d T (⋃ n : ℕ, {z | D.V z ≤ max (n : ℝ) 1}) = 0 :=
    measure_iUnion_null fun n => hcon _ (le_max_right _ _)
  have h2 : (⋃ n : ℕ, {z | D.V z ≤ max (n : ℝ) 1}) = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (D.V z)
    exact mem_iUnion.2 ⟨n, (hn.trans (le_max_left _ _))⟩
  rw [h2] at h
  exact cylinderMeasure_ne_zero_of_pos hT (by simpa using h)

/-- The growth bound at `p = 0`: `|H(z,0,m)| ≤ C (m^{β-1} + V)`. -/
theorem abs_H_zero_le (hα : 1 < α) {z : Q d} (hg : ∀ (p : E d) (m : ℝ≥0),
      D.H z 0 m ≤ -((m : ℝ) ^ (β - 1)) / D.C + D.C * D.V z ∧
      ‖D.G z p m‖ ≤ D.C * (‖p‖ ^ (α - 1) +
        (m : ℝ) ^ (((α - 1) / α) * (β - 1)) + D.V z ^ ((α - 1) / α)) ∧
      ‖p‖ ^ α / D.C - D.C * ((m : ℝ) ^ (β - 1) + D.V z) ≤ D.H z p m)
    (hV : 1 ≤ D.V z) (m : ℝ≥0) :
    |D.H z 0 m| ≤ D.C * ((m : ℝ) ^ (β - 1) + D.V z) := by
  have hC := D.hC
  have hm0 : 0 ≤ (m : ℝ) ^ (β - 1) := Real.rpow_nonneg (NNReal.coe_nonneg m) _
  have h1 := (hg 0 m).1
  have h3 := (hg 0 m).2.2
  have hα0 : α ≠ 0 := by linarith
  rw [norm_zero, Real.zero_rpow hα0, zero_div, zero_sub] at h3
  have h4 : 0 ≤ (m : ℝ) ^ (β - 1) / D.C := by positivity
  have e : -((m : ℝ) ^ (β - 1)) / D.C = -((m : ℝ) ^ (β - 1) / D.C) := by ring
  rw [abs_le]
  constructor
  · linarith
  · rw [e] at h1
    nlinarith

end Core

section Base

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} (D : Data d T α β b g)

/-- **The base points** `(t̄,x̄)`, `(t̃,x̃)` of `main.tex` 762-808 and 825, chosen once and for
all: for almost every pair `z, z'` (in a conull set `G`) there are `zb, zt` with `V(zb), V(zt)`
bounded by an explicit `M₀`, at which the triple-difference bound holds for both `z` and `z'`,
and at which `|H(zt,0,m)| ≤ C (m^{β-1} + V(zt))`. This replaces "taking the essential infimum
over `(t̄,x̄)`". -/
theorem exists_base_points (hA6 : TripleDeviation D) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∃ G : Set (Q d), (∀ᵐ z ∂cylinderMeasure d T, z ∈ G) ∧
      ∀ z ∈ G, ∀ z' ∈ G, ∃ zb zt : Q d, 1 ≤ D.V zb ∧ D.V zb ≤ M₀ ∧ 1 ≤ D.V zt ∧
        D.V zt ≤ M₀ ∧
        (∀ (p : E d) (m : ℝ≥0), |D.H z p m - D.H zb p 0 - D.H zt 0 m| ≤
          D.C * (‖p‖ ^ (α * (β - 1) / β) + (m : ℝ) ^ (β - 1) + D.V z + D.V zb + D.V zt) ^
            (1 - 1 / D.C)) ∧
        (∀ (p : E d) (m : ℝ≥0), |D.H z' p m - D.H zb p 0 - D.H zt 0 m| ≤
          D.C * (‖p‖ ^ (α * (β - 1) / β) + (m : ℝ) ^ (β - 1) + D.V z' + D.V zb + D.V zt) ^
            (1 - 1 / D.C)) ∧
        ∀ m : ℝ≥0, |D.H zt 0 m| ≤ D.C * ((m : ℝ) ^ (β - 1) + D.V zt) := by
  obtain ⟨M₀, hM₀, hS⟩ := exists_sublevel_pos D D.hT
  have hfreq : ∃ᵐ z ∂cylinderMeasure d T, D.V z ≤ M₀ := frequently_ae_iff.2 hS
  refine ⟨M₀, hM₀, {z | ∀ᵐ zb ∂cylinderMeasure d T, ∀ᵐ zt ∂cylinderMeasure d T,
    ∀ (p : E d) (m : ℝ≥0), |D.H z p m - D.H zb p 0 - D.H zt 0 m| ≤
      D.C * (‖p‖ ^ (α * (β - 1) / β) + (m : ℝ) ^ (β - 1) + D.V z + D.V zb + D.V zt) ^
        (1 - 1 / D.C)}, hA6, ?_⟩
  intro z hz z' hz'
  have hz1 : ∀ᵐ zb ∂cylinderMeasure d T, ∀ᵐ zt ∂cylinderMeasure d T,
      ∀ (p : E d) (m : ℝ≥0), |D.H z p m - D.H zb p 0 - D.H zt 0 m| ≤
        D.C * (‖p‖ ^ (α * (β - 1) / β) + (m : ℝ) ^ (β - 1) + D.V z + D.V zb + D.V zt) ^
          (1 - 1 / D.C) := hz
  have hz2 : ∀ᵐ zb ∂cylinderMeasure d T, ∀ᵐ zt ∂cylinderMeasure d T,
      ∀ (p : E d) (m : ℝ≥0), |D.H z' p m - D.H zb p 0 - D.H zt 0 m| ≤
        D.C * (‖p‖ ^ (α * (β - 1) / β) + (m : ℝ) ^ (β - 1) + D.V z' + D.V zb + D.V zt) ^
          (1 - 1 / D.C) := hz'
  obtain ⟨zb, hbM, hb1, hzb, hzb'⟩ :=
    (hfreq.and_eventually (D.potential_one.and (hz1.and hz2))).exists
  obtain ⟨zt, htM, ht1, hzt, hzt', hgr⟩ :=
    (hfreq.and_eventually (D.potential_one.and (hzb.and (hzb'.and D.growth)))).exists
  exact ⟨zb, zt, hb1, hbM, ht1, htM, hzt, hzt', fun m => abs_H_zero_le D D.hα hgr ht1 m⟩

end Base

section Implications

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} (D : Data d T α β b g)

theorem exp_le_one (hC : 1 ≤ D.C) : 1 - 1 / D.C ≤ 1 := by
  have : 0 < 1 / D.C := by have := D.hC; positivity
  linarith

theorem exp_nonneg (hC : 1 ≤ D.C) : 0 ≤ 1 - 1 / D.C := by
  have : 1 / D.C ≤ 1 := by
    rw [div_le_one D.hC]; exact hC
  linarith

theorem zero_rpow_coe (hβ : 1 < β) : (((0 : ℝ≥0) : ℝ)) ^ (β - 1) = 0 := by
  rw [NNReal.coe_zero]; exact Real.zero_rpow (by linarith)

/-- **A6 ⇒ A4** (`main.tex` 762-808). -/
theorem remedyBound_of_tripleDeviation (hA6 : TripleDeviation D) (hC1 : 1 ≤ D.C) :
    RemedyBound D := by
  have hC := D.hC
  obtain ⟨M₀, hM₀, G, hG, hpair⟩ := exists_base_points D hA6
  refine ⟨D.C * (2 + 4 * M₀), by positivity, ?_⟩
  filter_upwards [hG, D.potential_one] with z hz hVz
  filter_upwards [hG, D.potential_one] with z' hz' hVz' p
  obtain ⟨zb, zt, hb1, hbM, ht1, htM, h1, h2, -⟩ := hpair z hz z' hz'
  have a1 := h1 p 0
  have a2 := h2 p 0
  rw [zero_rpow_coe D.hβ, add_zero] at a1 a2
  set P : ℝ := ‖p‖ ^ (α * (β - 1) / β) with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg (norm_nonneg _) _
  have x1 : P + D.V z + D.V zb + D.V zt ≤ 2 * M₀ + P + D.V z := by linarith
  have e1 := Real.rpow_le_self_of_one_le (x := P + D.V z + D.V zb + D.V zt) (y := 1 - 1 / D.C)
    (by linarith) (exp_le_one D hC1)
  have e2 := Real.rpow_le_self_of_one_le (x := P + D.V z' + D.V zb + D.V zt) (y := 1 - 1 / D.C)
    (by linarith) (exp_le_one D hC1)
  have hsplit : D.H z p 0 - D.H z' p 0 = (D.H z p 0 - D.H zb p 0 - D.H zt 0 0) -
      (D.H z' p 0 - D.H zb p 0 - D.H zt 0 0) := by ring
  rw [hsplit]
  refine (abs_sub _ _).trans ?_
  have b1 := mul_le_mul_of_nonneg_left e1 hC.le
  have b2 := mul_le_mul_of_nonneg_left e2 hC.le
  have hM0 : 0 ≤ M₀ := by linarith
  have k1 : 4 * M₀ ≤ 4 * M₀ * D.V z := by nlinarith
  have k2 : 2 * P + D.V z + D.V z' + 4 * M₀ ≤ (2 + 4 * M₀) * (P + D.V z + D.V z') := by
    nlinarith [mul_nonneg hM0 hP0, mul_le_mul_of_nonneg_left hVz hM0,
      mul_le_mul_of_nonneg_left hVz' hM0]
  have : D.C * (P + D.V z + D.V zb + D.V zt) + D.C * (P + D.V z' + D.V zb + D.V zt) ≤
      D.C * (2 + 4 * M₀) * (P + D.V z + D.V z') := by
    have : (P + D.V z + D.V zb + D.V zt) + (P + D.V z' + D.V zb + D.V zt) ≤
        (2 + 4 * M₀) * (P + D.V z + D.V z') := by linarith
    nlinarith
  linarith

/-- **A6 ⇒ A3** (`main.tex` 809-826), with the constant `C (2 + 6 M₀)` for some `M₀ ≥ 1`. -/
theorem densityDeviationWith_of_tripleDeviation (hA6 : TripleDeviation D) (hC1 : 1 ≤ D.C) :
    ∃ C' : ℝ, 0 < C' ∧ DensityDeviationWith D C' := by
  have hC := D.hC
  obtain ⟨M₀, hM₀, G, hG, hpair⟩ := exists_base_points D hA6
  refine ⟨D.C * (2 + 6 * M₀), by positivity, ?_⟩
  filter_upwards [hG, D.potential_one] with z hz hVz p m
  rw [show α * ((β - 1) / β) = α * (β - 1) / β from (mul_div_assoc _ _ _).symm]
  obtain ⟨zb, zt, hb1, hbM, ht1, htM, h1, -, h3⟩ := hpair z hz z hz
  have a1 := h1 p m
  have a2 := h1 p 0
  rw [zero_rpow_coe D.hβ, add_zero] at a2
  have c1 := h3 m
  have c2 := h3 0
  rw [zero_rpow_coe D.hβ, zero_add] at c2
  set P : ℝ := ‖p‖ ^ (α * (β - 1) / β) with hP
  set Mm : ℝ := (m : ℝ) ^ (β - 1) with hMm
  have hP0 : 0 ≤ P := Real.rpow_nonneg (norm_nonneg _) _
  have hMm0 : 0 ≤ Mm := Real.rpow_nonneg (NNReal.coe_nonneg m) _
  have e1 := Real.rpow_le_self_of_one_le (x := P + Mm + D.V z + D.V zb + D.V zt)
    (y := 1 - 1 / D.C) (by linarith) (exp_le_one D hC1)
  have e2 := Real.rpow_le_self_of_one_le (x := P + D.V z + D.V zb + D.V zt)
    (y := 1 - 1 / D.C) (by linarith) (exp_le_one D hC1)
  have hsplit : D.H z p m - D.H z p 0 = (D.H z p m - D.H zb p 0 - D.H zt 0 m) -
      (D.H z p 0 - D.H zb p 0 - D.H zt 0 0) + (D.H zt 0 m - D.H zt 0 0) := by ring
  have hM0 : 0 ≤ M₀ := by linarith
  have b1 := mul_le_mul_of_nonneg_left e1 hC.le
  have b2 := mul_le_mul_of_nonneg_left e2 hC.le
  have t3 : |D.H zt 0 m - D.H zt 0 0| ≤ D.C * (Mm + D.V zt) + D.C * D.V zt := by
    refine (abs_sub _ _).trans ?_
    linarith
  rw [hsplit]
  refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) t3)).trans ?_
  have k : 2 * P + 2 * Mm + 2 * D.V z + 6 * M₀ ≤ (2 + 6 * M₀) * (P + Mm + D.V z) := by
    nlinarith [mul_nonneg hM0 hP0, mul_nonneg hM0 hMm0, mul_le_mul_of_nonneg_left hVz hM0]
  have kk : D.C * (P + Mm + D.V z + D.V zb + D.V zt) + D.C * (P + D.V z + D.V zb + D.V zt) +
      (D.C * (Mm + D.V zt) + D.C * D.V zt) ≤ D.C * (2 + 6 * M₀) * (P + Mm + D.V z) := by
    have : (P + Mm + D.V z + D.V zb + D.V zt) + (P + D.V z + D.V zb + D.V zt) +
        ((Mm + D.V zt) + D.V zt) ≤ (2 + 6 * M₀) * (P + Mm + D.V z) := by linarith
    nlinarith
  linarith

end Implications

section A5

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

theorem rpow_le_rpow_add_one {x s α : ℝ} (hx : 0 ≤ x) (hs0 : 0 ≤ s) (hsα : s ≤ α) :
    x ^ s ≤ x ^ α + 1 := by
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_one hx h hs0
    have := Real.rpow_nonneg hx α
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h hsα
    linarith

/-- **A6 ⇒ A5** (`main.tex` 725-757 and 826-844): `R(m) = (4 + 6 M₀)(1 + m^{β-1})`. The
constant `D.C` is the one of `Data`, as the exponent `1 - 1/D.C` is that of Assumption 6. -/
theorem highestOrderFree_of_tripleDeviation (hA6 : TripleDeviation D) (hC1 : 1 ≤ D.C) :
    Nonempty (HighestOrderFree D) := by
  have hC := D.hC
  have hα := D.hα
  have hβ := D.hβ
  obtain ⟨M₀, hM₀, G, hG, hpair⟩ := exists_base_points D hA6
  have hM0 : 0 ≤ M₀ := by linarith
  set K₁ : ℝ := 2 + 2 * M₀ with hK₁
  have hs0 : 0 ≤ α * (β - 1) / β := by
    have : 0 < β := by linarith
    have : 0 < β - 1 := by linarith
    positivity
  have hsα : α * (β - 1) / β ≤ α := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have he0 := exp_nonneg D hC1
  have he1 := exp_le_one D hC1
  refine ⟨⟨fun m => (2 * K₁ + 2 * M₀) * (1 + (m : ℝ) ^ (β - 1)), ?_, ?_, ?_⟩⟩
  · intro m₁ m₂ h
    have h1 : (m₁ : ℝ) ^ (β - 1) ≤ (m₂ : ℝ) ^ (β - 1) :=
      Real.rpow_le_rpow (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 h) (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · intro m
    have : 0 ≤ (m : ℝ) ^ (β - 1) := Real.rpow_nonneg (NNReal.coe_nonneg m) _
    show 1 ≤ (2 * K₁ + 2 * M₀) * (1 + (m : ℝ) ^ (β - 1))
    nlinarith
  · filter_upwards [hG, D.potential_one] with z hz hVz
    filter_upwards [hG, D.potential_one] with z' hz' hVz' p m
    obtain ⟨zb, zt, hb1, hbM, ht1, htM, h1, h2, h3⟩ := hpair z hz z' hz'
    have a1 := h1 p m
    have a2 := h2 p 0
    rw [zero_rpow_coe D.hβ, add_zero] at a2
    have c1 := h3 m
    have c2 := h3 0
    rw [zero_rpow_coe D.hβ, zero_add] at c2
    set P : ℝ := ‖p‖ ^ (α * (β - 1) / β) with hP
    set Mm : ℝ := (m : ℝ) ^ (β - 1) with hMm
    set Y : ℝ := ‖p‖ ^ α + D.V z + D.V z' with hY
    have hPα : P ≤ ‖p‖ ^ α + 1 := rpow_le_rpow_add_one (norm_nonneg _) hs0 hsα
    have hP0 : 0 ≤ P := Real.rpow_nonneg (norm_nonneg _) _
    have hMm0 : 0 ≤ Mm := Real.rpow_nonneg (NNReal.coe_nonneg m) _
    have hnα : 0 ≤ ‖p‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have hY1 : 1 ≤ Y := by linarith
    set q : ℝ := 1 + Mm with hq
    have hq1 : 1 ≤ q := by linarith
    set U : ℝ := K₁ * q with hU
    have hU1 : 1 ≤ U := by
      have : 1 ≤ K₁ := by linarith
      nlinarith
    have hU0 : 0 ≤ U := by linarith
    have hE1 : 1 ≤ Y ^ (1 - 1 / D.C) := Real.one_le_rpow hY1 he0
    have hE0 : 0 ≤ Y ^ (1 - 1 / D.C) := by linarith
    -- the two bases
    have hX1 : P + Mm + D.V z + D.V zb + D.V zt ≤ U * Y := by
      have h1 : P + Mm + D.V z + D.V zb + D.V zt ≤ 2 * Y + Mm + 2 * M₀ := by linarith
      have h2 : 2 * Y + Mm + 2 * M₀ ≤ U * Y := by
        have : 2 + Mm + 2 * M₀ ≤ K₁ * q := by
          rw [hK₁, hq]; nlinarith [mul_nonneg hM0 hMm0]
        nlinarith [mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ Y)]
      linarith
    have hX2 : P + D.V z' + D.V zb + D.V zt ≤ U * Y := by
      have h1 : P + D.V z' + D.V zb + D.V zt ≤ 2 * Y + 2 * M₀ := by linarith
      have h2 : 2 * Y + 2 * M₀ ≤ K₁ * Y := by rw [hK₁]; nlinarith
      have h3 : K₁ * Y ≤ U * Y := mul_le_mul_of_nonneg_right
        (by rw [hU]; nlinarith [(by linarith : 0 ≤ K₁)]) (by linarith)
      linarith
    have hR : ∀ X : ℝ, 0 ≤ X → X ≤ U * Y → X ^ (1 - 1 / D.C) ≤ U * Y ^ (1 - 1 / D.C) := by
      intro X hX0 hXU
      calc X ^ (1 - 1 / D.C) ≤ (U * Y) ^ (1 - 1 / D.C) := Real.rpow_le_rpow hX0 hXU he0
        _ = U ^ (1 - 1 / D.C) * Y ^ (1 - 1 / D.C) := Real.mul_rpow hU0 (by linarith)
        _ ≤ U * Y ^ (1 - 1 / D.C) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hU1 he1) hE0
    have r1 := hR _ (by linarith) hX1
    have r2 := hR _ (by linarith) hX2
    have hsplit : D.H z p m - D.H z' p 0 = (D.H z p m - D.H zb p 0 - D.H zt 0 m) -
        (D.H z' p 0 - D.H zb p 0 - D.H zt 0 0) + (D.H zt 0 m - D.H zt 0 0) := by ring
    have hq2 : 2 * M₀ * q = 2 * M₀ + 2 * M₀ * Mm := by rw [hq]; ring
    have t3 : |D.H zt 0 m - D.H zt 0 0| ≤ D.C * (2 * M₀ * q) := by
      refine (abs_sub _ _).trans ?_
      have h1 : Mm + D.V zt + D.V zt ≤ 2 * M₀ * q := by
        have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * M₀ - 1) hMm0
        rw [hq2]; linarith
      have h2 : D.C * (Mm + D.V zt) + D.C * (0 + D.V zt) ≤ D.C * (2 * M₀ * q) := by
        have := mul_le_mul_of_nonneg_left h1 hC.le
        linarith
      linarith
    have t3' : D.C * (2 * M₀ * q) ≤ D.C * (2 * M₀ * q * Y ^ (1 - 1 / D.C)) := by
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      have h0 : 0 ≤ 2 * M₀ * q := by rw [hq2]; positivity
      exact le_mul_of_one_le_right h0 hE1
    rw [hsplit]
    refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) t3)).trans ?_
    have b1 := mul_le_mul_of_nonneg_left r1 hC.le
    have b2 := mul_le_mul_of_nonneg_left r2 hC.le
    have : D.C * (2 * K₁ + 2 * M₀) * (1 + Mm) * Y ^ (1 - 1 / D.C) =
        D.C * (U * Y ^ (1 - 1 / D.C)) + D.C * (U * Y ^ (1 - 1 / D.C)) +
          D.C * (2 * M₀ * q * Y ^ (1 - 1 / D.C)) := by
      rw [hU, hq]; ring
    show _ ≤ D.C * ((2 * K₁ + 2 * M₀) * (1 + Mm)) * Y ^ (1 - 1 / D.C)
    have e : D.C * ((2 * K₁ + 2 * M₀) * (1 + Mm)) * Y ^ (1 - 1 / D.C) =
        D.C * (2 * K₁ + 2 * M₀) * (1 + Mm) * Y ^ (1 - 1 / D.C) := by ring
    rw [e, this]
    linarith

end A5

end

end Papers.GomesUcer2026
