/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.DualityMap
import AnalysisBase.Monotone.Pullback
import AnalysisBase.Sobolev.RectangleZero
import AnalysisBase.Sobolev.RectangleZeroReflexive

/-!
# The `q`-Laplacian regularizer on `RectW1p0`

This module defines the componentwise `q`-power regularizing operator
`⟨R w, ζ⟩ = ∫_Ω (|w|^{q-2} w ζ + |w_t|^{q-2} w_t ζ_t + |w_x|^{q-2} w_x ζ_x)`
on the zero-boundary rectangle Sobolev space `RectW1p0 hab hcd (ENNReal.ofReal q)` (`1 < q < ∞`),
built as the sum of pullbacks of `AnalysisBase.Lp.dualityMap` along `RectW1p0.valueMap`,
`RectW1p0.derivFstMap`, and `RectW1p0.derivSndMap` (following `TorusRegularizer`).

We prove that `RectW1p0.regularizer` is monotone, hemicontinuous, and coercive, satisfies the
energy identities `⟨R u, u⟩ = ‖u‖_q^q + ‖u_t‖_q^q + ‖u_x‖_q^q = u.qNorm^q` and `‖u‖^q ≤ ⟨R u, u⟩`,
obeys the radial difference lower bound, and supplies strong variational inequality solutions for
any positive regularization of a monotone hemicontinuous operator on a nonempty closed convex
subset of `RectW1p0`.

These results formalize the regularizing part `𝒜_reg` of the split operator (`Split_operator`,
lines 1063–1074) and its role in Propositions 3.14–3.16 (`Monotonicity theorem`, `Coercivity
theorem`, `hemicontinuity`, lines 1143–1182) and Corollary 3.17 (`approx_existence`, lines
1185–1193) of Almadeh, Bakaryan, Gomes, and Üçer, *Ranking Mean-Field Planning Games*
(`almadehRankingMeanFieldPlanning2026`, `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`).
-/

noncomputable section

open MeasureTheory Set Filter
open AnalysisBase.Monotone
open scoped ENNReal Topology

namespace AnalysisBase.Sobolev

/-! ### 1. Definition and integral representation -/

/-- **Componentwise `q`-power regularizer on `W^{1,q}_0(Ω)`**
(`almadehRankingMeanFieldPlanning2026`, `Split_operator`, lines 1069–1071). For `1 < q < ∞`, the
operator `R : RectW1p0 hab hcd (ENNReal.ofReal q) → StrongDual ℝ (RectW1p0 hab hcd _)`
defined as the sum of pullbacks of `AnalysisBase.Lp.dualityMap` along the value and first-order
partial-derivative maps. -/
def RectW1p0.regularizer {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q)
    (u : RectW1p0 hab hcd (ENNReal.ofReal q)) :
    StrongDual ℝ (RectW1p0 hab hcd (ENNReal.ofReal q)) :=
  (AnalysisBase.Lp.dualityMap hq (RectW1p0.valueMap hab hcd (ENNReal.ofReal q) u)).comp
      (RectW1p0.valueMap hab hcd (ENNReal.ofReal q)) +
    (AnalysisBase.Lp.dualityMap hq (RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q) u)).comp
      (RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q)) +
    (AnalysisBase.Lp.dualityMap hq (RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q) u)).comp
      (RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q))

/-- **Integral pairing formula for the regularizer** (`almadehRankingMeanFieldPlanning2026`,
`Split_operator`, lines 1069–1071). Pairing `RectW1p0.regularizer hq u` with `ζ` equals
`∫_Ω |u|^{q-2} u ζ + ∫_Ω |u_t|^{q-2} u_t ζ_t + ∫_Ω |u_x|^{q-2} u_x ζ_x`. -/
theorem RectW1p0.regularizer_apply {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q)
    (u ζ : RectW1p0 hab hcd (ENNReal.ofReal q)) :
    RectW1p0.regularizer hq u ζ =
      (∫ z in Ioo a b ×ˢ Ioo c d,
        |(RectW1p0.valueMap hab hcd (ENNReal.ofReal q) u) z| ^ (q - 2) *
          (RectW1p0.valueMap hab hcd (ENNReal.ofReal q) u) z *
          (RectW1p0.valueMap hab hcd (ENNReal.ofReal q) ζ) z) +
      (∫ z in Ioo a b ×ˢ Ioo c d,
        |(RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q) u) z| ^ (q - 2) *
          (RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q) u) z *
          (RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q) ζ) z) +
      (∫ z in Ioo a b ×ˢ Ioo c d,
        |(RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q) u) z| ^ (q - 2) *
          (RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q) u) z *
          (RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q) ζ) z) := by
  simp only [RectW1p0.regularizer, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.comp_apply, AnalysisBase.Lp.dualityMap_apply]
  rfl

/-! ### 2. Monotonicity and hemicontinuity -/

/-- **Monotonicity of the rectangle regularizer** (`almadehRankingMeanFieldPlanning2026`,
Proposition 3.14, `Monotonicity theorem`, lines 1143–1151). `RectW1p0.regularizer hq` is monotone
on every subset `D ⊆ RectW1p0 hab hcd (ENNReal.ofReal q)`. -/
theorem RectW1p0.isMonotoneOperator_regularizer {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q)
    (D : Set (RectW1p0 hab hcd (ENNReal.ofReal q))) :
    IsMonotoneOperator D (RectW1p0.regularizer hq) := by
  have hv := (AnalysisBase.Lp.isMonotoneOperator_dualityMap hq Set.univ).pullback
    (RectW1p0.valueMap hab hcd (ENNReal.ofReal q))
  have ht := (AnalysisBase.Lp.isMonotoneOperator_dualityMap hq Set.univ).pullback
    (RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q))
  have hx := (AnalysisBase.Lp.isMonotoneOperator_dualityMap hq Set.univ).pullback
    (RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q))
  have hv' := hv.mono (show D ⊆ RectW1p0.valueMap hab hcd (ENNReal.ofReal q) ⁻¹' Set.univ by simp)
  have ht' := ht.mono
    (show D ⊆ RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q) ⁻¹' Set.univ by simp)
  have hx' := hx.mono
    (show D ⊆ RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q) ⁻¹' Set.univ by simp)
  exact (hv'.add ht').add hx'

/-- **Hemicontinuity of the rectangle regularizer** (`almadehRankingMeanFieldPlanning2026`,
Proposition 3.16, `hemicontinuity`, lines 1173–1182). `RectW1p0.regularizer hq` is hemicontinuous
on every subset `D ⊆ RectW1p0 hab hcd (ENNReal.ofReal q)`. -/
theorem RectW1p0.isHemicontinuousOperator_regularizer {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q)
    (D : Set (RectW1p0 hab hcd (ENNReal.ofReal q))) :
    IsHemicontinuousOperator D (RectW1p0.regularizer hq) := by
  have hv := (AnalysisBase.Lp.isHemicontinuousOperator_dualityMap hq Set.univ).pullback
    (RectW1p0.valueMap hab hcd (ENNReal.ofReal q))
  have ht := (AnalysisBase.Lp.isHemicontinuousOperator_dualityMap hq Set.univ).pullback
    (RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q))
  have hx := (AnalysisBase.Lp.isHemicontinuousOperator_dualityMap hq Set.univ).pullback
    (RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q))
  have hv' := hv.mono (show D ⊆ RectW1p0.valueMap hab hcd (ENNReal.ofReal q) ⁻¹' Set.univ by simp)
  have ht' := ht.mono
    (show D ⊆ RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q) ⁻¹' Set.univ by simp)
  have hx' := hx.mono
    (show D ⊆ RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q) ⁻¹' Set.univ by simp)
  exact (hv'.add ht').add hx'

/-! ### 3. Energy identity, radial lower bound, and coercivity -/

/-- **Self-pairing energy identity for the rectangle regularizer**
(`almadehRankingMeanFieldPlanning2026`, Proposition 3.15, `Coercivity theorem`, lines 1159–1169).
Pairing `RectW1p0.regularizer hq u` with `u` yields `‖u‖_q^q + ‖u_t‖_q^q + ‖u_x‖_q^q`. -/
theorem RectW1p0.regularizer_self {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q)
    (u : RectW1p0 hab hcd (ENNReal.ofReal q)) :
    RectW1p0.regularizer hq u u =
      ‖RectW1p0.valueMap hab hcd (ENNReal.ofReal q) u‖ ^ q +
        ‖RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q) u‖ ^ q +
        ‖RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q) u‖ ^ q := by
  simp only [RectW1p0.regularizer, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.comp_apply, AnalysisBase.Lp.dualityMap_self]

/-- **Self-pairing equals the `q`th power of `RectW1p0.qNorm`**
(`almadehRankingMeanFieldPlanning2026`, Proposition 3.15, `Coercivity theorem`, lines 1159–1169). -/
theorem RectW1p0.regularizer_self_eq_qNorm_rpow {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q)
    (u : RectW1p0 hab hcd (ENNReal.ofReal q)) :
    RectW1p0.regularizer hq u u = u.qNorm ^ q := by
  have hq0 : 0 < q := by linarith
  have htoReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  rw [RectW1p0.regularizer_self hq u, RectW1p0.qNorm, htoReal]
  have hnonneg : 0 ≤ ‖RectW1p0.valueMap hab hcd (ENNReal.ofReal q) u‖ ^ q +
      ‖RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q) u‖ ^ q +
      ‖RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q) u‖ ^ q := by
    positivity
  rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hq0.ne', Real.rpow_one]

private theorem rectW1p0_norm_eq_component {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : RectW1p0 hab hcd q) :
    ‖u‖ = ‖RectW1p0.valueMap hab hcd q u‖ ∨
      ‖u‖ = ‖RectW1p0.derivFstMap hab hcd q u‖ ∨
      ‖u‖ = ‖RectW1p0.derivSndMap hab hcd q u‖ := by
  change max ‖u.1.1‖ (max ‖u.1.2.1‖ ‖u.1.2.2‖) = ‖u.1.1‖ ∨
    max ‖u.1.1‖ (max ‖u.1.2.1‖ ‖u.1.2.2‖) = ‖u.1.2.1‖ ∨
    max ‖u.1.1‖ (max ‖u.1.2.1‖ ‖u.1.2.2‖) = ‖u.1.2.2‖
  rcases max_choice ‖u.1.1‖ (max ‖u.1.2.1‖ ‖u.1.2.2‖) with h1 | h2
  · exact Or.inl h1
  · rcases max_choice ‖u.1.2.1‖ ‖u.1.2.2‖ with h3 | h4
    · exact Or.inr (Or.inl (h2.trans h3))
    · exact Or.inr (Or.inr (h2.trans h4))

/-- **The regularizer energy bounds the `q`th power of the inherited maximum norm on `RectW1p0`**
(`almadehRankingMeanFieldPlanning2026`, Proposition 3.15, `Coercivity theorem`, lines 1159–1169). -/
theorem RectW1p0.norm_rpow_le_regularizer_self {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q)
    (u : RectW1p0 hab hcd (ENNReal.ofReal q)) :
    ‖u‖ ^ q ≤ RectW1p0.regularizer hq u u := by
  rw [RectW1p0.regularizer_self hq u]
  have h0 : 0 ≤ ‖RectW1p0.valueMap hab hcd (ENNReal.ofReal q) u‖ ^ q :=
    Real.rpow_nonneg (norm_nonneg _) _
  have h1 : 0 ≤ ‖RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q) u‖ ^ q :=
    Real.rpow_nonneg (norm_nonneg _) _
  have h2 : 0 ≤ ‖RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q) u‖ ^ q :=
    Real.rpow_nonneg (norm_nonneg _) _
  rcases rectW1p0_norm_eq_component u with hv | ht | hx
  · rw [hv]; linarith
  · rw [ht]; linarith
  · rw [hx]; linarith

private theorem regularizer_sub_apply {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q)
    (u v : RectW1p0 hab hcd (ENNReal.ofReal q)) :
    (RectW1p0.regularizer hq u - RectW1p0.regularizer hq v) (u - v) =
      (AnalysisBase.Lp.dualityMap hq (RectW1p0.valueMap hab hcd (ENNReal.ofReal q) u) -
          AnalysisBase.Lp.dualityMap hq (RectW1p0.valueMap hab hcd (ENNReal.ofReal q) v))
        (RectW1p0.valueMap hab hcd (ENNReal.ofReal q) u -
          RectW1p0.valueMap hab hcd (ENNReal.ofReal q) v) +
      (AnalysisBase.Lp.dualityMap hq (RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q) u) -
          AnalysisBase.Lp.dualityMap hq (RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q) v))
        (RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q) u -
          RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q) v) +
      (AnalysisBase.Lp.dualityMap hq (RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q) u) -
          AnalysisBase.Lp.dualityMap hq (RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q) v))
        (RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q) u -
          RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q) v) := by
  simp only [RectW1p0.regularizer, FunLike.coe_sub, FunLike.coe_add,
    Pi.sub_apply, Pi.add_apply, ContinuousLinearMap.comp_apply, map_sub]
  ring

private theorem power_lower_bound_mono_base {p a b c : ℝ} (hp : 1 < p)
    (hb : 0 ≤ b) (hbc : b ≤ c) (hca : c ≤ a) :
    (a ^ (p - 1) - c ^ (p - 1)) * (a - c) ≤
      (a ^ (p - 1) - b ^ (p - 1)) * (a - b) := by
  have hc : 0 ≤ c := hb.trans hbc
  have hac : c ^ (p - 1) ≤ a ^ (p - 1) := Real.rpow_le_rpow hc hca (by linarith)
  have hbc' : b ^ (p - 1) ≤ c ^ (p - 1) := Real.rpow_le_rpow hb hbc (by linarith)
  exact mul_le_mul (sub_le_sub_left hbc' _) (sub_le_sub_left hbc _)
    (sub_nonneg.mpr hca) (sub_nonneg.mpr (hbc'.trans hac))

/-- **Radial difference lower bound for the rectangle regularizer**
(`almadehRankingMeanFieldPlanning2026`, Proposition 3.15, `Coercivity theorem`, lines 1159–1170).
Whenever `‖v‖ ≤ ‖u‖`, `(‖u‖^{q-1} - ‖v‖^{q-1})(‖u‖ - ‖v‖) ≤ ⟨R u - R v, u - v⟩`. -/
theorem RectW1p0.regularizer_sub_lower_bound {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q)
    (u v : RectW1p0 hab hcd (ENNReal.ofReal q)) (hvu : ‖v‖ ≤ ‖u‖) :
    (‖u‖ ^ (q - 1) - ‖v‖ ^ (q - 1)) * (‖u‖ - ‖v‖) ≤
      (RectW1p0.regularizer hq u - RectW1p0.regularizer hq v) (u - v) := by
  rw [regularizer_sub_apply]
  have hv := AnalysisBase.Lp.isMonotoneOperator_dualityMap hq Set.univ
    (Set.mem_univ (RectW1p0.valueMap hab hcd (ENNReal.ofReal q) u))
    (Set.mem_univ (RectW1p0.valueMap hab hcd (ENNReal.ofReal q) v))
  have ht := AnalysisBase.Lp.isMonotoneOperator_dualityMap hq Set.univ
    (Set.mem_univ (RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q) u))
    (Set.mem_univ (RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q) v))
  have hx := AnalysisBase.Lp.isMonotoneOperator_dualityMap hq Set.univ
    (Set.mem_univ (RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q) u))
    (Set.mem_univ (RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q) v))
  rcases rectW1p0_norm_eq_component u with hu | hu | hu
  · have hb := power_lower_bound_mono_base hq
      (norm_nonneg (RectW1p0.valueMap hab hcd (ENNReal.ofReal q) v))
      (RectW1p0.norm_valueMap_le v) hvu
    rw [hu] at hb
    have hdu := AnalysisBase.Lp.dualityMap_sub_lower_bound hq
      (RectW1p0.valueMap hab hcd (ENNReal.ofReal q) u)
      (RectW1p0.valueMap hab hcd (ENNReal.ofReal q) v)
    rw [hu]; linarith
  · have hb := power_lower_bound_mono_base hq
      (norm_nonneg (RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q) v))
      (RectW1p0.norm_derivFstMap_le v) hvu
    rw [hu] at hb
    have hdu := AnalysisBase.Lp.dualityMap_sub_lower_bound hq
      (RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q) u)
      (RectW1p0.derivFstMap hab hcd (ENNReal.ofReal q) v)
    rw [hu]; linarith
  · have hb := power_lower_bound_mono_base hq
      (norm_nonneg (RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q) v))
      (RectW1p0.norm_derivSndMap_le v) hvu
    rw [hu] at hb
    have hdu := AnalysisBase.Lp.dualityMap_sub_lower_bound hq
      (RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q) u)
      (RectW1p0.derivSndMap hab hcd (ENNReal.ofReal q) v)
    rw [hu]; linarith

/-- **Coercivity of the rectangle regularizer** (`almadehRankingMeanFieldPlanning2026`,
Proposition 3.15, `Coercivity theorem`, lines 1159–1170). `RectW1p0.regularizer hq` is coercive
in the sense of `AnalysisBase.Monotone.IsCoerciveOperator` on every nonempty subset `D`. -/
theorem RectW1p0.isCoerciveOperator_regularizer {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q)
    {D : Set (RectW1p0 hab hcd (ENNReal.ofReal q))} (hD : D.Nonempty) :
    IsCoerciveOperator D (RectW1p0.regularizer hq) := by
  apply isCoerciveOperator_of_power_lower_bound hD hq
  intro v _
  exact ⟨‖v‖ ^ (q - 1), ‖v‖, ‖v‖,
    fun u _ hu => RectW1p0.regularizer_sub_lower_bound hq u v hu⟩

/-- **Existence of strong variational inequality solutions under positive regularization**
(`almadehRankingMeanFieldPlanning2026`, Corollary 3.17, `approx_existence`, lines 1185–1193).
Every positive regularization `A + ε • RectW1p0.regularizer hq` of a monotone hemicontinuous
operator `A` on a nonempty closed convex subset `K ⊆ RectW1p0 hab hcd (ENNReal.ofReal q)`
(`1 < q < ∞`) admits a strong variational inequality solution. -/
theorem RectW1p0.exists_strong_vi_regularizer {a b c d : ℝ} {hab : a < b} {hcd : c < d} {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q)
    {K : Set (RectW1p0 hab hcd (ENNReal.ofReal q))} (hK : Convex ℝ K)
    (hK_closed : IsClosed K) (hK_nonempty : K.Nonempty)
    {A : RectW1p0 hab hcd (ENNReal.ofReal q) →
      StrongDual ℝ (RectW1p0 hab hcd (ENNReal.ofReal q))}
    {ε : ℝ} (hε : 0 < ε) (hA_mono : IsMonotoneOperator K A)
    (hA_hemi : IsHemicontinuousOperator K A) :
    ∃ u ∈ K, ∀ v ∈ K,
      0 ≤ (A + ε • RectW1p0.regularizer (hab := hab) (hcd := hcd) hq) u (v - u) :=
  exists_strong_vi_regularized (X := RectW1p0 hab hcd (ENNReal.ofReal q))
    (B := RectW1p0.regularizer (hab := hab) (hcd := hcd) hq)
    (RectW1p0.reflexive hab hcd (ENNReal.one_lt_ofReal.mpr hq) ENNReal.ofReal_ne_top)
    hK hK_closed hε hA_mono hA_hemi
    (RectW1p0.isMonotoneOperator_regularizer hq K)
    (RectW1p0.isCoerciveOperator_regularizer hq hK_nonempty)
    (RectW1p0.isHemicontinuousOperator_regularizer hq K)

end AnalysisBase.Sobolev
