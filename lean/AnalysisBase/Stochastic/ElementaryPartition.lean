/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoIsometry

/-!
# Elementary processes as step processes on one partition

An elementary process on `[S, T]` (Øksendal, *Stochastic Differential Equations*, (3.1.9)) is a
finite combination `∑_g c_g e_g 1_{[a_g, b_g)}` of generators, whose intervals may overlap.
Sorting all the end points `a_g, b_g` into one partition `S ≤ τ_0 ≤ τ_1 ≤ ⋯ ≤ T` rewrites it as a
step process `∑_j Y_j 1_{[τ_j, τ_{j+1})}`, with bounded `ℱ_{τ_j}`-measurable coefficients `Y_j`,
and its pathwise integral against any process `X` as `∑_j Y_j (X_{τ_{j+1}} - X_{τ_j})`.

## Main results

* `AnalysisBase.Stochastic.exists_partition_of_elementary`: every elementary process is a step
  process on one partition, with the same pathwise integral against every process.
* `AnalysisBase.Stochastic.lintegral_sq_step`: the integral over `[S, T]` of the square of a step
  process on a partition of `[S, T]` is `∑_j y_j² (τ_{j+1} - τ_j)`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- A nonempty finite set of times is the set of values, on `0, …, N`, of a monotone sequence
with values in the set. -/
private lemma exists_monotone_enum (E : Finset ℝ≥0) (hE : E.Nonempty) :
    ∃ (N : ℕ) (τ : ℕ → ℝ≥0), Monotone τ ∧ (∀ j, τ j ∈ E) ∧ ∀ x ∈ E, ∃ i ≤ N, τ i = x := by
  have hk : 0 < E.card := Finset.card_pos.mpr hE
  refine ⟨E.card - 1, fun j ↦ E.orderEmbOfFin rfl ⟨min j (E.card - 1), by omega⟩, ?_, ?_, ?_⟩
  · intro i j hij
    exact (E.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (by omega))
  · intro j
    exact E.orderEmbOfFin_mem rfl _
  · intro x hx
    rw [← Finset.mem_coe, ← E.range_orderEmbOfFin rfl] at hx
    obtain ⟨i, rfl⟩ := hx
    have hi := i.isLt
    refine ⟨i, by omega, ?_⟩
    exact congrArg _ (Fin.ext (by simp only; omega))

/-- On a monotone sequence of times, the indicator of `[τ_p, τ_q)` is the sum of the indicators
of the cells `[τ_j, τ_{j+1})`, `p ≤ j < q`. -/
private lemma indicator_Ico_eq_sum_cells {τ : ℕ → ℝ≥0} (hτ : Monotone τ) {p q : ℕ}
    (hpq : p ≤ q) (t : ℝ≥0) :
    (Set.Ico (τ p) (τ q)).indicator (1 : ℝ≥0 → ℝ) t =
      ∑ j ∈ Finset.Ico p q, (Set.Ico (τ j) (τ (j + 1))).indicator 1 t := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hpq ih =>
    rw [Finset.sum_Ico_succ_top hpq, ← ih,
      ← Set.Ico_union_Ico_eq_Ico (hτ hpq) (hτ (Nat.le_add_right q 1)),
      Set.indicator_union_of_disjoint Set.Ico_disjoint_Ico_same]

/-- Telescoping over `p ≤ j < q`. -/
private lemma sum_Ico_sub_telescope {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (τ : ℕ → ℝ≥0) (ω : Ω)
    {p q : ℕ} (hpq : p ≤ q) :
    ∑ j ∈ Finset.Ico p q, (X (τ (j + 1)) ω - X (τ j) ω) = X (τ q) ω - X (τ p) ω := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hpq ih =>
    rw [Finset.sum_Ico_succ_top hpq, ih]
    ring

/-- On a monotone sequence of times, the cells `[τ_j, τ_{j+1})`, `j < N`, inside `[τ_p, τ_q)` are
those with `p ≤ j < q`, up to empty cells, on which `F` vanishes. -/
private lemma sum_ite_cells {M : Type*} [AddCommMonoid M] {τ : ℕ → ℝ≥0} (hτ : Monotone τ)
    {p q N : ℕ} (hqN : q ≤ N) {a b : ℝ≥0} (hp : τ p = a) (hq : τ q = b) (F : ℕ → M)
    (hF : ∀ j, τ j = τ (j + 1) → F j = 0) :
    ∑ j ∈ Finset.range N, (if a ≤ τ j ∧ τ (j + 1) ≤ b then F j else 0) =
      ∑ j ∈ Finset.Ico p q, F j := by
  subst hp hq
  have hsub : Finset.Ico p q ⊆ Finset.range N := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_range]
    omega
  rw [← Finset.inter_eq_right.mpr hsub, ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : τ j = τ (j + 1)
  · simp [hF j hj]
  · refine if_congr ?_ rfl rfl
    rw [Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hc
      apply hj
      rcases Nat.lt_or_ge j p with h | h
      · exact le_antisymm (hτ (Nat.le_add_right j 1)) ((hτ (by omega : j + 1 ≤ p)).trans h1)
      · have hqj : q ≤ j := by
          by_contra h'
          exact hc ⟨h, by omega⟩
        exact le_antisymm (hτ (Nat.le_add_right j 1)) (h2.trans (hτ hqj))
    · rintro ⟨h1, h2⟩
      exact ⟨hτ h1, hτ (by omega)⟩

/-- **Every elementary process is a step process on one partition**: for a finite combination `φ`
of generators on `[S, T]` there are times `S ≤ τ_0 ≤ τ_1 ≤ ⋯ ≤ T` and coefficients `Y_j`, bounded
and `ℱ_{τ_j}`-measurable, such that the process of `φ` is `∑_{j<N} Y_j 1_{[τ_j, τ_{j+1})}` and,
for every `X`, `∑ c_g e_g (X_{b_g} - X_{a_g}) = ∑_{j<N} Y_j (X_{τ_{j+1}} - X_{τ_j})`. -/
theorem exists_partition_of_elementary {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0} (hST : S ≤ T) (φ : ElementaryGen ℱ S T →₀ ℝ) :
    ∃ (N : ℕ) (τ : ℕ → ℝ≥0) (Y : ℕ → Ω → ℝ), Monotone τ ∧ (∀ j, S ≤ τ j ∧ τ j ≤ T) ∧
      (∀ j, Measurable[ℱ (τ j)] (Y j)) ∧ (∃ M, ∀ j ω, |Y j ω| ≤ M) ∧
      (∀ t ω, (φ.sum fun g c ↦ c * g.process t ω) =
        ∑ j ∈ Finset.range N, (Set.Ico (τ j) (τ (j + 1))).indicator 1 t * Y j ω) ∧
      (∀ (X : ℝ≥0 → Ω → ℝ) ω, (φ.sum fun g c ↦ c * (g.e ω * (X g.b ω - X g.a ω))) =
        ∑ j ∈ Finset.range N, Y j ω * (X (τ (j + 1)) ω - X (τ j) ω)) := by
  set E : Finset ℝ≥0 := insert S (φ.support.biUnion fun g ↦ {g.a, g.b}) with hE
  have hES : ∀ x ∈ E, S ≤ x ∧ x ≤ T := by
    intro x hx
    rw [hE, Finset.mem_insert, Finset.mem_biUnion] at hx
    rcases hx with rfl | ⟨g, -, hg⟩
    · exact ⟨le_rfl, hST⟩
    · rw [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact ⟨g.le_a, g.a_le_b.trans g.b_le⟩
      · exact ⟨g.le_a.trans g.a_le_b, g.b_le⟩
  have haE : ∀ g ∈ φ.support, g.a ∈ E ∧ g.b ∈ E := fun g hg ↦
    ⟨Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨g, hg, by simp⟩),
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨g, hg, by simp⟩)⟩
  obtain ⟨N, τ, hτ, hτE, hEτ⟩ := exists_monotone_enum E ⟨S, Finset.mem_insert_self _ _⟩
  have hends : ∀ g ∈ φ.support, ∃ p q, p ≤ q ∧ q ≤ N ∧ τ p = g.a ∧ τ q = g.b := by
    intro g hg
    obtain ⟨p, hpN, hp⟩ := hEτ _ (haE g hg).1
    obtain ⟨q, hqN, hq⟩ := hEτ _ (haE g hg).2
    refine ⟨p, max p q, le_max_left _ _, max_le hpN hqN, hp, ?_⟩
    rcases le_total p q with h | h
    · rw [max_eq_right h, hq]
    · rw [max_eq_left h, hp]
      exact le_antisymm g.a_le_b (hq.symm.le.trans ((hτ h).trans hp.le))
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → Ω → ℝ, ∀ j ω, Y j ω = ∑ g ∈ φ.support,
      φ g * (if g.a ≤ τ j ∧ τ (j + 1) ≤ g.b then g.e ω else 0) := ⟨_, fun _ _ ↦ rfl⟩
  refine ⟨N, τ, Y, hτ, fun j ↦ hES _ (hτE j), fun j ↦ ?_, ?_, fun t ω ↦ ?_, fun X ω ↦ ?_⟩
  · -- the coefficients are adapted
    rw [funext (hY j)]
    refine Finset.measurable_sum _ fun g _ ↦ Measurable.const_mul ?_ _
    by_cases h : g.a ≤ τ j ∧ τ (j + 1) ≤ g.b
    · simp only [ite_eq_left h]
      exact g.measurable_e.mono (ℱ.mono h.1) le_rfl
    · simp only [ite_eq_right h]
      exact measurable_const
  · -- the coefficients are bounded
    refine ⟨∑ g ∈ φ.support, |φ g| * Classical.choose g.bounded_e, fun j ω ↦ ?_⟩
    rw [hY]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ ↦ ?_)
    have hC := Classical.choose_spec g.bounded_e
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    split_ifs
    · exact hC ω
    · rw [abs_zero]
      exact (abs_nonneg (g.e ω)).trans (hC ω)
  · -- the process
    simp only [Finsupp.sum, ElementaryGen.process, hY, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    obtain ⟨p, q, hpq, hqN, hp, hq⟩ := hends g hg
    simp only [mul_ite, mul_zero]
    rw [sum_ite_cells hτ hqN hp hq _ ?_, ← Finset.sum_mul, ← indicator_Ico_eq_sum_cells hτ hpq,
      hp, hq]
    · ring
    · intro j hj
      simp [hj]
  · -- the pathwise integral
    simp only [Finsupp.sum, hY, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    obtain ⟨p, q, hpq, hqN, hp, hq⟩ := hends g hg
    simp only [mul_ite, ite_mul, mul_zero, zero_mul]
    rw [sum_ite_cells hτ hqN hp hq _ ?_, ← Finset.mul_sum, sum_Ico_sub_telescope X τ ω hpq, hp,
      hq]
    · ring
    · intro j hj
      simp [hj]

/-- The square of a step process on a monotone sequence of times: the cells `[τ_j, τ_{j+1})` are
pairwise disjoint, so the square of the sum is the sum of the squares. -/
private lemma sq_sum_cells {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (y : ℕ → ℝ) (N : ℕ) (t : ℝ≥0) :
    (∑ j ∈ Finset.range N, (Set.Ico (τ j) (τ (j + 1))).indicator (1 : ℝ≥0 → ℝ) t * y j) ^ 2 =
      ∑ j ∈ Finset.range N, (Set.Ico (τ j) (τ (j + 1))).indicator (1 : ℝ≥0 → ℝ) t * y j ^ 2 := by
  by_cases ht : ∃ i ∈ Finset.range N, t ∈ Set.Ico (τ i) (τ (i + 1))
  · obtain ⟨i, hi, hti⟩ := ht
    have hzero : ∀ j ∈ Finset.range N, j ≠ i →
        (Set.Ico (τ j) (τ (j + 1))).indicator (1 : ℝ≥0 → ℝ) t = 0 := by
      intro j _ hji
      refine Set.indicator_of_notMem (fun htj ↦ ?_) _
      rcases lt_or_gt_of_ne hji with h | h
      · exact absurd (htj.2.trans_le (hτ (by omega : j + 1 ≤ i))) (not_lt.mpr hti.1)
      · exact absurd (hti.2.trans_le (hτ (by omega : i + 1 ≤ j))) (not_lt.mpr htj.1)
    rw [Finset.sum_eq_single i (fun j hj hji ↦ by rw [hzero j hj hji, zero_mul])
        (fun h ↦ absurd hi h),
      Finset.sum_eq_single i (fun j hj hji ↦ by rw [hzero j hj hji, zero_mul])
        (fun h ↦ absurd hi h),
      Set.indicator_of_mem hti]
    simp
  · simp only [not_exists, not_and] at ht
    rw [Finset.sum_eq_zero fun j hj ↦ by rw [Set.indicator_of_notMem (ht j hj), zero_mul],
      Finset.sum_eq_zero fun j hj ↦ by rw [Set.indicator_of_notMem (ht j hj), zero_mul]]
    simp

/-- The integral over `[S, T]` of the square of a step process on a partition of `[S, T]`:
`∫_S^T (∑_{j<N} y_j 1_{[τ_j, τ_{j+1})}(t))² dt = ∑_{j<N} y_j² (τ_{j+1} - τ_j)`. -/
theorem lintegral_sq_step {S T : ℝ≥0} {τ : ℕ → ℝ≥0} (hτ : Monotone τ)
    (hτST : ∀ j, S ≤ τ j ∧ τ j ≤ T) (y : ℕ → ℝ) (N : ℕ) :
    ∫⁻ t, ENNReal.ofReal ((∑ j ∈ Finset.range N,
        (Set.Ico (τ j) (τ (j + 1))).indicator 1 t * y j) ^ 2) ∂(timeVolume S T) =
      ENNReal.ofReal (∑ j ∈ Finset.range N, y j ^ 2 * ((τ (j + 1) : ℝ) - τ j)) := by
  have hfun : ∀ t, ENNReal.ofReal ((∑ j ∈ Finset.range N,
      (Set.Ico (τ j) (τ (j + 1))).indicator (1 : ℝ≥0 → ℝ) t * y j) ^ 2) =
      ∑ j ∈ Finset.range N,
        (Set.Ico (τ j) (τ (j + 1))).indicator (fun _ ↦ ENNReal.ofReal (y j ^ 2)) t := by
    intro t
    have hnn : ∀ j, 0 ≤ (Set.Ico (τ j) (τ (j + 1))).indicator (1 : ℝ≥0 → ℝ) t * y j ^ 2 :=
      fun j ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (sq_nonneg _)
    rw [sq_sum_cells hτ y N t, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases htj : t ∈ Set.Ico (τ j) (τ (j + 1))
    · simp [Set.indicator_of_mem htj]
    · simp [Set.indicator_of_notMem htj]
  rw [lintegral_congr hfun,
    lintegral_finsetSum _ fun j _ ↦ measurable_const.indicator measurableSet_Ico,
    ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ (Nat.le_add_right j 1))))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lintegral_indicator_const measurableSet_Ico, timeVolume_Ico (hτST j).1 (hτST (j + 1)).2,
    ENNReal.ofReal_mul (sq_nonneg _)]

end AnalysisBase.Stochastic
