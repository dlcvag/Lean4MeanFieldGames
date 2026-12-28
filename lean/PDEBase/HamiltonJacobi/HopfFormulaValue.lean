/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.Duality

/-!
# The Hopf value function

For a convex Lipschitz `u₀` and a Lipschitz `H`, the Hopf value
`w(t, x) = sup_{z ∈ Z} (⟪x, z⟫ - u₀*(z) - t H(z))`, where `Z` is the set of `z` for which
`y ↦ ⟪y, z⟫ - u₀ y` is bounded above and `u₀*(z)` is that supremum (Tran, Theorem 3.14,
`chapter3-HJ.tex`, lines 698–776). This file proves that `Z` lies in the ball of radius
`Lip(u₀)`, that `Z` is nonempty, that the supremum is finite and attained, that `w` is Lipschitz in
`(t, x)`, and that `w(0, ·) = u₀`.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- The set `Z` where `y ↦ ⟪y, z⟫ - u₀ y` is bounded above. -/
def hopfZ {n : ℕ} (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | BddAbove (Set.range fun y => ⟪y, z⟫ - u₀ y)}

/-- The Legendre transform `u₀*(z) = sup_y (⟪y, z⟫ - u₀ y)` (meaningful on `hopfZ u₀`). -/
def hopfL {n : ℕ} (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨆ y, (⟪y, z⟫ - u₀ y)

/-- The value `⟪x, z⟫ - u₀*(z) - t H(z)` of the dual plane `z` at `(t, x)`. -/
def hopfF {n : ℕ} (u₀ H : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x z : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  ⟪x, z⟫ - hopfL u₀ z - t * H z

/-- The Hopf value `w(t, x) = sup_{z ∈ Z} (⟪x, z⟫ - u₀*(z) - t H(z))`. -/
def hopfW {n : ℕ} (u₀ H : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  ⨆ z : hopfZ u₀, hopfF u₀ H t x z

variable {n : ℕ} {u₀ H : EuclideanSpace ℝ (Fin n) → ℝ}

theorem hopfL_ge {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ hopfZ u₀) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪y, z⟫ - u₀ y ≤ hopfL u₀ z :=
  le_ciSup hz y

theorem neg_le_hopfL {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ hopfZ u₀) : -u₀ 0 ≤ hopfL u₀ z := by
  have := hopfL_ge hz 0
  simpa using this

/-- The set `Z` lies in the ball of radius `C₀`, a Lipschitz constant of `u₀`. -/
theorem norm_le_of_mem_hopfZ {C₀ : ℝ≥0} (hu₀ : LipschitzWith C₀ u₀)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ hopfZ u₀) : ‖z‖ ≤ C₀ := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨b, hb⟩ := hz
  have hz0 : 0 < ‖z‖ := lt_of_le_of_lt C₀.2 hlt
  have hd : 0 < ‖z‖ * (‖z‖ - C₀) := mul_pos hz0 (by linarith)
  set r := (|b| + |u₀ 0| + 1) / (‖z‖ * (‖z‖ - C₀)) with hr
  have hr0 : 0 ≤ r := by positivity
  have h1 : ⟪r • z, z⟫ - u₀ (r • z) ≤ b := hb ⟨r • z, rfl⟩
  have h2 : u₀ (r • z) - u₀ 0 ≤ C₀ * (r * ‖z‖) := by
    have := hu₀.dist_le_mul (r • z) 0
    rw [Real.dist_eq, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0] at this
    exact (le_abs_self _).trans this
  have h3 : ⟪r • z, z⟫ = r * ‖z‖ ^ 2 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h4 : r * (‖z‖ * (‖z‖ - C₀)) = |b| + |u₀ 0| + 1 := by
    rw [hr]; field_simp
  have h5 := le_abs_self b
  have h6 := neg_abs_le (u₀ 0)
  nlinarith [h4, h1, h2, h3, le_abs_self (u₀ 0)]

/-- A convex Lipschitz `u₀` has a subgradient at every `x`; it lies in `Z`, and
`u₀*` at it is `⟪x, z⟫ - u₀ x`. -/
theorem exists_mem_hopfZ_hopfL_eq {C₀ : ℝ≥0} (hu₀ : LipschitzWith C₀ u₀)
    (hcvx : ConvexOn ℝ Set.univ u₀) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ z ∈ hopfZ u₀, hopfL u₀ z = ⟪x, z⟫ - u₀ x := by
  obtain ⟨φ, hφ⟩ := AnalysisBase.Convex.exists_subgradient_of_continuousAt isOpen_univ hcvx
    (mem_univ x) hu₀.continuous.continuousAt
  refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φ, ?_⟩
  set z := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φ with hz
  have hinner : ∀ v, ⟪z, v⟫ = φ v := fun v => InnerProductSpace.toDual_symm_apply
  have hle : ∀ y, ⟪y, z⟫ - u₀ y ≤ ⟪x, z⟫ - u₀ x := by
    intro y
    have h1 := hφ y (mem_univ y)
    have h2 : φ (y - x) = φ y - φ x := map_sub φ y x
    rw [real_inner_comm z y, real_inner_comm z x, hinner, hinner]
    linarith
  have hgreat : IsGreatest (Set.range fun y => ⟪y, z⟫ - u₀ y) (⟪x, z⟫ - u₀ x) :=
    ⟨⟨x, rfl⟩, by rintro _ ⟨y, rfl⟩; exact hle y⟩
  exact ⟨⟨_, hgreat.2⟩, IsGreatest.csSup_eq hgreat⟩

theorem hopfZ_nonempty {C₀ : ℝ≥0} (hu₀ : LipschitzWith C₀ u₀) (hcvx : ConvexOn ℝ Set.univ u₀) :
    (hopfZ u₀).Nonempty := by
  obtain ⟨z, hz, _⟩ := exists_mem_hopfZ_hopfL_eq hu₀ hcvx 0
  exact ⟨z, hz⟩

/-- The bound of `H` on the ball of radius `C₀`. -/
theorem abs_le_of_norm_le {CH : ℝ≥0} (hH : LipschitzWith CH H) {C₀ : ℝ≥0}
    {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ ≤ C₀) : |H z| ≤ |H 0| + CH * C₀ := by
  have := hH.dist_le_mul z 0
  rw [Real.dist_eq, dist_zero_right] at this
  have h2 : (CH : ℝ) * ‖z‖ ≤ CH * C₀ := mul_le_mul_of_nonneg_left hz CH.2
  have h3 : |H z| ≤ |H z - H 0| + |H 0| := by
    have := abs_sub_abs_le_abs_sub (H z) (H 0)
    linarith [abs_nonneg (H z - H 0)]
  linarith

/-- The dual planes are bounded above on `Z`. -/
theorem hopfF_le {C₀ CH : ℝ≥0} (hu₀ : LipschitzWith C₀ u₀) (hH : LipschitzWith CH H) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ hopfZ u₀) :
    hopfF u₀ H t x z ≤ C₀ * ‖x‖ + |u₀ 0| + |t| * (|H 0| + CH * C₀) := by
  have hzn := norm_le_of_mem_hopfZ hu₀ hz
  have h1 : ⟪x, z⟫ ≤ C₀ * ‖x‖ := by
    calc ⟪x, z⟫ ≤ ‖x‖ * ‖z‖ := real_inner_le_norm x z
      _ ≤ ‖x‖ * C₀ := mul_le_mul_of_nonneg_left hzn (norm_nonneg _)
      _ = C₀ * ‖x‖ := by ring
  have h2 := neg_le_hopfL hz
  have h3 : -(t * H z) ≤ |t| * (|H 0| + CH * C₀) := by
    calc -(t * H z) ≤ |t * H z| := neg_le_abs _
      _ = |t| * |H z| := abs_mul _ _
      _ ≤ |t| * (|H 0| + CH * C₀) :=
        mul_le_mul_of_nonneg_left (abs_le_of_norm_le hH hzn) (abs_nonneg _)
  have h4 := neg_abs_le (u₀ 0)
  unfold hopfF
  linarith [le_abs_self (u₀ 0), neg_abs_le (u₀ 0)]

theorem bddAbove_hopfF {C₀ CH : ℝ≥0} (hu₀ : LipschitzWith C₀ u₀) (hH : LipschitzWith CH H) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : BddAbove (Set.range fun z : hopfZ u₀ => hopfF u₀ H t x z) :=
  ⟨_, by rintro _ ⟨z, rfl⟩; exact hopfF_le hu₀ hH t x z.2⟩

theorem hopfF_le_hopfW {C₀ CH : ℝ≥0} (hu₀ : LipschitzWith C₀ u₀) (hH : LipschitzWith CH H) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ hopfZ u₀) :
    hopfF u₀ H t x z ≤ hopfW u₀ H t x :=
  le_ciSup (f := fun z : hopfZ u₀ => hopfF u₀ H t x z) (bddAbove_hopfF hu₀ hH t x) ⟨z, hz⟩

theorem hopfW_le {C₀ : ℝ≥0} (hu₀ : LipschitzWith C₀ u₀) (hcvx : ConvexOn ℝ Set.univ u₀)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) {b : ℝ} (hb : ∀ z ∈ hopfZ u₀, hopfF u₀ H t x z ≤ b) :
    hopfW u₀ H t x ≤ b := by
  have : Nonempty (hopfZ u₀) := (hopfZ_nonempty hu₀ hcvx).to_subtype
  exact ciSup_le fun z => hb z z.2

/-- A limit of points of `Z` whose `u₀*` stays below a convergent sequence stays in `Z`, with the
limit of the bounds as a bound. -/
theorem mem_hopfZ_of_tendsto {zk : ℕ → EuclideanSpace ℝ (Fin n)} {g : ℕ → ℝ}
    {z' : EuclideanSpace ℝ (Fin n)} {g' : ℝ} (hz : Tendsto zk atTop (𝓝 z'))
    (hg : Tendsto g atTop (𝓝 g')) (hle : ∀ k, zk k ∈ hopfZ u₀ ∧ hopfL u₀ (zk k) ≤ g k) :
    z' ∈ hopfZ u₀ ∧ hopfL u₀ z' ≤ g' := by
  have key : ∀ y, ⟪y, z'⟫ - u₀ y ≤ g' := by
    intro y
    have h1 : Tendsto (fun k => ⟪y, zk k⟫ - u₀ y) atTop (𝓝 (⟪y, z'⟫ - u₀ y)) :=
      (Continuous.tendsto (f := fun z => ⟪y, z⟫ - u₀ y) (by fun_prop) z').comp hz
    exact le_of_tendsto_of_tendsto' h1 hg fun k => ((hopfL_ge (hle k).1 y).trans (hle k).2)
  exact ⟨⟨g', by rintro _ ⟨y, rfl⟩; exact key y⟩,
    ciSup_le key⟩

/-- The supremum defining `hopfW` is attained. -/
theorem exists_hopfF_eq_hopfW {C₀ CH : ℝ≥0} (hu₀ : LipschitzWith C₀ u₀)
    (hcvx : ConvexOn ℝ Set.univ u₀) (hH : LipschitzWith CH H) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ z ∈ hopfZ u₀, hopfF u₀ H t x z = hopfW u₀ H t x := by
  have hne : Nonempty (hopfZ u₀) := (hopfZ_nonempty hu₀ hcvx).to_subtype
  set ws := hopfW u₀ H t x with hws
  have hk : ∀ k : ℕ, ∃ z ∈ hopfZ u₀, ws - 1 / ((k : ℝ) + 1) < hopfF u₀ H t x z := by
    intro k
    have : ws - 1 / ((k : ℝ) + 1) < ⨆ z : hopfZ u₀, hopfF u₀ H t x z := by
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      show ws - 1 / ((k : ℝ) + 1) < ws
      linarith
    obtain ⟨z, hz⟩ := exists_lt_of_lt_ciSup this
    exact ⟨z, z.2, hz⟩
  choose zk hzk hzk2 using hk
  have hmem : ∀ k, zk k ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C₀ := fun k => by
    rw [mem_closedBall_zero_iff]
    exact norm_le_of_mem_hopfZ hu₀ (hzk k)
  obtain ⟨a, _, φ, hφ, hlim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (C₀ : ℝ)).tendsto_subseq hmem
  have hHc : Continuous H := hH.continuous
  have hg : Tendsto (fun k => ⟪x, zk (φ k)⟫ - t * H (zk (φ k)) - ws + 1 / ((φ k : ℝ) + 1))
      atTop (𝓝 (⟪x, a⟫ - t * H a - ws + 0)) := by
    refine Tendsto.add ?_ ?_
    · have h1 : Tendsto (fun k => zk (φ k)) atTop (𝓝 a) := hlim
      have h2 : Continuous fun z : EuclideanSpace ℝ (Fin n) => ⟪x, z⟫ - t * H z - ws := by
        have := hHc
        fun_prop
      exact (h2.tendsto a).comp h1
    · have h3 : Tendsto (fun k : ℕ => (φ k : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
      have h4 : Tendsto (fun k : ℕ => (φ k : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 h3
      simpa using h4.inv_tendsto_atTop.congr (fun k => by simp)
  have hle : ∀ k, zk (φ k) ∈ hopfZ u₀ ∧
      hopfL u₀ (zk (φ k)) ≤ ⟪x, zk (φ k)⟫ - t * H (zk (φ k)) - ws + 1 / ((φ k : ℝ) + 1) := by
    intro k
    refine ⟨hzk _, ?_⟩
    have := hzk2 (φ k)
    unfold hopfF at this
    linarith
  obtain ⟨ha, hLa⟩ := mem_hopfZ_of_tendsto (u₀ := u₀) hlim hg hle
  refine ⟨a, ha, le_antisymm (hopfF_le_hopfW hu₀ hH t x ha) ?_⟩
  unfold hopfF
  linarith

/-- At time `0` the Hopf value is `u₀` (Fenchel–Moreau for convex Lipschitz `u₀`). -/
theorem hopfW_zero {C₀ CH : ℝ≥0} (hu₀ : LipschitzWith C₀ u₀) (hcvx : ConvexOn ℝ Set.univ u₀)
    (hH : LipschitzWith CH H) (x : EuclideanSpace ℝ (Fin n)) : hopfW u₀ H 0 x = u₀ x := by
  apply le_antisymm
  · refine hopfW_le hu₀ hcvx 0 x fun z hz => ?_
    have := hopfL_ge hz x
    unfold hopfF
    linarith
  · obtain ⟨z, hz, hLz⟩ := exists_mem_hopfZ_hopfL_eq hu₀ hcvx x
    have := hopfF_le_hopfW hu₀ hH 0 x hz
    unfold hopfF at this
    rw [hLz] at this
    linarith

/-- The Hopf value is Lipschitz in `(t, x)`. -/
theorem hopfW_lipschitz {C₀ CH : ℝ≥0} (hu₀ : LipschitzWith C₀ u₀)
    (hcvx : ConvexOn ℝ Set.univ u₀) (hH : LipschitzWith CH H) (t t' : ℝ)
    (x x' : EuclideanSpace ℝ (Fin n)) :
    |hopfW u₀ H t x - hopfW u₀ H t' x'| ≤
      max (C₀ : ℝ) (|H 0| + CH * C₀) * (|t - t'| + ‖x - x'‖) := by
  set K := max (C₀ : ℝ) (|H 0| + CH * C₀) with hK
  have key : ∀ t t' (x x' : EuclideanSpace ℝ (Fin n)),
      hopfW u₀ H t x ≤ hopfW u₀ H t' x' + K * (|t - t'| + ‖x - x'‖) := by
    intro t t' x x'
    refine hopfW_le hu₀ hcvx t x fun z hz => ?_
    have hzn := norm_le_of_mem_hopfZ hu₀ hz
    have h1 := hopfF_le_hopfW hu₀ hH t' x' hz
    have h2 : ⟪x - x', z⟫ ≤ C₀ * ‖x - x'‖ := by
      calc ⟪x - x', z⟫ ≤ ‖x - x'‖ * ‖z‖ := real_inner_le_norm _ _
        _ ≤ ‖x - x'‖ * C₀ := mul_le_mul_of_nonneg_left hzn (norm_nonneg _)
        _ = C₀ * ‖x - x'‖ := by ring
    have h3 : -((t - t') * H z) ≤ (|H 0| + CH * C₀) * |t - t'| := by
      calc -((t - t') * H z) ≤ |(t - t') * H z| := neg_le_abs _
        _ = |t - t'| * |H z| := abs_mul _ _
        _ ≤ |t - t'| * (|H 0| + CH * C₀) :=
          mul_le_mul_of_nonneg_left (abs_le_of_norm_le hH hzn) (abs_nonneg _)
        _ = (|H 0| + CH * C₀) * |t - t'| := by ring
    have hKa : (C₀ : ℝ) ≤ K := le_max_left _ _
    have hKb : |H 0| + CH * C₀ ≤ K := le_max_right _ _
    have h4 : (C₀ : ℝ) * ‖x - x'‖ ≤ K * ‖x - x'‖ := mul_le_mul_of_nonneg_right hKa (norm_nonneg _)
    have h5 : (|H 0| + CH * C₀) * |t - t'| ≤ K * |t - t'| :=
      mul_le_mul_of_nonneg_right hKb (abs_nonneg _)
    have h6 : hopfF u₀ H t x z = hopfF u₀ H t' x' z + ⟪x - x', z⟫ - (t - t') * H z := by
      unfold hopfF
      rw [inner_sub_left]
      ring
    nlinarith
  rw [abs_le]
  have a := key t t' x x'
  have b := key t' t x' x
  rw [abs_sub_comm t' t, norm_sub_rev x' x] at b
  constructor <;> linarith

end PDEBase.HamiltonJacobi

end
