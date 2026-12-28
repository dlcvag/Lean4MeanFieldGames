/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Whitney Covering and Partition of Unity on the Complement of a Closed Set

This file constructs the Whitney covering and smooth partition of unity on the open complement
$U = \mathbb{R}^n \setminus C$ of a closed nonempty set $C \subseteq \mathbb{R}^n$, following
Steps 1–3 of the proof of Theorem 6.10 in Evans and Gariepy, *Measure Theory and Fine Properties
of Functions*, revised edition (`evansgariepy2015`), Section 6.5 (printed pp. 277–279):

- `AnalysisBase.GeometricMeasure.whitneyRadius`: the local radius function
  $r(x) = \frac{1}{20} \min(1, \operatorname{dist}(x, C))$.
- `AnalysisBase.GeometricMeasure.WhitneyPartitionOfUnity`: structure packaging the Vitali
  covering centers, locally finite active index sets (`|S_x| ≤ 129^n`), comparable radii
  (`r(x) / 3 ≤ r(x_j) ≤ 3 r(x)`), and smooth partition of unity `{v_j}` with gradient bound
  `‖Dv_j(x)‖ ≤ C / r(x)`.
- `AnalysisBase.GeometricMeasure.exists_whitneyPartitionOfUnity`: existence of a
  `WhitneyPartitionOfUnity C` for every closed nonempty set $C \subseteq \mathbb{R}^n$.
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter Function ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Topology

namespace AnalysisBase.GeometricMeasure

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Section 1: The Whitney radius function -/

/-- The Whitney radius function $r(x) = \frac{1}{20} \min(1, \operatorname{dist}(x, C))$
from Evans–Gariepy (`evansgariepy2015`, Section 6.5, printed p. 277). -/
def whitneyRadius {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 20 : ℝ) * min 1 (Metric.infDist x C)

lemma whitneyRadius_nonneg {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ whitneyRadius C x := by
  unfold whitneyRadius
  exact mul_nonneg (by norm_num) (le_min zero_le_one Metric.infDist_nonneg)

lemma whitneyRadius_le {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    whitneyRadius C x ≤ 1 / 20 := by
  unfold whitneyRadius
  have h : min 1 (Metric.infDist x C) ≤ 1 := min_le_left _ _
  linarith

lemma whitneyRadius_pos {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsClosed C) (hC_ne : C.Nonempty) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Cᶜ) :
    0 < whitneyRadius C x := by
  unfold whitneyRadius
  refine mul_pos (by norm_num) (lt_min zero_lt_one ?_)
  exact (hC.notMem_iff_infDist_pos hC_ne).mp hx

lemma abs_whitneyRadius_sub_le {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) :
    |whitneyRadius C x - whitneyRadius C y| ≤ (1 / 20 : ℝ) * dist x y := by
  unfold whitneyRadius
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hlip : |min 1 (Metric.infDist x C) - min 1 (Metric.infDist y C)| ≤
      |Metric.infDist x C - Metric.infDist y C| := by
    rcases le_total 1 (Metric.infDist x C) with hx | hx <;>
      rcases le_total 1 (Metric.infDist y C) with hy | hy <;>
      simp only [min_eq_left, min_eq_right, hx, hy, sub_self, abs_zero, abs_nonneg]
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · exact le_rfl
  have hinf : |Metric.infDist x C - Metric.infDist y C| ≤ dist x y := by
    rw [abs_le]
    constructor
    · linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := C), dist_comm x y]
    · linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := C)]
  exact hlip.trans hinf

lemma whitneyRadius_comparable_of_ball_inter {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)}
    (h : (Metric.ball x (10 * whitneyRadius C x) ∩
      Metric.ball y (10 * whitneyRadius C y)).Nonempty) :
    whitneyRadius C x ≤ 3 * whitneyRadius C y ∧ whitneyRadius C y ≤ 3 * whitneyRadius C x := by
  obtain ⟨z, hzx, hzy⟩ := h
  rw [Metric.mem_ball] at hzx hzy
  have hdist : dist x y ≤ 10 * (whitneyRadius C x + whitneyRadius C y) := by
    linarith [dist_triangle x z y, dist_comm x z]
  have habs := abs_whitneyRadius_sub_le C x y
  rw [abs_le] at habs
  constructor <;> linarith

/-! ### Section 2: Structure and existence of the Whitney partition of unity -/

/-- **Whitney covering and smooth partition of unity** on the complement $C^c$ of a closed nonempty
set $C \subseteq \mathbb{R}^n$ (Evans–Gariepy, `evansgariepy2015`, Section 6.5, Steps 1–3 of
Theorem 6.10, printed pp. 277–279). -/
structure WhitneyPartitionOfUnity {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) where
  /-- Index type of the countable Vitali covering. -/
  index : Type
  /-- Center $x_j \in C^c$ of the $j$-th Whitney ball. -/
  center : index → EuclideanSpace ℝ (Fin n)
  /-- Every center lies in $C^c$. -/
  center_mem : ∀ j, center j ∈ Cᶜ
  /-- Partition of unity function $v_j$ on $C^c$ (extended by `0` outside $C^c$). -/
  v : index → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Nonnegativity $v_j \ge 0$. -/
  v_nonneg : ∀ j x, 0 ≤ v j x
  /-- For $x \in C^c$, the finite set $S_x$ of indices whose $10r$-ball meets $B(x, 10r(x))$. -/
  active : EuclideanSpace ℝ (Fin n) → Finset index
  /-- Overlap bound $|S_x| \le 129^n$ (Claim #1, p. 277). -/
  active_card_le : ∀ x ∈ Cᶜ, (active x).card ≤ 129 ^ n
  /-- Radius comparability $r(x_j) \le 3 r(x)$ for $j \in S_x$. -/
  active_rad_le : ∀ x ∈ Cᶜ, ∀ j ∈ active x,
    whitneyRadius C (center j) ≤ 3 * whitneyRadius C x
  /-- Radius comparability $r(x) \le 3 r(x_j)$ for $j \in S_x$. -/
  active_rad_ge : ∀ x ∈ Cᶜ, ∀ j ∈ active x,
    whitneyRadius C x ≤ 3 * whitneyRadius C (center j)
  /-- Intersection property for $j \in S_x$. -/
  active_ball_inter : ∀ x ∈ Cᶜ, ∀ j ∈ active x,
    (Metric.ball x (10 * whitneyRadius C x) ∩
      Metric.ball (center j) (10 * whitneyRadius C (center j))).Nonempty
  /-- Vanishing of inactive functions on $B(x, 10 r(x))$. -/
  v_zero_of_notMem_active : ∀ x ∈ Cᶜ, ∀ j ∉ active x,
    ∀ y ∈ Metric.ball x (10 * whitneyRadius C x), v j y = 0
  /-- Partition of unity: $\sum_{j \in S_x} v_j(y) = 1$ on $B(x, 10 r(x)) \cap C^c$. -/
  sum_active_eq_one : ∀ x ∈ Cᶜ, ∀ y ∈ Metric.ball x (10 * whitneyRadius C x) ∩ Cᶜ,
    ∑ j ∈ active x, v j y = 1
  /-- Each $v_j$ is $C^1$ on $C^c$. -/
  v_contDiffOn : ∀ j, ContDiffOn ℝ 1 (v j) Cᶜ
  /-- Derivative sum $\sum_{j \in S_x} D v_j(x) = 0$ on $C^c$. -/
  sum_fderiv_active_eq_zero : ∀ x ∈ Cᶜ, ∑ j ∈ active x, fderiv ℝ (v j) x = 0
  /-- Uniform gradient constant $C_3 \ge 0$ depending only on $n$. -/
  const_fderiv : ℝ
  /-- Nonnegativity of `const_fderiv`. -/
  const_fderiv_nonneg : 0 ≤ const_fderiv
  /-- Gradient estimate $\|D v_j(x)\| \le C_3 / r(x)$ for $x \in C^c$. -/
  norm_fderiv_le : ∀ x ∈ Cᶜ, ∀ j,
    ‖fderiv ℝ (v j) x‖ ≤ const_fderiv / whitneyRadius C x

/-- Canonical smooth bump on `ℝⁿ` equal to `1` on `closedBall 0 5` and `0` outside `ball 0 10`. -/
private def whitneyBump (n : ℕ) : ContDiffBump (0 : Euc n) where
  rIn := 5
  rOut := 10
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- **Existence of a Whitney covering and smooth partition of unity** (Evans–Gariepy,
`evansgariepy2015`, Section 6.5, Steps 1–3 of Theorem 6.10, printed pp. 277–279). For every closed
nonempty set $C \subseteq \mathbb{R}^n$, there exists a `WhitneyPartitionOfUnity C`. -/
theorem exists_whitneyPartitionOfUnity {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsClosed C) (hC_ne : C.Nonempty) :
    Nonempty (WhitneyPartitionOfUnity C) := by
  classical
  let r : Euc n → ℝ := whitneyRadius C
  have hr_pos : ∀ x ∈ Cᶜ, 0 < r x := fun _ hx => whitneyRadius_pos hC hC_ne hx
  -- Step 1: Vitali covering of `Cᶜ` by disjoint `closedBall y (r y)` whose `5r`-balls cover `Cᶜ`.
  obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement
      (fun x : Euc n => Metric.closedBall x (r x)) Cᶜ r 2 (by norm_num)
      (fun x _ => whitneyRadius_nonneg C x) (1 / 20 : ℝ)
      (fun x _ => whitneyRadius_le C x)
      (fun x hx => ⟨x, Metric.mem_closedBall_self (hr_pos x hx).le⟩)
  have hu_ball_cov : ∀ x ∈ Cᶜ, ∃ y ∈ u, x ∈ Metric.ball y (5 * r y) := by
    intro x hx
    obtain ⟨y, hyu, ⟨z, hzx, hzy⟩, hrx_le⟩ := hu_cov x hx
    refine ⟨y, hyu, ?_⟩
    rw [Metric.mem_closedBall] at hzx hzy
    rw [Metric.mem_ball]
    have hy_pos : 0 < r y := hr_pos y (hu_sub hyu)
    calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
      _ = dist z x + dist z y := by rw [dist_comm x z]
      _ ≤ r x + r y := add_le_add hzx hzy
      _ < 5 * r y := by linarith
  -- Step 2 (Claim #1): For `x ∈ Cᶜ`, the active set `S x` is finite with `card ≤ 129 ^ n`.
  let Sset : Euc n → Set u := fun x =>
    {y : u | (Metric.ball x (10 * r x) ∩ Metric.ball y.1 (10 * r y.1)).Nonempty}
  have hS_fin_card : ∀ x ∈ Cᶜ, ∃ F : Finset u,
      (∀ y : u, y ∈ F ↔ y ∈ Sset x) ∧ F.card ≤ 129 ^ n := by
    intro x hx
    have hrx : 0 < r x := hr_pos x hx
    have hball_sub : ∀ y ∈ Sset x, Metric.ball y.1 (r y.1) ⊆ Metric.ball x (43 * r x) := by
      intro y hy z hz
      obtain ⟨h1, h2⟩ := whitneyRadius_comparable_of_ball_inter hy
      obtain ⟨w, hwx, hwy⟩ := hy
      rw [Metric.mem_ball] at hz hwx hwy ⊢
      have hdxy : dist y.1 x < 10 * r x + 10 * r y.1 := by
        calc dist y.1 x ≤ dist y.1 w + dist w x := dist_triangle y.1 w x
          _ = dist w y.1 + dist w x := by rw [dist_comm y.1 w]
          _ < 10 * r y.1 + 10 * r x := add_lt_add hwy hwx
          _ = 10 * r x + 10 * r y.1 := add_comm _ _
      calc dist z x ≤ dist z y.1 + dist y.1 x := dist_triangle z y.1 x
        _ < r y.1 + (10 * r x + 10 * r y.1) := add_lt_add hz hdxy
        _ ≤ 43 * r x := by linarith
    -- Every finite subset `F ⊆ Sset x` has `F.card ≤ 129 ^ n` by volume comparison!
    have hfin_bound : ∀ F : Finset u, (∀ y ∈ F, y ∈ Sset x) → F.card ≤ 129 ^ n := by
      intro F hF
      by_cases hn0 : n = 0
      · subst hn0
        have : Subsingleton (Euc 0) := inferInstance
        have hsub : Subsingleton u := inferInstance
        exact (Fintype.card_le_one_iff_subsingleton.mpr hsub |> fun h =>
          (Finset.card_le_univ F).trans h)
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
        have hdisjF : (F : Set u).PairwiseDisjoint (fun y : u => Metric.ball y.1 (r y.1)) := by
          intro a _ b _ hab
          have hval : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
          exact (hu_disj a.2 b.2 hval).mono
            Metric.ball_subset_closedBall Metric.ball_subset_closedBall
        have hvol_unit_pos : 0 < volume (Metric.ball (0 : Euc n) 1) :=
          Metric.measure_ball_pos volume 0 zero_lt_one
        have hvol_unit_ne_top : volume (Metric.ball (0 : Euc n) 1) ≠ ⊤ :=
          measure_ball_lt_top.ne
        have hvol_ball : ∀ (c : Euc n) (ρ : ℝ), 0 ≤ ρ →
            volume (Metric.ball c ρ) =
              ENNReal.ofReal (ρ ^ n) * volume (Metric.ball (0 : Euc n) 1) := by
          intro c ρ hρ
          rw [InnerProductSpace.volume_ball, InnerProductSpace.volume_ball,
            finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul,
            ENNReal.ofReal_pow hρ]
        have hsum_le : ∑ y ∈ F, volume (Metric.ball y.1 (r y.1)) ≤
            volume (Metric.ball x (43 * r x)) := by
          rw [← measure_biUnion_finset hdisjF (fun _ _ => isOpen_ball.measurableSet)]
          exact measure_mono (iUnion₂_subset fun y hy => hball_sub y (hF y hy))
        have hlow : (F.card : ℝ≥0∞) *
            (ENNReal.ofReal ((r x / 3) ^ n) * volume (Metric.ball (0 : Euc n) 1)) ≤
            ∑ y ∈ F, volume (Metric.ball y.1 (r y.1)) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun y hy => ?_
          have h1 := (whitneyRadius_comparable_of_ball_inter (hF y hy)).1
          have hry_pos : 0 < r y.1 := hr_pos y.1 (hu_sub y.2)
          rw [hvol_ball y.1 (r y.1) hry_pos.le]
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          exact pow_le_pow_left₀ (by positivity) (by linarith) n
        have htot : (F.card : ℝ≥0∞) * ENNReal.ofReal ((r x / 3) ^ n) *
            volume (Metric.ball (0 : Euc n) 1) ≤
            ENNReal.ofReal ((43 * r x) ^ n) * volume (Metric.ball (0 : Euc n) 1) := by
          rw [mul_assoc]
          exact hlow.trans (hsum_le.trans_eq (hvol_ball x (43 * r x) (by positivity)))
        have hcancel := (ENNReal.mul_le_mul_iff_left hvol_unit_pos.ne' hvol_unit_ne_top).mp htot
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcancel
        have hrat : (43 * r x) ^ n = (129 : ℝ) ^ n * (r x / 3) ^ n := by
          rw [← mul_pow]; congr 1; ring
        rw [hrat] at hcancel
        have hle_real : (F.card : ℝ) ≤ (129 : ℝ) ^ n :=
          le_of_mul_le_mul_right hcancel (pow_pos (by positivity) n)
        exact_mod_cast hle_real
    -- Deduce `Sset x` is finite from the uniform bound on all finite subsets!
    have hS_fin : (Sset x).Finite := by
      by_contra hinf
      have hinf' : (Sset x).Infinite := hinf
      obtain ⟨F, hF_sub, hF_card⟩ := hinf'.exists_subset_card_eq (129 ^ n + 1)
      have hle := hfin_bound F (fun y hy => hF_sub hy)
      omega
    exact ⟨hS_fin.toFinset, fun y => hS_fin.mem_toFinset,
      hfin_bound hS_fin.toFinset (fun y hy => hS_fin.mem_toFinset.mp hy)⟩
  let active : Euc n → Finset u := fun x =>
    if hx : x ∈ Cᶜ then Classical.choose (hS_fin_card x hx) else ∅
  have hactive_mem : ∀ x ∈ Cᶜ, ∀ y : u, y ∈ active x ↔ y ∈ Sset x := fun x hx => by
    dsimp only [active]
    split_ifs with h
    · exact (Classical.choose_spec (hS_fin_card x h)).1
    · exact (h hx).elim
  have hactive_card : ∀ x ∈ Cᶜ, (active x).card ≤ 129 ^ n := fun x hx => by
    dsimp only [active]
    split_ifs with h
    · exact (Classical.choose_spec (hS_fin_card x h)).2
    · exact (h hx).elim
  -- Step 3: Smooth bump functions `u_j` and partition of unity `v_j = u_j / σ`.
  set b := whitneyBump n
  obtain ⟨M, hM_nn, hM_bd⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖fderiv ℝ b z‖ ≤ M := by
    have hcont : Continuous (fun z => ‖fderiv ℝ b z‖) :=
      (b.contDiff.continuous_fderiv one_ne_zero).norm
    have hsupp : HasCompactSupport (fun z => ‖fderiv ℝ b z‖) :=
      (b.hasCompactSupport.fderiv ℝ).norm
    obtain ⟨z₀, hz₀⟩ := hcont.exists_forall_ge_of_hasCompactSupport hsupp
    exact ⟨‖fderiv ℝ b z₀‖, norm_nonneg _, hz₀⟩
  let uf : u → Euc n → ℝ := fun y x => b ((r y.1)⁻¹ • (x - y.1))
  have huf_cd : ∀ y : u, ContDiff ℝ 1 (uf y) := fun y =>
    (b.contDiff (n := 1)).comp ((contDiff_id.sub contDiff_const).const_smul (r y.1)⁻¹)
  have huf_nn : ∀ y x, 0 ≤ uf y x := fun y x => b.nonneg' _
  have huf_le1 : ∀ y x, uf y x ≤ 1 := fun y x => b.le_one
  have huf_one : ∀ (y : u) {x : Euc n}, x ∈ Metric.ball y.1 (5 * r y.1) → uf y x = 1 := by
    intro y x hx
    have hry : 0 < r y.1 := hr_pos y.1 (hu_sub y.2)
    apply b.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hry.le)]
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hle : (r y.1)⁻¹ * ‖x - y.1‖ ≤ 5 := by
      rw [inv_mul_le_iff₀ hry]; linarith
    simpa [b, whitneyBump] using hle
  have huf_zero : ∀ (y : u) {x : Euc n}, x ∉ Metric.ball y.1 (10 * r y.1) → uf y x = 0 := by
    intro y x hx
    have hry : 0 < r y.1 := hr_pos y.1 (hu_sub y.2)
    apply b.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hry.le)]
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
    have hge : 10 ≤ (r y.1)⁻¹ * ‖x - y.1‖ := by
      rw [le_inv_mul_iff₀ hry]; linarith
    simpa [b, whitneyBump] using hge
  have huf_fderiv_bd : ∀ (y : u) (x : Euc n), ‖fderiv ℝ (uf y) x‖ ≤ M / r y.1 := by
    intro y x
    have hry : 0 < r y.1 := hr_pos y.1 (hu_sub y.2)
    have h1 := ((b.contDiff (n := 1)).differentiable one_ne_zero
      ((r y.1)⁻¹ • (x - y.1))).hasFDerivAt
    have h2 : HasFDerivAt (fun z : Euc n => (r y.1)⁻¹ • (z - y.1))
        ((r y.1)⁻¹ • ContinuousLinearMap.id ℝ (Euc n)) x :=
      ((hasFDerivAt_id x).sub_const y.1).const_smul (r y.1)⁻¹
    have h3 := HasFDerivAt.comp x h1 h2
    have hfd : fderiv ℝ (uf y) x = (r y.1)⁻¹ • fderiv ℝ b ((r y.1)⁻¹ • (x - y.1)) := by
      rw [show uf y = (b : Euc n → ℝ) ∘ (fun z => (r y.1)⁻¹ • (z - y.1)) from rfl, h3.fderiv]
      ext v; simp
    rw [hfd, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hry.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hM_bd _) (inv_nonneg.mpr hry.le)
  have huf_zero_notActive : ∀ x ∈ Cᶜ, ∀ y : u, y ∉ active x →
      ∀ z ∈ Metric.ball x (10 * r x), uf y z = 0 := by
    intro x hx y hy z hz
    apply huf_zero
    intro hzy
    exact hy ((hactive_mem x hx y).mpr ⟨z, hz, hzy⟩)
  -- Define `σ(x) = ∑ y ∈ active x, uf y x` on `Cᶜ` (0 on `C`), and `v y x = uf y x / σ x`.
  let σ : Euc n → ℝ := fun x => ∑ y ∈ active x, uf y x
  have hσ_local : ∀ x ∈ Cᶜ, ∀ z ∈ Metric.ball x (10 * r x) ∩ Cᶜ,
      σ z = ∑ y ∈ active x, uf y z := by
    intro x hx z ⟨hz_ball, hz_compl⟩
    dsimp only [σ]
    refine Finset.sum_subset_zero_on_sdiff (s₁ := active z ∩ active x) (s₂ := active z)
      Finset.inter_subset_left ?_ (fun _ _ => rfl) |>.symm.trans ?_
    · intro y hy
      rw [Finset.mem_sdiff] at hy
      exact huf_zero_notActive x hx y (fun h => hy.2 (Finset.mem_inter.mpr ⟨hy.1, h⟩)) z hz_ball
    · refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right ?_ (fun _ _ => rfl)
      intro y hy
      rw [Finset.mem_sdiff] at hy
      have hy_notz : y ∉ active z := fun h => hy.2 (Finset.mem_inter.mpr ⟨h, hy.1⟩)
      exact huf_zero_notActive z hz_compl y hy_notz z
        (Metric.mem_ball_self (by linarith [hr_pos z hz_compl]))
  have hσ_ge1 : ∀ x ∈ Cᶜ, 1 ≤ σ x := by
    intro x hx
    obtain ⟨y, hyu, hxy⟩ := hu_ball_cov x hx
    have hy_act : (⟨y, hyu⟩ : u) ∈ active x := by
      rw [hactive_mem x hx]
      refine ⟨x, Metric.mem_ball_self (by linarith [hr_pos x hx]), ?_⟩
      exact Metric.ball_subset_ball (by linarith [hr_pos y (hu_sub hyu)]) hxy
    calc (1 : ℝ) = uf ⟨y, hyu⟩ x := (huf_one ⟨y, hyu⟩ hxy).symm
      _ ≤ ∑ j ∈ active x, uf j x :=
          Finset.single_le_sum (fun j _ => huf_nn j x) hy_act
  have hσ_cd : ContDiffOn ℝ 1 σ Cᶜ := by
    intro x hx
    have hopen : IsOpen (Metric.ball x (10 * r x) ∩ Cᶜ) := isOpen_ball.inter hC.isOpen_compl
    have hmem : Metric.ball x (10 * r x) ∩ Cᶜ ∈ 𝓝 x :=
      hopen.mem_nhds ⟨Metric.mem_ball_self (by linarith [hr_pos x hx]), hx⟩
    have hsum_cd : ContDiff ℝ 1 (fun z => ∑ y ∈ active x, uf y z) :=
      ContDiff.sum fun y _ => huf_cd y
    exact ((hsum_cd.contDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem (hσ_local x hx))).contDiffWithinAt)
  have hσ_fderiv : ∀ x ∈ Cᶜ, fderiv ℝ σ x = ∑ y ∈ active x, fderiv ℝ (uf y) x := by
    intro x hx
    have hopen : IsOpen (Metric.ball x (10 * r x) ∩ Cᶜ) := isOpen_ball.inter hC.isOpen_compl
    have hmem : Metric.ball x (10 * r x) ∩ Cᶜ ∈ 𝓝 x :=
      hopen.mem_nhds ⟨Metric.mem_ball_self (by linarith [hr_pos x hx]), hx⟩
    have heq : σ =ᶠ[𝓝 x] fun z => ∑ y ∈ active x, uf y z :=
      Filter.eventually_of_mem hmem (hσ_local x hx)
    rw [heq.fderiv_eq, fderiv_fun_sum fun y _ => (huf_cd y).differentiable one_ne_zero x]
  have hσ_fderiv_bd : ∀ x ∈ Cᶜ, ‖fderiv ℝ σ x‖ ≤ (129 ^ n : ℝ) * (3 * M) / r x := by
    intro x hx
    rw [hσ_fderiv x hx]
    have hrx : 0 < r x := hr_pos x hx
    calc ‖∑ y ∈ active x, fderiv ℝ (uf y) x‖
        ≤ ∑ y ∈ active x, ‖fderiv ℝ (uf y) x‖ := norm_sum_le _ _
      _ ≤ ∑ _y ∈ active x, (3 * M / r x) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hcomp := (whitneyRadius_comparable_of_ball_inter ((hactive_mem x hx y).mp hy)).1
          have hry : 0 < r y.1 := hr_pos y.1 (hu_sub y.2)
          calc ‖fderiv ℝ (uf y) x‖ ≤ M / r y.1 := huf_fderiv_bd y x
            _ ≤ 3 * M / r x := by
                rw [div_le_div_iff₀ hry hrx]
                nlinarith
      _ = ((active x).card : ℝ) * (3 * M / r x) := by simp
      _ ≤ (129 ^ n : ℝ) * (3 * M / r x) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hactive_card x hx
      _ = (129 ^ n : ℝ) * (3 * M) / r x := by ring
  let vf : u → Euc n → ℝ := fun y x => uf y x / σ x
  have hvf_cd : ∀ y : u, ContDiffOn ℝ 1 (vf y) Cᶜ := fun y =>
    (huf_cd y).contDiffOn.div hσ_cd fun x hx => (lt_of_lt_of_le zero_lt_one (hσ_ge1 x hx)).ne'
  have hvf_zero_notActive : ∀ x ∈ Cᶜ, ∀ y : u, y ∉ active x →
      ∀ z ∈ Metric.ball x (10 * r x), vf y z = 0 := by
    intro x hx y hy z hz
    simp [vf, huf_zero_notActive x hx y hy z hz]
  have hvf_sum_one : ∀ x ∈ Cᶜ, ∀ z ∈ Metric.ball x (10 * r x) ∩ Cᶜ,
      ∑ y ∈ active x, vf y z = 1 := by
    intro x hx z hz
    simp only [vf, ← Finset.sum_div, ← hσ_local x hx z hz]
    exact div_self (lt_of_lt_of_le zero_lt_one (hσ_ge1 z hz.2)).ne'
  have hvf_sum_fderiv : ∀ x ∈ Cᶜ, ∑ y ∈ active x, fderiv ℝ (vf y) x = 0 := by
    intro x hx
    have hopen : IsOpen (Metric.ball x (10 * r x) ∩ Cᶜ) := isOpen_ball.inter hC.isOpen_compl
    have hmem : Metric.ball x (10 * r x) ∩ Cᶜ ∈ 𝓝 x :=
      hopen.mem_nhds ⟨Metric.mem_ball_self (by linarith [hr_pos x hx]), hx⟩
    have hdiff : ∀ y ∈ active x, DifferentiableAt ℝ (vf y) x := fun y _ =>
      ((hvf_cd y).differentiableOn one_ne_zero).differentiableAt (hC.isOpen_compl.mem_nhds hx)
    rw [← fderiv_fun_sum hdiff]
    have heq : (fun z => ∑ y ∈ active x, vf y z) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem hmem (hvf_sum_one x hx)
    rw [heq.fderiv_eq]
    exact fderiv_const_apply (1 : ℝ)
  have hvf_fderiv_bd : ∀ x ∈ Cᶜ, ∀ y : u,
      ‖fderiv ℝ (vf y) x‖ ≤ (3 * M + (129 ^ n : ℝ) * (3 * M)) / r x := by
    intro x hx y
    have hrx : 0 < r x := hr_pos x hx
    by_cases hy : y ∈ active x
    · have hσx : 1 ≤ σ x := hσ_ge1 x hx
      have hσ_ne : σ x ≠ 0 := (lt_of_lt_of_le zero_lt_one hσx).ne'
      have hd_u : HasFDerivAt (uf y) (fderiv ℝ (uf y) x) x :=
        ((huf_cd y).differentiable one_ne_zero x).hasFDerivAt
      have hd_σ : HasFDerivAt σ (fderiv ℝ σ x) x :=
        ((hσ_cd.differentiableOn one_ne_zero).differentiableAt
          (hC.isOpen_compl.mem_nhds hx)).hasFDerivAt
      have hd_inv : HasFDerivAt (fun z => (σ z)⁻¹) ((-(σ x ^ 2)⁻¹) • fderiv ℝ σ x) x :=
        (hasDerivAt_inv hσ_ne).comp_hasFDerivAt x hd_σ
      have hquot := hd_u.mul hd_inv
      have hfd_eq : fderiv ℝ (vf y) x =
          (σ x)⁻¹ • fderiv ℝ (uf y) x - (uf y x / (σ x) ^ 2) • fderiv ℝ σ x := by
        rw [show vf y = (fun z => uf y z) * (fun z => (σ z)⁻¹) by
          ext z; exact div_eq_mul_inv _ _, hquot.fderiv]
        ext v
        simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]
        field_simp
        ring
      rw [hfd_eq]
      have hcomp := (whitneyRadius_comparable_of_ball_inter ((hactive_mem x hx y).mp hy)).1
      have hry : 0 < r y.1 := hr_pos y.1 (hu_sub y.2)
      have h1 : ‖(σ x)⁻¹ • fderiv ℝ (uf y) x‖ ≤ 3 * M / r x := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
        calc (σ x)⁻¹ * ‖fderiv ℝ (uf y) x‖
            ≤ 1 * (M / r y.1) :=
              mul_le_mul (inv_le_one_of_one_le₀ hσx) (huf_fderiv_bd y x) (norm_nonneg _) zero_le_one
          _ = M / r y.1 := one_mul _
          _ ≤ 3 * M / r x := by rw [div_le_div_iff₀ hry hrx]; nlinarith
      have h2 : ‖(uf y x / (σ x) ^ 2) • fderiv ℝ σ x‖ ≤ (129 ^ n : ℝ) * (3 * M) / r x := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (huf_nn y x) (sq_nonneg _))]
        have hcoef : uf y x / (σ x) ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_ne_zero hσ_ne)]
          have : (1 : ℝ) ≤ (σ x) ^ 2 := by nlinarith
          linarith [huf_le1 y x]
        calc (uf y x / (σ x) ^ 2) * ‖fderiv ℝ σ x‖
            ≤ 1 * ((129 ^ n : ℝ) * (3 * M) / r x) :=
              mul_le_mul hcoef (hσ_fderiv_bd x hx) (norm_nonneg _) zero_le_one
          _ = (129 ^ n : ℝ) * (3 * M) / r x := one_mul _
      calc ‖(σ x)⁻¹ • fderiv ℝ (uf y) x - (uf y x / (σ x) ^ 2) • fderiv ℝ σ x‖
          ≤ ‖(σ x)⁻¹ • fderiv ℝ (uf y) x‖ + ‖(uf y x / (σ x) ^ 2) • fderiv ℝ σ x‖ :=
            norm_sub_le _ _
        _ ≤ 3 * M / r x + (129 ^ n : ℝ) * (3 * M) / r x := add_le_add h1 h2
        _ = (3 * M + (129 ^ n : ℝ) * (3 * M)) / r x := by rw [add_div]
    · have heq : vf y =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith)))
          (hvf_zero_notActive x hx y hy)
      rw [heq.fderiv_eq, fderiv_const_apply (0 : ℝ), norm_zero]
      positivity
  exact ⟨{
    index := u
    center := fun y => y.1
    center_mem := fun y => hu_sub y.2
    v := vf
    v_nonneg := fun y x => div_nonneg (huf_nn y x) (Finset.sum_nonneg fun j _ => huf_nn j x)
    active := active
    active_card_le := hactive_card
    active_rad_le := fun x hx y hy =>
      (whitneyRadius_comparable_of_ball_inter ((hactive_mem x hx y).mp hy)).2
    active_rad_ge := fun x hx y hy =>
      (whitneyRadius_comparable_of_ball_inter ((hactive_mem x hx y).mp hy)).1
    active_ball_inter := fun x hx y hy => (hactive_mem x hx y).mp hy
    v_zero_of_notMem_active := hvf_zero_notActive
    sum_active_eq_one := hvf_sum_one
    v_contDiffOn := hvf_cd
    sum_fderiv_active_eq_zero := hvf_sum_fderiv
    const_fderiv := 3 * M + (129 ^ n : ℝ) * (3 * M)
    const_fderiv_nonneg := by positivity
    norm_fderiv_le := hvf_fderiv_bd }⟩

end

end AnalysisBase.GeometricMeasure
