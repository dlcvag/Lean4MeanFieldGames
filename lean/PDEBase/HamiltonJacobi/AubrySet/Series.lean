/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AubrySet
import PDEBase.HamiltonJacobi.AubrySet.Strict

/-!
# Series of periodic subsolutions

The analytic part of the proof of Proposition 7.38 of Hung V. Tran, *Hamilton–Jacobi Equations:
Theory and Applications* (`chapter-weakkam.tex`, lines 1662–1690): for a sequence `ψ i` of
Lipschitz periodic subsolutions vanishing at `0`, the series `w = ∑ 2^{-(i+1)} ψ i` is a
Lipschitz periodic function, and the normalized partial sums `W N` converge to it uniformly.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The geometric weights `2^{-(i+1)}` of the series. -/
def aubryWeight (i : ℕ) : ℝ := (1 / 2) ^ (i + 1)

lemma aubryWeight_pos (i : ℕ) : 0 < aubryWeight i := by
  unfold aubryWeight
  positivity

lemma summable_aubryWeight : Summable aubryWeight := by
  have := summable_geometric_two.mul_left (1 / 2)
  refine this.congr fun i => ?_
  unfold aubryWeight
  ring

lemma tsum_aubryWeight_add (N : ℕ) : ∑' k, aubryWeight (k + N) = (1 / 2) ^ N := by
  have h : ∀ k, aubryWeight (k + N) = (1 / 2) ^ (N + 1) * (1 / 2) ^ k := fun k => by
    unfold aubryWeight
    ring
  simp only [h]
  rw [tsum_mul_left, tsum_geometric_two]
  ring

lemma tsum_aubryWeight : ∑' i, aubryWeight i = 1 := by
  have := tsum_aubryWeight_add 0
  simpa [aubryWeight] using this

/-- The partial sums of the weights: `∑_{i<N} 2^{-(i+1)} = 1 - 2^{-N}`. -/
lemma sum_range_aubryWeight (N : ℕ) : ∑ i ∈ Finset.range N, aubryWeight i = 1 - (1 / 2) ^ N := by
  have h := summable_aubryWeight.sum_add_tsum_nat_add N
  rw [tsum_aubryWeight_add N, tsum_aubryWeight] at h
  linarith

/-- A uniform bound for a family of normalized periodic subsolutions. -/
theorem exists_bound_of_normalized {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {c : ℝ} {ψ : ℕ → Eu n → ℝ}
    (hψ : ∀ i, ψ i ∈ periodicLipschitzSubsolutions H c) (h0 : ∀ i, ψ i 0 = 0) :
    ∃ B : ℝ, ∀ i z, |ψ i z| ≤ B := by
  obtain ⟨L, hL⟩ := periodicLipschitzSubsolutions_lipschitzWith hH c
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (isCompact_cellCube n).isBounded
  refine ⟨L * R, fun i z => ?_⟩
  obtain ⟨k, hk⟩ := exists_cellCube_shift z
  have hper : ψ i z = ψ i (z - latticeVec k) := by
    have := (hψ i).2.1 k (z - latticeVec k)
    rw [sub_add_cancel] at this
    exact this
  rw [hper]
  have h1 := lipschitzWith_iff_dist_le_mul.mp (hL _ (hψ i)) (z - latticeVec k) 0
  rw [h0 i, Real.dist_eq, sub_zero, dist_zero_right] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (hR _ hk) L.coe_nonneg)

/-- The sum of the series. -/
def aubrySeries {n : ℕ} (ψ : ℕ → Eu n → ℝ) (z : Eu n) : ℝ := ∑' i, aubryWeight i * ψ i z

/-- The normalized partial sums `W N = (∑_{i<N} 2^{-(i+1)} ψ i) / (1 - 2^{-N})`. -/
def aubryPartial {n : ℕ} (ψ : ℕ → Eu n → ℝ) (N : ℕ) (z : Eu n) : ℝ :=
  ∑ i ∈ Finset.range N, (aubryWeight i / (1 - (1 / 2) ^ N)) * ψ i z

lemma summable_aubryWeight_mul {n : ℕ} {ψ : ℕ → Eu n → ℝ} {B : ℝ} (hB : ∀ i z, |ψ i z| ≤ B)
    (z : Eu n) : Summable fun i => aubryWeight i * ψ i z := by
  refine Summable.of_norm_bounded (summable_aubryWeight.mul_right B) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (aubryWeight_pos i)]
  exact mul_le_mul_of_nonneg_left (hB i z) (aubryWeight_pos i).le

/-- The series is Lipschitz and periodic. -/
theorem aubrySeries_lipschitz {n : ℕ} {ψ : ℕ → Eu n → ℝ} {B : ℝ} (hB : ∀ i z, |ψ i z| ≤ B)
    {L : ℝ≥0} (hL : ∀ i, LipschitzWith L (ψ i)) : LipschitzWith L (aubrySeries ψ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hx := summable_aubryWeight_mul hB x
  have hy := summable_aubryWeight_mul hB y
  have hd : aubrySeries ψ x - aubrySeries ψ y = ∑' i, aubryWeight i * (ψ i x - ψ i y) := by
    unfold aubrySeries
    rw [← hx.tsum_sub hy]
    exact tsum_congr fun i => by ring
  rw [Real.dist_eq, hd]
  have hs : Summable fun i => aubryWeight i * ((L : ℝ) * dist x y) :=
    summable_aubryWeight.mul_right _
  have hs' : Summable fun i => aubryWeight i * (ψ i x - ψ i y) := by
    simpa [mul_sub] using hx.sub hy
  calc |∑' i, aubryWeight i * (ψ i x - ψ i y)|
      ≤ ∑' i, |aubryWeight i * (ψ i x - ψ i y)| := by
        have := norm_tsum_le_tsum_norm hs'.norm
        simpa [Real.norm_eq_abs] using this
    _ ≤ ∑' i, aubryWeight i * ((L : ℝ) * dist x y) := by
        refine Summable.tsum_le_tsum (fun i => ?_) hs'.norm hs
        rw [abs_mul, abs_of_pos (aubryWeight_pos i)]
        refine mul_le_mul_of_nonneg_left ?_ (aubryWeight_pos i).le
        have := lipschitzWith_iff_dist_le_mul.mp (hL i) x y
        rwa [Real.dist_eq] at this
    _ = (L : ℝ) * dist x y := by rw [tsum_mul_right, tsum_aubryWeight, one_mul]

/-- The series is periodic. -/
theorem aubrySeries_isPeriodic {n : ℕ} {ψ : ℕ → Eu n → ℝ} (hψ : ∀ i, IsPeriodic (ψ i)) :
    IsPeriodic (aubrySeries ψ) := by
  intro k z
  unfold aubrySeries
  exact tsum_congr fun i => by rw [hψ i k z]

/-- The normalized partial sums converge uniformly to the series, at the rate `2 B 2^{-N}`. -/
theorem abs_aubrySeries_sub_aubryPartial_le {n : ℕ} {ψ : ℕ → Eu n → ℝ} {B : ℝ}
    (hB : ∀ i z, |ψ i z| ≤ B) {N : ℕ} (hN : 1 ≤ N) (z : Eu n) :
    |aubrySeries ψ z - aubryPartial ψ N z| ≤ 2 * B * (1 / 2) ^ N := by
  have hs := summable_aubryWeight_mul hB z
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 z)
  set q : ℝ := (1 / 2) ^ N with hq
  have hq_pos : 0 < q := by positivity
  have hq_lt : q < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hsN : ∑ i ∈ Finset.range N, aubryWeight i = 1 - q := sum_range_aubryWeight N
  have hpos : 0 < 1 - q := by linarith
  -- the partial sums
  have hsplit := hs.sum_add_tsum_nat_add N
  set P : ℝ := ∑ i ∈ Finset.range N, aubryWeight i * ψ i z with hP
  set T : ℝ := ∑' k, aubryWeight (k + N) * ψ (k + N) z with hT
  have hW : aubryPartial ψ N z = P / (1 - q) := by
    unfold aubryPartial
    rw [hP, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hT_le : |T| ≤ B * q := by
    have h1 : Summable fun k => aubryWeight (k + N) * ψ (k + N) z :=
      (summable_nat_add_iff N).2 hs
    have h2 : Summable fun k => aubryWeight (k + N) := (summable_nat_add_iff N).2
      summable_aubryWeight
    have := norm_tsum_le_tsum_norm h1.norm
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    calc ∑' k, ‖aubryWeight (k + N) * ψ (k + N) z‖ ≤ ∑' k, aubryWeight (k + N) * B := by
          refine Summable.tsum_le_tsum (fun k => ?_) h1.norm (h2.mul_right B)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (aubryWeight_pos _)]
          exact mul_le_mul_of_nonneg_left (hB _ z) (aubryWeight_pos _).le
      _ = B * q := by rw [tsum_mul_right, tsum_aubryWeight_add N, mul_comm]
  have hP_le : |P| ≤ B * (1 - q) := by
    calc |P| ≤ ∑ i ∈ Finset.range N, |aubryWeight i * ψ i z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range N, aubryWeight i * B := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_pos (aubryWeight_pos i)]
          exact mul_le_mul_of_nonneg_left (hB i z) (aubryWeight_pos i).le
      _ = B * (1 - q) := by rw [← Finset.sum_mul, hsN, mul_comm]
  have hser : aubrySeries ψ z = P + T := by
    unfold aubrySeries
    rw [← hsplit]
  rw [hW, hser]
  have e : P + T - P / (1 - q) = T - q * (P / (1 - q)) := by
    field_simp
    ring
  rw [e]
  have h3 : |P / (1 - q)| ≤ B := by
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    linarith
  calc |T - q * (P / (1 - q))| ≤ |T| + |q * (P / (1 - q))| := abs_sub _ _
    _ ≤ B * q + q * B := by
        rw [abs_mul, abs_of_pos hq_pos]
        have := mul_le_mul_of_nonneg_left h3 hq_pos.le
        linarith
    _ = 2 * B * q := by ring

end PDEBase.HamiltonJacobi

end
