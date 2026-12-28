/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.LocalSubsolutionEstimates.HeatBallStageA
import PDEBase.Parabolic.LocalSubsolutionEstimates.HeatBallStageB

/-!
# The heat-ball measure step

A nonnegative supersolution of the heat equation on the unit ball, which is at least `a₀` on a
set filling half of `ball 0 (1 / 32)` at time `t₀`, is at least `heatBallConst n * a₀` on
`closedBall 0 (1 / 4)` at every time in `[t₀ + u / 2, t₀ + u]`, where `u = (15 / 16)² / (2 n)`.
Two steps: `stage_A` spreads the lower bound from the small set to `closedBall 0 (1 / 2)` by
comparison with the heat flow of a bump, and `stage_B` keeps it on `closedBall 0 (1 / 4)` by
comparison with a decaying paraboloid.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace Laplacian

noncomputable section

namespace PDEBase.Parabolic.LocalSubsolutionEstimates

/-- The unit-radius parabolic time step `(15 / 16)² / (2 n)`. -/
def unitHeatStep (n : ℕ) : ℝ :=
  (15 / 16 : ℝ) ^ 2 / (2 * (n : ℝ))

lemma unitHeatStep_pos {n : ℕ} (hn : 0 < n) : 0 < unitHeatStep n := by
  unfold unitHeatStep
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  positivity

/-- The constant of the heat-ball measure step, at most `1`. -/
def heatBallConst (n : ℕ) : ℝ :=
  min 1 (stageAConst n * (Real.exp (-stageBRate n * unitHeatStep n) * (9 / 16)))

lemma heatBallConst_pos {n : ℕ} (hn : 0 < n) : 0 < heatBallConst n := by
  unfold heatBallConst
  exact lt_min one_pos (mul_pos (stageAConst_pos hn) (mul_pos (Real.exp_pos _) (by norm_num)))

lemma heatBallConst_le_one (n : ℕ) : heatBallConst n ≤ 1 := min_le_left _ _

/-- **The heat-ball measure step.** -/
theorem heat_ball_step {n : ℕ} (hn : 0 < n) {t₀ a₀ : ℝ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (ha₀ : 0 < a₀) (hE : MeasurableSet E) (hEsub : E ⊆ ball 0 (1 / 32))
    (hvol : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 32)) ≤ 2 * volume E)
    {W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn (Function.uncurry W)
      (Icc t₀ (t₀ + unitHeatStep n) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hnn : ∀ t ∈ Icc t₀ (t₀ + unitHeatStep n),
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ W t y)
    (hreg : ∀ t ∈ Ioo t₀ (t₀ + unitHeatStep n), ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      DifferentiableAt ℝ (fun σ ↦ W σ y) t ∧ ContDiffAt ℝ 2 (W t) y ∧
        0 ≤ deriv (fun σ ↦ W σ y) t - Laplacian.laplacian (W t) y)
    (hinit : ∀ y ∈ E, a₀ ≤ W t₀ y) :
    ∀ t ∈ Icc (t₀ + unitHeatStep n / 2) (t₀ + unitHeatStep n),
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4), heatBallConst n * a₀ ≤ W t x := by
  set u := unitHeatStep n with hu
  set s := stageATime n with hs_def
  have hs : 0 < s := stageATime_pos hn
  have hsu : s ≤ u / 2 := stageATime_le_unit hn
  have hu0 : 0 < u := unitHeatStep_pos hn
  have hsub : Icc t₀ (t₀ + s) ⊆ Icc t₀ (t₀ + u) := Icc_subset_Icc_right (by linarith)
  have hsubo : Ioo t₀ (t₀ + s) ⊆ Ioo t₀ (t₀ + u) := Ioo_subset_Ioo_right (by linarith)
  have hA := stage_A hn hE hEsub hvol (hcont.mono (prod_mono hsub Subset.rfl))
    (fun t ht ↦ hnn t (hsub ht)) (fun t ht ↦ hreg t (hsubo ht)) hinit
  set b := stageAConst n * a₀ with hb
  have hb0 : 0 ≤ b := (mul_pos (stageAConst_pos hn) ha₀).le
  have hsubB : Icc (t₀ + s) (t₀ + u) ⊆ Icc t₀ (t₀ + u) := Icc_subset_Icc_left (by linarith)
  have hsuboB : Ioo (t₀ + s) (t₀ + u) ⊆ Ioo t₀ (t₀ + u) := Ioo_subset_Ioo_left (by linarith)
  have hballsub : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := closedBall_subset_closedBall (by norm_num)
  have hballsubo : ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ⊆
      ball (0 : EuclideanSpace ℝ (Fin n)) 1 := ball_subset_ball (by norm_num)
  have hB := stage_B (T₁ := t₀ + s) (T₂ := t₀ + u) (b := b) (by linarith) hb0
    (hcont.mono (prod_mono hsubB hballsub))
    (fun t ht y hy ↦ hnn t (hsubB ht) y (hballsub hy))
    (fun t ht y hy ↦ hreg t (hsuboB ht) y (hballsubo hy))
    (fun y hy ↦ hA y hy)
  intro t ht x hx
  have ht' : t ∈ Icc (t₀ + s) (t₀ + u) := ⟨by linarith [ht.1], ht.2⟩
  have h1 := hB t ht' x hx
  have hexp : Real.exp (-stageBRate n * u) ≤ Real.exp (-stageBRate n * (t₀ + u - (t₀ + s))) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ stageBRate n := by unfold stageBRate; positivity
    nlinarith
  have hc : heatBallConst n ≤ stageAConst n * (Real.exp (-stageBRate n * u) * (9 / 16)) :=
    min_le_right _ _
  calc heatBallConst n * a₀ ≤ stageAConst n * (Real.exp (-stageBRate n * u) * (9 / 16)) * a₀ :=
        mul_le_mul_of_nonneg_right hc ha₀.le
    _ = b * (Real.exp (-stageBRate n * u) * (9 / 16)) := by rw [hb]; ring
    _ ≤ b * (Real.exp (-stageBRate n * (t₀ + u - (t₀ + s))) * (9 / 16)) :=
        mul_le_mul_of_nonneg_left (by gcongr) hb0
    _ ≤ W t x := h1

end PDEBase.Parabolic.LocalSubsolutionEstimates

end
