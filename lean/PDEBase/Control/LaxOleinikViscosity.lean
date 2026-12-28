/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.LaxOleinikSemigroup
import PDEBase.Control.MinimizerRegularity
import PDEBase.Control.CauchyValue
import PDEBase.Control.AubryLagrangianHamiltonian
import PDEBase.HamiltonJacobi.CauchyValueViscosity
import PDEBase.HamiltonJacobi.LagrangianOfHamiltonian
import PDEBase.HamiltonJacobi.CellProblem
import PDEBase.HamiltonJacobi.ViscosityOpen

/-!
# Viscosity solution property of Lax–Oleinik

For a periodic Tonelli Lagrangian `L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ`
(`IsPeriodicTonelli L θ`), we show that `laxOleinikSemigroup L · u₀` solves the Cauchy problem
`u_t + H(x, Du) = 0`, `u(·, 0) = u₀`, with `H = hamOfTonelli L`, in the viscosity sense on
`(0, ∞) × ℝⁿ` for continuous `ℤⁿ`-periodic `u₀`. The facts about `H` that this uses (convexity,
`lagrangianOfHamiltonian H = L`, superlinearity, `IsPeriodicCoerciveHamiltonian H`) are in
`PDEBase.Control.AubryLagrangianHamiltonian`.

Follows Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, `chapter-weakkam.tex`
(lines 24–31 and 148–168) and Theorem 2.25 (`chapter2-HJ.tex`, lines 816–820), keeping
`IsPeriodicTonelli L θ` as the standing hypothesis.

## Main results

* `PDEBase.Control.laxOleinikSemigroup_isViscositySolution`: `laxOleinikSemigroup L · u₀` is a
  viscosity solution of `u_t + hamOfTonelli L x (Du) = 0` on `(0, ∞) × ℝⁿ`, continuous and
  bounded on strips `[0, T] × ℝⁿ`, with initial datum `u₀`.
-/

open MeasureTheory Filter Set Topology Metric
open PDEBase.HamiltonJacobi

noncomputable section

namespace PDEBase.Control

private lemma laxOleinikSemigroup_bounded_on_strip {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_per : AnalysisBase.Domains.IsPeriodic u₀) (T : ℝ) :
    ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin n),
      |laxOleinikSemigroup L t u₀ x| ≤ M := by
  obtain ⟨Kq, _, hKq⟩ := hL.quadratic_bounds
  obtain ⟨Klb, hKlb_pos, hKlb⟩ := hL.lower_bound
  obtain ⟨M₀, hM₀⟩ := exists_bound_of_periodic hu₀_cont hu₀_per
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  have hu₀_abs : ∀ z, |u₀ z| ≤ M₀ := fun z => by simpa [Real.norm_eq_abs] using hM₀ z
  refine ⟨max T 0 * max Klb Kq + M₀, fun t ht x => ?_⟩
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ max T 0 := ht.2.trans (le_max_left T 0)
  have hup : laxOleinikSemigroup L t u₀ x ≤ max T 0 * max Klb Kq + M₀ := by
    have hle := cauchyValue_le_action hKlb (fun z => (abs_le.mp (hu₀_abs z)).1) ht0
      (cauchyAdmissible_zero L x t)
    have hL0 : ∫ τ in (0 : ℝ)..t, L (path x t 0 τ) ((0 : ℝ → EuclideanSpace ℝ (Fin n)) τ) ≤
        max T 0 * Kq := by
      have hbound : ∀ τ ∈ Set.uIcc 0 t, L (path x t 0 τ) 0 ≤ Kq := fun τ _ => by
        have h := (hKq (path x t 0 τ) 0).2
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_add] at h
        exact h
      have hmono := intervalIntegral.integral_mono_on ht0 (cauchyAdmissible_zero L x t).2
        intervalIntegrable_const fun τ hτ => hbound τ (Set.uIcc_of_le ht0 ▸ hτ)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hKq_nn : 0 ≤ Kq := by
        have h := (hKq 0 0).2
        have h' : θ⁻¹ * 0 ^ 2 + Kq = Kq := by ring
        nlinarith [hKlb 0 0]
      calc ∫ τ in (0 : ℝ)..t, L (path x t 0 τ) 0
          ≤ (t - 0) * Kq := hmono
        _ = t * Kq := by ring
        _ ≤ max T 0 * Kq := mul_le_mul_of_nonneg_right htT hKq_nn
    have hu0_le : u₀ (path x t 0 0) ≤ M₀ := (abs_le.mp (hu₀_abs _)).2
    have hKmax : max T 0 * Kq ≤ max T 0 * max Klb Kq :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (le_max_right T 0)
    change cauchyValue L u₀ x t ≤ _
    unfold cauchyAction at hle
    simp only [Pi.zero_apply] at hle hL0
    linarith
  have hlo : -(max T 0 * max Klb Kq + M₀) ≤ laxOleinikSemigroup L t u₀ x := by
    change -(max T 0 * max Klb Kq + M₀) ≤ cauchyValue L u₀ x t
    refine le_csInf ⟨cauchyAction L u₀ x t 0, 0, cauchyAdmissible_zero L x t, rfl⟩ ?_
    rintro r ⟨ω, hω, rfl⟩
    unfold cauchyAction
    have hint : (-Klb) * t ≤ ∫ τ in (0 : ℝ)..t, L (path x t ω τ) (ω τ) := by
      have h := intervalIntegral.integral_mono_on ht0 intervalIntegrable_const hω.2
        fun τ _ => hKlb (path x t ω τ) (ω τ)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
    have hu_lb : -M₀ ≤ u₀ (path x t ω 0) := (abs_le.mp (hu₀_abs _)).1
    have hKt : -Klb * t ≥ -(max T 0 * max Klb Kq) := by
      have : Klb * t ≤ max Klb Kq * max T 0 :=
        mul_le_mul (le_max_left Klb Kq) htT ht0 (le_trans hKlb_pos.le (le_max_left Klb Kq))
      linarith
    linarith
  exact abs_le.mpr ⟨hlo, hup⟩

/-- **The Lax–Oleinik semigroup solves the Cauchy problem** (Tran, `chapter-weakkam.tex`,
lines 148–168, via Theorem 2.25, `chapter2-HJ.tex`, lines 816–820). Under `IsPeriodicTonelli L θ`,
for continuous `ℤⁿ`-periodic `u₀`, `(t, x) ↦ laxOleinikSemigroup L t u₀ x` is a viscosity
solution of `∂_t u + hamOfTonelli L x (Du) = 0` on `(0, ∞) × ℝⁿ`, equals `u₀` at `t = 0`, and
is continuous and bounded on every strip `[0, T] × ℝⁿ`. -/
theorem laxOleinikSemigroup_isViscositySolution {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_per : AnalysisBase.Domains.IsPeriodic u₀) :
    PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi (0 : ℝ))
        (fun _ x D => hamOfTonelli L x
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D))
        (fun p => laxOleinikSemigroup L p.1 u₀ p.2) ∧
      (∀ x, laxOleinikSemigroup L 0 u₀ x = u₀ x) ∧
      (∀ T : ℝ, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        laxOleinikSemigroup L p.1 u₀ p.2) (Set.Icc 0 T ×ˢ Set.univ)) ∧
      (∀ T : ℝ, Bornology.IsBounded ((fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        laxOleinikSemigroup L p.1 u₀ p.2) '' (Set.Icc 0 T ×ˢ Set.univ))) := by
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  have hH_bdd : ∀ R > 0, ∃ M, ∀ x p : EuclideanSpace ℝ (Fin n), ‖p‖ < R →
      |hamOfTonelli L x p| ≤ M := fun R _ => by
    obtain ⟨B, hB⟩ := bounded_of_periodic_fst hH R
    exact ⟨B, fun x p hp => hB x p hp.le⟩
  obtain ⟨M₀, hM₀⟩ := exists_bound_of_periodic hu₀_cont hu₀_per
  have hu₀_bdd : ∃ M : ℝ, ∀ z, |u₀ z| ≤ M := ⟨M₀, fun z => by
    simpa [Real.norm_eq_abs] using hM₀ z⟩
  have hvisc := cauchyValue_isViscositySolution hH_bdd (fun R _ => hH.uniformContinuousOn_ball R)
    (convexOn_hamOfTonelli hL) (hamOfTonelli_superlinear hL) hu₀_bdd
  have hL_eq : lagrangianOfHamiltonian (hamOfTonelli L) = L :=
    lagrangianOfHamiltonian_hamOfTonelli hL
  rw [hL_eq] at hvisc
  refine ⟨hvisc.1, hvisc.2, fun T => ?_, fun T => ?_⟩
  · have ht_uc := laxOleinikSemigroup_uniformContinuous_time hL hu₀_cont hu₀_per
    rw [Metric.continuousOn_iff]
    rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩ ε hε
    obtain ⟨δt, hδt_pos, hδt⟩ := ht_uc (ε / 2) (half_pos hε)
    have hx_cont := laxOleinikSemigroup_continuous hL hu₀_cont hu₀_per ht₀.1
    rw [Metric.continuous_iff] at hx_cont
    obtain ⟨δx, hδx_pos, hδx⟩ := hx_cont x₀ (ε / 2) (half_pos hε)
    refine ⟨min δt δx, lt_min hδt_pos hδx_pos, ?_⟩
    rintro ⟨t, x⟩ ⟨ht, _⟩ hdist
    have hdist_t : |t - t₀| < δt :=
      (le_max_left |t - t₀| (dist x x₀)).trans_lt (hdist.trans_le (min_le_left _ _))
    have hdist_x : dist x x₀ < δx :=
      (le_max_right |t - t₀| (dist x x₀)).trans_lt (hdist.trans_le (min_le_right _ _))
    obtain ⟨Mt, hMt⟩ := laxOleinikSemigroup_bounded_on_strip hL hu₀_cont hu₀_per (max t t₀)
    have hbdd : BddAbove (Set.range fun y : EuclideanSpace ℝ (Fin n) =>
        |laxOleinikSemigroup L t u₀ y - laxOleinikSemigroup L t₀ u₀ y|) := by
      refine ⟨2 * Mt, ?_⟩
      rintro _ ⟨y, rfl⟩
      have h1 := hMt t ⟨ht.1, le_max_left _ _⟩ y
      have h2 := hMt t₀ ⟨ht₀.1, le_max_right _ _⟩ y
      exact (abs_sub _ _).trans (by linarith)
    have h1 : |laxOleinikSemigroup L t u₀ x - laxOleinikSemigroup L t₀ u₀ x| ≤ ε / 2 :=
      (le_ciSup hbdd x).trans (hδt t ht.1 t₀ ht₀.1 hdist_t)
    have h2 : |laxOleinikSemigroup L t₀ u₀ x - laxOleinikSemigroup L t₀ u₀ x₀| < ε / 2 := by
      simpa [Real.dist_eq] using hδx x hdist_x
    rw [Real.dist_eq]
    have htri := abs_add_le
      (laxOleinikSemigroup L t u₀ x - laxOleinikSemigroup L t₀ u₀ x)
      (laxOleinikSemigroup L t₀ u₀ x - laxOleinikSemigroup L t₀ u₀ x₀)
    have hsub : laxOleinikSemigroup L t u₀ x - laxOleinikSemigroup L t₀ u₀ x +
        (laxOleinikSemigroup L t₀ u₀ x - laxOleinikSemigroup L t₀ u₀ x₀) =
        laxOleinikSemigroup L t u₀ x - laxOleinikSemigroup L t₀ u₀ x₀ := by ring
    rw [hsub] at htri
    linarith
  · obtain ⟨M, hM⟩ := laxOleinikSemigroup_bounded_on_strip hL hu₀_cont hu₀_per T
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact (hM t ht x).trans (le_max_left _ _)

end PDEBase.Control

end
