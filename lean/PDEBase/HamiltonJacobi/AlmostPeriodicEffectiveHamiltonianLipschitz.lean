/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties

/-!
# Local Lipschitz continuity of the almost periodic `H̄`

Corollary 5.16 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-almostperiodic.tex`, lines 618–627). The book says the result is clear from the proof of
Theorem 5.15 with a linear modulus `ω_R`, and this file repeats that proof with the modulus
`r ↦ C r`: an approximate corrector at `p` is a subsolution at `q` of the level raised by
`C ‖q - p‖`.

## Main declarations

* `IsAlmostPeriodicCoerciveHamiltonian.locallyLipschitz_almostPeriodicEffectiveHamiltonian`
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev EuL (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The one-sided Lipschitz estimate behind Corollary 5.16 (the proof of Theorem 5.15 with a linear
modulus): if `‖p‖ ≤ ‖p₀‖ + 1` and `‖q - p‖ < 2`, then `H̄(q) ≤ H̄(p) + C ‖q - p‖`, where `C` is
the Lipschitz constant of `H` in `p` on a ball determined by `p₀`. -/
private lemma effective_le_add_lipschitz {n : ℕ} {H : EuL n → EuL n → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H)
    (hLip : ∀ R > 0, ∃ C : ℝ, 0 < C ∧ ∀ (y p q : EuL n), p ∈ ball 0 R → q ∈ ball 0 R →
      |H y p - H y q| ≤ C * ‖p - q‖) (p₀ : EuL n) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : EuL n, ‖p‖ ≤ ‖p₀‖ + 1 → ‖q - p‖ < 2 →
      almostPeriodicEffectiveHamiltonian hH q ≤
        almostPeriodicEffectiveHamiltonian hH p + C * ‖q - p‖ := by
  obtain ⟨B, hB⟩ := hH.exists_bound (‖p₀‖ + 1)
  have hbound : ∀ p : EuL n, ‖p‖ ≤ ‖p₀‖ + 1 → almostPeriodicEffectiveHamiltonian hH p ≤ B :=
    fun p hp =>
      (hH.almostPeriodicEffectiveHamiltonian_rough_bounds p).2.trans
        (ciSup_le fun y => (abs_le.1 (hB y p hp)).2)
  obtain ⟨R₀, hR₀⟩ := hH.coercive (B + 2)
  have hR₁ : ∀ y r : EuL n, max R₀ 0 ≤ ‖r‖ → B + 2 ≤ H y r :=
    fun y r hr => hR₀ y r ((le_max_left _ _).trans hr)
  obtain ⟨C, hCpos, hC⟩ := hLip (max R₀ 0 + 2) (by positivity)
  refine ⟨C, hCpos, fun p q hp hpq => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ' : ℝ := min ε 1 with hδ'_def
  have hδ'pos : 0 < δ' := lt_min hε one_pos
  obtain ⟨w, hwb, hwu, hsub, -⟩ :=
    hH.exists_almostPeriodicApproxCorrector p hδ'pos
  have hsub' : IsStaticViscositySubsolution Set.univ
      (fun y _ z => H y (q + z) -
        (almostPeriodicEffectiveHamiltonian hH p + C * ‖q - p‖ + δ')) w := by
    intro y _ z hz
    rw [frechetSuperdiffWithin_univ] at hz
    have h1 : H y (p + z) - (almostPeriodicEffectiveHamiltonian hH p + δ') ≤ 0 :=
      hsub y trivial z (by rw [frechetSuperdiffWithin_univ]; exact hz)
    have hpz : ‖p + z‖ < max R₀ 0 := by
      by_contra hcon
      push Not at hcon
      have h2 := hR₁ y (p + z) hcon
      have h3 := hbound p hp
      have h4 : δ' ≤ 1 := min_le_right _ _
      linarith
    have hqz : ‖q + z‖ < max R₀ 0 + 2 := by
      have : q + z = (q - p) + (p + z) := by abel
      rw [this]
      have h5 := norm_add_le (q - p) (p + z)
      linarith
    have h7 := hC y (q + z) (p + z) (by rwa [mem_ball_zero_iff])
      (by rw [mem_ball_zero_iff]; linarith)
    have : q + z - (p + z) = q - p := by abel
    rw [this] at h7
    have h8 := (abs_le.1 h7).2
    change H y (q + z) - _ ≤ 0
    linarith
  have hle := (hH.isGLB_almostPeriodicEffectiveHamiltonian q).1 ⟨w, hwb, hwu, hsub'⟩
  have h9 : δ' ≤ ε := min_le_left _ _
  linarith

/-- **Corollary 5.16** (Tran, `cor: AP H bar locally Lipschitz`, `chapter-almostperiodic.tex`,
lines 618–627): under the standing assumptions of Chapter 5, if for every `R > 0` there is
`C_R > 0` with `|H(y, p) - H(y, q)| ≤ C_R |p - q|` for all `y` and all `p, q ∈ B(0, R)`, then the
almost periodic effective Hamiltonian `H̄` is locally Lipschitz.

The book proves it by the argument of Theorem 5.15, where the modulus `ω_R` is now linear: "it is
clear from the above proof". `LocallyLipschitz` is Mathlib's: every point has a neighbourhood on
which `H̄` is Lipschitz. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.locallyLipschitz_almostPeriodicEffectiveHamiltonian
    {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H)
    (hLip : ∀ R > 0, ∃ C : ℝ, 0 < C ∧ ∀ (y : EuclideanSpace ℝ (Fin n))
      (p q : EuclideanSpace ℝ (Fin n)), p ∈ ball 0 R → q ∈ ball 0 R →
        |H y p - H y q| ≤ C * ‖p - q‖) :
    LocallyLipschitz (almostPeriodicEffectiveHamiltonian hH) := by
  intro p₀
  obtain ⟨C, hCpos, hC⟩ := effective_le_add_lipschitz hH hLip p₀
  refine ⟨C.toNNReal, ball p₀ 1, ball_mem_nhds p₀ one_pos, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
  rw [mem_ball] at hp hq
  have hpn : ‖p‖ ≤ ‖p₀‖ + 1 := by
    have h := norm_le_insert' p p₀
    rw [dist_eq_norm] at hp
    linarith
  have hqn : ‖q‖ ≤ ‖p₀‖ + 1 := by
    have h := norm_le_insert' q p₀
    rw [dist_eq_norm] at hq
    linarith
  have hd : ‖q - p‖ < 2 := by
    have := norm_sub_le (q - p₀) (p - p₀)
    rw [dist_eq_norm] at hp hq
    have e : q - p₀ - (p - p₀) = q - p := by abel
    rw [e] at this
    linarith
  have hd' : ‖p - q‖ < 2 := by rwa [norm_sub_rev]
  have h1 := hC p q hpn hd
  have h2 := hC q p hqn hd'
  rw [norm_sub_rev q p] at h1
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  rw [Real.coe_toNNReal _ hCpos.le]
  constructor <;> linarith

end PDEBase.HamiltonJacobi

end
