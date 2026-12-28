/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AubrySet
import PDEBase.HamiltonJacobi.AubrySet.Bump

/-!
# The periodic Perron bump

The local bump of `PDEBase.HamiltonJacobi.AubrySet.Bump` is copied to every translate
`x₀ + k`, `k ∈ ℤⁿ`, so that the result is again `ℤⁿ`-periodic. This is the periodic form of the
Perron modification used in Tran's proofs of Theorem 7.31 and Proposition 7.33
(`chapter-weakkam.tex`, lines 1531–1563).
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The lattice vector `k ∈ ℤⁿ` as a point of `ℝⁿ`. -/
abbrev latticeVec {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

lemma latticeVec_sub {n : ℕ} (k k' : Fin n → ℤ) :
    latticeVec (k - k') = latticeVec k - latticeVec k' := by
  ext i
  simp

lemma latticeVec_neg {n : ℕ} (k : Fin n → ℤ) : latticeVec (-k) = -latticeVec k := by
  ext i
  simp

lemma latticeVec_zero {n : ℕ} : latticeVec (0 : Fin n → ℤ) = 0 := by
  ext i
  simp

/-- A nonzero lattice vector has norm at least `1`. -/
lemma one_le_norm_latticeVec {n : ℕ} {k : Fin n → ℤ} (hk : k ≠ 0) : 1 ≤ ‖latticeVec k‖ := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext h)
  have h1 : (1 : ℝ) ≤ |(k i : ℝ)| := by
    have : (1 : ℤ) ≤ |k i| := Int.one_le_abs hi
    exact_mod_cast this
  have h2 : ‖(latticeVec k) i‖ ≤ ‖latticeVec k‖ := PiLp.norm_apply_le _ i
  simp only [latticeVec, Real.norm_eq_abs] at h2
  linarith

/-- Distinct lattice translates of a point are at distance at least `1`. -/
lemma one_le_dist_lattice {n : ℕ} (x : Eu n) {k k' : Fin n → ℤ} (h : k ≠ k') :
    1 ≤ dist (x + latticeVec k) (x + latticeVec k') := by
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← latticeVec_sub]
  exact one_le_norm_latticeVec (sub_ne_zero.mpr h)

/-- **The periodic Perron bump** (Tran, proofs of Theorem 7.31 and Proposition 7.33,
`chapter-weakkam.tex`, lines 1531–1563). Let `H` be periodic and continuous and `u` a continuous
periodic viscosity subsolution of `H(x, Du) = c`. If a `C¹` function `φ₀` touches `u` strictly from
below at `x₀` with `H(x₀, Dφ₀(x₀)) < c`, then for every `r₀ > 0` there is a continuous periodic
subsolution `w ≥ u`, equal to `u` at every point at distance at least `r₀` from the lattice
`x₀ + ℤⁿ`, with `w = φ₀ + (u(x₀) - φ₀(x₀)) + e` and `H(·, Dφ₀) ≤ c - η` on a ball about `x₀`, and
`w(x₀) = u(x₀) + e`, for some `e, η > 0`. -/
theorem exists_periodic_perron_bump {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {c : ℝ} {u : Eu n → ℝ}
    (hu_cont : Continuous u) (hu_per : IsPeriodic u)
    (hu_sub : IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - c) u)
    {x₀ : Eu n} {φ₀ : Eu n → ℝ} (hφ₀ : ContDiff ℝ 1 φ₀)
    (hlt : H x₀ (gradient φ₀ x₀) < c)
    (hstrict : ∀ᶠ z in 𝓝[≠] x₀, u x₀ - φ₀ x₀ < u z - φ₀ z) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (w : Eu n → ℝ) (e ρ η : ℝ), Continuous w ∧ IsPeriodic w ∧
      IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - c) w ∧
      (∀ z, u z ≤ w z) ∧ (∀ z, (∀ k : Fin n → ℤ, r₀ ≤ dist z (x₀ + latticeVec k)) → w z = u z) ∧
      0 < e ∧ 0 < ρ ∧ 0 < η ∧ w x₀ = u x₀ + e ∧
      (∀ z ∈ ball x₀ ρ, w z = φ₀ z + (u x₀ - φ₀ x₀) + e) ∧
      (∀ z ∈ ball x₀ ρ, H z (gradient φ₀ z) ≤ c - η) := by
  classical
  obtain ⟨r, e, ρ, η, g, hr, hr_le, he, hρ, hρr, hη, hg_cont, hg_nonneg, hg_supp, hw0_sub, hnear,
    hgrad⟩ := exists_perron_bump hH.continuous hu_cont hu_sub hφ₀ hlt hstrict
      (r₀ := min r₀ (1 / 4)) (lt_min hr₀ (by norm_num))
  have hr4 : r ≤ 1 / 4 := hr_le.trans (min_le_right _ _)
  have hrr₀ : r ≤ r₀ := hr_le.trans (min_le_left _ _)
  -- the periodized bump
  let G : Eu n → ℝ := fun z => ∑' k : Fin n → ℤ, g (z - latticeVec k)
  have hterm : ∀ (z : Eu n) (k : Fin n → ℤ), r ≤ dist z (x₀ + latticeVec k) →
      g (z - latticeVec k) = 0 := by
    intro z k hk
    apply hg_supp
    have : dist (z - latticeVec k) x₀ = dist z (x₀ + latticeVec k) := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    rw [this]
    exact hk
  have hG_single : ∀ (z : Eu n) (k₀ : Fin n → ℤ), dist z (x₀ + latticeVec k₀) < 1 / 2 →
      G z = g (z - latticeVec k₀) := by
    intro z k₀ hz
    refine tsum_eq_single k₀ fun k hk => hterm z k ?_
    have h1 := one_le_dist_lattice x₀ hk.symm
    have h2 := dist_triangle (x₀ + latticeVec k₀) z (x₀ + latticeVec k)
    rw [dist_comm (x₀ + latticeVec k₀) z] at h2
    linarith
  have hG_zero : ∀ z : Eu n, (∀ k, r ≤ dist z (x₀ + latticeVec k)) → G z = 0 := by
    intro z hz
    have : (fun k : Fin n → ℤ => g (z - latticeVec k)) = fun _ => 0 :=
      funext fun k => hterm z k (hz k)
    simp only [G, this, tsum_zero]
  have hG_nonneg : ∀ z, 0 ≤ G z := fun z => tsum_nonneg fun k => hg_nonneg _
  have hG_per : IsPeriodic G := by
    intro k₁ z
    refine Eq.trans ?_ ((Equiv.subRight k₁).tsum_eq fun k => g (z - latticeVec k))
    refine tsum_congr fun k => ?_
    congr 1
    simp only [Equiv.subRight_apply, latticeVec_sub]
    abel
  have hu_shift : ∀ (z : Eu n) (k : Fin n → ℤ), u (z - latticeVec k) = u z := by
    intro z k
    have := hu_per k (z - latticeVec k)
    rw [sub_add_cancel] at this
    exact this.symm
  let w : Eu n → ℝ := fun z => u z + G z
  -- local structure of `w`
  have hlocal : ∀ z₀ : Eu n, ∃ N ∈ 𝓝 z₀,
      (∃ k₀ : Fin n → ℤ, ∀ z ∈ N, w z = u (z - latticeVec k₀) + g (z - latticeVec k₀)) ∨
      (∀ z ∈ N, w z = u z) := by
    intro z₀
    by_cases h : ∃ k₀ : Fin n → ℤ, dist z₀ (x₀ + latticeVec k₀) < 1 / 2
    · obtain ⟨k₀, hk₀⟩ := h
      refine ⟨ball (x₀ + latticeVec k₀) (1 / 2), isOpen_ball.mem_nhds hk₀, Or.inl ⟨k₀, ?_⟩⟩
      intro z hz
      simp only [w, hG_single z k₀ (mem_ball.mp hz), hu_shift]
    · push Not at h
      refine ⟨ball z₀ (1 / 4), ball_mem_nhds _ (by norm_num), Or.inr ?_⟩
      intro z hz
      have : G z = 0 := by
        refine hG_zero z fun k => ?_
        have h1 := h k
        have h2 := dist_triangle z₀ z (x₀ + latticeVec k)
        have h3 := mem_ball.mp hz
        rw [dist_comm z₀ z] at h2
        linarith
      simp only [w, this, add_zero]
  have hw_cont : Continuous w := by
    rw [continuous_iff_continuousAt]
    intro z₀
    obtain ⟨N, hN, hcase⟩ := hlocal z₀
    rcases hcase with ⟨k₀, hk₀⟩ | hk
    · have hcont : Continuous (fun z => u (z - latticeVec k₀) + g (z - latticeVec k₀)) :=
        (hu_cont.comp (continuous_sub_right _)).add (hg_cont.comp (continuous_sub_right _))
      exact hcont.continuousAt.congr (Filter.eventuallyEq_of_mem hN fun z hz => (hk₀ z hz).symm)
    · exact hu_cont.continuousAt.congr (Filter.eventuallyEq_of_mem hN fun z hz => (hk z hz).symm)
  have hw_sub : IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - c) w := by
    rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
    intro z₀ _ p hp
    obtain ⟨N, hN, hcase⟩ := hlocal z₀
    rcases hcase with ⟨k₀, hk₀⟩ | hk
    · have heq : w =ᶠ[𝓝 z₀] fun z => (fun v => u v + g v) (z + latticeVec (-k₀)) := by
        filter_upwards [hN] with z hz
        rw [hk₀ z hz, latticeVec_neg, ← sub_eq_add_neg]
      rw [frechetSuperdiff_congr_eventuallyEq heq] at hp
      have hp' : p ∈ AnalysisBase.Convex.frechetSuperdiff (fun v => u v + g v)
          (z₀ + latticeVec (-k₀)) := by
        simp only [AnalysisBase.Convex.mem_frechetSuperdiff, AnalysisBase.Convex.IsSupergradient]
          at hp ⊢
        intro ε hε
        filter_upwards [hp ε hε] with h hh
        simpa [add_right_comm, add_assoc] using hh
      have := (isStaticViscositySubsolution_iff_of_isOpen isOpen_univ).1 hw0_sub _ trivial p hp'
      simpa [hH.periodic] using this
    · rw [frechetSuperdiff_congr_eventuallyEq (Filter.eventuallyEq_of_mem hN hk)] at hp
      exact (isStaticViscositySubsolution_iff_of_isOpen isOpen_univ).1 hu_sub z₀ trivial p hp
  have hw_per : IsPeriodic w := by
    intro k z
    simp only [w, hG_per k z, hu_per k z]
  have hw_ball : ∀ z ∈ ball x₀ ρ, w z = u z + g z := by
    intro z hz
    have hd : dist z (x₀ + latticeVec (0 : Fin n → ℤ)) < 1 / 2 := by
      rw [latticeVec_zero, add_zero]
      have := mem_ball.mp hz
      linarith
    have := hG_single z 0 hd
    simp only [w, this, latticeVec_zero, sub_zero]
  have hx₀ρ : x₀ ∈ ball x₀ ρ := mem_ball_self hρ
  refine ⟨w, e, ρ, η, hw_cont, hw_per, hw_sub, fun z => ?_, ?_, he, hρ, hη, ?_, ?_, hgrad⟩
  · simpa [w] using hG_nonneg z
  · intro z hz
    have : G z = 0 := hG_zero z fun k => (hrr₀.trans (hz k))
    simp [w, this]
  · rw [hw_ball x₀ hx₀ρ, hnear x₀ hx₀ρ]
    ring
  · intro z hz
    rw [hw_ball z hz, hnear z hz]

end PDEBase.HamiltonJacobi

end
