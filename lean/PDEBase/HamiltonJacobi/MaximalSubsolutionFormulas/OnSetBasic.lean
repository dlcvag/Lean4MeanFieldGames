/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.MaximalSubsolutionFormulas
import PDEBase.HamiltonJacobi.StaticLipschitz
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.LocalLipschitz

/-!
# The class of subsolutions nonpositive on a closed set: Lipschitz bounds and finiteness

The first half of the proof of Theorem 2.52 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter2-HJ.tex`, lines 1950–1956), which "follows exactly that of Theorem 2.39"
(lines 1504–1522). The members of `constrainedSubsolutions H μ K` have supergradients of norm at
most `C_μ` off `K`, so they are `C_μ`-Lipschitz on balls inside `ℝⁿ \ K`, and they are bounded by
`C_μ dist(x, K)`; hence `m_μ(x, K)` is finite and `C_μ`-Lipschitz on small balls around each point
of `ℝⁿ \ K`.

## Main declarations

* `PDEBase.HamiltonJacobi.constrained_le_mul_infDist`: `u(x) ≤ C_μ dist(x, K)` for a member `u`.
* `PDEBase.HamiltonJacobi.constrained_bddAbove`: the values at `x` of the members are bounded.
* `PDEBase.HamiltonJacobi.maximalSubsolutionOn_lipschitzOnWith_ball`: `m_μ(·, K)` is `C_μ`-Lipschitz
  on `ball x (dist(x, K) / 4)`.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

section OnSet

variable {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
  {K : Set (EuclideanSpace ℝ (Fin n))}

/-- A member of `constrainedSubsolutions H μ K` has supergradients of norm at most `C_μ` at the
points of `ℝⁿ \ K`, where `C_μ` bounds `‖p‖` on `H(x, p) ≤ μ`. -/
theorem constrained_norm_le_of_isSupergradient {Cμ : ℝ≥0}
    (hCμ : ∀ x p, H x p ≤ μ → ‖p‖ ≤ (Cμ : ℝ)) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : u ∈ constrainedSubsolutions H μ K) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ Kᶜ)
    {p : EuclideanSpace ℝ (Fin n)} (hp : AnalysisBase.Convex.IsSupergradient u z p) :
    ‖p‖ ≤ (Cμ : ℝ) := by
  have h := hu.2.2.1.le_zero hz (AnalysisBase.Convex.mem_frechetSuperdiff.2 hp)
  exact hCμ z p (by simpa using h)

/-- A member `u` of the class is `C_μ`-Lipschitz from the centre of a ball inside `ℝⁿ \ K`:
`u(x₀) - u(y₀) ≤ C_μ ‖x₀ - y₀‖` for `x₀ ∈ ball y₀ R ⊆ Kᶜ`. -/
theorem constrained_sub_le_of_ball {Cμ : ℝ≥0} (hCμ : ∀ x p, H x p ≤ μ → ‖p‖ ≤ (Cμ : ℝ))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : u ∈ constrainedSubsolutions H μ K)
    {y₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hball : ball y₀ R ⊆ Kᶜ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ball y₀ R) :
    u x₀ - u y₀ ≤ (Cμ : ℝ) * ‖x₀ - y₀‖ :=
  sub_le_mul_norm_of_isSupergradient_norm_le_ball hu.1
    (fun x hx _ hp => constrained_norm_le_of_isSupergradient hCμ hu (hball hx) hp) hx₀

/-- **A member of the class is bounded by `C_μ dist(x, K)`** (Tran, proof of Theorem 2.39,
`chapter2-HJ.tex`, lines 1514–1518, with the segment from a nearest point of `K`): for `K` closed
and nonempty, `u(x) ≤ C_μ dist(x, K)` for every member `u` of `constrainedSubsolutions H μ K`. -/
theorem constrained_le_mul_infDist {Cμ : ℝ≥0} (hCμ : ∀ x p, H x p ≤ μ → ‖p‖ ≤ (Cμ : ℝ))
    (hK : IsClosed K) (hK_ne : K.Nonempty) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : u ∈ constrainedSubsolutions H μ K) (x : EuclideanSpace ℝ (Fin n)) :
    u x ≤ (Cμ : ℝ) * infDist x K := by
  by_cases hxK : x ∈ K
  · rw [(infDist_zero_of_mem hxK : infDist x K = 0), mul_zero]
    exact hu.2.2.2 x hxK
  obtain ⟨k, hkK, hk⟩ := hK.exists_infDist_eq_dist hK_ne x
  set D : ℝ := infDist x K with hD
  have hDpos : 0 < D := (hK.notMem_iff_infDist_pos hK_ne).1 hxK
  have hxk : ‖x - k‖ = D := by rw [← dist_eq_norm]; exact hk.symm
  -- the segment from `k` to `x`
  let z : ℝ → EuclideanSpace ℝ (Fin n) := fun l => k + l • (x - k)
  have hz_cont : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  have hz_one : z 1 = x := by simp [z]
  have hz_zero : z 0 = k := by simp [z]
  have hz_dist : ∀ l l' : ℝ, dist (z l) (z l') = |l - l'| * D := by
    intro l l'
    have : z l - z l' = (l - l') • (x - k) := by simp only [z]; module
    rw [dist_eq_norm, this, norm_smul, hxk, Real.norm_eq_abs]
  have hz_ball : ∀ l : ℝ, 0 < l → l ≤ 1 → ball (z l) (l * D) ⊆ Kᶜ := by
    intro l hl hl1 w hw hwK
    have h1 : D ≤ dist x w := infDist_le_dist_of_mem hwK
    have h2 : dist x (z l) = (1 - l) * D := by
      have e : |1 - l| = 1 - l := abs_of_nonneg (by linarith)
      have := hz_dist 1 l
      rwa [hz_one, e] at this
    have h3 : dist x w ≤ dist x (z l) + dist (z l) w := dist_triangle _ _ _
    rw [mem_ball, dist_comm] at hw
    linarith
  -- one step of the chain
  have hstep : ∀ l : ℝ, 0 < l → l ≤ 1 →
      u (z l) - u (z (2 / 3 * l)) ≤ (Cμ : ℝ) * (l / 3 * D) := by
    intro l hl hl1
    have hl' : 0 < 2 / 3 * l := by positivity
    have e : |l - 2 / 3 * l| = l / 3 := by
      have h0 : 0 ≤ l - 2 / 3 * l := by linarith
      rw [abs_of_nonneg h0]; ring
    have hlD := mul_pos hl hDpos
    have hmem : z l ∈ ball (z (2 / 3 * l)) (2 / 3 * l * D) := by
      rw [mem_ball, hz_dist, e]
      nlinarith
    have h := constrained_sub_le_of_ball hCμ hu (hz_ball _ hl' (by linarith)) hmem
    have hn : ‖z l - z (2 / 3 * l)‖ = l / 3 * D := by
      rw [← dist_eq_norm, hz_dist, e]
    rwa [hn] at h
  have hchain : ∀ j : ℕ, u x - u (z ((2 / 3 : ℝ) ^ j)) ≤
      (Cμ : ℝ) * D * (1 - (2 / 3 : ℝ) ^ j) := by
    intro j
    induction j with
    | zero => simp [hz_one]
    | succ j ih =>
      have hpow_pos : 0 < (2 / 3 : ℝ) ^ j := by positivity
      have hpow_le : (2 / 3 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h := hstep _ hpow_pos hpow_le
      rw [pow_succ]
      have e : (2 / 3 : ℝ) ^ j * (2 / 3) = 2 / 3 * (2 / 3 : ℝ) ^ j := mul_comm _ _
      rw [e]
      nlinarith
  have htend : Tendsto (fun j : ℕ => z ((2 / 3 : ℝ) ^ j)) atTop (𝓝 k) := by
    have h0 : Tendsto (fun j : ℕ => (2 / 3 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have := (hz_cont.tendsto 0).comp h0
    rwa [hz_zero] at this
  have hlim : Tendsto (fun j : ℕ => u x - u (z ((2 / 3 : ℝ) ^ j))) atTop (𝓝 (u x - u k)) :=
    tendsto_const_nhds.sub ((hu.1.tendsto k).comp htend)
  have hle : u x - u k ≤ (Cμ : ℝ) * D := by
    refine le_of_tendsto' hlim fun j => (hchain j).trans ?_
    have : 0 ≤ (2 / 3 : ℝ) ^ j := by positivity
    have hC : 0 ≤ (Cμ : ℝ) * D := mul_nonneg Cμ.coe_nonneg hDpos.le
    nlinarith
  have := hu.2.2.2 k hkK
  linarith

/-- The values at `x` of the members of `constrainedSubsolutions H μ K` are bounded above. -/
theorem constrained_bddAbove {Cμ : ℝ≥0} (hCμ : ∀ x p, H x p ≤ μ → ‖p‖ ≤ (Cμ : ℝ))
    (hK : IsClosed K) (hK_ne : K.Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun u : EuclideanSpace ℝ (Fin n) → ℝ => u x) '' constrainedSubsolutions H μ K) :=
  ⟨(Cμ : ℝ) * infDist x K, by
    rintro _ ⟨u, hu, rfl⟩
    exact constrained_le_mul_infDist hCμ hK hK_ne hu x⟩

/-- A member of the class is at most `m_μ(x, K)` at `x`. -/
theorem le_maximalSubsolutionOn {Cμ : ℝ≥0} (hCμ : ∀ x p, H x p ≤ μ → ‖p‖ ≤ (Cμ : ℝ))
    (hK : IsClosed K) (hK_ne : K.Nonempty) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : u ∈ constrainedSubsolutions H μ K) (x : EuclideanSpace ℝ (Fin n)) :
    u x ≤ maximalSubsolutionOn H μ K x :=
  le_csSup (constrained_bddAbove hCμ hK hK_ne x) ⟨u, hu, rfl⟩

/-- If every member of the (nonempty) class is at most `c` at `x`, so is `m_μ(x, K)`. -/
theorem maximalSubsolutionOn_le {x : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hne : (constrainedSubsolutions H μ K).Nonempty)
    (h : ∀ u ∈ constrainedSubsolutions H μ K, u x ≤ c) : maximalSubsolutionOn H μ K x ≤ c := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

/-- **`m_μ(·, K)` is `C_μ`-Lipschitz on small balls** (Tran, proof of Theorem 2.39,
`chapter2-HJ.tex`, lines 1514–1518, for Theorem 2.52): for `x ∉ K`, `m_μ(·, K)` is `C_μ`-Lipschitz
on `ball x (dist(x, K) / 4)`. -/
theorem maximalSubsolutionOn_lipschitzOnWith_ball {Cμ : ℝ≥0}
    (hCμ : ∀ x p, H x p ≤ μ → ‖p‖ ≤ (Cμ : ℝ)) (hK : IsClosed K) (hK_ne : K.Nonempty)
    (hne : (constrainedSubsolutions H μ K).Nonempty) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) :
    LipschitzOnWith Cμ (maximalSubsolutionOn H μ K) (ball x (infDist x K / 4)) := by
  have hd : 0 < infDist x K := (hK.notMem_iff_infDist_pos hK_ne).1 hx
  have key : ∀ a ∈ ball x (infDist x K / 4), ∀ b ∈ ball x (infDist x K / 4),
      maximalSubsolutionOn H μ K a - maximalSubsolutionOn H μ K b ≤ (Cμ : ℝ) * dist a b := by
    intro a ha b hb
    have hab : dist a b < infDist x K / 2 := by
      have h1 := dist_triangle_right a b x
      rw [mem_ball] at ha hb
      linarith
    have hball : ball b (infDist x K / 2) ⊆ Kᶜ := by
      intro w hw hwK
      have h1 : infDist x K ≤ dist x w := infDist_le_dist_of_mem hwK
      have h2 : dist x w ≤ dist x b + dist b w := dist_triangle _ _ _
      rw [mem_ball] at hw hb
      rw [dist_comm x b] at h2
      have h3 := dist_comm b w
      linarith
    have : maximalSubsolutionOn H μ K a ≤
        maximalSubsolutionOn H μ K b + (Cμ : ℝ) * dist a b := by
      refine maximalSubsolutionOn_le hne fun u hu => ?_
      have h1 := constrained_sub_le_of_ball hCμ hu hball (mem_ball.2 hab)
      have h2 := le_maximalSubsolutionOn hCμ hK hK_ne hu b
      rw [← dist_eq_norm] at h1
      linarith
    linarith
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  rw [Real.dist_eq, abs_le]
  refine ⟨?_, key a ha b hb⟩
  have := key b hb a ha
  rw [dist_comm] at this
  linarith

end OnSet

end PDEBase.HamiltonJacobi

end
