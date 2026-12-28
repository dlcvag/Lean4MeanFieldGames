/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJBernsteinMax
import PDEBase.Spec.Parabolic.ViscousHJ

/-!
# Bernstein's gradient bound for the viscous Hamilton–Jacobi equation (a priori form)

Fourth file of the packet `TRAN-BERNSTEIN-CAUCHY` (plan in `ViscousHJBernsteinCalculus.lean`).

Theorem 1.25 of H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`thm: gradient bounds by Bernstein`, `chapter1-HJ.tex` lines 1297 to 1304, proof to line 1401), as
an a priori estimate: a classical solution `u` of `u_t + H(x, Du) = ε Δu` on `ℝⁿ × (0, T]` with the
regularity of the regularity packet (`IsRegularHJSolution`), continuous up to `t = 0` with
`u(·, 0) = u₀`, satisfies `|u_t| ≤ C₀` and `|Du| ≤ max G R`, with constants that do not depend on
`ε` or `T`.

## The constants

* `C₀` bounds `|H(x, Du₀)| + |Δu₀|` (Step 1: `viscous_hj_time_derivative_bound`);
* `G` bounds `|Du₀|`;
* `R` is such that `Φ(x, p) = ½ H(x, p)² + D_xH(x, p) · p ≥ C₀²` for `|p| ≥ R`, by the coercivity
  of `Φ` (the book's `Lec7-coercivity of H`, line 1290).

## Differences from the book

* `H ∈ C³` with bounded derivatives on `ℝⁿ × B(0, R)` for all `R` (`IsBoundedHamiltonian 3`;
  the book has `H ∈ C²`), a decision of the owner (`docs/TRAN2021_PLAN.md`, sections 14 and 16).
* The range of `ε`: the book states `ε ∈ (0, 1)`; the proof uses `ε < 1/n`
  (`bernstein_pointwise`, `bern_alg`), and so does the Lean statement, `ε n < 1`.  The time
  derivative bound needs `ε < 1`, which follows.
* A priori form: the existence of `u` is not part of the statement (the book quotes classical
  results for it); `u` is assumed to be in `IsRegularHJSolution`.
* The bound on `u_t` is for `t ∈ (0, T)`, since at `t = T` the solution has no two-sided time
  derivative; the bound on `Du` is on all of `ℝⁿ × [0, T]`.
* The maximum point of Step 2 is replaced by `core_max` (see `ViscousHJBernsteinMax.lean`).
* The initial datum is the restriction `u(·, 0) = u₀` with `u₀ ∈ C²`, `Du₀` and `Δu₀`-controlled
  by `C₀`, and `u(·, 0) = u₀` continuous up to `t = 0` through the hypotheses `hcont`.

## Main declarations

* `IsCoercivePhi`: `Φ(x, p) → +∞` as `|p| → ∞`, uniformly in `x`.
* `viscous_hj_bernstein_apriori`, `viscous_hj_bernstein_apriori_coercive`.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

section Coercive

variable {n : ℕ}

/-- Lipschitz bound in `p` of a bounded Hamiltonian on balls, uniformly in `x`. -/
theorem IsBoundedHamiltonian.lipschitz_ball {H : Eucl n → Eucl n → ℝ}
    (hH : IsBoundedHamiltonian 3 H) (R : ℝ) :
    ∃ L : ℝ, ∀ x : Eucl n, ∀ p ∈ closedBall (0 : Eucl n) R, ∀ q ∈ closedBall (0 : Eucl n) R,
      |H x p - H x q| ≤ L * ‖p - q‖ := by
  obtain ⟨C0, C1, C2, -, -, -, hb⟩ := hH.exists_hamBounds (k := 3) (by norm_num)
    (le_max_right R 0)
  refine ⟨C1, fun x p hp q hq => ?_⟩
  have hp' : ‖p‖ ≤ max R 0 := by
    have := mem_closedBall_zero_iff.mp hp
    exact this.trans (le_max_left _ _)
  have hq' : ‖q‖ ≤ max R 0 := by
    have := mem_closedBall_zero_iff.mp hq
    exact this.trans (le_max_left _ _)
  exact abs_ham_sub_le (hH.contDiff.of_le (by norm_num)) hb x hp' hq'

end Coercive

section Apriori

variable {n : ℕ} {ε : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- **Theorem 1.25 of Tran's book as an a priori estimate (`λ = 0`).**
Source: `chapter1-HJ.tex`, `thm: gradient bounds by Bernstein`, statement lines 1297 to 1304, proof
lines 1306 to 1401 (Step 1: `viscous_hj_time_derivative_bound`; Step 2: `bernstein_pointwise` and
`bernstein_psi_le`).

Let `0 < ε`, `ε n < 1`, `H ∈ C³` with bounded derivatives (`IsBoundedHamiltonian 3`), `u` a regular
solution of `u_t + H(x, Du) = ε Δu` on `ℝⁿ × (0, T]` with `Du` continuous on `ℝⁿ × [0, T]` and
`u(·, 0) = u₀`, `u₀ ∈ C²` with `u₀`, `Du₀` bounded (`|Du₀| ≤ G`) and `|H(x, Du₀)| + |Δu₀| ≤ C₀`.
If `R ≥ 0` is such that `Φ(x, p) ≥ C₀²` for `|p| ≥ R` (`Φ = ½ H² + D_xH · p`), then
`|u_t| ≤ C₀` on `ℝⁿ × (0, T)` and `|Du| ≤ max G R` on `ℝⁿ × [0, T]`.  The constants depend on
`u₀` and `H` through `C₀`, `G`, `R` and not on `ε` or `T`.

Differences from the book: see the module docstring (`H ∈ C³`; `ε n < 1` instead of the stated
`ε ∈ (0, 1)`; a priori form; `u_t` on `(0, T)`; no maximum point). -/
theorem viscous_hj_bernstein_apriori (hn : 0 < n) (hε : 0 < ε) (hεn : ε * n < 1)
    (hH : IsBoundedHamiltonian 3 H) {T A0 A1 A2 : ℝ} (hT : 0 < T) {u : Eucl n × ℝ → ℝ}
    (hu : IsRegularHJSolution ε 0 H T u A0 A1 A2)
    (hcont : ContinuousOn (fun p : Eucl n × ℝ => dx1 u p.1 p.2) (univ ×ˢ Icc 0 T))
    {u₀ : Eucl n → ℝ} (hu₀ : ContDiff ℝ 2 u₀) (hu₀_bdd : ∃ C : ℝ, ∀ x, |u₀ x| ≤ C)
    {G : ℝ} (hG : ∀ x, ‖gradient u₀ x‖ ≤ G)
    (hinit : ∀ x : Eucl n, u (x, 0) = u₀ x) {C₀ : ℝ}
    (hC₀ : ∀ x : Eucl n, |H x (gradient u₀ x)| +
      |∑ i : Fin n, fderiv ℝ (fderiv ℝ u₀) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)| ≤ C₀)
    {R : ℝ} (hR : 0 ≤ R) (hcoer : ∀ x p : Eucl n, R ≤ ‖p‖ → C₀ ^ 2 ≤ hjPhi H x p) :
    (∀ x : Eucl n, ∀ t ∈ Ioo (0 : ℝ) T, |deriv (fun s => u (x, s)) t| ≤ C₀) ∧
      ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T, ‖gradient (fun y => u (y, t)) x‖ ≤ max G R := by
  have hT0 : (T : ℝ) ∈ Ioc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have hA1 : 0 ≤ A1 := (norm_nonneg _).trans (hu.bound1 0 T hT0)
  obtain ⟨C0, C1, C2, -, hC1, hC2, hb⟩ := hH.exists_hamBounds (k := 3) (by norm_num) hA1
  have hnε : ε < 1 := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hGnn : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  -- the initial datum
  have hdx0 : ∀ x : Eucl n, dx1 u x 0 = fderiv ℝ u₀ x := fun x => by
    have : (fun y => u (y, 0)) = u₀ := funext fun y => hinit y
    simp only [dx1, this]
  have hG' : ∀ x : Eucl n, ‖dx1 u x 0‖ ≤ G := fun x => by
    rw [hdx0, ← norm_rieszSymm, rieszSymm_gradient]
    exact hG x
  -- Step 1: the bound on `u_t`
  have hut_bound : ∀ x : Eucl n, ∀ t ∈ Ioo (0 : ℝ) T, |deriv (fun s => u (x, s)) t| ≤ C₀ := by
    intro x t ht
    set T' : ℝ := (t + T) / 2 with hT'
    have hT'0 : 0 < T' := by rw [hT']; linarith [ht.1, ht.2]
    have htT' : t < T' := by rw [hT']; linarith [ht.2]
    have hT'T : T' < T := by rw [hT']; linarith [ht.2]
    have hIoc : Ioc (0 : ℝ) T' ⊆ Ioc 0 T := Ioc_subset_Ioc_right hT'T.le
    have hd : HasDerivAt (fun s => u (x, s)) (deriv (fun s => u (x, s)) t) t := by
      have h1 := (hu.heat.t_smooth x).contDiffAt (Ioc_mem_nhds ht.1 ht.2)
      exact (h1.differentiableAt one_ne_zero).hasDerivAt
    refine viscous_hj_time_derivative_bound hT'0 hε (hε1 := hnε) (H := H)
      (hH.lipschitz_ball) (u := u)
      (fun t ht' => hu.smooth t (hIoc ht')) (fun x => (hu.heat.t_smooth x).mono hIoc)
      (hu.heat.cont.mono (prod_mono (subset_refl _) (Icc_subset_Icc_right hT'T.le)))
      ?_ ?_ ?_ hu₀ hu₀_bdd ⟨G, hG⟩ hinit hC₀ ⟨ht.1, htT'⟩ hd
    · obtain ⟨Cb, hCb⟩ := hu₀_bdd
      refine ⟨max A0 Cb, fun p hp => ?_⟩
      rcases eq_or_lt_of_le hp.2.1 with h0 | h0
      · have : p = (p.1, 0) := Prod.ext rfl h0.symm
        rw [this, hinit]
        exact (hCb _).trans (le_max_right _ _)
      · have := hu.bound0 p.1 p.2 ⟨h0, hp.2.2.trans hT'T.le⟩
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
    · refine ⟨A1, fun p hp => ?_⟩
      rw [norm_gradient_eq]
      exact hu.bound1 p.1 p.2 ⟨hp.2.1, hp.2.2.trans hT'T.le⟩
    · intro p hp
      have hpT : p.2 ∈ Ioo (0 : ℝ) T := ⟨hp.2.1, lt_of_le_of_lt hp.2.2 hT'T⟩
      have h := hu.eq p ⟨trivial, hpT⟩
      have hdiff : DifferentiableAt ℝ (fun s => u (p.1, s)) p.2 :=
        (((hu.heat.t_smooth p.1).differentiableOn (by norm_num)) p.2
          ⟨hpT.1, hpT.2.le⟩).differentiableAt (Ioc_mem_nhds hpT.1 hpT.2)
      rw [hdiff.derivWithin (uniqueDiffOn_Ioc 0 T' _ hp.2)]
      simpa using h
  -- Step 2
  refine ⟨hut_bound, ?_⟩
  have hmain := bernstein_psi_le hn hε le_rfl hH hT hu hb hC1 hC2
    hεn.le (Z := C₀) (R := R) (G := G) hR
    (fun x t ht => by simpa using hut_bound x t ht) hcoer hcont hG'
  intro x t ht
  rw [norm_gradient_eq]
  exact hmain x t ht

end Apriori

end PDEBase.Parabolic

end
