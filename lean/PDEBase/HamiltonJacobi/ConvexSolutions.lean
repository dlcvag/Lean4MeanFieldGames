/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.ConvexSubsolutions
import PDEBase.HamiltonJacobi.StaticSupremum
import PDEBase.HamiltonJacobi.StaticLipschitz
import AnalysisBase.Convex.SupergradientOperations
import PDEBase.HamiltonJacobi.HamiltonianBounds

/-!
# Subdifferential Characterization of Solutions of Convex Static Equations

This file formalizes Theorem 2.34 (`Lec18 - thm2`, `chapter2-HJ.tex`, lines 1220–1231; proof at
lines 1236–1272) and Corollary 2.36 (`cor: inf stability`, `chapter2-HJ.tex`, lines 1332–1339) of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*:

* **Theorem 2.34** (`isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_convex`): for `H`
  bounded and uniformly continuous on `ℝⁿ × B(0, R)` (`R > 0`) and convex in `p`, a Lipschitz
  function `u : ℝⁿ → ℝ` is a static viscosity solution of `λ u + H(x, Du) = 0` on `ℝⁿ` if and
  only if `λ u(x) + H(x, p) = 0` for every `x ∈ ℝⁿ` and every `p ∈ D⁻u(x)`.
* **Corollary 2.36(i)** (`isStaticViscositySolution_min_of_convex`): the pointwise minimum of two
  Lipschitz static viscosity solutions of `λ u + H(x, Du) = 0` is a static viscosity solution.
* **Corollary 2.36(ii)** (`isStaticViscositySolution_iInf_of_convex`): under `λ ≥ 0`,
  `IsCoerciveStaticHamiltonian H`, and convexity in `p`, the pointwise infimum of a nonempty
  pointwise-bounded-below family of Lipschitz static viscosity solutions is a static viscosity
  solution.

## Main declarations

* `PDEBase.HamiltonJacobi.isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_convex`
* `PDEBase.HamiltonJacobi.isStaticViscositySolution_min_of_convex`
* `PDEBase.HamiltonJacobi.isStaticViscositySolution_iInf_of_convex`
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Convex (frechetSubdiff_neg_iff)

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Helper lemmas -/

/-- An almost everywhere upper bound for a continuous function holds everywhere. -/
lemma forall_le_of_ae_le_of_continuous {n : ℕ}
    {f : E n → ℝ} {M : ℝ} (hf : Continuous f) (hae : ∀ᵐ x ∂volume, f x ≤ M) :
    ∀ x, f x ≤ M :=
  (Measure.dense_of_ae hae).induction (fun _ hx => hx) (isClosed_le hf continuous_const)

/-- The gradient of a `K`-Lipschitz function has norm at most `K`. -/
lemma norm_gradient_le_of_lipschitzWith {n : ℕ} {K : ℝ≥0}
    {u : E n → ℝ} (hu : LipschitzWith K u) (x : E n) :
    ‖gradient u x‖ ≤ (K : ℝ) := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ hu

/-- A Lipschitz solution `u` of `λ u + H(x, Du) = 0` has `λ u` bounded. -/
lemma bound_lam_mul_of_solution {n : ℕ} {K : ℝ≥0} {lam : ℝ}
    {H : E n → E n → ℝ} {u : E n → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hu : LipschitzWith K u)
    (hu_sol : IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p) u) :
    ∃ M₀ : ℝ, ∀ x : E n, |lam * u x| ≤ M₀ := by
  obtain ⟨M₀, hM₀⟩ := hH_bdd ((K : ℝ) + 1) (by positivity)
  refine ⟨M₀, forall_le_of_ae_le_of_continuous (continuous_const.mul hu.continuous).abs ?_⟩
  filter_upwards [hu.ae_differentiableAt] with x hx
  have heq : lam * u x + H x (gradient u x) = 0 :=
    staticViscositySolution_eq_zero_of_differentiableAt hu_sol trivial hx
  have hng : ‖gradient u x‖ < (K : ℝ) + 1 :=
    lt_of_le_of_lt (norm_gradient_le_of_lipschitzWith hu _) (by linarith)
  have h1 : lam * u x = -H x (gradient u x) := by linarith
  rw [h1, abs_neg]
  exact hM₀ x (gradient u x) hng

/-! ### Theorem 2.34: Subdifferential characterization of Lipschitz solutions -/

/-- **Theorem 2.34** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`Lec18 - thm2`, `chapter2-HJ.tex`, lines 1220–1231; proof at lines 1236–1272):

Let `λ ∈ ℝ` and let `H : ℝⁿ → ℝⁿ → ℝ` be bounded and uniformly continuous on `ℝⁿ × B(0, R)`
for every `R > 0`, and convex in `p`. A `K`-Lipschitz function `u : ℝⁿ → ℝ` is a static
viscosity solution of `λ u + H(x, Du) = 0` on `ℝⁿ` if and only if `λ u(x) + H(x, p) = 0` for
every `x ∈ ℝⁿ` and every `p ∈ D⁻u(x)`. -/
theorem isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_convex {n : ℕ} {K : NNReal}
    {lam : ℝ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hu : LipschitzWith K u) :
    IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p) u ↔
      ∀ x : EuclideanSpace ℝ (Fin n), ∀ p ∈ AnalysisBase.Convex.frechetSubdiff u x,
        lam * u x + H x p = 0 := by
  constructor
  · -- (i) → (ii): apply Theorem 2.32 with λ = 0 to v = -u and K(x, q) = λ u(x) + H(x, -q)
    intro hu_sol x p hp
    have hge : 0 ≤ lam * u x + H x p := hu_sol.2.nonneg trivial hp
    let v : E n → ℝ := -u
    have hv_lip : LipschitzWith K v := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      simpa [v, Real.dist_eq, abs_sub_comm] using lipschitzWith_iff_dist_le_mul.mp hu a b
    let H' : E n → E n → ℝ := fun y q => lam * u y + H y (-q)
    obtain ⟨M₀, hM₀⟩ := bound_lam_mul_of_solution hH_bdd hu hu_sol
    have hH'_bdd : ∀ R > 0, ∃ M, ∀ y q, ‖q‖ < R → |H' y q| ≤ M := by
      intro R hR
      obtain ⟨MR, hMR⟩ := hH_bdd R hR
      refine ⟨M₀ + MR, fun y q hq => ?_⟩
      have hq' : ‖-q‖ < R := by simpa using hq
      calc
        |H' y q| = |lam * u y + H y (-q)| := rfl
        _ ≤ |lam * u y| + |H y (-q)| := abs_add_le _ _
        _ ≤ M₀ + MR := add_le_add (hM₀ y) (hMR y (-q) hq')
    have hH'_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H')
        (Set.univ ×ˢ Metric.ball (0 : E n) R) := by
      intro R hR
      have h1 : UniformContinuousOn (fun q : E n × E n => lam * u q.1)
          (Set.univ ×ˢ Metric.ball (0 : E n) R) := by
        have huc_u : UniformContinuous (fun y : E n => lam * u y) := by
          have h := (uniformContinuous_const_smul (M := ℝ) (X := ℝ) lam).comp hu.uniformContinuous
          have heq : ((fun x : ℝ => lam • x) ∘ u) = fun y : E n => lam * u y := by
            ext y; simp [smul_eq_mul]
          rwa [heq] at h
        exact (huc_u.comp uniformContinuous_fst).uniformContinuousOn
      have h2 : UniformContinuousOn (fun q : E n × E n => H q.1 (-q.2))
          (Set.univ ×ˢ Metric.ball (0 : E n) R) := by
        have hneg : UniformContinuous (fun q : E n × E n => (q.1, -q.2)) :=
          uniformContinuous_fst.prodMk uniformContinuous_snd.neg
        refine (hH_uc R hR).comp hneg.uniformContinuousOn fun q hq => ?_
        refine ⟨trivial, ?_⟩
        simpa [mem_ball_zero_iff] using hq.2
      rw [uniformContinuousOn_iff_restrict] at h1 h2 ⊢
      exact uniformContinuous_add.comp (h1.prodMk h2)
    have hH'_conv : ∀ y, ConvexOn ℝ Set.univ (H' y) := by
      intro y
      refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
      have hc := (hH_conv y).2 (Set.mem_univ (-a)) (Set.mem_univ (-b)) hs ht hst
      have hneg : -(s • a + t • b) = s • (-a) + t • (-b) := by module
      dsimp only [H']
      rw [hneg]
      simp only [smul_eq_mul] at hc ⊢
      have hlin : s * (lam * u y) + t * (lam * u y) = lam * u y := by
        calc
          s * (lam * u y) + t * (lam * u y) = (s + t) * (lam * u y) := by ring
          _ = 1 * (lam * u y) := by rw [hst]
          _ = lam * u y := one_mul _
      linarith
    have hv_ae : ∀ᵐ y ∂volume, (0 : ℝ) * v y + H' y (gradient v y) ≤ 0 := by
      filter_upwards [hu.ae_differentiableAt] with y hy
      have heq : lam * u y + H y (gradient u y) = 0 :=
        staticViscositySolution_eq_zero_of_differentiableAt hu_sol trivial hy
      have hgv : gradient v y = -gradient u y := by
        have hfd : fderiv ℝ v y = -fderiv ℝ u y := fderiv_neg
        simp [gradient, hfd]
      simp only [zero_mul, zero_add, H', hgv, neg_neg]
      exact heq.le
    have hv_sub : IsStaticViscositySubsolution Set.univ (fun y r q => (0 : ℝ) * r + H' y q) v :=
      (isStaticViscositySubsolution_iff_ae_of_convex hH'_bdd hH'_uc hH'_conv hv_lip).mpr hv_ae
    have hneg_p : -p ∈ AnalysisBase.Convex.frechetSuperdiff v x :=
      (frechetSubdiff_neg_iff u x p).mpr hp
    have hle : (0 : ℝ) * v x + H' x (-p) ≤ 0 := hv_sub.le_zero trivial hneg_p
    simp only [zero_mul, zero_add, H', neg_neg] at hle
    exact le_antisymm hle hge
  · -- (ii) → (i): supersolution is immediate, subsolution follows from Rademacher + Theorem 2.32
    intro hsub
    refine ⟨?_, fun x _ p hp => (hsub x p (by rwa [frechetSubdiffWithin_univ] at hp)).ge⟩
    refine (isStaticViscositySubsolution_iff_ae_of_convex hH_bdd hH_uc hH_conv hu).mpr ?_
    filter_upwards [hu.ae_differentiableAt] with x hx
    have hmem : gradient u x ∈ AnalysisBase.Convex.frechetSubdiff u x := by
      rw [(AnalysisBase.Convex.frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient hx).2]
      exact Set.mem_singleton _
    exact (hsub x (gradient u x) hmem).le

/-! ### Corollary 2.36: Stability of Lipschitz solutions under minima and infima -/

/-- **Corollary 2.36(i)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`cor: inf stability`, `chapter2-HJ.tex`, lines 1332–1336):

For `λ ∈ ℝ` and `H` bounded and uniformly continuous on `ℝⁿ × B(0, R)` (`R > 0`) and convex in
`p`, the pointwise minimum of two Lipschitz static viscosity solutions of `λ u + H(x, Du) = 0`
on `ℝⁿ` is a static viscosity solution. -/
theorem isStaticViscositySolution_min_of_convex {n : ℕ} {K₁ K₂ : NNReal}
    {lam : ℝ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hu₁ : LipschitzWith K₁ u₁) (hu₂ : LipschitzWith K₂ u₂)
    (hsol₁ : IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p) u₁)
    (hsol₂ : IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p) u₂) :
    IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p)
      (fun x => min (u₁ x) (u₂ x)) := by
  have hmin_lip : LipschitzWith (max K₁ K₂) (fun x => min (u₁ x) (u₂ x)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    have h1 : dist (u₁ a) (u₁ b) ≤ (max K₁ K₂ : ℝ≥0) * dist a b :=
      (lipschitzWith_iff_dist_le_mul.mp hu₁ a b).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left K₁ K₂) dist_nonneg)
    have h2 : dist (u₂ a) (u₂ b) ≤ (max K₁ K₂ : ℝ≥0) * dist a b :=
      (lipschitzWith_iff_dist_le_mul.mp hu₂ a b).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right K₁ K₂) dist_nonneg)
    rw [Real.dist_eq, abs_le] at h1 h2 ⊢
    rcases le_total (u₁ a) (u₂ a) with ha | ha <;>
      rcases le_total (u₁ b) (u₂ b) with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb] <;>
      constructor <;> linarith
  have hchar₁ :=
    (isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_convex hH_bdd hH_uc hH_conv hu₁).mp
      hsol₁
  have hchar₂ :=
    (isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_convex hH_bdd hH_uc hH_conv hu₂).mp
      hsol₂
  refine (isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_convex
    hH_bdd hH_uc hH_conv hmin_lip).mpr ?_
  intro x p hp
  rcases le_total (u₁ x) (u₂ x) with hle | hle
  · have hmin_x : min (u₁ x) (u₂ x) = u₁ x := min_eq_left hle
    have hp₁ : p ∈ AnalysisBase.Convex.frechetSubdiff u₁ x := by
      rw [AnalysisBase.Convex.mem_frechetSubdiff] at hp ⊢
      intro ε hε
      filter_upwards [hp ε hε] with h hh
      rw [hmin_x] at hh
      have hle_h : min (u₁ (x + h)) (u₂ (x + h)) ≤ u₁ (x + h) := min_le_left _ _
      linarith
    rw [hmin_x]
    exact hchar₁ x p hp₁
  · have hmin_x : min (u₁ x) (u₂ x) = u₂ x := min_eq_right hle
    have hp₂ : p ∈ AnalysisBase.Convex.frechetSubdiff u₂ x := by
      rw [AnalysisBase.Convex.mem_frechetSubdiff] at hp ⊢
      intro ε hε
      filter_upwards [hp ε hε] with h hh
      rw [hmin_x] at hh
      have hle_h : min (u₁ (x + h)) (u₂ (x + h)) ≤ u₂ (x + h) := min_le_right _ _
      linarith
    rw [hmin_x]
    exact hchar₂ x p hp₂

private lemma isCoerciveStaticHamiltonian_const_mul {n : ℕ}
    {H : E n → E n → ℝ} (hH : IsCoerciveStaticHamiltonian H) {c : ℝ} (hc : 0 < c) :
    IsCoerciveStaticHamiltonian (fun x p => c * H x p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨M, hM⟩ := (hH.bdd_ball R hR).subset_closedBall (0 : ℝ)
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨c * M, ?_⟩
    rintro _ ⟨⟨x, p⟩, hxp, rfl⟩
    have hmem := hM ⟨(x, p), hxp, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem ⊢
    change |c * H x p| ≤ c * M
    rw [abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left hmem hc.le
  · intro R hR
    have hmul : UniformContinuous (fun r : ℝ => c * r) := by
      have h := uniformContinuous_const_smul (M := ℝ) (X := ℝ) c
      have heq : (fun r : ℝ => c • r) = fun r : ℝ => c * r := by
        ext r; simp [smul_eq_mul]
      rwa [heq] at h
    exact hmul.comp_uniformContinuousOn (hH.uc_ball R hR)
  · have h_eq : (fun p : E n => ⨅ x : E n, c * H x p) =
        fun p : E n => c * (⨅ x : E n, H x p) := by
      ext p
      have hbdd : BddBelow (Set.range fun x : E n => H x p) := by
        obtain ⟨M, hM⟩ := isCoerciveStaticHamiltonian_bdd hH (‖p‖ + 1) (by positivity)
        refine ⟨-M, ?_⟩
        rintro _ ⟨x, rfl⟩
        exact (abs_le.mp (hM x p (by linarith))).1
      exact (Real.mul_iInf_of_nonneg hc.le (f := fun x : E n => H x p)).symm
    rw [h_eq]
    exact Tendsto.const_mul_atTop hc hH.coercive

/-- **Corollary 2.36(ii)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`cor: inf stability`, `chapter2-HJ.tex`, lines 1332–1338):

Under `λ ≥ 0`, `IsCoerciveStaticHamiltonian H`, and convexity of `H` in `p`, if `{f i}_{i ∈ ι}`
(`ι` nonempty) is a family of Lipschitz static viscosity solutions of `λ u + H(x, Du) = 0` on
`ℝⁿ` whose pointwise infimum `u(x) = ⨅ i, f i x` is finite (pointwise bounded below), then `u`
is a static viscosity solution of `λ u + H(x, Du) = 0` on `ℝⁿ`. -/
theorem isStaticViscositySolution_iInf_of_convex {n : ℕ} {ι : Type*} [Nonempty ι]
    {lam : ℝ} (hlam : 0 ≤ lam)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_lip : ∀ i, ∃ K : NNReal, LipschitzWith K (f i))
    (hf_sol : ∀ i, IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p) (f i))
    (hbdd : ∀ x, BddBelow (Set.range fun i => f i x)) :
    IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p) (fun x => ⨅ i, f i x) := by
  have hH_bdd := isCoerciveStaticHamiltonian_bdd hH
  have hH_cont := isCoerciveStaticHamiltonian_continuous_uncurry hH
  -- Step 1: Uniform Lipschitz constant C₁ for all f i
  obtain ⟨C₁, hC₁_all⟩ : ∃ C₁ : ℝ≥0, ∀ i : ι, LipschitzWith C₁ (f i) := by
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · obtain ⟨C₁, hC₁⟩ := hH.exists_norm_le_of_le 0
      refine ⟨C₁, fun i => ?_⟩
      obtain ⟨Ki, hKi⟩ := hf_lip i
      refine AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le hKi.continuous
        fun x p hp => ?_
      have hsub := (hf_sol i).1.le_zero trivial hp
      simp only [zero_mul, zero_add] at hsub
      exact hC₁ x p hsub
    · let C₀ : ℝ := ⨆ y : E n, |H y 0|
      obtain ⟨C₁, hC₁⟩ := hH.exists_norm_le_of_le C₀
      refine ⟨C₁, fun i => ?_⟩
      obtain ⟨Ki, hKi⟩ := hf_lip i
      obtain ⟨M₀, hM₀⟩ := bound_lam_mul_of_solution hH_bdd hKi (hf_sol i)
      have hf_bdd : Bornology.IsBounded (Set.range (f i)) := by
        rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
        refine ⟨M₀ / lam, ?_⟩
        rintro _ ⟨x, rfl⟩
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, le_div_iff₀ hlam_pos]
        have h1 := hM₀ x
        rw [abs_mul, abs_of_pos hlam_pos] at h1
        linarith
      let Hlam : E n → E n → ℝ := fun x p => (1 / lam) * H x p
      have hHlam : IsCoerciveStaticHamiltonian Hlam :=
        isCoerciveStaticHamiltonian_const_mul hH (by positivity)
      have hf_sol_lam : IsStaticViscositySolution Set.univ (fun x r p => r + Hlam x p) (f i) := by
        constructor
        · intro x _ p hp
          have h := (hf_sol i).1 x trivial p hp
          have hmul := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hlam_pos.le) h
          dsimp only [Hlam]
          have hsimp : lam⁻¹ * (lam * f i x + H x p) = f i x + (1 / lam) * H x p := by
            field_simp [hlam_pos.ne']
          linarith
        · intro x _ p hp
          have h := (hf_sol i).2 x trivial p hp
          have hmul := mul_nonneg (inv_nonneg.mpr hlam_pos.le) h
          dsimp only [Hlam]
          have hsimp : lam⁻¹ * (lam * f i x + H x p) = f i x + (1 / lam) * H x p := by
            field_simp [hlam_pos.ne']
          linarith
      have habs := staticViscosity_abs_le_sup_zero hHlam hf_bdd hKi.continuous hf_sol_lam
      have hsup_eq : (⨆ y : E n, |Hlam y 0|) = (1 / lam) * C₀ := by
        have h_rw : (fun y : E n => |Hlam y 0|) = fun y : E n => (1 / lam) * |H y 0| := by
          ext y
          dsimp only [Hlam]
          rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / lam)]
        rw [h_rw]
        exact (Real.mul_iSup_of_nonneg (by positivity) (f := fun y : E n => |H y 0|)).symm
      refine AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le hKi.continuous
        fun x p hp => ?_
      have hsub := (hf_sol i).1.le_zero trivial hp
      have hfi_le : |f i x| ≤ (1 / lam) * C₀ := by rw [← hsup_eq]; exact habs x
      have hlb : -(1 / lam) * C₀ ≤ f i x := by linarith [(abs_le.mp hfi_le).1]
      have hlb_lam : -C₀ ≤ lam * f i x := by
        have h1 := mul_le_mul_of_nonneg_left hlb hlam_pos.le
        have h2 : lam * (-(1 / lam) * C₀) = -C₀ := by field_simp [hlam_pos.ne']
        linarith
      exact hC₁ x p (by linarith)
  -- Step 2: u = ⨅ i, f i is C₁-Lipschitz (hence continuous)
  let u : E n → ℝ := fun x => ⨅ i, f i x
  have hu_lip : LipschitzWith C₁ u := by
    rw [lipschitzWith_iff_dist_le_mul]
    have hle : ∀ a b : E n, u a - u b ≤ (C₁ : ℝ) * dist a b := fun a b => by
      have hinf : u a - (C₁ : ℝ) * dist a b ≤ u b := by
        refine le_ciInf fun i => ?_
        have hia : u a ≤ f i a := ciInf_le (hbdd a) i
        have hlip : dist (f i a) (f i b) ≤ (C₁ : ℝ) * dist a b :=
          lipschitzWith_iff_dist_le_mul.mp (hC₁_all i) a b
        rw [Real.dist_eq] at hlip
        linarith [(abs_le.mp hlip).2]
      linarith
    intro a b
    rw [Real.dist_eq, abs_le]
    refine ⟨?_, hle a b⟩
    have hsym := hle b a
    rw [dist_comm] at hsym
    linarith
  -- Step 3: Apply Lemma 1.29 to v i = -f i for both signs, then apply Theorem 2.34
  let v : ι → E n → ℝ := fun i => -f i
  have hv_bdd : ∀ x : E n, BddAbove (Set.range fun i => v i x) := by
    intro x
    obtain ⟨m, hm⟩ := hbdd x
    refine ⟨-m, ?_⟩
    rintro _ ⟨i, rfl⟩
    have : m ≤ f i x := hm ⟨i, rfl⟩
    dsimp only [v, Pi.neg_apply]
    linarith
  have hv_sup_eq : (fun x => ⨆ i, v i x) = -u := by
    ext x
    dsimp only [u, v, Pi.neg_apply]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun i => neg_le_neg (ciInf_le (hbdd x) i)
    · rw [neg_le]
      refine le_ciInf fun i => ?_
      have h1 : -f i x ≤ ⨆ j, -f j x := le_ciSup (hv_bdd x) i
      linarith
  have hv_cont : Continuous (fun x => ⨆ i, v i x) := by
    rw [hv_sup_eq]
    exact hu_lip.continuous.neg
  have hchar : ∀ i, ∀ x, ∀ p ∈ AnalysisBase.Convex.frechetSubdiff (f i) x,
      lam * f i x + H x p = 0 := fun i =>
    (isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_convex
      hH_bdd hH.uc_ball hH_conv (hC₁_all i)).mp (hf_sol i)
  -- Subsolution of F₁(x, r, q) = -lam * r + H x (-q) gives lam * u x + H x p ≤ 0 for p ∈ D⁻u(x)
  have hF₁_cont : ContinuousOn
      (fun q : E n × ℝ × E n => -lam * q.2.1 + H q.1 (-q.2.2))
      (Set.univ ×ˢ Set.univ ×ˢ Set.univ) := by
    have h1 : Continuous (fun q : E n × ℝ × E n => -lam * q.2.1) :=
      continuous_const.mul (continuous_fst.comp continuous_snd)
    have h2 : Continuous (fun q : E n × ℝ × E n => H q.1 (-q.2.2)) :=
      hH_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd).neg)
    exact (h1.add h2).continuousOn
  have hv_sub₁ : IsStaticViscositySubsolution Set.univ (fun x r q => -lam * r + H x (-q)) (-u) := by
    rw [← hv_sup_eq]
    refine isStaticViscositySubsolution_iSup isOpen_univ hF₁_cont
      (fun i => (hC₁_all i).continuous.neg.continuousOn) (fun i x _ q hq => ?_)
      (fun x _ => hv_bdd x) hv_cont.continuousOn
    have hq' : -q ∈ AnalysisBase.Convex.frechetSubdiff (f i) x := by
      have h := (frechetSubdiff_neg_iff (f i) x (-q)).mp
        (by simpa [v, frechetSuperdiffWithin_univ] using hq)
      exact h
    have heq := hchar i x (-q) hq'
    dsimp only [v, Pi.neg_apply]
    linarith
  -- Subsolution of F₂(x, r, q) = lam * r - H x (-q) gives 0 ≤ lam * u x + H x p for p ∈ D⁻u(x)
  have hF₂_cont : ContinuousOn
      (fun q : E n × ℝ × E n => lam * q.2.1 - H q.1 (-q.2.2))
      (Set.univ ×ˢ Set.univ ×ˢ Set.univ) := by
    have h1 : Continuous (fun q : E n × ℝ × E n => lam * q.2.1) :=
      continuous_const.mul (continuous_fst.comp continuous_snd)
    have h2 : Continuous (fun q : E n × ℝ × E n => H q.1 (-q.2.2)) :=
      hH_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd).neg)
    exact (h1.sub h2).continuousOn
  have hv_sub₂ : IsStaticViscositySubsolution Set.univ (fun x r q => lam * r - H x (-q)) (-u) := by
    rw [← hv_sup_eq]
    refine isStaticViscositySubsolution_iSup isOpen_univ hF₂_cont
      (fun i => (hC₁_all i).continuous.neg.continuousOn) (fun i x _ q hq => ?_)
      (fun x _ => hv_bdd x) hv_cont.continuousOn
    have hq' : -q ∈ AnalysisBase.Convex.frechetSubdiff (f i) x := by
      have h := (frechetSubdiff_neg_iff (f i) x (-q)).mp
        (by simpa [v, frechetSuperdiffWithin_univ] using hq)
      exact h
    have heq := hchar i x (-q) hq'
    dsimp only [v, Pi.neg_apply]
    linarith
  refine (isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_convex
    hH_bdd hH.uc_ball hH_conv hu_lip).mpr ?_
  intro x p hp
  have hnp : -p ∈ AnalysisBase.Convex.frechetSuperdiff (-u) x :=
    (frechetSubdiff_neg_iff u x p).mpr hp
  have hle := hv_sub₁.le_zero trivial hnp
  have hge := hv_sub₂.le_zero trivial hnp
  simp only [Pi.neg_apply, neg_neg] at hle hge
  linarith

end PDEBase.HamiltonJacobi
