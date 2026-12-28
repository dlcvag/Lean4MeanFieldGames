/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.PerronCauchyExistenceBump
import PDEBase.HamiltonJacobi.CauchyExistenceNoStructure
import PDEBase.HamiltonJacobi.ViscosityStability
import AnalysisBase.Lp.BumpKernel
import AnalysisBase.Sobolev.LipschitzMollification
import PDEBase.HamiltonJacobi.HamiltonianBounds

/-! # Cauchy problem with bounded Lipschitz initial data and no structure condition

This file proves two ingredients toward Chapter 4 homogenization without a Lipschitz structure
condition on `H`:

* `exists_viscositySolution_cauchy_of_constants`: Perron existence with the constants `C₀` and
  `L` supplied by the caller rather than hidden behind existential quantifiers, a project lemma
  related to, but not printed in, Theorem 1.36 of Tran, *Hamilton–Jacobi Equations: Theory and
  Applications* (`chapter1-HJ.tex`, lines 1814–1869). (Boundedness of `u₀` is not needed here.)
* `exists_viscositySolution_cauchy_of_lipschitz_data` and
  `cauchy_existence_uniqueness_lipschitz_data`:
  extension of Theorem 1.38 (`chapter1-HJ.tex`, line 1919) from `C¹` initial data to arbitrary
  bounded Lipschitz initial data `u₀ ∈ BUC(ℝ^d) ∩ Lip(ℝ^d)`. The book states this extension without
  proof; here it is proved by mollifying `u₀` against `bumpKernel`, applying Perron existence with
  uniform constants `(C₀, L)`, comparing pairs via `cauchy_comparison_of_lipschitz_solutions`, and
  passing to the uniform limit via `isViscositySolution_of_tendstoLocallyUniformly`.
-/

open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open AnalysisBase.Lp AnalysisBase.Sobolev
open scoped ContDiff RealInnerProductSpace NNReal Convolution

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma bdd_uc_of_lipschitz_strip {d : ℕ} {g : Eu d → ℝ}
    (hg : ∃ M : ℝ, ∀ x : Eu d, |g x| ≤ M) {u : ℝ × Eu d → ℝ} {L C : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hlip : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : Eu d,
      |u (t, x) - u (s, y)| ≤ L * ‖x - y‖ + C * |t - s|)
    (hinit : ∀ x : Eu d, u (0, x) = g x) {T : ℝ} (_hT : 0 < T) :
    Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ (Set.univ : Set (Eu d)))) ∧
      UniformContinuousOn u (Set.Icc 0 T ×ˢ (Set.univ : Set (Eu d))) := by
  obtain ⟨M, hM⟩ := hg
  refine ⟨?_, ?_⟩
  · refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := M + C * max T 0)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    have hq0 : 0 ≤ q.1 := hq.1.1
    have hqT : q.1 ≤ max T 0 := hq.1.2.trans (le_max_left _ _)
    have h := hlip q.1 hq0 0 le_rfl q.2 q.2
    rw [sub_self, norm_zero, mul_zero, zero_add, sub_zero, abs_of_nonneg hq0, hinit] at h
    have h1 := abs_le.mp h
    have h2 := abs_le.mp (hM q.2)
    have hCt : C * q.1 ≤ C * max T 0 := mul_le_mul_of_nonneg_left hqT hC
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have hl : LipschitzOnWith (Real.toNNReal (L + C)) u
        (Set.Icc 0 T ×ˢ (Set.univ : Set (Eu d))) := by
      refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
      have h := hlip p.1 hp.1.1 q.1 hq.1.1 p.2 q.2
      rw [Real.coe_toNNReal (L + C) (add_nonneg hL hC), Real.dist_eq, Prod.dist_eq]
      have h1 : ‖p.2 - q.2‖ ≤ max (dist p.1 q.1) (dist p.2 q.2) := by
        rw [← dist_eq_norm]; exact le_max_right _ _
      have h2 : |p.1 - q.1| ≤ max (dist p.1 q.1) (dist p.2 q.2) := by
        rw [← Real.dist_eq]; exact le_max_left _ _
      nlinarith
    exact hl.uniformContinuousOn

private lemma continuousOn_Ioi_of_lipschitz {d : ℕ} {u : ℝ × Eu d → ℝ} {L C : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hlip : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : Eu d,
      |u (t, x) - u (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) :
    ContinuousOn u (Set.Ioi 0 ×ˢ (Set.univ : Set (Eu d))) := by
  rw [(isOpen_Ioi.prod isOpen_univ).continuousOn_iff]
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have hLipOn : LipschitzOnWith (Real.toNNReal (L + C)) u
      (Set.Icc (0 : ℝ) (t + 1) ×ˢ (Set.univ : Set (Eu d))) := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
    have h := hlip p.1 hp.1.1 q.1 hq.1.1 p.2 q.2
    rw [Real.coe_toNNReal (L + C) (add_nonneg hL hC), Real.dist_eq, Prod.dist_eq]
    have h1 : ‖p.2 - q.2‖ ≤ max (dist p.1 q.1) (dist p.2 q.2) := by
      rw [← dist_eq_norm]; exact le_max_right _ _
    have h2 : |p.1 - q.1| ≤ max (dist p.1 q.1) (dist p.2 q.2) := by
      rw [← Real.dist_eq]; exact le_max_left _ _
    nlinarith
  have hmem : Set.Icc (0 : ℝ) (t + 1) ×ˢ (Set.univ : Set (Eu d)) ∈ 𝓝 (t, x) :=
    prod_mem_nhds (Icc_mem_nhds ht (by linarith)) univ_mem
  exact hLipOn.continuousOn.continuousAt hmem

private lemma isViscositySupersolution_add_const {d : ℕ} {I : Set ℝ}
    {H : ℝ → Eu d → (Eu d →L[ℝ] ℝ) → ℝ} {u : ℝ × Eu d → ℝ} (c : ℝ)
    (hu : IsViscositySupersolution I H u) :
    IsViscositySupersolution I H (fun p => u p + c) := by
  intro φ hφ t₀ ht₀ x₀ hmin
  have hmin' : IsLocalMinOn (fun p => u p - φ p) (I ×ˢ Set.univ) (t₀, x₀) := by
    filter_upwards [hmin] with p hp
    linarith
  exact hu φ hφ t₀ ht₀ x₀ hmin'

/-- **Perron existence for the Cauchy problem with given constants**, a project lemma
with no printed source. It is related to the existence part of Theorem 1.36 of Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter1-HJ.tex`, lines 1814–1869), but the
book never takes `C₀` and `L` as given, and its proof uses the comparison principle; the proof
here is the project's Lipschitz-in-`x` Perron construction, with the barriers `u₀ ∓ C₀ t` of
Theorem 1.34.

Given continuous `H`, `u₀ ∈ C¹(ℝ^d)` that is `L`-Lipschitz, `C₀ ≥ 0`, `L ≥ 0` with
`|H x (Du₀ x)| ≤ C₀` everywhere and coercivity `L ≤ ‖p‖ → C₀ ≤ H x p`, the Perron construction
`if 0 < t then perronLipSupremum H u₀ C₀ L (t, x) else u₀ x` solves `∂_t U + H(x, Du) = 0` on
`(0, ∞) × ℝ^d` with `U(0, ·) = u₀` and explicit joint Lipschitz bound
`|U(t, x) - U(s, y)| ≤ L ‖x - y‖ + C₀ |t - s|` for `t, s ≥ 0`. (Unlike
`exists_bounded_uc_viscositySolution_cauchy`, boundedness of `u₀` is not required.) -/
theorem exists_viscositySolution_cauchy_of_constants {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀)
    {C₀ L : ℝ} (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L)
    (hH_u₀ : ∀ x : EuclideanSpace ℝ (Fin d), |H x (fderiv ℝ u₀ x)| ≤ C₀)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin d), |u₀ x - u₀ y| ≤ L * ‖x - y‖)
    (hLcoer : ∀ (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      L ≤ ‖p‖ → C₀ ≤ H x p) :
    ∃ U : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x : EuclideanSpace ℝ (Fin d), U (0, x) = u₀ x) ∧
      IsViscositySolution (Ioi 0) (fun _ x p => H x p) U ∧
      (∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : EuclideanSpace ℝ (Fin d),
        |U (t, x) - U (s, y)| ≤ L * ‖x - y‖ + C₀ * |t - s|) := by
  let u := perronLipSupremum H u₀ C₀ L
  have hu_sub : IsViscositySubsolution (Set.Ioi 0) (fun _ x p => H x p) u :=
    perronLipSupremum_isViscositySubsolution hH_cont hu₀ hC₀ hL hH_u₀ hLip
  have hu_sup : IsViscositySupersolution (Set.Ioi 0) (fun _ x p => H x p) u :=
    perronLipSupremum_isViscositySupersolution hH_cont hu₀ hC₀ hL hH_u₀ hLip hLcoer
  have hu_bnd : ∀ t : ℝ, 0 < t → ∀ x, u₀ x - C₀ * t ≤ u (t, x) ∧ u (t, x) ≤ u₀ x + C₀ * t :=
    fun t ht x => perronLipSupremum_bounds hu₀ hC₀ hH_u₀ hLip (z := (t, x)) ⟨ht, trivial⟩
  let U : ℝ × Eu d → ℝ := fun z => if 0 < z.1 then u z else u₀ z.2
  have hU_init : ∀ x, U (0, x) = u₀ x := fun x => by
    dsimp only [U]
    split_ifs with h
    · exact (lt_irrefl 0 h).elim
    · rfl
  have hU_pos : ∀ t : ℝ, 0 < t → ∀ x, U (t, x) = u (t, x) := fun t ht x => by
    dsimp only [U]
    split_ifs
    rfl
  have hU_lip : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : Eu d,
      |U (t, x) - U (s, y)| ≤ L * ‖x - y‖ + C₀ * |t - s| := by
    have half : ∀ t : ℝ, 0 < t → ∀ x y : Eu d,
        |U (t, x) - U (0, y)| ≤ L * ‖x - y‖ + C₀ * |t - 0| := by
      intro t ht x y
      rw [hU_pos t ht, hU_init, sub_zero, abs_of_pos ht]
      have h1 := hu_bnd t ht x
      have h3 := abs_le.mp (hLip x y)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
    intro t ht s hs x y
    rcases ht.eq_or_lt with ht0 | htpos <;> rcases hs.eq_or_lt with hs0 | hspos
    · subst ht0; subst hs0
      rw [hU_init, hU_init, sub_self, abs_zero, mul_zero, add_zero]
      exact hLip x y
    · subst ht0
      have h := half s hspos y x
      rw [abs_sub_comm, norm_sub_rev, sub_zero] at h
      rw [zero_sub, abs_neg]
      exact h
    · subst hs0
      exact half t htpos x y
    · rw [hU_pos t htpos, hU_pos s hspos]
      exact perronLipSupremum_lipschitz_joint hu₀ hC₀ hH_u₀ hLip hspos htpos x y
  refine ⟨U, hU_init, ⟨?_, ?_⟩, hU_lip⟩
  · intro φ hφ t₀ ht₀ x₀ hmax
    have heq : Set.EqOn (fun p => U p - φ p) (fun p => u p - φ p) (Set.Ioi 0 ×ˢ Set.univ) := by
      intro p hp
      exact congrArg (· - φ p) (hU_pos p.1 hp.1 p.2)
    exact hu_sub φ hφ t₀ ht₀ x₀
      (hmax.congr (eventuallyEq_nhdsWithin_of_eqOn heq) ⟨ht₀, trivial⟩)
  · intro φ hφ t₀ ht₀ x₀ hmin
    have heq : Set.EqOn (fun p => U p - φ p) (fun p => u p - φ p) (Set.Ioi 0 ×ˢ Set.univ) := by
      intro p hp
      exact congrArg (· - φ p) (hU_pos p.1 hp.1 p.2)
    exact hu_sup φ hφ t₀ ht₀ x₀
      (hmin.congr (eventuallyEq_nhdsWithin_of_eqOn heq) ⟨ht₀, trivial⟩)

/-- **Theorem 1.38 for `u₀ ∈ BUC(ℝ^d) ∩ Lip(ℝ^d)` with explicit uniform constants** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, sentence after Theorem 1.38,
`chapter1-HJ.tex`, line 1919).

Assuming `H` is bounded on `ℝ^d × B̄(0, R)` and uniformly continuous on `ℝ^d × B(0, R)` for all
`R > 0`, `u₀` is bounded and `K`-Lipschitz, and `C₀ ≥ 0`, `L ≥ K` satisfy
`‖p‖ ≤ K → |H x p| ≤ C₀` and `L ≤ ‖p‖ → C₀ ≤ H x p`, there exists a viscosity solution `U` on
`(0, ∞) × ℝ^d` with `U(0, ·) = u₀` and the explicit joint Lipschitz bound `(L, C₀)`. (The book
states this extension without proof; here it is proved by mollifying `u₀`, solving with the same
explicit `(C₀, L)`, comparing pairs with `cauchy_comparison_of_lipschitz_solutions`, and taking
the uniform limit via `isViscositySolution_of_tendstoLocallyUniformly`.) -/
theorem exists_viscositySolution_cauchy_of_lipschitz_data {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ‖p‖ ≤ R → |H x p| ≤ M)
    (hH_buc : ∀ R : ℝ, 0 < R → UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) R))
    {K : ℝ≥0} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_bdd : ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), |u₀ x| ≤ M)
    (hu₀_lip : LipschitzWith K u₀)
    {C₀ L : ℝ} (hC₀ : 0 ≤ C₀) (hKL : (K : ℝ) ≤ L)
    (hH_K : ∀ (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      ‖p‖ ≤ (K : ℝ) → |H x p| ≤ C₀)
    (hLcoer : ∀ (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      L ≤ ‖p‖ → C₀ ≤ H x p) :
    ∃ U : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x : EuclideanSpace ℝ (Fin d), U (0, x) = u₀ x) ∧
      IsViscositySolution (Ioi 0) (fun _ x p => H x p) U ∧
      (∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : EuclideanSpace ℝ (Fin d),
        |U (t, x) - U (s, y)| ≤ L * ‖x - y‖ + C₀ * |t - s|) := by
  have hL : 0 ≤ L := K.coe_nonneg.trans hKL
  have hH_cont : Continuous (Function.uncurry H) := continuous_of_uniformContinuousOn_balls hH_buc
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k => by positivity
  have hδ_tend : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let ρ : ℕ → Eu d → ℝ := fun k => bumpKernel volume (δ k) (hδ_pos k)
  let u₀k : ℕ → Eu d → ℝ := fun k => ρ k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u₀
  have hu₀k_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (u₀k k) := fun k =>
    contDiff_mollify_lipschitz hu₀_lip (bumpKernel_contDiff volume (δ k) (hδ_pos k))
      (tsupport_bumpKernel volume (δ k) (hδ_pos k))
  have hu₀k_c1 : ∀ k, ContDiff ℝ 1 (u₀k k) := fun k =>
    (hu₀k_smooth k).of_le (by simp)
  have hu₀k_lip : ∀ k, LipschitzWith K (u₀k k) := fun k =>
    lipschitzWith_mollify hu₀_lip (bumpKernel_contDiff volume (δ k) (hδ_pos k)).continuous
      (bumpKernel_nonneg volume (δ k) (hδ_pos k))
      (tsupport_bumpKernel volume (δ k) (hδ_pos k))
      (integral_bumpKernel volume (δ k) (hδ_pos k))
  have hu₀k_lip_L : ∀ k, ∀ x y : Eu d, |u₀k k x - u₀k k y| ≤ L * ‖x - y‖ := by
    intro k x y
    have h := (hu₀k_lip k).dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right hKL (norm_nonneg _))
  have hH_u₀k : ∀ k, ∀ x : Eu d, |H x (fderiv ℝ (u₀k k) x)| ≤ C₀ := fun k x =>
    hH_K x _ (norm_fderiv_le_of_lipschitz ℝ (hu₀k_lip k))
  have hu₀k_sub : ∀ k, ∀ x : Eu d, |u₀k k x - u₀ x| ≤ (K : ℝ) * δ k := fun k x =>
    abs_mollify_sub_le (hδ_pos k).le hu₀_lip
      (bumpKernel_contDiff volume (δ k) (hδ_pos k)).continuous
      (bumpKernel_nonneg volume (δ k) (hδ_pos k))
      (tsupport_bumpKernel volume (δ k) (hδ_pos k))
      (integral_bumpKernel volume (δ k) (hδ_pos k)) x
  obtain ⟨M₀, hM₀⟩ := hu₀_bdd
  have hu₀k_bdd : ∀ k, ∃ M : ℝ, ∀ x : Eu d, |u₀k k x| ≤ M := fun k =>
    ⟨M₀ + (K : ℝ) * δ k, fun x => by
      have h1 := abs_add_le (u₀k k x - u₀ x) (u₀ x)
      rw [sub_add_cancel] at h1
      linarith [hu₀k_sub k x, hM₀ x]⟩
  have hex_k : ∀ k : ℕ, ∃ U : ℝ × Eu d → ℝ,
      (∀ x : Eu d, U (0, x) = u₀k k x) ∧
      IsViscositySolution (Ioi 0) (fun _ x p => H x p) U ∧
      (∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : Eu d,
        |U (t, x) - U (s, y)| ≤ L * ‖x - y‖ + C₀ * |t - s|) := fun k =>
    exists_viscositySolution_cauchy_of_constants hH_cont (hu₀k_c1 k) hC₀ hL
      (hH_u₀k k) (hu₀k_lip_L k) hLcoer
  choose Uk hUk_init hUk_sol hUk_lip using hex_k
  obtain ⟨MH, hMH⟩ := hH_bdd L
  have hH_ucL : UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.closedBall (0 : Eu d →L[ℝ] ℝ) L) :=
    (hH_buc (L + 1) (by linarith)).mono
      (Set.prod_mono Subset.rfl (Metric.closedBall_subset_ball (by linarith)))
  have hUk_le : ∀ k m : ℕ, ∀ t : ℝ, 0 ≤ t → ∀ x : Eu d,
      Uk k (t, x) ≤ Uk m (t, x) + (K : ℝ) * (δ k + δ m) := by
    intro k m t ht x
    have hT : 0 < t + 1 := by linarith
    let c : ℝ := (K : ℝ) * (δ k + δ m)
    let v : ℝ × Eu d → ℝ := fun z => Uk m z + c
    have hu_strip := bdd_uc_of_lipschitz_strip (hu₀k_bdd k) hL hC₀ (hUk_lip k) (hUk_init k) hT
    have hv_lip_all : ∀ t' : ℝ, 0 ≤ t' → ∀ s' : ℝ, 0 ≤ s' → ∀ x' y' : Eu d,
        |v (t', x') - v (s', y')| ≤ L * ‖x' - y'‖ + C₀ * |t' - s'| := by
      intro t' ht' s' hs' x' y'
      simpa only [v, add_sub_add_right_eq_sub] using hUk_lip m t' ht' s' hs' x' y'
    obtain ⟨Mm, hMm⟩ := hu₀k_bdd m
    have hv_bdd0 : ∃ M : ℝ, ∀ y : Eu d, |v (0, y)| ≤ M := by
      refine ⟨Mm + |c|, fun y => ?_⟩
      dsimp only [v]
      exact (abs_add_le (Uk m (0, y)) c).trans
        (add_le_add (by rw [hUk_init m y]; exact hMm y) le_rfl)
    have hv_strip := bdd_uc_of_lipschitz_strip hv_bdd0 hL hC₀ hv_lip_all (fun _ => rfl) hT
    have hu_x : ∀ s : ℝ, 0 ≤ s → ∀ x' y' : Eu d,
        |Uk k (s, x') - Uk k (s, y')| ≤ L * ‖x' - y'‖ := by
      intro s hs x' y'
      have h := hUk_lip k s hs s hs x' y'
      rwa [sub_self, abs_zero, mul_zero, add_zero] at h
    have hv_x : ∀ s : ℝ, 0 ≤ s → ∀ x' y' : Eu d,
        |v (s, x') - v (s, y')| ≤ L * ‖x' - y'‖ := by
      intro s hs x' y'
      have h := hv_lip_all s hs s hs x' y'
      rwa [sub_self, abs_zero, mul_zero, add_zero] at h
    have hu_sub : IsViscositySubsolution (Ioo 0 (t + 1)) (fun _ x p => H x p) (Uk k) :=
      isViscositySubsolution_mono isOpen_Ioo Ioo_subset_Ioi_self (hUk_sol k).1
    have hv_sup : IsViscositySupersolution (Ioo 0 (t + 1)) (fun _ x p => H x p) v :=
      isViscositySupersolution_add_const c
        (isViscositySupersolution_mono isOpen_Ioo Ioo_subset_Ioi_self (hUk_sol m).2)
    have hinit_le : ∀ y : Eu d, Uk k (0, y) ≤ v (0, y) := by
      intro y
      rw [hUk_init k y]
      change u₀k k y ≤ Uk m (0, y) + (K : ℝ) * (δ k + δ m)
      rw [hUk_init m y]
      have hk := (abs_le.mp (hu₀k_sub k y)).2
      have hm := (abs_le.mp (hu₀k_sub m y)).1
      linarith
    exact cauchy_comparison_of_lipschitz_solutions hT hL hMH hH_ucL
      hu_strip.1 hu_strip.2 hv_strip.1 hv_strip.2 hu_x hv_x hu_sub hv_sup hinit_le
      (t, x) ⟨⟨ht, by linarith⟩, trivial⟩
  have hUk_abs : ∀ k m : ℕ, ∀ t : ℝ, 0 ≤ t → ∀ x : Eu d,
      |Uk k (t, x) - Uk m (t, x)| ≤ (K : ℝ) * (δ k + δ m) := by
    intro k m t ht x
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have h1 := hUk_le k m t ht x; linarith
    · have h2 := hUk_le m k t ht x; linarith [add_comm (δ m) (δ k)]
  have hcauchy : ∀ z : ℝ × Eu d, 0 ≤ z.1 → CauchySeq (fun k => Uk k z) := by
    intro z hz
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim : Tendsto (fun k => (K : ℝ) * δ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hδ_tend.const_mul (K : ℝ)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
    refine ⟨N, fun k hk m hm => ?_⟩
    have hdk : (K : ℝ) * δ k < ε / 2 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg K.coe_nonneg (hδ_pos k).le)] using hN k hk
    have hdm : (K : ℝ) * δ m < ε / 2 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg K.coe_nonneg (hδ_pos m).le)] using hN m hm
    rw [Real.dist_eq]
    have hkm := hUk_abs k m z.1 hz z.2
    linarith
  have hex_lim : ∀ z : ℝ × Eu d, 0 ≤ z.1 → ∃ y : ℝ, Tendsto (fun k => Uk k z) atTop (𝓝 y) :=
    fun z hz => cauchySeq_tendsto_of_complete (hcauchy z hz)
  let U : ℝ × Eu d → ℝ := fun z =>
    if hz : 0 ≤ z.1 then Classical.choose (hex_lim z hz) else u₀ z.2
  have hU_pt : ∀ z : ℝ × Eu d, 0 ≤ z.1 → Tendsto (fun k => Uk k z) atTop (𝓝 (U z)) := by
    intro z hz
    dsimp only [U]
    split_ifs
    exact Classical.choose_spec (hex_lim z hz)
  have hU_rate : ∀ k : ℕ, ∀ z ∈ Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (Eu d)),
      |Uk k z - U z| ≤ (K : ℝ) * δ k := by
    intro k z hz
    have hlim : Tendsto (fun m => |Uk k z - Uk m z|) atTop (𝓝 |Uk k z - U z|) :=
      (tendsto_const_nhds.sub (hU_pt z hz.1)).abs
    have hbound : Tendsto (fun m => (K : ℝ) * (δ k + δ m)) atTop (𝓝 ((K : ℝ) * δ k)) := by
      have h1 : Tendsto (fun m => δ k + δ m) atTop (𝓝 (δ k + 0)) :=
        tendsto_const_nhds.add hδ_tend
      simpa only [add_zero] using h1.const_mul (K : ℝ)
    exact le_of_tendsto_of_tendsto hlim hbound
      (Eventually.of_forall fun m => hUk_abs k m z.1 hz.1 z.2)
  have hU_init : ∀ x : Eu d, U (0, x) = u₀ x := by
    intro x
    have h1 := hU_pt (0, x) le_rfl
    have h2 : Tendsto (fun k => Uk k (0, x)) atTop (𝓝 (u₀ x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hlim : Tendsto (fun k => (K : ℝ) * δ k) atTop (𝓝 0) := by
        simpa only [mul_zero] using hδ_tend.const_mul (K : ℝ)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
      refine ⟨N, fun k hk => ?_⟩
      rw [Real.dist_eq, hUk_init k x]
      have hk_lt : (K : ℝ) * δ k < ε := by
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg
          (mul_nonneg K.coe_nonneg (hδ_pos k).le)] using hN k hk
      exact (hu₀k_sub k x).trans_lt hk_lt
    exact tendsto_nhds_unique h1 h2
  have hU_lip : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : Eu d,
      |U (t, x) - U (s, y)| ≤ L * ‖x - y‖ + C₀ * |t - s| := by
    intro t ht s hs x y
    exact le_of_tendsto' (((hU_pt (t, x) ht).sub (hU_pt (s, y) hs)).abs)
      fun k => hUk_lip k t ht s hs x y
  have hU_tend_unif : TendstoUniformlyOn Uk U atTop (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun k => (K : ℝ) * δ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hδ_tend.const_mul (K : ℝ)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk z hz => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hk_lt : (K : ℝ) * δ k < ε := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg K.coe_nonneg (hδ_pos k).le)] using hN k hk
    exact (hU_rate k z hz).trans_lt hk_lt
  have hU_tend_local : TendstoLocallyUniformlyOn Uk U atTop (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    (hU_tend_unif.mono (Set.prod_mono Ioi_subset_Ici_self Subset.rfl)).tendstoLocallyUniformlyOn
  have hH_const_tend : TendstoLocallyUniformly
      (fun (_ : ℕ) (q : ℝ × Eu d × (Eu d →L[ℝ] ℝ)) => H q.2.1 q.2.2)
      (fun q => H q.2.1 q.2.2) atTop := by
    refine TendstoUniformly.tendstoLocallyUniformly ?_
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    exact Eventually.of_forall fun _ _ => by simpa only [dist_self] using hε
  refine ⟨U, hU_init, ?_, hU_lip⟩
  exact isViscositySolution_of_tendstoLocallyUniformly isOpen_Ioi
    (hH_cont.comp continuous_snd) hH_const_tend
    (fun k => continuousOn_Ioi_of_lipschitz hL hC₀ (hUk_lip k))
    hU_tend_local hUk_sol

/-- **Theorem 1.38 for bounded Lipschitz initial data** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, `chapter1-HJ.tex`, lines 1911–1919, with Remark 1.37 lines 1874–1909):
exact analogue of `cauchy_existence_uniqueness_no_structure` with `ContDiff ℝ 1 u₀` and bounded
derivative replaced by `LipschitzWith K u₀`. -/
theorem cauchy_existence_uniqueness_lipschitz_data {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ‖p‖ ≤ R → |H x p| ≤ M)
    (hH_buc : ∀ R : ℝ, 0 < R → UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) R))
    (hcoer : ∀ M : ℝ, ∃ R : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), R ≤ ‖p‖ → M ≤ H x p)
    {K : ℝ≥0} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_bdd : ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), |u₀ x| ≤ M)
    (hu₀_lip : LipschitzWith K u₀) :
    ∃ U : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x : EuclideanSpace ℝ (Fin d), U (0, x) = u₀ x) ∧
      (∀ T : ℝ, 0 < T →
        Bornology.IsBounded (U '' (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))) ∧
      (∀ T : ℝ, 0 < T →
        UniformContinuousOn U (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) ∧
      IsViscositySolution (Set.Ioi 0) (fun _ x p => H x p) U ∧
      (∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
        ∀ x y : EuclideanSpace ℝ (Fin d), |U (t, x) - U (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) ∧
      (∀ V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        (∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
          ∀ x y : EuclideanSpace ℝ (Fin d), |V (t, x) - V (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) →
        IsViscositySolution (Set.Ioi 0) (fun _ x p => H x p) V →
        (∀ x : EuclideanSpace ℝ (Fin d), V (0, x) = u₀ x) →
        ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin d), V (t, x) = U (t, x)) := by
  obtain ⟨MK, hMK⟩ := hH_bdd (K : ℝ)
  let C₀ : ℝ := max MK 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hH_K : ∀ (x : Eu d) (p : Eu d →L[ℝ] ℝ), ‖p‖ ≤ (K : ℝ) → |H x p| ≤ C₀ := fun x p hp =>
    (hMK x p hp).trans (le_max_left _ _)
  obtain ⟨R₀, hR₀⟩ := hcoer C₀
  let L : ℝ := max (K : ℝ) R₀
  have hKL : (K : ℝ) ≤ L := le_max_left _ _
  have hL : 0 ≤ L := K.coe_nonneg.trans hKL
  have hLcoer : ∀ (x : Eu d) (p : Eu d →L[ℝ] ℝ), L ≤ ‖p‖ → C₀ ≤ H x p := fun x p hp =>
    hR₀ x p ((le_max_right _ _).trans hp)
  obtain ⟨U, hU_init, hU_sol, hU_lip⟩ := exists_viscositySolution_cauchy_of_lipschitz_data
    hH_bdd hH_buc hu₀_bdd hu₀_lip hC₀ hKL hH_K hLcoer
  have hstrip : ∀ T : ℝ, 0 < T →
      Bornology.IsBounded (U '' (Set.Icc 0 T ×ˢ (Set.univ : Set (Eu d)))) ∧
      UniformContinuousOn U (Set.Icc 0 T ×ˢ (Set.univ : Set (Eu d))) := fun T hT =>
    bdd_uc_of_lipschitz_strip hu₀_bdd hL hC₀ hU_lip hU_init hT
  refine ⟨U, hU_init, fun T hT => (hstrip T hT).1, fun T hT => (hstrip T hT).2, hU_sol,
    ⟨L, C₀, hL, hC₀, hU_lip⟩, ?_⟩
  intro V hV_lip hV_sol hV_init t ht x
  exact cauchy_unique_of_lipschitz hH_bdd hH_buc hu₀_bdd hV_lip ⟨L, C₀, hL, hC₀, hU_lip⟩
    (fun T _ => isViscositySolution_mono isOpen_Ioo Ioo_subset_Ioi_self hV_sol)
    (fun T _ => isViscositySolution_mono isOpen_Ioo Ioo_subset_Ioi_self hU_sol)
    hV_init hU_init t ht x

end PDEBase.HamiltonJacobi

end
