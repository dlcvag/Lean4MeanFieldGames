/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.SecondOrderTest

/-!
# Classical weak maximum principle, comparison, and uniqueness (Gilbarg–Trudinger §3.1)

This module establishes the classical weak maximum principle, its extension to nonpositive
zeroth-order coefficients, and the comparison and uniqueness principles for second-order elliptic
operators `Lu = aⁱʲ D_{ij} u + bⁱ D_i u + c u` under Gilbarg and Trudinger's minimal pointwise
ellipticity and bounded-ratio hypotheses (`|bⁱ| / λ ≤ β`), following D. Gilbarg and
N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order* (Springer, 2001),
Chapter 3, Section 3.1, Theorem 3.1 (p. 32), Corollary 3.2 (p. 33), and Theorem 3.3 (p. 33).

## Main declarations

* `PDEBase.Elliptic.gt_weak_maximum_principle`, `PDEBase.Elliptic.gt_weak_minimum_principle`:
  Gilbarg–Trudinger, Theorem 3.1, p. 32 (`GT-Weak-Maximum-Principle`).
* `PDEBase.Elliptic.gt_weak_maximum_principle_nonpos_zeroth_order`,
  `PDEBase.Elliptic.gt_weak_minimum_principle_nonpos_zeroth_order`,
  `PDEBase.Elliptic.gt_sup_abs_eq_frontier`: Gilbarg–Trudinger, Corollary 3.2, p. 33
  (`GT-Weak-Maximum-Principle-Nonpos-Zeroth-Order`).
* `PDEBase.Elliptic.gt_comparison_principle`, `PDEBase.Elliptic.gt_dirichlet_uniqueness`:
  Gilbarg–Trudinger, Theorem 3.3, p. 33 (`GT-Comparison-And-Uniqueness`).
-/

open Set Filter Topology
open scoped BigOperators

noncomputable section

namespace PDEBase.Elliptic

/-! ### Private helpers for the Gilbarg–Trudinger operator -/

/-- The Gilbarg–Trudinger principal + first-order operator `L₀ u = aⁱʲ D_{ij} u + bⁱ D_i u`. -/
private def gtL0 {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n,
      a x i j * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
    ∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1)

private lemma gtL0_neg {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (x : EuclideanSpace ℝ (Fin n)) :
    gtL0 a b (-u) x = -gtL0 a b u x := by
  have h1 : fderiv ℝ (-u) = -(fderiv ℝ u) := by
    ext y v
    simp [fderiv_neg]
  have h2 : fderiv ℝ (fderiv ℝ (-u)) x = -(fderiv ℝ (fderiv ℝ u) x) := by
    rw [h1, fderiv_neg]
  unfold gtL0
  rw [h2, h1]
  simp only [Pi.neg_apply, neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

private lemma gtL0_sub {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    gtL0 a b (u - v) x = gtL0 a b u x - gtL0 a b v x := by
  have h1 : ∀ y ∈ U, fderiv ℝ (u - v) y = fderiv ℝ u y - fderiv ℝ v y := fun y hy => by
    have huy : DifferentiableAt ℝ u y :=
      (hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hvy : DifferentiableAt ℝ v y :=
      (hv.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    exact (huy.hasFDerivAt.sub hvy.hasFDerivAt).fderiv
  have h1_ev : fderiv ℝ (u - v) =ᶠ[𝓝 x] fun y => fderiv ℝ u y - fderiv ℝ v y :=
    Filter.eventually_of_mem (hU.mem_nhds hx) h1
  have hDu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by decide)).differentiableAt
      (by simp)
  have hDv : DifferentiableAt ℝ (fderiv ℝ v) x :=
    ((hv.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by decide)).differentiableAt
      (by simp)
  have h2 : fderiv ℝ (fderiv ℝ (u - v)) x =
      fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x := by
    rw [h1_ev.fderiv_eq]
    exact (hDu.hasFDerivAt.sub hDv.hasFDerivAt).fderiv
  unfold gtL0
  simp only [h1 x hx, h2, sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma gtL0_add_exp {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (ε : ℝ) :
    gtL0 a b (fun y => u y + ε * Real.exp (ℓ y)) x =
      gtL0 a b u x +
        ε * Real.exp (ℓ x) *
          ((∑ i : Fin n, ∑ j : Fin n,
              a x i j * ℓ (EuclideanSpace.single i 1) * ℓ (EuclideanSpace.single j 1)) +
            ∑ i : Fin n, b x i * ℓ (EuclideanSpace.single i 1)) := by
  have hE : ∀ y, HasFDerivAt (fun z => Real.exp (ℓ z)) (Real.exp (ℓ y) • ℓ) y :=
    fun y => ℓ.hasFDerivAt.exp
  have hu_at : ContDiffAt ℝ 2 u x := hu.contDiffAt (hU.mem_nhds hx)
  have hDu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu_at.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have hfirst : ∀ y ∈ U, fderiv ℝ (fun z => u z + ε * Real.exp (ℓ z)) y =
      fderiv ℝ u y + ε • (Real.exp (ℓ y) • ℓ) := fun y hy => by
    have hy' : DifferentiableAt ℝ u y :=
      (hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    exact (hy'.hasFDerivAt.add ((hE y).const_mul ε)).fderiv
  have hsecond : HasFDerivAt (fun y => fderiv ℝ u y + ε • (Real.exp (ℓ y) • ℓ))
      (fderiv ℝ (fderiv ℝ u) x + ε • (Real.exp (ℓ x) • ℓ).smulRight ℓ) x :=
    hDu.hasFDerivAt.add (((hE x).smul_const ℓ).const_smul ε)
  have hsec_eq : fderiv ℝ (fderiv ℝ fun z => u z + ε * Real.exp (ℓ z)) x =
      fderiv ℝ (fderiv ℝ u) x + ε • (Real.exp (ℓ x) • ℓ).smulRight ℓ := by
    have : fderiv ℝ (fun z => u z + ε * Real.exp (ℓ z)) =ᶠ[𝓝 x]
        fun y => fderiv ℝ u y + ε • (Real.exp (ℓ y) • ℓ) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) hfirst
    rw [this.fderiv_eq]
    exact hsecond.fderiv
  have h2 : ∀ i j, fderiv ℝ (fderiv ℝ fun z => u z + ε * Real.exp (ℓ z)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ε * Real.exp (ℓ x) * (ℓ (EuclideanSpace.single i 1) * ℓ (EuclideanSpace.single j 1)) :=
    fun i j => by
      rw [hsec_eq]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
      ring
  have h1 : ∀ i, fderiv ℝ (fun z => u z + ε * Real.exp (ℓ z)) x (EuclideanSpace.single i 1) =
      fderiv ℝ u x (EuclideanSpace.single i 1) +
        ε * Real.exp (ℓ x) * ℓ (EuclideanSpace.single i 1) :=
    fun i => by
      rw [hfirst x hx]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
  unfold gtL0
  simp only [h2, h1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hA : ∑ i : Fin n, ∑ j : Fin n,
      a x i j * (ε * Real.exp (ℓ x) *
        (ℓ (EuclideanSpace.single i 1) * ℓ (EuclideanSpace.single j 1))) =
      ∑ i : Fin n, ∑ j : Fin n,
        ε * Real.exp (ℓ x) *
          (a x i j * ℓ (EuclideanSpace.single i 1) * ℓ (EuclideanSpace.single j 1)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hB : ∑ i : Fin n, b x i * (ε * Real.exp (ℓ x) * ℓ (EuclideanSpace.single i 1)) =
      ∑ i : Fin n, ε * Real.exp (ℓ x) * (b x i * ℓ (EuclideanSpace.single i 1)) := by
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hA, hB]
  ring

/-- A bounded nonempty open subset of a positive-dimensional Euclidean space has nonempty
frontier. -/
lemma frontier_nonempty_of_isBounded_nonempty {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUb : Bornology.IsBounded U) (hUne : U.Nonempty) :
    (frontier U).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hclopen : IsClopen U := by
    rw [isClopen_iff_frontier_eq_empty]
    exact h
  have hne_univ : U ≠ univ := by
    intro huniv
    rw [huniv] at hUb
    obtain ⟨C, hC⟩ := hUb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    have hmem : ((max C 0 + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) C := hC (mem_univ _)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one] at hmem
    linarith [le_max_left C 0]
  have hconn := isClopen_iff.mp hclopen
  rcases hconn with rfl | rfl
  · exact hUne.ne_empty rfl
  · exact hne_univ rfl

private lemma sSup_image_eq_sSup_frontier {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (closure U))
    (hmax : ∀ x ∈ closure U, g x ≤ sSup (g '' frontier U)) :
    sSup (g '' U) = sSup (g '' frontier U) := by
  have hKne : (frontier U).Nonempty := frontier_nonempty_of_isBounded_nonempty hn hUb hUne
  have hcl_comp : IsCompact (closure U) := hUb.isCompact_closure
  have hbdd_cl : BddAbove (g '' closure U) := hcl_comp.bddAbove_image hg
  have hbdd_U : BddAbove (g '' U) := hbdd_cl.mono (image_mono subset_closure)
  apply le_antisymm
  · refine csSup_le (hUne.image g) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmax x (subset_closure hx)
  · refine csSup_le (hKne.image g) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hycl : y ∈ closure U := frontier_subset_closure hy
    have hcl_le : g y ≤ sSup (g '' U) := by
      have hmem : g y ∈ closure (g '' U) := by
        have hcont_at : ContinuousWithinAt g (closure U) y := hg y hycl
        have hnhds : Tendsto g (𝓝[U] y) (𝓝 (g y)) :=
          hcont_at.tendsto.mono_left (nhdsWithin_mono y subset_closure)
        have : (𝓝[U] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hycl
        exact mem_closure_of_tendsto hnhds (eventually_of_mem self_mem_nhdsWithin fun x hx =>
          mem_image_of_mem g hx)
      have hle_set : g '' U ⊆ Iic (sSup (g '' U)) := fun z hz => le_csSup hbdd_U hz
      exact closure_minimal hle_set isClosed_Iic hmem
    exact hcl_le

/-! ### Theorem 3.1 (Weak Maximum Principle, p. 32) -/

/-- **Weak maximum principle** (`GT-Weak-Maximum-Principle`, D. Gilbarg and N. S. Trudinger,
*Elliptic Partial Differential Equations of Second Order*, §3.1, Theorem 3.1, printed p. 32).
Let `U ⊆ ℝⁿ` (`n > 0`) be a bounded nonempty open set, let `a` be symmetric and pointwise elliptic
with positive lower eigenvalue bound `lam`, and suppose `|b x i| ≤ β * lam x` on `U` for some
`β ≥ 0`. If `u ∈ C²(U) ∩ C⁰(closure U)` satisfies `aⁱʲ D_{ij} u + bⁱ D_i u ≥ 0` on `U`, then `u`
attains its maximum over `closure U` on `frontier U` and `sSup (u '' U) = sSup (u '' frontier U)`.

Comparison with the source's wording:
* Positive dimension `0 < n` and `U.Nonempty` are made explicit (to ensure `frontier U` is
  nonempty), while connectedness of `U` is not needed.
* `lam x` is any positive lower bound for the least eigenvalue of `a x`
  (`lam x * ∑ ξᵢ² ≤ aⁱʲ ξᵢ ξⱼ`), and the operator is written directly with Gilbarg–Trudinger's
  sign `+aⁱʲ D_{ij} + bⁱ D_i`. -/
theorem gt_weak_maximum_principle {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {lam : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_symm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hlam_pos : ∀ x ∈ U, 0 < lam x)
    (ha_ellip : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      lam x * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb_ratio : ∃ β : ℝ, 0 ≤ β ∧ ∀ x ∈ U, ∀ i, |b x i| ≤ β * lam x)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (huc : ContinuousOn u (closure U))
    (hLu : ∀ x ∈ U,
      0 ≤ (∑ i : Fin n, ∑ j : Fin n,
            a x i j * fderiv ℝ (fderiv ℝ u) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          ∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1)) :
    (∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ u y) ∧
      sSup (u '' U) = sSup (u '' frontier U) := by
  obtain ⟨β, hβ, hb_bound⟩ := hb_ratio
  have hKne : (frontier U).Nonempty := frontier_nonempty_of_isBounded_nonempty hn hUb hUne
  have hK_comp : IsCompact (frontier U) :=
    hUb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  -- Strict case helper: if `L₀ v > 0` on `U`, `v` attains its maximum on `frontier U`
  have hstrict : ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 v U → ContinuousOn v (closure U) →
      (∀ x ∈ U, 0 < gtL0 a b v x) →
      ∃ y ∈ frontier U, ∀ x ∈ closure U, v x ≤ v y := by
    intro v hv hvc hLv
    obtain ⟨y, hycl, hmax⟩ := hUb.isCompact_closure.exists_isMaxOn (hUne.mono subset_closure) hvc
    by_cases hyU : y ∈ U
    · exfalso
      have hloc : IsLocalMax v y := by
        filter_upwards [hU.mem_nhds hyU] with z hz
        exact hmax (subset_closure hz)
      have hpsd : ∀ ξ : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, a y i j * ξ i * ξ j := fun ξ =>
        (mul_nonneg (hlam_pos y hyU).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
          (ha_ellip y hyU ξ)
      have htest := PDEBase.spatial_operator_nonneg_of_isLocalMax
        (ha_symm y hyU) hpsd (β := fun i => -b y i) (hv.contDiffAt (hU.mem_nhds hyU)) hloc
      have hL_nonpos : gtL0 a b v y ≤ 0 := by
        unfold gtL0
        simp only [neg_mul, Finset.sum_neg_distrib] at htest
        linarith
      linarith [hLv y hyU]
    · exact ⟨y, ⟨hycl, by rwa [hU.interior_eq]⟩, fun x hx => hmax hx⟩
  -- Perturb `u` by `ε * exp (γ * x₀)` with `γ = β + 1`
  set i₀ : Fin n := ⟨0, hn⟩
  set γ : ℝ := β + 1
  have hγ_pos : 0 < γ := by linarith
  let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    γ • (EuclideanSpace.proj i₀)
  have hℓ_single : ∀ i : Fin n, ℓ (EuclideanSpace.single i 1) = if i = i₀ then γ else 0 := by
    intro i
    simp only [ℓ, smul_apply, smul_eq_mul]
    by_cases hi : i = i₀
    · subst hi
      simp [EuclideanSpace.single]
    · simp [hi, EuclideanSpace.single]
  have hL0_exp_pos : ∀ x ∈ U,
      0 < (∑ i : Fin n, ∑ j : Fin n,
            a x i j * ℓ (EuclideanSpace.single i 1) * ℓ (EuclideanSpace.single j 1)) +
          ∑ i : Fin n, b x i * ℓ (EuclideanSpace.single i 1) := by
    intro x hx
    have hdiag : lam x ≤ a x i₀ i₀ := by
      have h := ha_ellip x hx (fun i => if i = i₀ then 1 else 0)
      have h1 : ∑ i : Fin n, (if i = i₀ then (1 : ℝ) else 0) ^ 2 = 1 := by
        simp
      have h2 : ∑ i : Fin n, ∑ j : Fin n,
          a x i j * (if i = i₀ then (1 : ℝ) else 0) * (if j = i₀ then (1 : ℝ) else 0) =
          a x i₀ i₀ := by
        simp
      rw [h1, mul_one, h2] at h
      exact h
    have hsum2 : ∑ i : Fin n, ∑ j : Fin n,
        a x i j * ℓ (EuclideanSpace.single i 1) * ℓ (EuclideanSpace.single j 1) =
        γ ^ 2 * a x i₀ i₀ := by
      simp_rw [hℓ_single]
      simp [sq]
      ring
    have hsum1 : ∑ i : Fin n, b x i * ℓ (EuclideanSpace.single i 1) = γ * b x i₀ := by
      simp_rw [hℓ_single]
      simp [mul_comm]
    rw [hsum2, hsum1]
    have hb0 : -(β * lam x) ≤ b x i₀ := (abs_le.mp (hb_bound x hx i₀)).1
    have h1 : γ ^ 2 * lam x ≤ γ ^ 2 * a x i₀ i₀ :=
      mul_le_mul_of_nonneg_left hdiag (sq_nonneg γ)
    have h2 : -(γ * (β * lam x)) ≤ γ * b x i₀ := by nlinarith
    have h3 : 0 < lam x * (γ ^ 2 - γ * β) := by
      have hfactor : γ ^ 2 - γ * β = γ := by dsimp only [γ]; ring
      rw [hfactor]
      exact mul_pos (hlam_pos x hx) hγ_pos
    nlinarith
  -- Boundary maximum of `u`
  obtain ⟨y₀, hy₀, hy₀_max⟩ := hK_comp.exists_isMaxOn hKne (huc.mono frontier_subset_closure)
  -- Upper bound on `exp (ℓ x)` over compact `closure U`
  obtain ⟨M, hM⟩ := hUb.isCompact_closure.bddAbove_image
    (Real.continuous_exp.comp ℓ.continuous).continuousOn
  have hmax_cl : ∀ x ∈ closure U, u x ≤ u y₀ := by
    intro x hx
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ : ℝ := ε / (max M 1)
    have hδ : 0 < δ := div_pos hε (lt_of_lt_of_le zero_lt_one (le_max_right M 1))
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun z => u z + δ * Real.exp (ℓ z)
    have hv_cd : ContDiffOn ℝ 2 v U :=
      hu.add (contDiffOn_const.mul (Real.contDiff_exp.comp ℓ.contDiff).contDiffOn)
    have hv_cont : ContinuousOn v (closure U) :=
      huc.add (continuousOn_const.mul (Real.continuous_exp.comp ℓ.continuous).continuousOn)
    have hv_L : ∀ z ∈ U, 0 < gtL0 a b v z := by
      intro z hz
      rw [gtL0_add_exp hU hu hz ℓ δ]
      have h1 : 0 ≤ gtL0 a b u z := hLu z hz
      have h2 : 0 < δ * Real.exp (ℓ z) *
          ((∑ i : Fin n, ∑ j : Fin n,
              a z i j * ℓ (EuclideanSpace.single i 1) * ℓ (EuclideanSpace.single j 1)) +
            ∑ i : Fin n, b z i * ℓ (EuclideanSpace.single i 1)) :=
        mul_pos (mul_pos hδ (Real.exp_pos _)) (hL0_exp_pos z hz)
      linarith
    obtain ⟨y, hyf, hymax⟩ := hstrict v hv_cd hv_cont hv_L
    have hxy : v x ≤ v y := hymax x hx
    have hExp_y : Real.exp (ℓ y) ≤ max M 1 :=
      (hM ⟨y, frontier_subset_closure hyf, rfl⟩).trans (le_max_left M 1)
    have hExp_x : 0 < δ * Real.exp (ℓ x) := mul_pos hδ (Real.exp_pos _)
    have huy : u y ≤ u y₀ := hy₀_max hyf
    have hδM : δ * Real.exp (ℓ y) ≤ ε := by
      calc δ * Real.exp (ℓ y) ≤ δ * max M 1 := mul_le_mul_of_nonneg_left hExp_y hδ.le
        _ = ε := div_mul_cancel₀ ε (lt_of_lt_of_le zero_lt_one (le_max_right M 1)).ne'
    dsimp only [v] at hxy
    linarith
  refine ⟨⟨y₀, hy₀, hmax_cl⟩, ?_⟩
  refine sSup_image_eq_sSup_frontier hn hUb hUne huc fun x hx => ?_
  have hbdd_K : BddAbove (u '' frontier U) :=
    hK_comp.bddAbove_image (huc.mono frontier_subset_closure)
  exact (hmax_cl x hx).trans (le_csSup hbdd_K ⟨y₀, hy₀, rfl⟩)

/-- **Weak minimum principle** (`GT-Weak-Maximum-Principle`, D. Gilbarg and N. S. Trudinger,
*Elliptic Partial Differential Equations of Second Order*, §3.1, Theorem 3.1, printed p. 32).
Dual form of `gt_weak_maximum_principle` for supersolutions `aⁱʲ D_{ij} u + bⁱ D_i u ≤ 0`. -/
theorem gt_weak_minimum_principle {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {lam : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_symm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hlam_pos : ∀ x ∈ U, 0 < lam x)
    (ha_ellip : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      lam x * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb_ratio : ∃ β : ℝ, 0 ≤ β ∧ ∀ x ∈ U, ∀ i, |b x i| ≤ β * lam x)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (huc : ContinuousOn u (closure U))
    (hLu : ∀ x ∈ U,
      (∑ i : Fin n, ∑ j : Fin n,
          a x i j * fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        ∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) ≤ 0) :
    (∃ y ∈ frontier U, ∀ x ∈ closure U, u y ≤ u x) ∧
      sInf (u '' U) = sInf (u '' frontier U) := by
  have hLneg : ∀ x ∈ U, 0 ≤ gtL0 a b (-u) x := fun x hx => by
    rw [gtL0_neg x]
    exact neg_nonneg.mpr (hLu x hx)
  obtain ⟨⟨y, hy, hmax⟩, hsup⟩ := gt_weak_maximum_principle hn hU hUb hUne ha_symm hlam_pos
    ha_ellip hb_ratio hu.neg huc.neg hLneg
  refine ⟨⟨y, hy, fun x hx => by linarith [hmax x hx]⟩, ?_⟩
  have hneg_img : ∀ s : Set (EuclideanSpace ℝ (Fin n)), (-u) '' s = -(u '' s) := by
    intro s
    ext r
    simp only [mem_image, Set.mem_neg, Pi.neg_apply]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, by linarith⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, by linarith⟩⟩
  change sSup ((-u) '' U) = sSup ((-u) '' frontier U) at hsup
  rw [hneg_img, hneg_img, Real.sSup_neg, Real.sSup_neg] at hsup
  linarith

/-! ### Corollary 3.2 (Nonpositive zeroth-order coefficient, p. 33) -/

/-- **Weak maximum principle with nonpositive zeroth-order term**
(`GT-Weak-Maximum-Principle-Nonpos-Zeroth-Order`, D. Gilbarg and N. S. Trudinger,
*Elliptic Partial Differential Equations of Second Order*, §3.1, Corollary 3.2, eq. (3.8),
printed p. 33).
If `c ≤ 0` and `aⁱʲ D_{ij} u + bⁱ D_i u + c u ≥ 0` on `U`, then `u x ≤ sSup (u⁺ '' frontier U)`
for all `x ∈ closure U` and `sSup (u '' U) ≤ sSup (u⁺ '' frontier U)`. -/
theorem gt_weak_maximum_principle_nonpos_zeroth_order {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c lam : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_symm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hlam_pos : ∀ x ∈ U, 0 < lam x)
    (ha_ellip : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      lam x * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb_ratio : ∃ β : ℝ, 0 ≤ β ∧ ∀ x ∈ U, ∀ i, |b x i| ≤ β * lam x)
    (hc : ∀ x ∈ U, c x ≤ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (huc : ContinuousOn u (closure U))
    (hLu : ∀ x ∈ U,
      0 ≤ (∑ i : Fin n, ∑ j : Fin n,
            a x i j * fderiv ℝ (fderiv ℝ u) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          (∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1)) + c x * u x) :
    (∀ x ∈ closure U, u x ≤ sSup ((fun y => max (u y) 0) '' frontier U)) ∧
      sSup (u '' U) ≤ sSup ((fun y => max (u y) 0) '' frontier U) := by
  have hKne : (frontier U).Nonempty := frontier_nonempty_of_isBounded_nonempty hn hUb hUne
  have hK_comp : IsCompact (frontier U) :=
    hUb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hpos_cont : ContinuousOn (fun y => max (u y) 0) (frontier U) :=
    (huc.mono frontier_subset_closure).sup continuousOn_const
  have hbdd_pos : BddAbove ((fun y => max (u y) 0) '' frontier U) :=
    hK_comp.bddAbove_image hpos_cont
  set M : ℝ := sSup ((fun y => max (u y) 0) '' frontier U)
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨y, hy⟩ := hKne
    exact (le_max_right (u y) 0).trans (le_csSup hbdd_pos ⟨y, hy, rfl⟩)
  have hle_M : ∀ x ∈ closure U, u x ≤ M := by
    -- Consider the open subset `U⁺ = {x ∈ U | 0 < u x}`
    set Upos : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ U | 0 < u x}
    have hUpos_sub : Upos ⊆ U := fun _ hx => hx.1
    have hUpos_open : IsOpen Upos := by
      have hcont_U : ContinuousOn u U := huc.mono subset_closure
      exact hcont_U.isOpen_inter_preimage hU isOpen_Ioi
    by_cases hne : Upos.Nonempty
    · have hUpos_bdd : Bornology.IsBounded Upos := hUb.subset hUpos_sub
      obtain ⟨β, hβ, hb_bound⟩ := hb_ratio
      have hL0_pos : ∀ x ∈ Upos, 0 ≤ gtL0 a b u x := by
        intro x hx
        have h1 := hLu x hx.1
        have h2 : c x * u x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hc x hx.1) hx.2.le
        unfold gtL0
        linarith
      obtain ⟨y, hyf, hymax⟩ :=
        (gt_weak_maximum_principle hn hUpos_open hUpos_bdd hne
          (fun x hx => ha_symm x (hUpos_sub hx))
          (fun x hx => hlam_pos x (hUpos_sub hx))
          (fun x hx => ha_ellip x (hUpos_sub hx))
          ⟨β, hβ, fun x hx => hb_bound x (hUpos_sub hx)⟩
          (hu.mono hUpos_sub) (huc.mono (closure_mono hUpos_sub)) hL0_pos).1
      have huy_le_M : u y ≤ M := by
        by_cases hyU : y ∈ U
        · have hy_not : y ∉ Upos := by
            intro hm
            exact hyf.2 (hUpos_open.interior_eq.symm ▸ hm)
          have huy_le0 : u y ≤ 0 := by
            by_contra hpos
            push Not at hpos
            exact hy_not ⟨hyU, hpos⟩
          exact huy_le0.trans hM_nonneg
        · have hyfU : y ∈ frontier U :=
            ⟨closure_mono hUpos_sub hyf.1, by rwa [hU.interior_eq]⟩
          exact (le_max_left (u y) 0).trans (le_csSup hbdd_pos ⟨y, hyfU, rfl⟩)
      intro x hx
      by_cases hxU : x ∈ U
      · by_cases hxpos : 0 < u x
        · exact (hymax x (subset_closure ⟨hxU, hxpos⟩)).trans huy_le_M
        · push Not at hxpos
          exact hxpos.trans hM_nonneg
      · have hxf : x ∈ frontier U := ⟨hx, by rwa [hU.interior_eq]⟩
        exact (le_max_left (u x) 0).trans (le_csSup hbdd_pos ⟨x, hxf, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      intro x hx
      by_cases hxU : x ∈ U
      · have hx_le0 : u x ≤ 0 := by
          by_contra hpos
          push Not at hpos
          have hm : x ∈ Upos := ⟨hxU, hpos⟩
          rw [hne] at hm
          exact hm
        exact hx_le0.trans hM_nonneg
      · have hxf : x ∈ frontier U := ⟨hx, by rwa [hU.interior_eq]⟩
        exact (le_max_left (u x) 0).trans (le_csSup hbdd_pos ⟨x, hxf, rfl⟩)
  refine ⟨hle_M, csSup_le (hUne.image u) ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hle_M x (subset_closure hx)

/-- **Weak minimum principle with nonpositive zeroth-order term**
(`GT-Weak-Maximum-Principle-Nonpos-Zeroth-Order`, D. Gilbarg and N. S. Trudinger,
*Elliptic Partial Differential Equations of Second Order*, §3.1, Corollary 3.2, eq. (3.8),
printed p. 33). -/
theorem gt_weak_minimum_principle_nonpos_zeroth_order {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c lam : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_symm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hlam_pos : ∀ x ∈ U, 0 < lam x)
    (ha_ellip : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      lam x * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb_ratio : ∃ β : ℝ, 0 ≤ β ∧ ∀ x ∈ U, ∀ i, |b x i| ≤ β * lam x)
    (hc : ∀ x ∈ U, c x ≤ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (huc : ContinuousOn u (closure U))
    (hLu : ∀ x ∈ U,
      (∑ i : Fin n, ∑ j : Fin n,
          a x i j * fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1)) + c x * u x ≤ 0) :
    (∀ x ∈ closure U, sInf ((fun y => min (u y) 0) '' frontier U) ≤ u x) ∧
      sInf ((fun y => min (u y) 0) '' frontier U) ≤ sInf (u '' U) := by
  have hLneg : ∀ x ∈ U, 0 ≤ gtL0 a b (-u) x + c x * (-u) x := fun x hx => by
    rw [gtL0_neg x]
    unfold gtL0
    simp only [Pi.neg_apply, mul_neg]
    linarith [hLu x hx]
  obtain ⟨hmax_cl, hmax_U⟩ := gt_weak_maximum_principle_nonpos_zeroth_order hn hU hUb hUne
    ha_symm hlam_pos ha_ellip hb_ratio hc hu.neg huc.neg hLneg
  have hmin_eq : sSup ((fun y => max ((-u) y) 0) '' frontier U) =
      -sInf ((fun y => min (u y) 0) '' frontier U) := by
    have hneg_max : ∀ r : ℝ, max (-r) 0 = -min r 0 := fun r => by
      rcases le_total r 0 with h | h
      · rw [min_eq_left h, max_eq_left (neg_nonneg.mpr h)]
      · rw [min_eq_right h, max_eq_right (neg_nonpos.mpr h), neg_zero]
    have hset : (fun y => max ((-u) y) 0) '' frontier U =
        -((fun y => min (u y) 0) '' frontier U) := by
      ext r
      simp only [mem_image, Set.mem_neg, Pi.neg_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by rw [hneg_max, neg_neg]⟩
      · rintro ⟨y, hy, h⟩
        exact ⟨y, hy, by rw [hneg_max]; linarith⟩
    rw [hset, Real.sSup_neg]
  have hneg_img : (-u) '' U = -(u '' U) := by
    ext r
    simp only [mem_image, Set.mem_neg, Pi.neg_apply]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, by linarith⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, by linarith⟩⟩
  change ∀ x ∈ closure U, (-u) x ≤ sSup ((fun y => max ((-u) y) 0) '' frontier U) at hmax_cl
  change sSup ((-u) '' U) ≤ sSup ((fun y => max ((-u) y) 0) '' frontier U) at hmax_U
  rw [hmin_eq] at hmax_cl hmax_U
  rw [hneg_img, Real.sSup_neg] at hmax_U
  exact ⟨fun x hx => by have := hmax_cl x hx; simp only [Pi.neg_apply] at this; linarith,
    by linarith⟩

/-- **Boundary bound for solutions `Lu = 0` with `c ≤ 0`**
(`GT-Weak-Maximum-Principle-Nonpos-Zeroth-Order`, D. Gilbarg and N. S. Trudinger,
*Elliptic Partial Differential Equations of Second Order*, §3.1, Corollary 3.2, eq. (3.9),
printed p. 33). -/
theorem gt_sup_abs_eq_frontier {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c lam : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_symm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hlam_pos : ∀ x ∈ U, 0 < lam x)
    (ha_ellip : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      lam x * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb_ratio : ∃ β : ℝ, 0 ≤ β ∧ ∀ x ∈ U, ∀ i, |b x i| ≤ β * lam x)
    (hc : ∀ x ∈ U, c x ≤ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (huc : ContinuousOn u (closure U))
    (hLu : ∀ x ∈ U,
      (∑ i : Fin n, ∑ j : Fin n,
          a x i j * fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1)) + c x * u x = 0) :
    sSup ((fun x => |u x|) '' U) = sSup ((fun x => |u x|) '' frontier U) := by
  have hKne : (frontier U).Nonempty := frontier_nonempty_of_isBounded_nonempty hn hUb hUne
  have hK_comp : IsCompact (frontier U) :=
    hUb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hbdd_abs : BddAbove ((fun x => |u x|) '' frontier U) :=
    hK_comp.bddAbove_image (huc.mono frontier_subset_closure).abs
  have hpos_le : sSup ((fun y => max (u y) 0) '' frontier U) ≤
      sSup ((fun y => |u y|) '' frontier U) := by
    refine csSup_le (hKne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (max_le (le_abs_self (u y)) (abs_nonneg (u y))).trans (le_csSup hbdd_abs ⟨y, hy, rfl⟩)
  have hneg_le : sSup ((fun y => max ((-u) y) 0) '' frontier U) ≤
      sSup ((fun y => |u y|) '' frontier U) := by
    refine csSup_le (hKne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (max_le (neg_le_abs (u y)) (abs_nonneg (u y))).trans (le_csSup hbdd_abs ⟨y, hy, rfl⟩)
  have h1 := (gt_weak_maximum_principle_nonpos_zeroth_order hn hU hUb hUne ha_symm hlam_pos
    ha_ellip hb_ratio hc hu huc (fun x hx => (hLu x hx).ge)).1
  have hLneg : ∀ x ∈ U, 0 ≤ gtL0 a b (-u) x + c x * (-u) x := fun x hx => by
    rw [gtL0_neg x]
    unfold gtL0
    simp only [Pi.neg_apply, mul_neg]
    linarith [hLu x hx]
  have h2 := (gt_weak_maximum_principle_nonpos_zeroth_order hn hU hUb hUne ha_symm hlam_pos
    ha_ellip hb_ratio hc hu.neg huc.neg hLneg).1
  refine sSup_image_eq_sSup_frontier hn hUb hUne huc.abs fun x hx => ?_
  rw [abs_le]
  exact ⟨by linarith [(h2 x hx).trans hneg_le], (h1 x hx).trans hpos_le⟩

/-! ### Theorem 3.3 (Comparison and Uniqueness, p. 33) -/

/-- **Comparison principle** (`GT-Comparison-And-Uniqueness`, D. Gilbarg and N. S. Trudinger,
*Elliptic Partial Differential Equations of Second Order*, §3.1, Theorem 3.3, printed p. 33).
Under the hypotheses of Corollary 3.2 with `c ≤ 0`, if `u, v ∈ C²(U) ∩ C⁰(closure U)` satisfy
`Lu ≥ Lv` in `U` and `u ≤ v` on `frontier U`, then `u ≤ v` on `closure U`. -/
theorem gt_comparison_principle {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c lam : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_symm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hlam_pos : ∀ x ∈ U, 0 < lam x)
    (ha_ellip : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      lam x * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb_ratio : ∃ β : ℝ, 0 ≤ β ∧ ∀ x ∈ U, ∀ i, |b x i| ≤ β * lam x)
    (hc : ∀ x ∈ U, c x ≤ 0)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    (huc : ContinuousOn u (closure U)) (hvc : ContinuousOn v (closure U))
    (hLuv : ∀ x ∈ U,
      (∑ i : Fin n, ∑ j : Fin n,
          a x i j * fderiv ℝ (fderiv ℝ v) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, b x i * fderiv ℝ v x (EuclideanSpace.single i 1)) + c x * v x ≤
      (∑ i : Fin n, ∑ j : Fin n,
          a x i j * fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1)) + c x * u x)
    (hbd : ∀ x ∈ frontier U, u x ≤ v x) :
    ∀ x ∈ closure U, u x ≤ v x := by
  have hLsub : ∀ x ∈ U, 0 ≤ gtL0 a b (u - v) x + c x * (u - v) x := fun x hx => by
    rw [gtL0_sub hU hu hv hx]
    unfold gtL0
    simp only [Pi.sub_apply, mul_sub]
    linarith [hLuv x hx]
  have hmax := (gt_weak_maximum_principle_nonpos_zeroth_order hn hU hUb hUne ha_symm hlam_pos
    ha_ellip hb_ratio hc (hu.sub hv) (huc.sub hvc) hLsub).1
  have hKne : (frontier U).Nonempty := frontier_nonempty_of_isBounded_nonempty hn hUb hUne
  have hsup0 : sSup ((fun y => max ((u - v) y) 0) '' frontier U) ≤ 0 := by
    refine csSup_le (hKne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    simp only [Pi.sub_apply, max_le_iff, le_refl, and_true]
    linarith [hbd y hy]
  intro x hx
  have hle := (hmax x hx).trans hsup0
  linarith

/-- **Uniqueness for the classical Dirichlet problem** (`GT-Comparison-And-Uniqueness`, D. Gilbarg
and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, §3.1, Theorem 3.3,
printed p. 33).
Under the hypotheses of Corollary 3.2 with `c ≤ 0`, if `u, v ∈ C²(U) ∩ C⁰(closure U)` satisfy
`Lu = Lv` in `U` and `u = v` on `frontier U`, then `u = v` on `closure U`. -/
theorem gt_dirichlet_uniqueness {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c lam : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_symm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hlam_pos : ∀ x ∈ U, 0 < lam x)
    (ha_ellip : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      lam x * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb_ratio : ∃ β : ℝ, 0 ≤ β ∧ ∀ x ∈ U, ∀ i, |b x i| ≤ β * lam x)
    (hc : ∀ x ∈ U, c x ≤ 0)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    (huc : ContinuousOn u (closure U)) (hvc : ContinuousOn v (closure U))
    (hLuv : ∀ x ∈ U,
      (∑ i : Fin n, ∑ j : Fin n,
          a x i j * fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1)) + c x * u x =
      (∑ i : Fin n, ∑ j : Fin n,
          a x i j * fderiv ℝ (fderiv ℝ v) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, b x i * fderiv ℝ v x (EuclideanSpace.single i 1)) + c x * v x)
    (hbd : ∀ x ∈ frontier U, u x = v x) :
    ∀ x ∈ closure U, u x = v x := by
  have hle := gt_comparison_principle hn hU hUb hUne ha_symm hlam_pos ha_ellip hb_ratio hc
    hu hv huc hvc (fun x hx => (hLuv x hx).ge) (fun x hx => (hbd x hx).le)
  have hge := gt_comparison_principle hn hU hUb hUne ha_symm hlam_pos ha_ellip hb_ratio hc
    hv hu hvc huc (fun x hx => (hLuv x hx).le) (fun x hx => (hbd x hx).ge)
  exact fun x hx => le_antisymm (hle x hx) (hge x hx)

end PDEBase.Elliptic

end
