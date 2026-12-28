/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Elliptic.ClassicalMaximumPrinciple

/-!
# Classical a priori supremum bounds (Gilbarg–Trudinger §3.3)

This module establishes the classical a priori supremum bounds for second-order elliptic equations
`Lu = aⁱʲ D_{ij} u + bⁱ D_i u + c u ≥ f` (or `= f`) on bounded domains (and in particular on
domains lying in a slab of width `d` between two parallel hyperplanes), following D. Gilbarg and
N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order* (Springer, 2001),
Chapter 3, Section 3.3, Theorem 3.7 (p. 36) and Corollary 3.8 (p. 37).

## Main declarations

* `PDEBase.Elliptic.gt_apriori_bound_slab`, `PDEBase.Elliptic.gt_apriori_bound_eq_slab`,
  `PDEBase.Elliptic.gt_apriori_bound`, `PDEBase.Elliptic.gt_apriori_bound_eq`:
  Gilbarg–Trudinger, Theorem 3.7, eq. (3.12), p. 36 (`GT-Apriori-Bound`).
* `PDEBase.Elliptic.gt_apriori_bound_general_c_slab`,
  `PDEBase.Elliptic.gt_apriori_bound_general_c`: Gilbarg–Trudinger, Corollary 3.8,
  eqs. (3.13)–(3.14), p. 37 (`GT-Apriori-Bound-General-Zeroth-Order`).
-/

open Set Filter Topology
open scoped BigOperators

noncomputable section

namespace PDEBase.Elliptic

/-! ### Private helpers for barrier functions and slabs -/

private lemma coord_bound_of_norm_bound {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {lam : EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hb_ratio : ∀ x ∈ U, Real.sqrt (∑ i, b x i ^ 2) ≤ β * lam x) :
    ∃ β' : ℝ, 0 ≤ β' ∧ ∀ x ∈ U, ∀ i, |b x i| ≤ β' * lam x := by
  refine ⟨β, hβ, fun x hx i => ?_⟩
  have h1 : |b x i| ≤ Real.sqrt (∑ j : Fin n, b x j ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (f := fun j => b x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact h1.trans (hb_ratio x hx)

private lemma exists_diam_slab {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUb : Bornology.IsBounded U) (hUne : U.Nonempty) :
    ∃ (ν : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ), ‖ν‖ = 1 ∧
      ∀ x ∈ U, t₀ ≤ inner ℝ ν x ∧ inner ℝ ν x ≤ t₀ + Metric.diam U := by
  set ν : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hν : ‖ν‖ = 1 := by simp [ν]
  obtain ⟨x₀, hx₀⟩ := hUne
  have hbdd : BddBelow ((fun x => inner ℝ ν x) '' U) := by
    obtain ⟨C, hC⟩ := hUb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    refine ⟨-C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxC : ‖x‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hx
    have hcs := abs_real_inner_le_norm ν x
    rw [hν, one_mul] at hcs
    linarith [(abs_le.mp hcs).1]
  set t₀ : ℝ := sInf ((fun x => inner ℝ ν x) '' U)
  refine ⟨ν, t₀, hν, fun x hx => ?_⟩
  refine ⟨csInf_le hbdd ⟨x, hx, rfl⟩, ?_⟩
  have hle : inner ℝ ν x - Metric.diam U ≤ t₀ := by
    refine le_csInf ⟨inner ℝ ν x₀, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    have hdiff : inner ℝ ν x - inner ℝ ν y ≤ Metric.diam U := by
      rw [← inner_sub_right]
      calc inner ℝ ν (x - y) ≤ ‖ν‖ * ‖x - y‖ := real_inner_le_norm ν (x - y)
        _ = dist x y := by rw [hν, one_mul, dist_eq_norm]
        _ ≤ Metric.diam U := Metric.dist_le_diam_of_mem hUb hx hy
    linarith
  linarith

private lemma barrier_derivs {n : ℕ} (M₁ M₂ α t₀ d : ℝ) (ν : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    let v : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y => M₁ + (Real.exp (α * d) - Real.exp (α * (inner ℝ ν y - t₀))) * M₂
    (∀ i : Fin n,
      fderiv ℝ v x (EuclideanSpace.single i 1) =
        -M₂ * α * Real.exp (α * (inner ℝ ν x - t₀)) * ν i) ∧
    (∀ i j : Fin n,
      fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        -M₂ * α ^ 2 * Real.exp (α * (inner ℝ ν x - t₀)) * ν i * ν j) := by
  intro v
  let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := α • (innerSL ℝ ν)
  have hℓ_apply : ∀ y, ℓ y = α * inner ℝ ν y := fun y => by
    simp [ℓ, innerSL_apply_apply]
  have hℓ_single : ∀ i : Fin n, ℓ (EuclideanSpace.single i 1) = α * ν i := fun i => by
    rw [hℓ_apply, EuclideanSpace.inner_single_right]
    simp
  have hE : ∀ y, HasFDerivAt (fun z => Real.exp (α * (inner ℝ ν z - t₀)))
      (Real.exp (α * (inner ℝ ν y - t₀)) • ℓ) y := by
    intro y
    have haff : HasFDerivAt (fun z => α * (inner ℝ ν z - t₀)) ℓ y := by
      have hsub : HasFDerivAt (fun z => ℓ z - α * t₀) ℓ y := ℓ.hasFDerivAt.sub_const (α * t₀)
      convert hsub using 1
      ext z
      rw [hℓ_apply]
      ring
    exact haff.exp
  have hfirst : ∀ y, fderiv ℝ v y = (-M₂ * Real.exp (α * (inner ℝ ν y - t₀))) • ℓ := by
    intro y
    have hv_y : HasFDerivAt v ((-M₂ * Real.exp (α * (inner ℝ ν y - t₀))) • ℓ) y := by
      have h1 : HasFDerivAt (fun z => Real.exp (α * d) - Real.exp (α * (inner ℝ ν z - t₀)))
          (-(Real.exp (α * (inner ℝ ν y - t₀)) • ℓ)) y :=
        (hE y).const_sub (Real.exp (α * d))
      have h2 := (h1.mul_const M₂).const_add M₁
      have heq : (-(Real.exp (α * (inner ℝ ν y - t₀)) • ℓ)).smulRight (1 : ℝ) =
          -(Real.exp (α * (inner ℝ ν y - t₀)) • ℓ) := by ext w; simp
      have hder : M₂ • (-(Real.exp (α * (inner ℝ ν y - t₀)) • ℓ)) =
          (-M₂ * Real.exp (α * (inner ℝ ν y - t₀))) • ℓ := by
        ext w
        simp only [smul_apply, neg_apply, smul_eq_mul]
        ring
      have h2' : HasFDerivAt v (M₂ • (-(Real.exp (α * (inner ℝ ν y - t₀)) • ℓ))) y := by
        simpa [v, mul_comm] using h2
      rwa [hder] at h2'
    exact hv_y.fderiv
  have hsec : fderiv ℝ (fderiv ℝ v) x =
      ((-M₂ * Real.exp (α * (inner ℝ ν x - t₀))) • ℓ).smulRight ℓ := by
    have hf_eq : fderiv ℝ v = fun y => (-M₂ * Real.exp (α * (inner ℝ ν y - t₀))) • ℓ :=
      funext hfirst
    rw [hf_eq]
    have h1 := ((hE x).const_mul (-M₂)).smul_const ℓ
    have hder : ((-M₂ • (Real.exp (α * (inner ℝ ν x - t₀)) • ℓ)).smulRight ℓ) =
        ((-M₂ * Real.exp (α * (inner ℝ ν x - t₀))) • ℓ).smulRight ℓ := by
      ext w z
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
      ring
    rw [hder] at h1
    exact h1.fderiv
  constructor
  · intro i
    rw [hfirst x, smul_apply, hℓ_single i, smul_eq_mul]
    ring
  · intro i j
    simp only [hsec, ContinuousLinearMap.smulRight_apply, smul_apply, hℓ_single, smul_eq_mul]
    ring

/-! ### Theorem 3.7 (A priori bounds for `c ≤ 0`, p. 36) -/

/-- **A priori supremum bound on a slab for `Lu ≥ f` with `c ≤ 0`** (`GT-Apriori-Bound`,
D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, §3.3,
Theorem 3.7, eq. (3.12), printed p. 36).
Let `U ⊆ ℝⁿ` (`n > 0`) be a bounded nonempty open set lying in a slab
`t₀ ≤ ⟪ν, x⟫ ≤ t₀ + d` (`‖ν‖ = 1`, `d ≥ 0`). If `L` is elliptic with `|b| ≤ β λ` and `c ≤ 0`,
`|f⁻| / λ` is bounded above on `U`, and `u ∈ C²(U) ∩ C⁰(closure U)` satisfies `Lu ≥ f` in `U`,
then `sSup (u '' U) ≤ sSup (u⁺ '' frontier U) + (exp ((β + 1) * d) - 1) * sSup (|f⁻| / λ)`. -/
theorem gt_apriori_bound_slab {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c lam f : EuclideanSpace ℝ (Fin n) → ℝ}
    {β : ℝ} (hβ : 0 ≤ β)
    (ha_symm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hlam_pos : ∀ x ∈ U, 0 < lam x)
    (ha_ellip : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      lam x * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb_ratio : ∀ x ∈ U, Real.sqrt (∑ i, b x i ^ 2) ≤ β * lam x)
    (hc : ∀ x ∈ U, c x ≤ 0)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    {t₀ d : ℝ} (hd : 0 ≤ d)
    (hslab : ∀ x ∈ U, t₀ ≤ inner ℝ ν x ∧ inner ℝ ν x ≤ t₀ + d)
    (hf_bdd : BddAbove ((fun x => |min (f x) 0| / lam x) '' U))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (huc : ContinuousOn u (closure U))
    (hLu : ∀ x ∈ U,
      f x ≤ (∑ i : Fin n, ∑ j : Fin n,
              a x i j * fderiv ℝ (fderiv ℝ u) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
            (∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1)) + c x * u x) :
    sSup (u '' U) ≤
      sSup ((fun y => max (u y) 0) '' frontier U) +
        (Real.exp ((β + 1) * d) - 1) * sSup ((fun x => |min (f x) 0| / lam x) '' U) := by
  have _ := hd
  set α : ℝ := β + 1
  have hα : 0 < α := by linarith
  set M₁ : ℝ := sSup ((fun y => max (u y) 0) '' frontier U)
  set M₂ : ℝ := sSup ((fun x => |min (f x) 0| / lam x) '' U)
  have hM₂_nn : 0 ≤ M₂ := by
    obtain ⟨x₀, hx₀⟩ := hUne
    have h0 : 0 ≤ |min (f x₀) 0| / lam x₀ := div_nonneg (abs_nonneg _) (hlam_pos x₀ hx₀).le
    exact h0.trans (le_csSup hf_bdd ⟨x₀, hx₀, rfl⟩)
  -- `M₁ ≥ 0`
  have hKne : (frontier U).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hclopen : IsClopen U := (isClopen_iff_frontier_eq_empty).mpr h
    have hne_univ : U ≠ univ := by
      intro huniv
      rw [huniv] at hUb
      obtain ⟨C, hC⟩ := hUb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
      have hmem := hC (mem_univ ((max C 0 + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)))
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one] at hmem
      linarith [le_max_left C 0]
    rcases isClopen_iff.mp hclopen with rfl | rfl
    · exact hUne.ne_empty rfl
    · exact hne_univ rfl
  have hK_comp : IsCompact (frontier U) :=
    hUb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hbdd_M₁ : BddAbove ((fun y => max (u y) 0) '' frontier U) :=
    hK_comp.bddAbove_image ((huc.mono frontier_subset_closure).sup continuousOn_const)
  have hM₁_nn : 0 ≤ M₁ := by
    obtain ⟨y, hy⟩ := hKne
    exact (le_max_right (u y) 0).trans (le_csSup hbdd_M₁ ⟨y, hy, rfl⟩)
  -- Slab inequality extends to `closure U`
  have hslab_cl : ∀ x ∈ closure U, t₀ ≤ inner ℝ ν x ∧ inner ℝ ν x ≤ t₀ + d := by
    intro x hx
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) => inner ℝ ν y) :=
      (innerSL ℝ ν).continuous
    constructor
    · exact closure_minimal (fun y hy => (hslab y hy).1)
        (isClosed_Ici.preimage hcont) hx
    · exact closure_minimal (fun y hy => (hslab y hy).2)
        (isClosed_Iic.preimage hcont) hx
  -- Barrier function `v x = M₁ + (exp (α * d) - exp (α * (⟪ν, x⟫ - t₀))) * M₂`
  let v : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y => M₁ + (Real.exp (α * d) - Real.exp (α * (inner ℝ ν y - t₀))) * M₂
  have hv_cd : ContDiffOn ℝ 2 v U := by
    have hinner : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) => α * (inner ℝ ν y - t₀)) :=
      contDiff_const.mul ((innerSL ℝ ν).contDiff.sub contDiff_const)
    exact (contDiff_const.add ((contDiff_const.sub (Real.contDiff_exp.comp hinner)).mul
      contDiff_const)).contDiffOn
  have hv_cont : ContinuousOn v (closure U) := by
    have hinner : Continuous (fun y : EuclideanSpace ℝ (Fin n) => α * (inner ℝ ν y - t₀)) :=
      continuous_const.mul ((innerSL ℝ ν).continuous.sub continuous_const)
    exact (continuous_const.add ((continuous_const.sub (Real.continuous_exp.comp hinner)).mul
      continuous_const)).continuousOn
  have hv_nonneg : ∀ x ∈ closure U, 0 ≤ v x := by
    intro x hx
    have hle : α * (inner ℝ ν x - t₀) ≤ α * d :=
      mul_le_mul_of_nonneg_left (by linarith [(hslab_cl x hx).2]) hα.le
    have hexp : Real.exp (α * (inner ℝ ν x - t₀)) ≤ Real.exp (α * d) := Real.exp_le_exp.mpr hle
    have hterm : 0 ≤ (Real.exp (α * d) - Real.exp (α * (inner ℝ ν x - t₀))) * M₂ :=
      mul_nonneg (sub_nonneg.mpr hexp) hM₂_nn
    dsimp only [v]
    linarith
  -- Compute `Lv ≤ f ≤ Lu` on `U`
  have hLv_le : ∀ x ∈ U,
      (∑ i : Fin n, ∑ j : Fin n,
          a x i j * fderiv ℝ (fderiv ℝ v) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, b x i * fderiv ℝ v x (EuclideanSpace.single i 1)) + c x * v x ≤
      (∑ i : Fin n, ∑ j : Fin n,
          a x i j * fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1)) + c x * u x := by
    intro x hx
    obtain ⟨hd1, hd2⟩ := barrier_derivs M₁ M₂ α t₀ d ν x
    have hν_sq : ∑ i : Fin n, ν i ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq ν
      rw [hν, one_pow] at h
      simpa using h.symm
    have haν : lam x ≤ ∑ i : Fin n, ∑ j : Fin n, a x i j * ν i * ν j := by
      simpa [hν_sq] using ha_ellip x hx (fun i => ν i)
    have hbν : |∑ i : Fin n, b x i * ν i| ≤ β * lam x := by
      have hcs : |∑ i : Fin n, b x i * ν i| ≤
          Real.sqrt (∑ i : Fin n, b x i ^ 2) * Real.sqrt (∑ i : Fin n, ν i ^ 2) := by
        have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |b x i|) (fun i => |ν i|)
        have htri : |∑ i : Fin n, b x i * ν i| ≤ ∑ i : Fin n, |b x i| * |ν i| := by
          calc |∑ i : Fin n, b x i * ν i|
              ≤ ∑ i : Fin n, |b x i * ν i| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ i : Fin n, |b x i| * |ν i| :=
                  Finset.sum_congr rfl fun i _ => abs_mul _ _
        simpa [sq_abs] using htri.trans h
      rw [hν_sq, Real.sqrt_one, mul_one] at hcs
      exact hcs.trans (hb_ratio x hx)
    have hexp_ge : 1 ≤ Real.exp (α * (inner ℝ ν x - t₀)) := by
      rw [Real.one_le_exp_iff]
      exact mul_nonneg hα.le (by linarith [(hslab x hx).1])
    have hquad_ge : lam x ≤
        Real.exp (α * (inner ℝ ν x - t₀)) *
          (α ^ 2 * (∑ i : Fin n, ∑ j : Fin n, a x i j * ν i * ν j) +
            α * (∑ i : Fin n, b x i * ν i)) := by
      have hb_low : -(β * lam x) ≤ ∑ i : Fin n, b x i * ν i := (abs_le.mp hbν).1
      have h1 : α ^ 2 * lam x + α * (-(β * lam x)) ≤
          α ^ 2 * (∑ i : Fin n, ∑ j : Fin n, a x i j * ν i * ν j) +
            α * (∑ i : Fin n, b x i * ν i) := by
        nlinarith [sq_nonneg α, hα]
      have h2 : α ^ 2 * lam x + α * (-(β * lam x)) = α * lam x := by dsimp only [α]; ring
      have h3 : lam x ≤ α * lam x := by nlinarith [hlam_pos x hx, hβ]
      have h4 : lam x ≤ α ^ 2 * (∑ i : Fin n, ∑ j : Fin n, a x i j * ν i * ν j) +
          α * (∑ i : Fin n, b x i * ν i) := by linarith
      nlinarith [hlam_pos x hx]
    have hL0v : (∑ i : Fin n, ∑ j : Fin n,
          a x i j * fderiv ℝ (fderiv ℝ v) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, b x i * fderiv ℝ v x (EuclideanSpace.single i 1)) =
        -M₂ * (Real.exp (α * (inner ℝ ν x - t₀)) *
          (α ^ 2 * (∑ i : Fin n, ∑ j : Fin n, a x i j * ν i * ν j) +
            α * (∑ i : Fin n, b x i * ν i))) := by
      dsimp only [v]
      simp_rw [hd2, hd1]
      have hS2 : ∑ i : Fin n, ∑ j : Fin n,
          a x i j * (-M₂ * α ^ 2 * Real.exp (α * (inner ℝ ν x - t₀)) * ν i * ν j) =
          -M₂ * Real.exp (α * (inner ℝ ν x - t₀)) * α ^ 2 *
            ∑ i : Fin n, ∑ j : Fin n, a x i j * ν i * ν j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hS1 : ∑ i : Fin n,
          b x i * (-M₂ * α * Real.exp (α * (inner ℝ ν x - t₀)) * ν i) =
          -M₂ * Real.exp (α * (inner ℝ ν x - t₀)) * α * ∑ i : Fin n, b x i * ν i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hS2, hS1]
      ring
    have hcv_nonpos : c x * v x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hc x hx) (hv_nonneg x (subset_closure hx))
    have hM₂_ge : |min (f x) 0| / lam x ≤ M₂ := le_csSup hf_bdd ⟨x, hx, rfl⟩
    have hf_ge : -M₂ * lam x ≤ f x := by
      have h1 : |min (f x) 0| ≤ M₂ * lam x := (div_le_iff₀ (hlam_pos x hx)).mp hM₂_ge
      have h2 : -f x ≤ |min (f x) 0| := by
        rcases le_total (f x) 0 with hfx | hfx
        · rw [min_eq_left hfx, abs_of_nonpos hfx]
        · rw [min_eq_right hfx, abs_zero]; linarith
      linarith
    have hLv_le_f : (∑ i : Fin n, ∑ j : Fin n,
          a x i j * fderiv ℝ (fderiv ℝ v) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, b x i * fderiv ℝ v x (EuclideanSpace.single i 1)) + c x * v x ≤ f x := by
      rw [hL0v]
      nlinarith
    exact hLv_le_f.trans (hLu x hx)
  -- Boundary inequality `u ≤ v` on `frontier U`
  have hbd : ∀ y ∈ frontier U, u y ≤ v y := by
    intro y hy
    have huM₁ : u y ≤ M₁ := (le_max_left (u y) 0).trans (le_csSup hbdd_M₁ ⟨y, hy, rfl⟩)
    have hle : α * (inner ℝ ν y - t₀) ≤ α * d :=
      mul_le_mul_of_nonneg_left (by linarith [(hslab_cl y (frontier_subset_closure hy)).2]) hα.le
    have hterm : 0 ≤ (Real.exp (α * d) - Real.exp (α * (inner ℝ ν y - t₀))) * M₂ :=
      mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)) hM₂_nn
    dsimp only [v]
    linarith
  -- Apply comparison principle `u ≤ v` on `closure U`
  have huv := gt_comparison_principle hn hU hUb hUne ha_symm hlam_pos ha_ellip
    (coord_bound_of_norm_bound hβ hb_ratio) hc hu hv_cd huc hv_cont hLv_le hbd
  refine csSup_le (hUne.image u) ?_
  rintro _ ⟨x, hx, rfl⟩
  have h1 : u x ≤ v x := huv x (subset_closure hx)
  have hexp_ge : 1 ≤ Real.exp (α * (inner ℝ ν x - t₀)) := by
    rw [Real.one_le_exp_iff]
    exact mul_nonneg hα.le (by linarith [(hslab x hx).1])
  have hv_le : v x ≤ M₁ + (Real.exp (α * d) - 1) * M₂ := by
    dsimp only [v]
    nlinarith
  exact h1.trans hv_le

/-- **A priori supremum bound on a slab for `Lu = f` with `c ≤ 0`** (`GT-Apriori-Bound`,
D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, §3.3,
Theorem 3.7, eq. (3.12), printed p. 36). -/
theorem gt_apriori_bound_eq_slab {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c lam f : EuclideanSpace ℝ (Fin n) → ℝ}
    {β : ℝ} (hβ : 0 ≤ β)
    (ha_symm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hlam_pos : ∀ x ∈ U, 0 < lam x)
    (ha_ellip : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      lam x * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb_ratio : ∀ x ∈ U, Real.sqrt (∑ i, b x i ^ 2) ≤ β * lam x)
    (hc : ∀ x ∈ U, c x ≤ 0)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    {t₀ d : ℝ} (hd : 0 ≤ d)
    (hslab : ∀ x ∈ U, t₀ ≤ inner ℝ ν x ∧ inner ℝ ν x ≤ t₀ + d)
    (hf_bdd : BddAbove ((fun x => |f x| / lam x) '' U))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (huc : ContinuousOn u (closure U))
    (hLu : ∀ x ∈ U,
      (∑ i : Fin n, ∑ j : Fin n,
          a x i j * fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1)) + c x * u x = f x) :
    sSup ((fun x => |u x|) '' U) ≤
      sSup ((fun y => |u y|) '' frontier U) +
        (Real.exp ((β + 1) * d) - 1) * sSup ((fun x => |f x| / lam x) '' U) := by
  have hKne : (frontier U).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hclopen : IsClopen U := (isClopen_iff_frontier_eq_empty).mpr h
    have hne_univ : U ≠ univ := by
      intro huniv
      rw [huniv] at hUb
      obtain ⟨C, hC⟩ := hUb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
      have hmem := hC (mem_univ ((max C 0 + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)))
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one] at hmem
      linarith [le_max_left C 0]
    rcases isClopen_iff.mp hclopen with rfl | rfl
    · exact hUne.ne_empty rfl
    · exact hne_univ rfl
  have hK_comp : IsCompact (frontier U) :=
    hUb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hbdd_abs : BddAbove ((fun y => |u y|) '' frontier U) :=
    hK_comp.bddAbove_image (huc.mono frontier_subset_closure).abs
  have hC_nn : 0 ≤ Real.exp ((β + 1) * d) - 1 := by
    have : (1 : ℝ) ≤ Real.exp ((β + 1) * d) := Real.one_le_exp (by positivity)
    linarith
  have hmin_le_abs : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ x ∈ U, |min (g x) 0| ≤ |f x|) →
      BddAbove ((fun x => |min (g x) 0| / lam x) '' U) ∧
        sSup ((fun x => |min (g x) 0| / lam x) '' U) ≤ sSup ((fun x => |f x| / lam x) '' U) := by
    intro g hg
    have ⟨M, hM⟩ := hf_bdd
    have hbdd : BddAbove ((fun x => |min (g x) 0| / lam x) '' U) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (div_le_div_of_nonneg_right (hg x hx) (hlam_pos x hx).le).trans (hM ⟨x, hx, rfl⟩)
    refine ⟨hbdd, csSup_le (hUne.image _) ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (div_le_div_of_nonneg_right (hg x hx) (hlam_pos x hx).le).trans
      (le_csSup hf_bdd ⟨x, hx, rfl⟩)
  have hf_neg_le : ∀ x ∈ U, |min (f x) 0| ≤ |f x| := fun x _ => by
    rcases le_total (f x) 0 with hfx | hfx
    · rw [min_eq_left hfx]
    · rw [min_eq_right hfx, abs_zero]; exact abs_nonneg _
  have hnf_neg_le : ∀ x ∈ U, |min ((-f) x) 0| ≤ |f x| := fun x _ => by
    simp only [Pi.neg_apply]
    rcases le_total (-f x) 0 with hfx | hfx
    · rw [min_eq_left hfx, abs_neg]
    · rw [min_eq_right hfx, abs_zero]; exact abs_nonneg _
  obtain ⟨hf_bdd1, hf_sup1⟩ := hmin_le_abs f hf_neg_le
  obtain ⟨hf_bdd2, hf_sup2⟩ := hmin_le_abs (-f) hnf_neg_le
  have h1 := gt_apriori_bound_slab hn hU hUb hUne hβ ha_symm hlam_pos ha_ellip hb_ratio hc
    hν hd hslab hf_bdd1 hu huc (fun x hx => (hLu x hx).ge)
  have hLneg : ∀ x ∈ U,
      (-f) x ≤ (∑ i : Fin n, ∑ j : Fin n,
          a x i j * fderiv ℝ (fderiv ℝ (-u)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, b x i * fderiv ℝ (-u) x (EuclideanSpace.single i 1)) + c x * (-u) x := by
    intro x hx
    have hfd1 : fderiv ℝ (-u) = -(fderiv ℝ u) := by ext y w; simp [fderiv_neg]
    have hfd2 : fderiv ℝ (fderiv ℝ (-u)) x = -(fderiv ℝ (fderiv ℝ u) x) := by rw [hfd1, fderiv_neg]
    rw [hfd2, hfd1]
    simp only [Pi.neg_apply, neg_apply, mul_neg, Finset.sum_neg_distrib]
    linarith [hLu x hx]
  have h2 := gt_apriori_bound_slab hn hU hUb hUne hβ ha_symm hlam_pos ha_ellip hb_ratio hc
    hν hd hslab hf_bdd2 hu.neg huc.neg hLneg
  change sSup ((-u) '' U) ≤
    sSup ((fun y => max ((-u) y) 0) '' frontier U) +
      (Real.exp ((β + 1) * d) - 1) * sSup ((fun x => |min ((-f) x) 0| / lam x) '' U) at h2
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
  have hbdd_u : BddAbove (u '' U) :=
    (hUb.isCompact_closure.bddAbove_image huc).mono (image_mono subset_closure)
  have hbdd_nu : BddAbove ((-u) '' U) :=
    (hUb.isCompact_closure.bddAbove_image huc.neg).mono (image_mono subset_closure)
  refine csSup_le (hUne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [abs_le]
  constructor
  · have hnx : -u x ≤ sSup ((-u) '' U) := le_csSup hbdd_nu ⟨x, hx, rfl⟩
    have hmul : (Real.exp ((β + 1) * d) - 1) * sSup ((fun x => |min ((-f) x) 0| / lam x) '' U) ≤
        (Real.exp ((β + 1) * d) - 1) * sSup ((fun x => |f x| / lam x) '' U) :=
      mul_le_mul_of_nonneg_left hf_sup2 hC_nn
    linarith
  · have hux : u x ≤ sSup (u '' U) := le_csSup hbdd_u ⟨x, hx, rfl⟩
    have hmul : (Real.exp ((β + 1) * d) - 1) * sSup ((fun x => |min (f x) 0| / lam x) '' U) ≤
        (Real.exp ((β + 1) * d) - 1) * sSup ((fun x => |f x| / lam x) '' U) :=
      mul_le_mul_of_nonneg_left hf_sup1 hC_nn
    linarith

/-- **A priori supremum bound on a bounded domain for `Lu ≥ f` with `c ≤ 0`** (`GT-Apriori-Bound`,
D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, §3.3,
Theorem 3.7, eq. (3.12), printed p. 36). -/
theorem gt_apriori_bound {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c lam f : EuclideanSpace ℝ (Fin n) → ℝ}
    {β : ℝ} (hβ : 0 ≤ β)
    (ha_symm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hlam_pos : ∀ x ∈ U, 0 < lam x)
    (ha_ellip : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      lam x * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb_ratio : ∀ x ∈ U, Real.sqrt (∑ i, b x i ^ 2) ≤ β * lam x)
    (hc : ∀ x ∈ U, c x ≤ 0)
    (hf_bdd : BddAbove ((fun x => |min (f x) 0| / lam x) '' U))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (huc : ContinuousOn u (closure U))
    (hLu : ∀ x ∈ U,
      f x ≤ (∑ i : Fin n, ∑ j : Fin n,
              a x i j * fderiv ℝ (fderiv ℝ u) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
            (∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1)) + c x * u x) :
    sSup (u '' U) ≤
      sSup ((fun y => max (u y) 0) '' frontier U) +
        (Real.exp ((β + 1) * Metric.diam U) - 1) *
          sSup ((fun x => |min (f x) 0| / lam x) '' U) := by
  obtain ⟨ν, t₀, hν, hslab⟩ := exists_diam_slab hn hUb hUne
  exact gt_apriori_bound_slab hn hU hUb hUne hβ ha_symm hlam_pos ha_ellip hb_ratio hc
    hν Metric.diam_nonneg hslab hf_bdd hu huc hLu

/-- **A priori supremum bound on a bounded domain for `Lu = f` with `c ≤ 0`** (`GT-Apriori-Bound`,
D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, §3.3,
Theorem 3.7, eq. (3.12), printed p. 36). -/
theorem gt_apriori_bound_eq {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c lam f : EuclideanSpace ℝ (Fin n) → ℝ}
    {β : ℝ} (hβ : 0 ≤ β)
    (ha_symm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hlam_pos : ∀ x ∈ U, 0 < lam x)
    (ha_ellip : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      lam x * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb_ratio : ∀ x ∈ U, Real.sqrt (∑ i, b x i ^ 2) ≤ β * lam x)
    (hc : ∀ x ∈ U, c x ≤ 0)
    (hf_bdd : BddAbove ((fun x => |f x| / lam x) '' U))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (huc : ContinuousOn u (closure U))
    (hLu : ∀ x ∈ U,
      (∑ i : Fin n, ∑ j : Fin n,
          a x i j * fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1)) + c x * u x = f x) :
    sSup ((fun x => |u x|) '' U) ≤
      sSup ((fun y => |u y|) '' frontier U) +
        (Real.exp ((β + 1) * Metric.diam U) - 1) * sSup ((fun x => |f x| / lam x) '' U) := by
  obtain ⟨ν, t₀, hν, hslab⟩ := exists_diam_slab hn hUb hUne
  exact gt_apriori_bound_eq_slab hn hU hUb hUne hβ ha_symm hlam_pos ha_ellip hb_ratio hc
    hν Metric.diam_nonneg hslab hf_bdd hu huc hLu

/-! ### Corollary 3.8 (A priori bound without `c ≤ 0`, p. 37) -/

/-- **A priori supremum bound on a narrow slab without `c ≤ 0`**
(`GT-Apriori-Bound-General-Zeroth-Order`, D. Gilbarg and N. S. Trudinger,
*Elliptic Partial Differential Equations of Second Order*, §3.3, Corollary 3.8,
eqs. (3.13)–(3.14), printed p. 37). -/
theorem gt_apriori_bound_general_c_slab {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c lam f : EuclideanSpace ℝ (Fin n) → ℝ}
    {β : ℝ} (hβ : 0 ≤ β)
    (ha_symm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hlam_pos : ∀ x ∈ U, 0 < lam x)
    (ha_ellip : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      lam x * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb_ratio : ∀ x ∈ U, Real.sqrt (∑ i, b x i ^ 2) ≤ β * lam x)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    {t₀ d : ℝ} (hd : 0 ≤ d)
    (hslab : ∀ x ∈ U, t₀ ≤ inner ℝ ν x ∧ inner ℝ ν x ≤ t₀ + d)
    (hf_bdd : BddAbove ((fun x => |f x| / lam x) '' U))
    (hc_bdd : BddAbove ((fun x => max (c x) 0 / lam x) '' U))
    (hC1 : 0 < 1 - (Real.exp ((β + 1) * d) - 1) * sSup ((fun x => max (c x) 0 / lam x) '' U))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (huc : ContinuousOn u (closure U))
    (hLu : ∀ x ∈ U,
      (∑ i : Fin n, ∑ j : Fin n,
          a x i j * fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1)) + c x * u x = f x) :
    sSup ((fun x => |u x|) '' U) ≤
      (1 - (Real.exp ((β + 1) * d) - 1) * sSup ((fun x => max (c x) 0 / lam x) '' U))⁻¹ *
        (sSup ((fun y => |u y|) '' frontier U) +
          (Real.exp ((β + 1) * d) - 1) * sSup ((fun x => |f x| / lam x) '' U)) := by
  set C : ℝ := Real.exp ((β + 1) * d) - 1
  have hC_nn : 0 ≤ C := by
    have : (1 : ℝ) ≤ Real.exp ((β + 1) * d) := Real.one_le_exp (by positivity)
    linarith
  set f' : EuclideanSpace ℝ (Fin n) → ℝ := fun x => f x - max (c x) 0 * u x
  set c' : EuclideanSpace ℝ (Fin n) → ℝ := fun x => min (c x) 0
  have hc'_nonpos : ∀ x ∈ U, c' x ≤ 0 := fun x _ => min_le_right _ _
  have hLu' : ∀ x ∈ U,
      (∑ i : Fin n, ∑ j : Fin n,
          a x i j * fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1)) + c' x * u x = f' x := by
    intro x hx
    have hsplit : min (c x) 0 + max (c x) 0 = c x := by simp
    dsimp only [c', f']
    linarith [hLu x hx, show c x * u x = min (c x) 0 * u x + max (c x) 0 * u x by
      rw [← add_mul, hsplit]]
  have hbdd_u : BddAbove ((fun x => |u x|) '' U) :=
    (hUb.isCompact_closure.bddAbove_image huc.abs).mono (image_mono subset_closure)
  set Su : ℝ := sSup ((fun x => |u x|) '' U)
  set Sf : ℝ := sSup ((fun x => |f x| / lam x) '' U)
  set Sc : ℝ := sSup ((fun x => max (c x) 0 / lam x) '' U)
  have hf'_pointwise : ∀ x ∈ U, |f' x| / lam x ≤ Sf + Sc * Su := by
    intro x hx
    have hlam : 0 < lam x := hlam_pos x hx
    have h1 : |f' x| / lam x ≤ |f x| / lam x + (max (c x) 0 / lam x) * |u x| := by
      have htri : |f x - max (c x) 0 * u x| ≤ |f x| + max (c x) 0 * |u x| := by
        calc |f x - max (c x) 0 * u x| ≤ |f x| + |max (c x) 0 * u x| := abs_sub _ _
          _ = |f x| + max (c x) 0 * |u x| := by
              rw [abs_mul, abs_of_nonneg (le_max_right (c x) 0)]
      calc |f' x| / lam x ≤ (|f x| + max (c x) 0 * |u x|) / lam x :=
            div_le_div_of_nonneg_right htri hlam.le
        _ = |f x| / lam x + (max (c x) 0 / lam x) * |u x| := by ring
    have h2 : |f x| / lam x ≤ Sf := le_csSup hf_bdd ⟨x, hx, rfl⟩
    have h3 : max (c x) 0 / lam x ≤ Sc := le_csSup hc_bdd ⟨x, hx, rfl⟩
    have h4 : |u x| ≤ Su := le_csSup hbdd_u ⟨x, hx, rfl⟩
    have h5 : (max (c x) 0 / lam x) * |u x| ≤ Sc * Su :=
      mul_le_mul h3 h4 (abs_nonneg _) ((div_nonneg (le_max_right _ _) hlam.le).trans h3)
    linarith
  have hf'_bdd : BddAbove ((fun x => |f' x| / lam x) '' U) :=
    ⟨Sf + Sc * Su, by rintro _ ⟨x, hx, rfl⟩; exact hf'_pointwise x hx⟩
  have hf'_sup : sSup ((fun x => |f' x| / lam x) '' U) ≤ Sf + Sc * Su :=
    csSup_le (hUne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hf'_pointwise x hx)
  have hbound := gt_apriori_bound_eq_slab hn hU hUb hUne hβ ha_symm hlam_pos ha_ellip hb_ratio
    hc'_nonpos hν hd hslab hf'_bdd hu huc hLu'
  have hrearr : (1 - C * Sc) * Su ≤ sSup ((fun y => |u y|) '' frontier U) + C * Sf := by
    have hmul : C * sSup ((fun x => |f' x| / lam x) '' U) ≤ C * (Sf + Sc * Su) :=
      mul_le_mul_of_nonneg_left hf'_sup hC_nn
    linarith
  rw [inv_mul_eq_div, le_div_iff₀' hC1]
  exact hrearr

/-- **A priori supremum bound on a bounded domain without `c ≤ 0`**
(`GT-Apriori-Bound-General-Zeroth-Order`, D. Gilbarg and N. S. Trudinger,
*Elliptic Partial Differential Equations of Second Order*, §3.3, Corollary 3.8,
eqs. (3.13)–(3.14), printed p. 37). -/
theorem gt_apriori_bound_general_c {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c lam f : EuclideanSpace ℝ (Fin n) → ℝ}
    {β : ℝ} (hβ : 0 ≤ β)
    (ha_symm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hlam_pos : ∀ x ∈ U, 0 < lam x)
    (ha_ellip : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      lam x * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb_ratio : ∀ x ∈ U, Real.sqrt (∑ i, b x i ^ 2) ≤ β * lam x)
    (hf_bdd : BddAbove ((fun x => |f x| / lam x) '' U))
    (hc_bdd : BddAbove ((fun x => max (c x) 0 / lam x) '' U))
    (hC1 : 0 < 1 - (Real.exp ((β + 1) * Metric.diam U) - 1) *
      sSup ((fun x => max (c x) 0 / lam x) '' U))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (huc : ContinuousOn u (closure U))
    (hLu : ∀ x ∈ U,
      (∑ i : Fin n, ∑ j : Fin n,
          a x i j * fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1)) + c x * u x = f x) :
    sSup ((fun x => |u x|) '' U) ≤
      (1 - (Real.exp ((β + 1) * Metric.diam U) - 1) *
        sSup ((fun x => max (c x) 0 / lam x) '' U))⁻¹ *
        (sSup ((fun y => |u y|) '' frontier U) +
          (Real.exp ((β + 1) * Metric.diam U) - 1) * sSup ((fun x => |f x| / lam x) '' U)) := by
  obtain ⟨ν, t₀, hν, hslab⟩ := exists_diam_slab hn hUb hUne
  exact gt_apriori_bound_general_c_slab hn hU hUb hUne hβ ha_symm hlam_pos ha_ellip hb_ratio
    hν Metric.diam_nonneg hslab hf_bdd hc_bdd hC1 hu huc hLu

end PDEBase.Elliptic

end
