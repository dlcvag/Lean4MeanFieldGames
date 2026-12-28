/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Elliptic.ClassicalMaximumPrinciple

/-!
# Classical weak maximum principle for second-order elliptic equations

The weak maximum principle for `Lu = -∑ aⁱʲ ∂ᵢ∂ⱼu + ∑ bⁱ ∂ᵢu (+ c u)` on a bounded nonempty open
subset of `ℝⁿ`, for `u ∈ C²(U) ∩ C(Ū)`, following L. C. Evans, *Partial Differential Equations*,
2nd ed., §6.4.1, Theorems 1 and 2 (pp. 344–346), and uniqueness for the classical Dirichlet
problem.

The theorems are read off the Gilbarg–Trudinger ones of `PDEBase.Elliptic.ClassicalMaximumPrinciple`
(which carry the exponential-perturbation argument): Evans's operator `-aⁱʲ ∂ᵢⱼ + bⁱ ∂ᵢ` is the
negative of `aⁱʲ ∂ᵢⱼ + (-bⁱ) ∂ᵢ`, with `lam = θ` and `c` replaced by `-c`.

## Main declarations

* `PDEBase.Elliptic.weak_maximum_principle`: Evans, Theorem 1 (`c = 0`).
* `PDEBase.Elliptic.weak_maximum_principle_nonneg_zeroth_order`: Evans, Theorem 2 (`c ≥ 0`).
* `PDEBase.Elliptic.classical_dirichlet_uniqueness`: uniqueness for the Dirichlet problem.
-/

open Set Filter Topology
open scoped BigOperators

noncomputable section

namespace PDEBase.Elliptic

/-- The operator `-∑ aⁱʲ ∂ᵢ∂ⱼu + ∑ bⁱ ∂ᵢu` (without zeroth-order term) at `x`. -/
def ellipticOperator {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(∑ i : Fin n, ∑ j : Fin n,
      a x i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
    ∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1)

private theorem ellipticOperator_neg {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ellipticOperator a b (fun y => -u y) x = -ellipticOperator a b u x := by
  have h1 : fderiv ℝ (fun y => -u y) = fun y => -fderiv ℝ u y :=
    funext fun y => fderiv_neg
  have h2 : fderiv ℝ (fun y => -fderiv ℝ u y) x = -fderiv ℝ (fderiv ℝ u) x := fderiv_neg
  simp only [ellipticOperator, h1, h2, neg_apply, mul_neg,
    Finset.sum_neg_distrib, neg_neg]
  ring

private theorem ellipticOperator_sub {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ellipticOperator a b (fun y => u y - v y) x =
      ellipticOperator a b u x - ellipticOperator a b v x := by
  have hd1 : ∀ y ∈ U, fderiv ℝ (fun z => u z - v z) y = fderiv ℝ u y - fderiv ℝ v y :=
    fun y hy => fderiv_sub
      ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
      ((hv.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by decide)).differentiableAt
      (by simp)
  have hdv : DifferentiableAt ℝ (fderiv ℝ v) x :=
    ((hv.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by decide)).differentiableAt
      (by simp)
  have h2 : fderiv ℝ (fderiv ℝ fun z => u z - v z) x =
      fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x := by
    have : fderiv ℝ (fun z => u z - v z) =ᶠ[𝓝 x] fun y => fderiv ℝ u y - fderiv ℝ v y :=
      Filter.eventually_of_mem (hU.mem_nhds hx) hd1
    rw [this.fderiv_eq]
    exact fderiv_sub hdu hdv
  simp only [ellipticOperator, hd1 x hx, h2, sub_apply, mul_sub,
    Finset.sum_sub_distrib]
  ring


/-- `ellipticOperator` is the negative of the Gilbarg–Trudinger operator `aⁱʲ D_{ij} + (-bⁱ) D_i`:
the bridge that lets the Evans theorems below be read off the `gt_*` ones. -/
private theorem ellipticOperator_eq_neg_gt {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n,
        a x i j *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      ∑ i : Fin n, -b x i * fderiv ℝ u x (EuclideanSpace.single i 1) =
    -ellipticOperator a b u x := by
  simp only [ellipticOperator, neg_mul, Finset.sum_neg_distrib]
  ring

/-- The Gilbarg–Trudinger ratio hypothesis for the constant `lam = θ` from a bound on `b`. -/
private theorem neg_ratio {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hb_bdd : ∃ B : ℝ, ∀ x ∈ U, ∀ i, |b x i| ≤ B) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ x ∈ U, ∀ i, |(fun x i => -b x i) x i| ≤ β * (fun _ => θ) x := by
  obtain ⟨B, hB⟩ := hb_bdd
  refine ⟨|B| / θ, by positivity, fun x hx i => ?_⟩
  change |-b x i| ≤ |B| / θ * θ
  rw [abs_neg, div_mul_cancel₀ _ hθ.ne']
  exact (hB x hx i).trans (le_abs_self B)

/-- A maximizer of the positive part of `u` on the frontier of a bounded nonempty open set. -/
private theorem exists_frontier_max_pos {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (huc : ContinuousOn u (closure U)) :
    ∃ y ∈ frontier U, sSup ((fun x => max (u x) 0) '' frontier U) = max (u y) 0 := by
  have hfc : IsCompact (frontier U) :=
    hUb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨y, hy, hymax⟩ := hfc.exists_isMaxOn
    (frontier_nonempty_of_isBounded_nonempty hn hUb hUne)
    ((huc.mono frontier_subset_closure).sup continuousOn_const)
  exact ⟨y, hy, (IsGreatest.csSup_eq
    ⟨⟨y, hy, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hymax hx⟩)⟩


/-- The weak maximum and minimum principles for a uniformly elliptic operator without
a zeroth-order term, with boundary attainment and supremum/infimum identities. -/
theorem weak_maximum_principle {n : ℕ} (hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {θ : ℝ} (hθ : 0 < θ)
    (ha_cont : ∀ i j, ContinuousOn (fun x => a x i j) U)
    (hb_cont : ∀ i, ContinuousOn (fun x => b x i) U)
    (ha_bdd : ∃ A : ℝ, ∀ x ∈ U, ∀ i j, |a x i j| ≤ A)
    (hb_bdd : ∃ B : ℝ, ∀ x ∈ U, ∀ i, |b x i| ≤ B)
    (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      θ * ∑ i : Fin n, ξ i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a x i j * ξ i * ξ j)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) :
    ((∀ x ∈ U,
        -(∑ i : Fin n, ∑ j : Fin n,
            a x i j *
              fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          ∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) ≤ 0) →
      (∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ u y) ∧
        sSup (u '' closure U) = sSup (u '' frontier U)) ∧
    ((∀ x ∈ U,
        0 ≤ -(∑ i : Fin n, ∑ j : Fin n,
            a x i j *
              fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          ∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1)) →
      (∃ y ∈ frontier U, ∀ x ∈ closure U, u y ≤ u x) ∧
        sInf (u '' closure U) = sInf (u '' frontier U)) := by
  have hr := neg_ratio (U := U) (b := b) hθ hb_bdd
  have hsubG : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ x ∈ U, ellipticOperator a b u x ≤ 0) → ∀ x ∈ U,
      0 ≤ (∑ i : Fin n, ∑ j : Fin n,
            a x i j * fderiv ℝ (fderiv ℝ u) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          ∑ i : Fin n, (fun x i => -b x i) x i * fderiv ℝ u x (EuclideanSpace.single i 1) :=
    fun u h x hx => by
      beta_reduce
      rw [ellipticOperator_eq_neg_gt]
      linarith [h x hx]
  refine ⟨fun hsub => ?_, fun hsub => ?_⟩
  · obtain ⟨⟨y, hy, hmax⟩, -⟩ := gt_weak_maximum_principle hn hU hUb hUne hsymm
      (lam := fun _ => θ) (fun _ _ => hθ) hell hr hu huc
      (hsubG u fun x hx => by have := hsub x hx; simpa only [ellipticOperator] using this)
    have hG : IsGreatest (u '' closure U) (u y) :=
      ⟨⟨y, frontier_subset_closure hy, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmax x hx⟩
    have hG' : IsGreatest (u '' frontier U) (u y) :=
      ⟨⟨y, hy, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmax x (frontier_subset_closure hx)⟩
    exact ⟨⟨y, hy, hmax⟩, by rw [hG.csSup_eq, hG'.csSup_eq]⟩
  · obtain ⟨⟨y, hy, hmin⟩, -⟩ := gt_weak_minimum_principle hn hU hUb hUne hsymm
      (lam := fun _ => θ) (fun _ _ => hθ) hell hr hu huc (b := fun x i => -b x i)
      (fun x hx => by
        have h : 0 ≤ ellipticOperator a b u x := hsub x hx
        beta_reduce
        rw [ellipticOperator_eq_neg_gt]
        linarith)
    have hL : IsLeast (u '' closure U) (u y) :=
      ⟨⟨y, frontier_subset_closure hy, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx⟩
    have hL' : IsLeast (u '' frontier U) (u y) :=
      ⟨⟨y, hy, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmin x (frontier_subset_closure hx)⟩
    exact ⟨⟨y, hy, hmin⟩, by rw [hL.csInf_eq, hL'.csInf_eq]⟩


/-- The weak maximum and minimum principles for a uniformly elliptic operator with
a nonnegative zeroth-order coefficient, bounded by the positive and negative boundary parts. -/
theorem weak_maximum_principle_nonneg_zeroth_order {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : ℝ} (hθ : 0 < θ)
    (ha_cont : ∀ i j, ContinuousOn (fun x => a x i j) U)
    (hb_cont : ∀ i, ContinuousOn (fun x => b x i) U)
    (hc_cont : ContinuousOn c U)
    (ha_bdd : ∃ A : ℝ, ∀ x ∈ U, ∀ i j, |a x i j| ≤ A)
    (hb_bdd : ∃ B : ℝ, ∀ x ∈ U, ∀ i, |b x i| ≤ B)
    (hc_bdd : ∃ C : ℝ, ∀ x ∈ U, |c x| ≤ C)
    (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      θ * ∑ i : Fin n, ξ i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a x i j * ξ i * ξ j)
    (hc_nonneg : ∀ x ∈ U, 0 ≤ c x)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (huc : ContinuousOn u (closure U)) :
    ((∀ x ∈ U,
        -(∑ i : Fin n, ∑ j : Fin n,
            a x i j *
              fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          ∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) +
          c x * u x ≤ 0) →
      (∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ max (u y) 0) ∧
        sSup (u '' closure U) ≤ sSup ((fun x => max (u x) 0) '' frontier U)) ∧
    ((∀ x ∈ U,
        0 ≤ -(∑ i : Fin n, ∑ j : Fin n,
            a x i j *
              fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          ∑ i : Fin n, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) +
          c x * u x) →
      (∃ y ∈ frontier U, ∀ x ∈ closure U, -max (-u y) 0 ≤ u x) ∧
        -sSup ((fun x => max (-u x) 0) '' frontier U) ≤ sInf (u '' closure U)) := by
  have hr := neg_ratio (U := U) (b := b) hθ hb_bdd
  have hfc : IsCompact (frontier U) :=
    hUb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hcne : (u '' closure U).Nonempty :=
    ⟨u _, (frontier_nonempty_of_isBounded_nonempty hn hUb hUne).choose,
      frontier_subset_closure (frontier_nonempty_of_isBounded_nonempty hn hUb hUne).choose_spec,
      rfl⟩
  have hc' : ∀ x ∈ U, (fun x => -c x) x ≤ 0 := fun x hx => by
    have := hc_nonneg x hx
    change -c x ≤ 0
    linarith
  refine ⟨fun hsub => ?_, fun hsub => ?_⟩
  · obtain ⟨hall, -⟩ := gt_weak_maximum_principle_nonpos_zeroth_order hn hU hUb hUne hsymm
      (lam := fun _ => θ) (fun _ _ => hθ) hell hr hc' hu huc
      (b := fun x i => -b x i) (fun x hx => by
        have h : ellipticOperator a b u x + c x * u x ≤ 0 := hsub x hx
        beta_reduce
        rw [ellipticOperator_eq_neg_gt]
        linarith)
    obtain ⟨y, hy, hy'⟩ := exists_frontier_max_pos hn hUb hUne huc
    refine ⟨⟨y, hy, fun x hx => ?_⟩, csSup_le hcne ?_⟩
    · exact hy' ▸ hall x hx
    · rintro _ ⟨x, hx, rfl⟩
      exact hall x hx
  · obtain ⟨hall, -⟩ := gt_weak_maximum_principle_nonpos_zeroth_order hn hU hUb hUne hsymm
      (lam := fun _ => θ) (fun _ _ => hθ) hell hr hc' hu.neg huc.neg
      (b := fun x i => -b x i) (c := fun x => -c x) (fun x hx => by
        have h : 0 ≤ ellipticOperator a b u x + c x * u x := hsub x hx
        beta_reduce
        have := ellipticOperator_eq_neg_gt a b (fun y => -u y) x
        rw [ellipticOperator_neg] at this
        linarith)
    obtain ⟨y, hy, hy'⟩ := exists_frontier_max_pos hn hUb hUne huc.neg
    refine ⟨⟨y, hy, fun x hx => ?_⟩, le_csInf hcne ?_⟩
    · have h : -u x ≤ max (-u y) 0 := hy' ▸ hall x hx
      linarith
    · rintro _ ⟨x, hx, rfl⟩
      have h := hall x hx
      linarith


/-- Classical solutions with the same right-hand side and boundary values agree on the
closure of the domain when the zeroth-order coefficient is nonnegative. -/
theorem classical_dirichlet_uniqueness {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : ℝ} (hθ : 0 < θ)
    (ha_cont : ∀ i j, ContinuousOn (fun x => a x i j) U)
    (hb_cont : ∀ i, ContinuousOn (fun x => b x i) U)
    (hc_cont : ContinuousOn c U)
    (ha_bdd : ∃ A : ℝ, ∀ x ∈ U, ∀ i j, |a x i j| ≤ A)
    (hb_bdd : ∃ B : ℝ, ∀ x ∈ U, ∀ i, |b x i| ≤ B)
    (hc_bdd : ∃ C : ℝ, ∀ x ∈ U, |c x| ≤ C)
    (hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)
    (hell : ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
      θ * ∑ i : Fin n, ξ i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a x i j * ξ i * ξ j)
    (hc_nonneg : ∀ x ∈ U, 0 ≤ c x)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : ContDiffOn ℝ 2 u₁ U) (hu₂ : ContDiffOn ℝ 2 u₂ U)
    (hu₁c : ContinuousOn u₁ (closure U)) (hu₂c : ContinuousOn u₂ (closure U))
    (hsol₁ : ∀ x ∈ U,
      -(∑ i : Fin n, ∑ j : Fin n,
          a x i j *
            fderiv ℝ (fderiv ℝ u₁) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        ∑ i : Fin n, b x i * fderiv ℝ u₁ x (EuclideanSpace.single i 1) +
        c x * u₁ x = f x)
    (hsol₂ : ∀ x ∈ U,
      -(∑ i : Fin n, ∑ j : Fin n,
          a x i j *
            fderiv ℝ (fderiv ℝ u₂) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        ∑ i : Fin n, b x i * fderiv ℝ u₂ x (EuclideanSpace.single i 1) +
        c x * u₂ x = f x)
    (hbd : ∀ x ∈ frontier U, u₁ x = u₂ x) :
    ∀ x ∈ closure U, u₁ x = u₂ x := by
  intro x hx
  have hwd : ContDiffOn ℝ 2 (fun y => u₁ y - u₂ y) U := hu₁.sub hu₂
  have hwc : ContinuousOn (fun y => u₁ y - u₂ y) (closure U) := hu₁c.sub hu₂c
  have heq : ∀ y ∈ U, ellipticOperator a b (fun z => u₁ z - u₂ z) y +
      c y * (u₁ y - u₂ y) = 0 := fun y hy => by
    have h1 : ellipticOperator a b u₁ y + c y * u₁ y = f y := hsol₁ y hy
    have h2 : ellipticOperator a b u₂ y + c y * u₂ y = f y := hsol₂ y hy
    rw [ellipticOperator_sub hU a b hu₁ hu₂ hy, mul_sub]
    linarith
  have key := weak_maximum_principle_nonneg_zeroth_order hn hU hUb hUne hθ ha_cont hb_cont hc_cont
    ha_bdd hb_bdd hc_bdd hsymm hell hc_nonneg (u := fun y => u₁ y - u₂ y) hwd hwc
  obtain ⟨⟨y₁, hy₁, hm₁⟩, -⟩ := key.1 fun y hy => (heq y hy).le
  obtain ⟨⟨y₂, hy₂, hm₂⟩, -⟩ := key.2 fun y hy => (heq y hy).ge
  have e₁ : u₁ y₁ - u₂ y₁ = 0 := sub_eq_zero.mpr (hbd y₁ hy₁)
  have e₂ : u₁ y₂ - u₂ y₂ = 0 := sub_eq_zero.mpr (hbd y₂ hy₂)
  have h₁ : u₁ x - u₂ x ≤ max (u₁ y₁ - u₂ y₁) 0 := hm₁ x hx
  have h₂ : -max (-(u₁ y₂ - u₂ y₂)) 0 ≤ u₁ x - u₂ x := hm₂ x hx
  rw [e₁, max_self] at h₁
  rw [e₂, neg_zero, max_self, neg_zero] at h₂
  linarith

end PDEBase.Elliptic
