/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Holder.TaylorJets

/-!
# Multi-index derivatives and Taylor's formula with integral remainder

For functions `u : EuclideanSpace ℝ (Fin d) → F` taking values in a real normed space `F`, this
file develops higher partial derivatives indexed by multi-indices `α : Fin d →₀ ℕ` (`Finsupp` of
degree `α.degree = ∑ i, α i`) and translates the diagonal Taylor polynomial and integral remainder
from `AnalysisBase.Holder.TaylorJets` into multi-index form:

1. Symmetry of `iteratedFDeriv ℝ k u x` under coordinate permutations for `Cᵏ` functions between
   arbitrary real normed spaces `E` and `F` (`iteratedFDeriv_comp_perm`,
   `iteratedFDeriv_comp_eq_of_count_eq`).
2. `multiIndexDeriv α u x` (`∂^α u(x)`), invariance under tuple choice with matching multiplicities
   (`multiIndexDeriv_eq_iteratedFDeriv`), zero and unit multi-index formulas
   (`multiIndexDeriv_zero`, `multiIndexDeriv_single_one`), and `ContDiffAt` propagation
   (`contDiffAt_multiIndexDeriv`).
3. Multinomial expansion of the diagonal derivative (`iteratedFDeriv_diag_eq_sum_multiIndexDeriv`).
4. Linearity (`multiIndexDeriv_add`, `multiIndexDeriv_const_smul`, `multiIndexDeriv_linear_comb`).
5. Composition (`multiIndexDeriv_single_add`, `multiIndexDeriv_add_index`).
6. Leibniz rule for a continuous bilinear map (`multiIndexDeriv_bilinear`,
   `multiIndexDeriv_bilinear_factorial`).
7. Multi-index Taylor polynomial (`taylorPoly_add_eq_sum_multiIndexDeriv`), `IntervalIntegrable` of
   the remainder integrands (`intervalIntegrable_multiIndexDeriv_remainder`,
   `intervalIntegrable_multiIndexDeriv_sub_remainder`), and integral remainder formulas
   (`sub_taylorPoly_eq_sum_integral_multiIndexDeriv`,
   `sub_taylorPoly_eq_sum_integral_sub_multiIndexDeriv`,
   `sub_self_eq_sum_add_integral_multiIndexDeriv`).
8. Norm bounds for the multi-index Taylor remainder
   (`norm_sub_taylorPoly_le_sum_multiIndexDeriv_of_bound`,
   `norm_sub_taylorPoly_le_sum_multiIndexDeriv_sSup`).

Sources: J. Dieudonné, *Foundations of Modern Analysis*, Sections 8.12 and 8.14 (`Die`);
G. B. Folland, *Real Analysis* (2nd ed.), Section 8.1, pp. 236 and 239 (`FollandRealAnalysis`);
L. C. Evans, *Partial Differential Equations* (2nd ed.), Appendix A
(`evansPartialDifferentialEquations2010`).
-/

open Filter Finset Set Topology
open scoped Nat

namespace AnalysisBase.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### 1. Symmetry of `iteratedFDeriv` for `Cᵏ` functions -/

private lemma iteratedFDeriv_swap_zero_one {m : ℕ} {n : WithTop ℕ∞} {u : E → F} {x : E}
    (hu : ContDiffAt ℝ n u x) (hk : ((m + 2 : ℕ) : WithTop ℕ∞) ≤ n)
    (w : Fin (m + 2) → E) :
    iteratedFDeriv ℝ (m + 2) u x (w ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (m + 2) u x w := by
  have h2 : ContDiffAt ℝ 2 (iteratedFDeriv ℝ m u) x :=
    hu.iteratedFDeriv_right (le_trans (by norm_cast; omega) hk)
  have hsymm : IsSymmSndFDerivAt ℝ (iteratedFDeriv ℝ m u) x := h2.isSymmSndFDerivAt (by simp)
  have hcur : ∀ (a b : E) (z : Fin m → E),
      iteratedFDeriv ℝ (m + 2) u x (Fin.cons a (Fin.cons b z)) =
        fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ m u)) x a b z := fun a b z => by
    conv_rhs => rw [fderiv_iteratedFDeriv, LinearIsometryEquiv.comp_fderiv]
    rw [iteratedFDeriv_succ_apply_left]
    simp [continuousMultilinearCurryLeftEquiv_apply]
  have hw : w = Fin.cons (w 0) (Fin.cons (w 1) (Fin.tail (Fin.tail w))) := by
    ext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun k => ?_) j
    simp [Fin.tail]
  have hw_sw : w ∘ Equiv.swap 0 1 =
      Fin.cons (w 1) (Fin.cons (w 0) (Fin.tail (Fin.tail w))) := by
    ext i
    refine Fin.cases (by simp [Equiv.swap_apply_left]) (fun j => ?_) i
    refine Fin.cases (by simp [Equiv.swap_apply_right]) (fun k => ?_) j
    have hk0 : k.succ.succ ≠ 0 := Fin.succ_ne_zero _
    have hk1 : k.succ.succ ≠ 1 := by
      intro h
      have : (k.succ : Fin (m + 1)) = 0 := Fin.succ_inj.mp (h.trans Fin.succ_zero_eq_one.symm)
      exact Fin.succ_ne_zero k this
    simp [Equiv.swap_apply_of_ne_of_ne hk0 hk1, Fin.tail]
  rw [hw_sw, hcur, hsymm.eq, ← hcur, ← hw]

private lemma iteratedFDeriv_comp_perm_aux (k : ℕ) :
    ∀ {n : WithTop ℕ∞} {u : E → F} {x : E},
      ContDiffAt ℝ n u x → (k : WithTop ℕ∞) ≤ n →
        ∀ (v : Fin k → E) (σ : Equiv.Perm (Fin k)),
          iteratedFDeriv ℝ k u x (v ∘ σ) = iteratedFDeriv ℝ k u x v := by
  induction k with
  | zero =>
    intro _ _ _ _ _ v σ
    congr 1; exact Subsingleton.elim (v ∘ σ) v
  | succ m' ih =>
    cases m' with
    | zero =>
      intro _ _ _ _ _ v σ
      have hσ : σ = 1 := Equiv.ext fun i => (Fin.eq_zero (σ i)).trans (Fin.eq_zero i).symm
      rw [hσ]; rfl
    | succ m =>
      intro n u x hu hk v σ
      have hfix : ∀ (τ : Equiv.Perm (Fin (m + 2))) (hτ : τ 0 = 0) (w : Fin (m + 2) → E),
          iteratedFDeriv ℝ (m + 2) u x (w ∘ τ) = iteratedFDeriv ℝ (m + 2) u x w := by
        intro τ hτ w
        let τ' : Equiv.Perm (Fin (m + 1)) :=
          { toFun := fun i =>
              (τ i.succ).pred (fun h => Fin.succ_ne_zero i (τ.injective (h.trans hτ.symm)))
            invFun := fun i =>
              (τ.symm i.succ).pred (fun h => Fin.succ_ne_zero i (τ.symm.injective
                (h.trans ((Equiv.symm_apply_eq τ).mpr hτ.symm).symm)))
            left_inv := fun i => by ext; simp
            right_inv := fun i => by ext; simp }
        have htail : Fin.tail (w ∘ τ) = Fin.tail w ∘ τ' := by
          ext i; simp [Fin.tail, τ']
        have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) u) x :=
          hu.differentiableAt_iteratedFDeriv
            (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) hk)
        rw [hdiff.iteratedFDeriv_succ_apply_left', hdiff.iteratedFDeriv_succ_apply_left']
        have hnhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) u y :=
          (hu.of_le (le_trans (by norm_cast; omega) hk)).eventually (by simp)
        have hev : (fun y => iteratedFDeriv ℝ (m + 1) u y (Fin.tail (w ∘ τ))) =ᶠ[𝓝 x]
            fun y => iteratedFDeriv ℝ (m + 1) u y (Fin.tail w) :=
          hnhds.mono fun y hy => by dsimp only; rw [htail, ih hy le_rfl]
        rw [hev.fderiv_eq]
        simp [hτ]
      have hswap0 : ∀ (b : Fin (m + 2)) (w : Fin (m + 2) → E),
          iteratedFDeriv ℝ (m + 2) u x (w ∘ Equiv.swap 0 b) = iteratedFDeriv ℝ (m + 2) u x w := by
        intro b w
        by_cases hb0 : b = 0
        · subst hb0; simp
        · by_cases hb1 : b = 1
          · subst hb1; exact iteratedFDeriv_swap_zero_one hu hk w
          · have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
            have hcomp : Equiv.swap (0 : Fin (m + 2)) b =
                Equiv.swap 1 b * Equiv.swap 0 1 * Equiv.swap 1 b := by
              ext i
              by_cases hi0 : i = 0
              · subst hi0; simp only [Equiv.Perm.coe_mul, Function.comp_apply,
                  Equiv.swap_apply_def]; split_ifs <;> simp_all
              · by_cases hi1 : i = 1
                · subst hi1; simp only [Equiv.Perm.coe_mul, Function.comp_apply,
                    Equiv.swap_apply_def]; split_ifs <;> simp_all
                · by_cases hib : i = b
                  · subst hib; simp only [Equiv.Perm.coe_mul, Function.comp_apply,
                      Equiv.swap_apply_def]; split_ifs <;> simp_all
                  · simp only [Equiv.Perm.coe_mul, Function.comp_apply,
                      Equiv.swap_apply_def]; split_ifs; all_goals simp_all
            have hf1b : (Equiv.swap (1 : Fin (m + 2)) b) 0 = 0 :=
              Equiv.swap_apply_of_ne_of_ne h01 (Ne.symm hb0)
            rw [hcomp]
            change iteratedFDeriv ℝ (m + 2) u x
                (((w ∘ Equiv.swap 1 b) ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 b) = _
            rw [hfix _ hf1b, iteratedFDeriv_swap_zero_one hu hk, hfix _ hf1b]
      have hswap : ∀ (a b : Fin (m + 2)) (w : Fin (m + 2) → E),
          iteratedFDeriv ℝ (m + 2) u x (w ∘ Equiv.swap a b) = iteratedFDeriv ℝ (m + 2) u x w := by
        intro a b w
        by_cases ha : a = 0
        · subst ha; exact hswap0 b w
        · by_cases hb : b = 0
          · subst hb; rw [Equiv.swap_comm]; exact hswap0 a w
          · exact hfix _ (Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb)) w
      induction σ using Equiv.Perm.swap_induction_on' with
      | one => rfl
      | mul_swap f a b _ ihf =>
        change iteratedFDeriv ℝ (m + 2) u x ((v ∘ f) ∘ Equiv.swap a b) = _
        rw [hswap a b (v ∘ f), ihf]

/-- **Symmetry of higher Fréchet derivatives** (`Die`, §8.12): if `u` is `Cᵏ` at `x`, then
`iteratedFDeriv ℝ k u x` is invariant under permutations of its `k` arguments. -/
theorem iteratedFDeriv_comp_perm {n : WithTop ℕ∞} {k : ℕ} {u : E → F} {x : E}
    (hu : ContDiffAt ℝ n u x) (hk : (k : WithTop ℕ∞) ≤ n) (v : Fin k → E)
    (σ : Equiv.Perm (Fin k)) :
    iteratedFDeriv ℝ k u x (v ∘ σ) = iteratedFDeriv ℝ k u x v :=
  iteratedFDeriv_comp_perm_aux k hu hk v σ

/-- **Permuting tuples with equal multiplicities**: if `σ₁, σ₂ : Fin k → ι` hit each `j : ι` the
same number of times and `u` is `Cᵏ` at `x`, then `iteratedFDeriv ℝ k u x (e ∘ σ₁)` equals
`iteratedFDeriv ℝ k u x (e ∘ σ₂)`. -/
theorem iteratedFDeriv_comp_eq_of_count_eq {ι : Type*} [DecidableEq ι] {n : WithTop ℕ∞} {k : ℕ}
    {u : E → F} {x : E} (hu : ContDiffAt ℝ n u x) (hk : (k : WithTop ℕ∞) ≤ n) (e : ι → E)
    {σ₁ σ₂ : Fin k → ι}
    (hcount : ∀ j : ι, (Finset.univ.filter fun i => σ₁ i = j).card =
      (Finset.univ.filter fun i => σ₂ i = j).card) :
    iteratedFDeriv ℝ k u x (e ∘ σ₁) = iteratedFDeriv ℝ k u x (e ∘ σ₂) := by
  have hcard : ∀ j : ι,
      Fintype.card {i : Fin k // σ₁ i = j} = Fintype.card {i : Fin k // σ₂ i = j} := fun j => by
    simpa only [Fintype.card_subtype] using hcount j
  let g : ∀ j : ι, {i : Fin k // σ₁ i = j} ≃ {i : Fin k // σ₂ i = j} :=
    fun j => Fintype.equivOfCardEq (hcard j)
  let π : Equiv.Perm (Fin k) :=
    (Equiv.sigmaFiberEquiv σ₂).symm.trans
      ((Equiv.sigmaCongrRight g).symm.trans (Equiv.sigmaFiberEquiv σ₁))
  have hcomp : e ∘ σ₂ = (e ∘ σ₁) ∘ π := by
    ext i
    change e (σ₂ i) = e (σ₁ (Equiv.sigmaFiberEquiv σ₁
      ((Equiv.sigmaCongrRight g).symm ⟨σ₂ i, ⟨i, rfl⟩⟩)))
    have hmem : σ₁ (Equiv.sigmaFiberEquiv σ₁ ((Equiv.sigmaCongrRight g).symm ⟨σ₂ i, ⟨i, rfl⟩⟩)) =
        σ₂ i := ((g (σ₂ i)).symm ⟨i, rfl⟩).2
    rw [hmem]
  rw [hcomp, iteratedFDeriv_comp_perm hu hk]

/-! ### 2. The multi-index derivative `multiIndexDeriv` -/

private def multiIndexList {d : ℕ} (α : Fin d →₀ ℕ) : List (Fin d) :=
  (List.finRange d).flatMap fun j => List.replicate (α j) j

private lemma length_multiIndexList {d : ℕ} (α : Fin d →₀ ℕ) :
    (multiIndexList α).length = α.degree := by
  rw [multiIndexList, List.length_flatMap, Finsupp.degree_eq_sum]
  simpa [List.length_replicate, Function.comp_def, List.toFinset_finRange] using
    (List.sum_toFinset (fun j : Fin d => α j) (List.nodup_finRange d)).symm

private lemma count_multiIndexList {d : ℕ} (α : Fin d →₀ ℕ) (j : Fin d) :
    (multiIndexList α).count j = α j := by
  rw [multiIndexList, List.count_flatMap]
  have hmap : ((List.finRange d).map (List.count j ∘ fun a => List.replicate (α a) a)).sum =
      ∑ a ∈ (Finset.univ : Finset (Fin d)), if a = j then α a else 0 := by
    simpa [Function.comp_def, List.count_replicate, beq_iff_eq, List.toFinset_finRange] using
      (List.sum_toFinset (fun a : Fin d => if a = j then α a else 0)
        (List.nodup_finRange d)).symm
  rw [hmap]
  simp

private def multiIndexTuple {d : ℕ} (α : Fin d →₀ ℕ) : Fin α.degree → Fin d :=
  fun i => (multiIndexList α).get (i.cast (length_multiIndexList α).symm)

private lemma card_filter_eq_count_ofFn {ι : Type*} [DecidableEq ι] :
    ∀ {n : ℕ} (f : Fin n → ι) (a : ι),
      (Finset.univ.filter fun i : Fin n => f i = a).card = (List.ofFn f).count a
  | 0, f, a => by simp
  | n + 1, f, a => by
    rw [Finset.card_filter, Fin.sum_univ_succ, List.ofFn_succ, List.count_cons,
      ← Finset.card_filter, card_filter_eq_count_ofFn]
    by_cases h : f 0 = a <;> (simp [h]; try omega)

private lemma card_filter_multiIndexTuple {d : ℕ} (α : Fin d →₀ ℕ) (j : Fin d) :
    (Finset.univ.filter fun i => multiIndexTuple α i = j).card = α j := by
  rw [card_filter_eq_count_ofFn]
  have hof : List.ofFn (multiIndexTuple α) = multiIndexList α := by
    refine List.ext_get (by simp [length_multiIndexList]) fun n h1 h2 => ?_
    simp [multiIndexTuple]
  rw [hof, count_multiIndexList]

/-- **Multi-index partial derivative** `∂^α u(x)` (`FollandRealAnalysis` §8.1, p. 236;
`evansPartialDifferentialEquations2010` Appendix A): for `α : Fin d →₀ ℕ`, evaluates
`iteratedFDeriv ℝ α.degree u x` on the canonical tuple with `α j` copies of
`EuclideanSpace.single j 1`. -/
noncomputable def multiIndexDeriv {d : ℕ} (α : Fin d →₀ ℕ)
    (u : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) : F :=
  iteratedFDeriv ℝ α.degree u x (fun i => EuclideanSpace.single (multiIndexTuple α i) (1 : ℝ))

/-- Tuple invariance of `multiIndexDeriv`: any tuple `σ : Fin α.degree → Fin d` hitting each
coordinate `j` exactly `α j` times yields `multiIndexDeriv α u x` when `u` is `C^{|α|}` at `x`. -/
theorem multiIndexDeriv_eq_iteratedFDeriv {d : ℕ} {n : WithTop ℕ∞} (α : Fin d →₀ ℕ)
    {u : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ n u x) (hα : (α.degree : WithTop ℕ∞) ≤ n)
    {σ : Fin α.degree → Fin d}
    (hcount : ∀ j : Fin d, (Finset.univ.filter fun i => σ i = j).card = α j) :
    multiIndexDeriv α u x =
      iteratedFDeriv ℝ α.degree u x (fun i => EuclideanSpace.single (σ i) (1 : ℝ)) :=
  iteratedFDeriv_comp_eq_of_count_eq hu hα (fun j => EuclideanSpace.single j (1 : ℝ)) fun j =>
    (card_filter_multiIndexTuple α j).trans (hcount j).symm

private lemma multiIndexDeriv_eq_iteratedFDeriv_deg {d k : ℕ} {n : WithTop ℕ∞} (α : Fin d →₀ ℕ)
    (hk : α.degree = k) {u : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ n u x) (hα : (k : WithTop ℕ∞) ≤ n) {σ : Fin k → Fin d}
    (hcount : ∀ j : Fin d, (Finset.univ.filter fun i => σ i = j).card = α j) :
    multiIndexDeriv α u x =
      iteratedFDeriv ℝ k u x (fun i => EuclideanSpace.single (σ i) (1 : ℝ)) := by
  subst hk
  exact multiIndexDeriv_eq_iteratedFDeriv α hu hα hcount

/-- Order-zero multi-index derivative is function evaluation: `∂^0 u(x) = u x`. -/
@[simp]
theorem multiIndexDeriv_zero {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    multiIndexDeriv (0 : Fin d →₀ ℕ) u x = u x := by
  have hdeg : (0 : Fin d →₀ ℕ).degree = 0 := map_zero _
  rw [multiIndexDeriv]
  generalize (fun t => EuclideanSpace.single (multiIndexTuple (0 : Fin d →₀ ℕ) t) (1 : ℝ)) = w
  revert w; rw [hdeg]; intro w
  exact iteratedFDeriv_zero_apply w

/-- First-order multi-index derivative agrees with the coordinate Fréchet derivative along
`EuclideanSpace.single i 1`. -/
@[simp]
theorem multiIndexDeriv_single_one {d : ℕ} (i : Fin d) (u : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    multiIndexDeriv (Finsupp.single i 1) u x = fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)) := by
  have hdeg : (Finsupp.single i 1 : Fin d →₀ ℕ).degree = 1 := Finsupp.degree_single i 1
  have h1 : multiIndexTuple (Finsupp.single i 1) ⟨0, zero_lt_one.trans_eq hdeg.symm⟩ = i := by
    have hmem : multiIndexTuple (Finsupp.single i 1) ⟨0, zero_lt_one.trans_eq hdeg.symm⟩ ∈
        multiIndexList (Finsupp.single i 1) := List.get_mem _ _
    have hc : ∀ j : Fin d, j ∈ multiIndexList (Finsupp.single i 1) → j = i := fun j hj => by
      have hpos : 0 < (multiIndexList (Finsupp.single i 1)).count j := List.count_pos_iff.mpr hj
      rw [count_multiIndexList, Finsupp.single_apply] at hpos
      exact (ite_ne_right_iff.mp hpos.ne').1.symm
    exact hc _ hmem
  have hcast : iteratedFDeriv ℝ (Finsupp.single i 1 : Fin d →₀ ℕ).degree u x
      (fun t => EuclideanSpace.single (multiIndexTuple (Finsupp.single i 1) t) (1 : ℝ)) =
      iteratedFDeriv ℝ 1 u x (fun _ => EuclideanSpace.single i (1 : ℝ)) := by
    have heq : ∀ (k : ℕ) (hk : k = 1) (f : Fin k → Fin d),
        (∀ h : 0 < k, f ⟨0, h⟩ = i) →
        iteratedFDeriv ℝ k u x (fun t => EuclideanSpace.single (f t) (1 : ℝ)) =
          iteratedFDeriv ℝ 1 u x (fun _ => EuclideanSpace.single i (1 : ℝ)) := by
      rintro k rfl f hf
      congr 1; funext t
      have ht : f t = i := by rw [Fin.eq_zero t]; exact hf zero_lt_one
      rw [ht]
    exact heq _ hdeg _ (fun _ => h1)
  rw [multiIndexDeriv, hcast, iteratedFDeriv_one_apply]

/-- Regularity propagation: if `u` is `Cⁿ` at `x` with `m + |α| ≤ n`, then `∂^α u` is `Cᵐ` at
`x`. -/
theorem contDiffAt_multiIndexDeriv {d : ℕ} {m n : WithTop ℕ∞} (α : Fin d →₀ ℕ)
    {u : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ n u x) (hmn : m + (α.degree : WithTop ℕ∞) ≤ n) :
    ContDiffAt ℝ m (multiIndexDeriv α u) x :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin α.degree => EuclideanSpace ℝ (Fin d)) F
    (fun i => EuclideanSpace.single (multiIndexTuple α i) (1 : ℝ))).contDiff.contDiffAt.comp x
    (hu.iteratedFDeriv_right hmn)

/-! ### 3. Diagonal expansion into multi-index derivatives -/

private noncomputable def tupleCount {d k : ℕ} (σ : Fin k → Fin d) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (Finset.univ.filter fun i => σ i = j).card

@[simp]
private lemma tupleCount_apply {d k : ℕ} (σ : Fin k → Fin d) (j : Fin d) :
    tupleCount σ j = (Finset.univ.filter fun i => σ i = j).card := rfl

private lemma degree_tupleCount {d k : ℕ} (σ : Fin k → Fin d) : (tupleCount σ).degree = k := by
  rw [Finsupp.degree_eq_sum]
  simpa only [tupleCount_apply, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := σ)
      fun _ _ => Finset.mem_univ _).symm

private lemma card_filter_tupleCount_eq_multinomial {d k : ℕ} {α : Fin d →₀ ℕ}
    (hα : α.degree = k) :
    (Finset.univ.filter fun σ : Fin k → Fin d => tupleCount σ = α).card = α.multinomial := by
  let S : MvPolynomial (Fin d) ℕ := ∑ j : Fin d, MvPolynomial.X j
  have h1 : S ^ k = ∑ σ : Fin k → Fin d, MvPolynomial.monomial (tupleCount σ) 1 := by
    rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hprod : (∏ i : Fin k, (MvPolynomial.X (σ i) : MvPolynomial (Fin d) ℕ)) =
        ∏ j : Fin d, MvPolynomial.X j ^ tupleCount σ j := by
      symm
      simpa only [tupleCount_apply, Finset.prod_const, Finset.card_filter] using
        Finset.prod_fiberwise_of_maps_to' (s := (Finset.univ : Finset (Fin k)))
          (t := (Finset.univ : Finset (Fin d))) (g := σ) (fun _ _ => Finset.mem_univ _)
          (fun j => (MvPolynomial.X j : MvPolynomial (Fin d) ℕ))
    have hind : Finsupp.indicator (Finset.univ : Finset (Fin d)) (fun i _ => tupleCount σ i) =
        tupleCount σ := by
      ext j; simp
    rw [hprod, MvPolynomial.prod_X_pow, hind]
  have h2 : S ^ k = ∑ g ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) k,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm g) (Nat.multinomial Finset.univ g) := by
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hind : Finsupp.indicator (Finset.univ : Finset (Fin d)) (fun i _ => g i) =
        Finsupp.equivFunOnFinite.symm g := by
      ext j; simp
    rw [MvPolynomial.prod_X_pow, hind, ← nsmul_eq_mul, MvPolynomial.smul_monomial, smul_eq_mul,
      mul_one]
  have hc1 : (S ^ k).coeff α =
      (Finset.univ.filter fun σ : Fin k → Fin d => tupleCount σ = α).card := by
    rw [h1, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.card_filter]
  have hα_mem : (⇑α : Fin d → ℕ) ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) k :=
    Finset.mem_piAntidiag.mpr
      ⟨by simpa [Finsupp.degree_eq_sum] using hα, fun _ _ => Finset.mem_univ _⟩
  have hc2 : (S ^ k).coeff α = α.multinomial := by
    rw [h2, MvPolynomial.coeff_sum, Finset.sum_eq_single (⇑α)]
    · rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
      · exact absurd (by ext j; simp) heq
    · intro g _ hg
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso; apply hg; ext j; simpa using congrFun (congrArg DFunLike.coe heq) j
      · rfl
    · intro hnot; exact absurd hα_mem hnot
  exact hc1.symm.trans hc2

private lemma iteratedFDeriv_eq_multiIndexDeriv_of_tupleCount {d k : ℕ} {n : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ n u x) (hk : (k : WithTop ℕ∞) ≤ n) (σ : Fin k → Fin d) :
    iteratedFDeriv ℝ k u x (fun i => EuclideanSpace.single (σ i) (1 : ℝ)) =
      multiIndexDeriv (tupleCount σ) u x :=
  (multiIndexDeriv_eq_iteratedFDeriv_deg (tupleCount σ) (degree_tupleCount σ) hu hk
    fun _ => rfl).symm

/-- **Diagonal expansion in multi-indices** (`FollandRealAnalysis` §8.1, p. 239): for `u` of
class `Cᵏ` at `x`, `Dᵏu(x)[v]ᵏ = ∑_{|α|=k} (k!/α!) • v^α • ∂^α u(x)`. -/
theorem iteratedFDeriv_diag_eq_sum_multiIndexDeriv {d k : ℕ} {n : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ n u x) (hk : (k : WithTop ℕ∞) ≤ n)
    (v : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ k u x (fun _ => v) =
      ∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag k,
        (α.multinomial : ℝ) • (∏ j : Fin d, (v j) ^ (α j)) • multiIndexDeriv α u x := by
  have hv : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
  conv_lhs => rw [hv]
  rw [ContinuousMultilinearMap.map_sum]
  have hsimp : (∑ σ : Fin k → Fin d,
      iteratedFDeriv ℝ k u x (fun i => v (σ i) • EuclideanSpace.single (σ i) (1 : ℝ))) =
      ∑ σ : Fin k → Fin d, (∏ j : Fin d, (v j) ^ (tupleCount σ j)) •
        multiIndexDeriv (tupleCount σ) u x := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [ContinuousMultilinearMap.map_smul_univ,
      iteratedFDeriv_eq_multiIndexDeriv_of_tupleCount hu hk σ]
    congr 1
    simpa only [tupleCount_apply, Finset.prod_const, Finset.card_filter] using
      (Finset.prod_fiberwise_of_maps_to' (s := (Finset.univ : Finset (Fin k)))
        (t := (Finset.univ : Finset (Fin d))) (g := σ) (fun _ _ => Finset.mem_univ _)
        fun j => v j).symm
  rw [hsimp]
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Fin k → Fin d)),
      tupleCount σ ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag k := fun σ _ =>
    Finset.mem_finsuppAntidiag.mpr
      ⟨by rw [← Finsupp.degree_eq_sum]; exact degree_tupleCount σ, Finset.subset_univ _⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hα_deg : α.degree = k := by
    rw [Finsupp.degree_eq_sum]
    exact (Finset.mem_finsuppAntidiag.mp hα).1
  rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]]
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    card_filter_tupleCount_eq_multinomial hα_deg]

/-! ### 4. Linearity -/

/-- Additivity of `multiIndexDeriv` at a point where both functions are `C^{|α|}`. -/
theorem multiIndexDeriv_add {d : ℕ} {n : WithTop ℕ∞} (α : Fin d →₀ ℕ)
    {u w : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ n u x) (hw : ContDiffAt ℝ n w x) (hα : (α.degree : WithTop ℕ∞) ≤ n) :
    multiIndexDeriv α (fun y => u y + w y) x =
      multiIndexDeriv α u x + multiIndexDeriv α w x := by
  unfold multiIndexDeriv
  change iteratedFDeriv ℝ α.degree (u + w) x _ = _
  rw [iteratedFDeriv_add_apply (hu.of_le hα) (hw.of_le hα)]
  rfl

/-- Scalar homogeneity of `multiIndexDeriv` at a point where `u` is `C^{|α|}`. -/
theorem multiIndexDeriv_const_smul {d : ℕ} {n : WithTop ℕ∞} (α : Fin d →₀ ℕ) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ n u x) (hα : (α.degree : WithTop ℕ∞) ≤ n) :
    multiIndexDeriv α (fun y => c • u y) x = c • multiIndexDeriv α u x := by
  unfold multiIndexDeriv
  rw [iteratedFDeriv_const_smul_apply' (hu.of_le hα)]
  rfl

/-- Linearity of `multiIndexDeriv` on linear combinations `a • u + b • w`. -/
theorem multiIndexDeriv_linear_comb {d : ℕ} {n : WithTop ℕ∞} (α : Fin d →₀ ℕ) (a b : ℝ)
    {u w : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ n u x) (hw : ContDiffAt ℝ n w x) (hα : (α.degree : WithTop ℕ∞) ≤ n) :
    multiIndexDeriv α (fun y => a • u y + b • w y) x =
      a • multiIndexDeriv α u x + b • multiIndexDeriv α w x := by
  rw [multiIndexDeriv_add α (hu.const_smul a) (hw.const_smul b) hα,
    multiIndexDeriv_const_smul α a hu hα, multiIndexDeriv_const_smul α b hw hα]

/-! ### 5. Composition of multi-index derivatives -/

private lemma degree_single_one_add {d : ℕ} (i : Fin d) (β : Fin d →₀ ℕ) :
    (Finsupp.single i 1 + β).degree = β.degree + 1 := by
  rw [map_add, Finsupp.degree_single, Nat.add_comm]

/-- Peeling one unit multi-index off `Finsupp.single i 1 + β` corresponds to `fderiv` along
`EuclideanSpace.single i 1`. -/
theorem multiIndexDeriv_single_add {d : ℕ} {n : WithTop ℕ∞} (i : Fin d) (β : Fin d →₀ ℕ)
    {u : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ n u x) (hβ : ((β.degree + 1 : ℕ) : WithTop ℕ∞) ≤ n) :
    multiIndexDeriv (Finsupp.single i 1 + β) u x =
      fderiv ℝ (multiIndexDeriv β u) x (EuclideanSpace.single i (1 : ℝ)) := by
  let σ : Fin (β.degree + 1) → Fin d := Fin.cons i (multiIndexTuple β)
  have hcount : ∀ j : Fin d, (Finset.univ.filter fun t => σ t = j).card =
      ((Finsupp.single i 1 : Fin d →₀ ℕ) + β) j := fun j => by
    rw [Finset.card_filter, Fin.sum_univ_succ]
    simp only [σ, Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.card_filter, card_filter_multiIndexTuple, Finsupp.add_apply,
      Finsupp.single_apply]
  rw [multiIndexDeriv_eq_iteratedFDeriv_deg (Finsupp.single i 1 + β) (degree_single_one_add i β)
    hu hβ hcount]
  have hvec : (fun t => EuclideanSpace.single (σ t) (1 : ℝ)) =
      Fin.cons (EuclideanSpace.single i (1 : ℝ))
        (fun t => EuclideanSpace.single (multiIndexTuple β t) (1 : ℝ)) := by
    ext t; refine Fin.cases rfl (fun _ => rfl) t
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ β.degree u) x :=
    hu.differentiableAt_iteratedFDeriv (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) hβ)
  rw [hvec, hdiff.iteratedFDeriv_succ_apply_left']
  rfl

/-- **Composition of multi-index derivatives**:
`∂^{α + β} u(x) = ∂^α (∂^β u)(x)` when `u` is `C^{|α| + |β|}` at `x`. -/
theorem multiIndexDeriv_add_index {d : ℕ} {n : WithTop ℕ∞} (α β : Fin d →₀ ℕ)
    {u : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ n u x) (hαβ : ((α.degree + β.degree : ℕ) : WithTop ℕ∞) ≤ n) :
    multiIndexDeriv (α + β) u x = multiIndexDeriv α (multiIndexDeriv β u) x := by
  suffices h : ∀ (m : ℕ) {n' : WithTop ℕ∞} {α' : Fin d →₀ ℕ} {x' : EuclideanSpace ℝ (Fin d)},
      α'.degree = m → ContDiffAt ℝ n' u x' →
        ((α'.degree + β.degree : ℕ) : WithTop ℕ∞) ≤ n' →
        multiIndexDeriv (α' + β) u x' = multiIndexDeriv α' (multiIndexDeriv β u) x' from
    h α.degree rfl hu hαβ
  intro m
  induction m with
  | zero =>
    intro n' α' x' hm _ _
    have h0 : α' = 0 := (Finsupp.degree_eq_zero_iff α').mp hm
    subst h0; simp
  | succ m ih =>
    intro n' α' x' hm hu' hdeg
    have hne : α'.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have h0 : α' = 0 := Finsupp.support_eq_empty.mp hemp
      simp [h0] at hm
    obtain ⟨i, hi⟩ := hne
    have hi_pos : 1 ≤ α' i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hle : Finsupp.single i 1 ≤ α' := fun j => by
      rw [Finsupp.single_apply]
      split_ifs with hji
      · subst hji; exact hi_pos
      · exact Nat.zero_le _
    let γ : Fin d →₀ ℕ := α' - Finsupp.single i 1
    have hsplit : Finsupp.single i 1 + γ = α' := add_tsub_cancel_of_le hle
    have hγ_deg : γ.degree = m := by
      have h := congrArg Finsupp.degree hsplit
      rw [degree_single_one_add] at h
      omega
    have hdeg_eq : (γ + β).degree + 1 = α'.degree + β.degree := by
      rw [map_add]
      omega
    have hle1 : (((γ + β).degree + 1 : ℕ) : WithTop ℕ∞) ≤ n' := by
      rwa [hdeg_eq]
    rw [← hsplit, add_assoc, multiIndexDeriv_single_add i (γ + β) hu' hle1]
    have hnhds : ∀ᶠ y in 𝓝 x', ContDiffAt ℝ ((α'.degree + β.degree : ℕ) : WithTop ℕ∞) u y :=
      (hu'.of_le hdeg).eventually (by generalize (α'.degree + β.degree : ℕ) = r; simp)
    have hev : multiIndexDeriv (γ + β) u =ᶠ[𝓝 x'] multiIndexDeriv γ (multiIndexDeriv β u) :=
      hnhds.mono fun y hy =>
        ih hγ_deg hy (by exact_mod_cast (by omega : γ.degree + β.degree ≤ α'.degree + β.degree))
    rw [hev.fderiv_eq]
    have hcdβ : ContDiffAt ℝ ((α'.degree : ℕ) : WithTop ℕ∞) (multiIndexDeriv β u) x' :=
      contDiffAt_multiIndexDeriv β hu' (by simpa only [Nat.cast_add] using hdeg)
    exact (multiIndexDeriv_single_add i γ hcdβ
      (by exact_mod_cast (by omega : γ.degree + 1 ≤ α'.degree))).symm

/-! ### 6. Leibniz rule for continuous bilinear maps -/

private lemma choose_split_of_add_eq_succ {a b n : ℕ} (hab : a + b = n + 1) :
    (if 0 < a then n.choose (a - 1) else 0) + (if 0 < b then n.choose a else 0) =
      (n + 1).choose a := by
  rcases a with _ | k
  · have hb : 0 < b := by omega
    simp [hb]
  · by_cases hb : 0 < b
    · simp [hb, Nat.choose_succ_succ]
    · have hkn : k = n := by omega
      simp [hb, hkn]

private lemma prod_factorial_pos {d : ℕ} (α : Fin d →₀ ℕ) : 0 < α.prod fun _ m => m ! :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

/-- **Multivariate Leibniz rule** (`FollandRealAnalysis` §8.1, p. 236): for a continuous bilinear
map `B : F₁ →L[ℝ] F₂ →L[ℝ] G`, if `f` and `g` are `C^{|α|}` at `x`, then
`∂^α (B (f ·) (g ·)) x = ∑_{β + γ = α} (∏ j, (α j).choose (β j)) • B (∂^β f x) (∂^γ g x)`. -/
theorem multiIndexDeriv_bilinear {d : ℕ} {n : WithTop ℕ∞}
    {F₁ F₂ G : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] G) (α : Fin d →₀ ℕ)
    {f : EuclideanSpace ℝ (Fin d) → F₁} {g : EuclideanSpace ℝ (Fin d) → F₂}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) (hα : (α.degree : WithTop ℕ∞) ≤ n) :
    multiIndexDeriv α (fun y => B (f y) (g y)) x =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, (∏ j : Fin d, (α j).choose (p.1 j)) •
        B (multiIndexDeriv p.1 f x) (multiIndexDeriv p.2 g x) := by
  suffices h : ∀ (m : ℕ) {n' : WithTop ℕ∞} {α' : Fin d →₀ ℕ} {x' : EuclideanSpace ℝ (Fin d)},
      α'.degree = m → ContDiffAt ℝ n' f x' → ContDiffAt ℝ n' g x' →
        (α'.degree : WithTop ℕ∞) ≤ n' →
        multiIndexDeriv α' (fun y => B (f y) (g y)) x' =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α',
            (∏ j : Fin d, (α' j).choose (p.1 j)) •
              B (multiIndexDeriv p.1 f x') (multiIndexDeriv p.2 g x') from
    h α.degree rfl hf hg hα
  intro m
  induction m with
  | zero =>
    intro n' α' x' hm _ _ _
    have h0 : α' = 0 := (Finsupp.degree_eq_zero_iff α').mp hm
    subst h0; simp
  | succ m ih =>
    intro n' α' x' hm hf' hg' hdeg
    have hne : α'.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have h0 : α' = 0 := Finsupp.support_eq_empty.mp hemp
      simp [h0] at hm
    obtain ⟨i, hi⟩ := hne
    have hi_pos : 1 ≤ α' i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hle : Finsupp.single i 1 ≤ α' := fun j => by
      rw [Finsupp.single_apply]; split_ifs with hji
      · subst hji; exact hi_pos
      · exact Nat.zero_le _
    let γ : Fin d →₀ ℕ := α' - Finsupp.single i 1
    have hsplit : Finsupp.single i 1 + γ = α' := add_tsub_cancel_of_le hle
    have hγ_deg : γ.degree = m := by
      have h := congrArg Finsupp.degree hsplit
      rw [degree_single_one_add] at h; omega
    have hcdB : ContDiffAt ℝ n' (fun y => B (f y) (g y)) x' :=
      (B.contDiff.contDiffAt.comp x' hf').clm_apply hg'
    have hle_γ1 : ((γ.degree + 1 : ℕ) : WithTop ℕ∞) ≤ n' :=
      le_trans (by exact_mod_cast (by omega : γ.degree + 1 ≤ α'.degree)) hdeg
    conv_lhs => rw [← hsplit]
    rw [multiIndexDeriv_single_add i γ hcdB hle_γ1]
    have hnhds_f : ∀ᶠ y in 𝓝 x', ContDiffAt ℝ (α'.degree : WithTop ℕ∞) f y :=
      (hf'.of_le hdeg).eventually (by simp)
    have hnhds_g : ∀ᶠ y in 𝓝 x', ContDiffAt ℝ (α'.degree : WithTop ℕ∞) g y :=
      (hg'.of_le hdeg).eventually (by simp)
    have hnhds_γ : multiIndexDeriv γ (fun z => B (f z) (g z)) =ᶠ[𝓝 x']
        fun y => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal γ,
          (∏ j : Fin d, (γ j).choose (q.1 j)) •
            B (multiIndexDeriv q.1 f y) (multiIndexDeriv q.2 g y) :=
      (hnhds_f.and hnhds_g).mono fun y ⟨hyf, hyg⟩ =>
        ih hγ_deg hyf hyg (by exact_mod_cast (by omega : γ.degree ≤ α'.degree))
    rw [hnhds_γ.fderiv_eq]
    have hq_cd : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal γ,
        ContDiffAt ℝ (1 : WithTop ℕ∞) (multiIndexDeriv q.1 f) x' ∧
        ContDiffAt ℝ (1 : WithTop ℕ∞) (multiIndexDeriv q.2 g) x' := fun q hq => by
      have hadd : q.1 + q.2 = γ := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      have hd12 : q.1.degree + q.2.degree = γ.degree := by rw [← map_add, hadd]
      have hle1 : (1 : WithTop ℕ∞) + (q.1.degree : WithTop ℕ∞) ≤ n' :=
        le_trans (by exact_mod_cast (by omega : 1 + q.1.degree ≤ α'.degree)) hdeg
      have hle2 : (1 : WithTop ℕ∞) + (q.2.degree : WithTop ℕ∞) ≤ n' :=
        le_trans (by exact_mod_cast (by omega : 1 + q.2.degree ≤ α'.degree)) hdeg
      exact ⟨contDiffAt_multiIndexDeriv q.1 hf' hle1, contDiffAt_multiIndexDeriv q.2 hg' hle2⟩
    have hq_diff : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal γ, DifferentiableAt ℝ (fun y =>
        (∏ j : Fin d, (γ j).choose (q.1 j) : ℕ) •
          B (multiIndexDeriv q.1 f y) (multiIndexDeriv q.2 g y)) x' := fun q hq => by
      obtain ⟨hfq, hgq⟩ := hq_cd q hq
      simp_rw [← Nat.cast_smul_eq_nsmul ℝ]
      exact (((B.contDiff.contDiffAt.comp x' hfq).clm_apply hgq).const_smul
        ((∏ j : Fin d, (γ j).choose (q.1 j) : ℕ) : ℝ)).differentiableAt (by simp)
    have hsum_apply : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal γ, fderiv ℝ (fun y =>
        (∏ j : Fin d, (γ j).choose (q.1 j) : ℕ) •
          B (multiIndexDeriv q.1 f y) (multiIndexDeriv q.2 g y)) x')
        (EuclideanSpace.single i (1 : ℝ)) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal γ, fderiv ℝ (fun y =>
          (∏ j : Fin d, (γ j).choose (q.1 j) : ℕ) •
            B (multiIndexDeriv q.1 f y) (multiIndexDeriv q.2 g y)) x'
          (EuclideanSpace.single i (1 : ℝ)) :=
      map_sum (ContinuousLinearMap.apply ℝ G (EuclideanSpace.single i (1 : ℝ))) _ _
    rw [fderiv_fun_sum hq_diff, hsum_apply]
    have hterm : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal γ,
        fderiv ℝ (fun y => (∏ j : Fin d, (γ j).choose (q.1 j) : ℕ) •
          B (multiIndexDeriv q.1 f y) (multiIndexDeriv q.2 g y)) x'
          (EuclideanSpace.single i (1 : ℝ)) =
        (∏ j : Fin d, (γ j).choose (q.1 j)) •
          (B (multiIndexDeriv (Finsupp.single i 1 + q.1) f x') (multiIndexDeriv q.2 g x') +
            B (multiIndexDeriv q.1 f x') (multiIndexDeriv (Finsupp.single i 1 + q.2) g x')) := by
      intro q hq
      obtain ⟨hfq, hgq⟩ := hq_cd q hq
      have hadd : q.1 + q.2 = γ := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      have hd12 : q.1.degree + q.2.degree = γ.degree := by rw [← map_add, hadd]
      have h1 : DifferentiableAt ℝ (multiIndexDeriv q.1 f) x' := hfq.differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ (multiIndexDeriv q.2 g) x' := hgq.differentiableAt (by simp)
      have hbdiff : DifferentiableAt ℝ
          (fun y => B (multiIndexDeriv q.1 f y) (multiIndexDeriv q.2 g y)) x' :=
        ((B.contDiff.contDiffAt.comp x' hfq).clm_apply hgq).differentiableAt (by simp)
      simp_rw [← Nat.cast_smul_eq_nsmul ℝ]
      rw [fderiv_fun_const_smul hbdiff, smul_apply,
        ContinuousLinearMap.fderiv_of_bilinear B h1 h2]
      simp only [add_apply, ContinuousLinearMap.precompR_apply,
        ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.comp_apply]
      have hl1 := multiIndexDeriv_single_add i q.1 hf'
        (le_trans (by exact_mod_cast (by omega : q.1.degree + 1 ≤ α'.degree)) hdeg)
      have hl2 := multiIndexDeriv_single_add i q.2 hg'
        (le_trans (by exact_mod_cast (by omega : q.2.degree + 1 ≤ α'.degree)) hdeg)
      rw [hl1, hl2, add_comm]
    rw [Finset.sum_congr rfl hterm]
    simp only [smul_add, Finset.sum_add_distrib]
    let eᵢ : Fin d →₀ ℕ := Finsupp.single i 1
    let S := Finset.HasAntidiagonal.antidiagonal (eᵢ + γ)
    have hL : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal γ,
        (∏ j : Fin d, (γ j).choose (q.1 j)) •
          B (multiIndexDeriv (eᵢ + q.1) f x') (multiIndexDeriv q.2 g x')) =
        ∑ p ∈ S.filter (fun p => 0 < p.1 i),
          ((∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, (α' j).choose (p.1 j)) *
            (γ i).choose (p.1 i - 1)) •
            B (multiIndexDeriv p.1 f x') (multiIndexDeriv p.2 g x') := by
      refine Finset.sum_bij (fun q _ => (eᵢ + q.1, q.2)) ?_ ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        refine ⟨by rw [add_assoc, Finset.HasAntidiagonal.mem_antidiagonal.mp hq], ?_⟩
        simp [eᵢ]
      · intro q₁ _ q₂ _ h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (add_left_cancel h1) h2
      · intro p hp
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hle1 : eᵢ ≤ p.1 := fun j => by
          rw [Finsupp.single_apply]; split_ifs with hji
          · subst hji; exact hp.2
          · exact Nat.zero_le _
        refine ⟨(p.1 - eᵢ, p.2), Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, ?_⟩
        · have hsub : eᵢ + (p.1 - eᵢ) = p.1 := add_tsub_cancel_of_le hle1
          exact add_left_cancel (by rw [← add_assoc, hsub, hp.1])
        · exact Prod.ext (add_tsub_cancel_of_le hle1) rfl
      · intro q _
        congr 1
        rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin d)) _ (Finset.mem_univ i), mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hj1 : α' j = γ j := by
            rw [← hsplit, Finsupp.add_apply, Finsupp.single_apply]
            simp [hji.symm]
          have hj2 : (eᵢ + q.1) j = q.1 j := by simp [eᵢ, hji.symm]
          rw [hj1, hj2]
        · simp [eᵢ]
    have hR : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal γ,
        (∏ j : Fin d, (γ j).choose (q.1 j)) •
          B (multiIndexDeriv q.1 f x') (multiIndexDeriv (eᵢ + q.2) g x')) =
        ∑ p ∈ S.filter (fun p => 0 < p.2 i),
          ((∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, (α' j).choose (p.1 j)) *
            (γ i).choose (p.1 i)) • B (multiIndexDeriv p.1 f x') (multiIndexDeriv p.2 g x') := by
      refine Finset.sum_bij (fun q _ => (q.1, eᵢ + q.2)) ?_ ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        refine ⟨by rw [add_left_comm, Finset.HasAntidiagonal.mem_antidiagonal.mp hq], ?_⟩
        simp [eᵢ]
      · intro q₁ _ q₂ _ h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext h1 (add_left_cancel h2)
      · intro p hp
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hle2 : eᵢ ≤ p.2 := fun j => by
          rw [Finsupp.single_apply]; split_ifs with hji
          · subst hji; exact hp.2
          · exact Nat.zero_le _
        refine ⟨(p.1, p.2 - eᵢ), Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, ?_⟩
        · have hsub : eᵢ + (p.2 - eᵢ) = p.2 := add_tsub_cancel_of_le hle2
          exact add_left_cancel (by rw [← add_left_comm, hsub, hp.1])
        · exact Prod.ext rfl (add_tsub_cancel_of_le hle2)
      · intro q _
        congr 1
        rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin d)) _ (Finset.mem_univ i), mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [← hsplit, Finsupp.add_apply, Finsupp.single_apply]
        simp [hji.symm]
    have hS : S = Finset.HasAntidiagonal.antidiagonal α' := by simp [S, eᵢ, hsplit]
    rw [hL, hR, hS, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hpi : p.1 i + p.2 i = γ i + 1 := by
      have := congrArg (fun z : Fin d →₀ ℕ => z i) hp
      simpa [← hsplit, Finsupp.add_apply, Finsupp.single_apply, Nat.add_comm] using this
    have hsplit_ch := choose_split_of_add_eq_succ hpi
    have hαi : α' i = γ i + 1 := by simp [← hsplit, add_comm]
    let P0 := ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, (α' j).choose (p.1 j)
    have hcoef : (if 0 < p.1 i then P0 * (γ i).choose (p.1 i - 1) else 0) +
        (if 0 < p.2 i then P0 * (γ i).choose (p.1 i) else 0) =
        ∏ j : Fin d, (α' j).choose (p.1 j) := by
      have hfac : (if 0 < p.1 i then P0 * (γ i).choose (p.1 i - 1) else 0) +
          (if 0 < p.2 i then P0 * (γ i).choose (p.1 i) else 0) =
          P0 * ((if 0 < p.1 i then (γ i).choose (p.1 i - 1) else 0) +
            (if 0 < p.2 i then (γ i).choose (p.1 i) else 0)) := by split_ifs <;> ring
      rw [hfac, hsplit_ch, ← hαi, mul_comm]
      dsimp only [P0]
      exact Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
        (fun j => (α' j).choose (p.1 j)) (Finset.mem_univ i)
    have hsum_ite : (if 0 < p.1 i then (P0 * (γ i).choose (p.1 i - 1)) •
          B (multiIndexDeriv p.1 f x') (multiIndexDeriv p.2 g x') else 0) +
        (if 0 < p.2 i then (P0 * (γ i).choose (p.1 i)) •
          B (multiIndexDeriv p.1 f x') (multiIndexDeriv p.2 g x') else 0) =
        ((if 0 < p.1 i then P0 * (γ i).choose (p.1 i - 1) else 0) +
          (if 0 < p.2 i then P0 * (γ i).choose (p.1 i) else 0)) •
          B (multiIndexDeriv p.1 f x') (multiIndexDeriv p.2 g x') := by
      split_ifs <;> simp [add_smul]
    rw [hsum_ite, hcoef]

private lemma prod_choose_eq_factorial_div {d : ℕ} {α β γ : Fin d →₀ ℕ} (h : β + γ = α) :
    (∏ j : Fin d, (α j).choose (β j) : ℝ) =
      (α.prod fun _ m => m ! : ℝ) /
        ((β.prod fun _ m => m ! : ℝ) * (γ.prod fun _ m => m ! : ℝ)) := by
  have hmul : (∏ j : Fin d, (α j).choose (β j)) *
      ((β.prod fun _ m => m !) * (γ.prod fun _ m => m !)) = α.prod fun _ m => m ! := by
    rw [Finsupp.prod_of_support_subset β (Finset.subset_univ _) _ (fun _ _ => Nat.factorial_zero),
      Finsupp.prod_of_support_subset γ (Finset.subset_univ _) _ (fun _ _ => Nat.factorial_zero),
      Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => Nat.factorial_zero),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : β j + γ j = α j := by
      have := congrArg (fun z : Fin d →₀ ℕ => z j) h
      simpa using this
    rw [← hj]
    simpa [mul_assoc] using
      (β j + γ j).choose_mul_factorial_mul_factorial (by omega : β j ≤ β j + γ j)
  have hden : ((β.prod fun _ m => m ! : ℝ) * (γ.prod fun _ m => m ! : ℝ)) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (prod_factorial_pos β) (prod_factorial_pos γ)).ne'
  rw [eq_div_iff hden]
  exact_mod_cast hmul

/-- Factorial form of the multivariate Leibniz rule:
`∂^α (B (f ·) (g ·)) x = ∑_{β + γ = α} (α! / (β! γ!)) • B (∂^β f x) (∂^γ g x)`. -/
theorem multiIndexDeriv_bilinear_factorial {d : ℕ} {n : WithTop ℕ∞}
    {F₁ F₂ G : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] G) (α : Fin d →₀ ℕ)
    {f : EuclideanSpace ℝ (Fin d) → F₁} {g : EuclideanSpace ℝ (Fin d) → F₂}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) (hα : (α.degree : WithTop ℕ∞) ≤ n) :
    multiIndexDeriv α (fun y => B (f y) (g y)) x =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
        ((α.prod fun _ m => m ! : ℝ) /
          ((p.1.prod fun _ m => m ! : ℝ) * (p.2.prod fun _ m => m ! : ℝ))) •
          B (multiIndexDeriv p.1 f x) (multiIndexDeriv p.2 g x) := by
  rw [multiIndexDeriv_bilinear B α hf hg hα]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  push_cast
  rw [prod_choose_eq_factorial_div (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)]

/-! ### 7. Multi-index Taylor's formula and integral remainder -/

private lemma inv_factorial_mul_multinomial {d k : ℕ} {α : Fin d →₀ ℕ} (hα : α.degree = k) :
    (k ! : ℝ)⁻¹ * (α.multinomial : ℝ) = ((α.prod fun _ m => m ! : ℝ))⁻¹ := by
  have hspec : (α.prod fun _ m => m !) * α.multinomial = k ! := by
    rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
    have hsum : ∑ j ∈ (Finset.univ : Finset (Fin d)), α j = k := by
      simpa [Finsupp.degree_eq_sum] using hα
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => Nat.factorial_zero)]
    simpa [hsum] using Nat.multinomial_spec (Finset.univ : Finset (Fin d)) ⇑α
  have hkf : (k ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hαf : (α.prod fun _ m => m ! : ℝ) ≠ 0 := by exact_mod_cast (prod_factorial_pos α).ne'
  have hspecR : (α.prod fun _ m => m ! : ℝ) * (α.multinomial : ℝ) = (k ! : ℝ) := by
    exact_mod_cast hspec
  rw [inv_mul_eq_iff_eq_mul₀ hkf, ← hspecR, mul_comm (α.prod fun _ m => m ! : ℝ),
    mul_inv_cancel_right₀ hαf]

private lemma pairwiseDisjoint_finsuppAntidiag (d : ℕ) (s : Finset ℕ) :
    Set.PairwiseDisjoint (↑s : Set ℕ) fun j =>
      (Finset.univ : Finset (Fin d)).finsuppAntidiag j := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro α hi hj
  exact hij (((Finset.mem_finsuppAntidiag.mp hi).1).symm.trans (Finset.mem_finsuppAntidiag.mp hj).1)

/-- **Multi-index Taylor polynomial** (`FollandRealAnalysis` §8.1, p. 236): for `u` of class `Cᵏ` at
`x`, `taylorPoly k u x (x + v) = ∑_{|α| ≤ k} (α!)⁻¹ • v^α • ∂^α u(x)`. -/
theorem taylorPoly_add_eq_sum_multiIndexDeriv {d k : ℕ} {n : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ n u x) (hk : (k : WithTop ℕ∞) ≤ n) (v : EuclideanSpace ℝ (Fin d)) :
    taylorPoly k u x (x + v) =
      ∑ α ∈ (Finset.range (k + 1)).biUnion
          (fun j => (Finset.univ : Finset (Fin d)).finsuppAntidiag j),
        ((α.prod fun _ m => m ! : ℝ))⁻¹ • (∏ j : Fin d, (v j) ^ (α j)) •
          multiIndexDeriv α u x := by
  rw [taylorPoly_add,
    Finset.sum_biUnion (pairwiseDisjoint_finsuppAntidiag d (Finset.range (k + 1)))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : (j : WithTop ℕ∞) ≤ n :=
    le_trans (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hk
  rw [iteratedFDeriv_diag_eq_sum_multiIndexDeriv hu hjn v, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg : α.degree = j := by
    rw [Finsupp.degree_eq_sum]
    exact (Finset.mem_finsuppAntidiag.mp hα).1
  rw [smul_smul, inv_factorial_mul_multinomial hdeg]

/-- **Interval integrability of multi-index Taylor remainder integrands**: when `u` is `Cᵏ` at each
point of the segment `[x, x + v]`, `(1 - t)^p • ∂^α u(x + t • v)` is `IntervalIntegrable` on
`[0, 1]` whenever `α.degree ≤ k`. -/
theorem intervalIntegrable_multiIndexDeriv_remainder {d : ℕ} {n : WithTop ℕ∞} (p : ℕ)
    (α : Fin d →₀ ℕ) {u : EuclideanSpace ℝ (Fin d) → F} {x v : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ n u (x + t • v))
    (hα : (α.degree : WithTop ℕ∞) ≤ n) :
    IntervalIntegrable (fun t : ℝ => (1 - t) ^ p • multiIndexDeriv α u (x + t • v))
      MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zero_le_one]
  refine (by fun_prop : Continuous fun t : ℝ => (1 - t) ^ p).continuousOn.smul fun t ht => ?_
  have h1 : ContinuousAt (iteratedFDeriv ℝ α.degree u) (x + t • v) :=
    (hu t ht).continuousAt_iteratedFDeriv hα
  have h2 : ContinuousAt (fun s : ℝ => x + s • v) t := by fun_prop
  exact ((h1.comp_of_eq h2 rfl).eval_const _).continuousWithinAt

/-- Interval integrability of the subtracted multi-index Taylor remainder integrand
`(1 - t)^p • (∂^α u(x + t • v) - ∂^α u(x))` on `[0, 1]`. -/
theorem intervalIntegrable_multiIndexDeriv_sub_remainder {d : ℕ} {n : WithTop ℕ∞} (p : ℕ)
    (α : Fin d →₀ ℕ) {u : EuclideanSpace ℝ (Fin d) → F} {x v : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ n u (x + t • v))
    (hα : (α.degree : WithTop ℕ∞) ≤ n) :
    IntervalIntegrable
      (fun t : ℝ => (1 - t) ^ p • (multiIndexDeriv α u (x + t • v) - multiIndexDeriv α u x))
      MeasureTheory.volume 0 1 := by
  simp_rw [smul_sub]
  exact (intervalIntegrable_multiIndexDeriv_remainder p α hu hα).sub
    ((by fun_prop : Continuous fun t : ℝ =>
      (1 - t) ^ p • multiIndexDeriv α u x).intervalIntegrable _ _)

section Remainder

variable [CompleteSpace F]

private lemma inv_factorial_mul_multinomial_succ {d n : ℕ} {α : Fin d →₀ ℕ}
    (hα : α.degree = n + 1) :
    (n ! : ℝ)⁻¹ * (α.multinomial : ℝ) = ((n + 1 : ℕ) : ℝ) / (α.prod fun _ m => m ! : ℝ) := by
  have h1 := inv_factorial_mul_multinomial hα
  have hnf : (n ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  calc (n ! : ℝ)⁻¹ * (α.multinomial : ℝ)
      = ((n + 1 : ℕ) : ℝ) * (((n + 1)! : ℝ)⁻¹ * (α.multinomial : ℝ)) := by
          rw [Nat.factorial_succ]; push_cast; field_simp
    _ = ((n + 1 : ℕ) : ℝ) / (α.prod fun _ m => m ! : ℝ) := by rw [h1]; ring

/-- **Multi-index Taylor's formula with integral remainder (`C^{n+1}` form)**:
`u (x + v) - taylorPoly n u x (x + v)` equals
`∑_{|α|=n+1} ((n+1)/α!) • v^α • ∫₀¹ (1-t)^n • ∂^α u(x+tv) dt`. -/
theorem sub_taylorPoly_eq_sum_integral_multiIndexDeriv {d n : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → F} {x v : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) u (x + t • v)) :
    u (x + v) - taylorPoly n u x (x + v) =
      ∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag (n + 1),
        (((n + 1 : ℕ) : ℝ) / (α.prod fun _ m => m ! : ℝ)) •
          (∏ j : Fin d, (v j) ^ (α j)) •
          ∫ t in (0 : ℝ)..1, (1 - t) ^ n • multiIndexDeriv α u (x + t • v) := by
  rw [sub_taylorPoly_eq_integral hu]
  have hint_fn : ∀ t ∈ uIcc (0 : ℝ) 1,
      (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) u (x + t • v) (fun _ => v) =
        ∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag (n + 1),
          ((α.multinomial : ℝ) * (∏ j : Fin d, (v j) ^ (α j))) •
            ((1 - t) ^ n • multiIndexDeriv α u (x + t • v)) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [iteratedFDeriv_diag_eq_sum_multiIndexDeriv (hu t ht) le_rfl v, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [smul_smul]
    congr 1; ring
  rw [intervalIntegral.integral_congr hint_fn]
  have hint : ∀ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag (n + 1),
      IntervalIntegrable (fun t : ℝ =>
        ((α.multinomial : ℝ) * (∏ j : Fin d, (v j) ^ (α j))) •
          ((1 - t) ^ n • multiIndexDeriv α u (x + t • v))) MeasureTheory.volume 0 1 := by
    intro α hα
    have hdeg : (α.degree : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
      have : α.degree = n + 1 := by
        rw [Finsupp.degree_eq_sum]
        exact (Finset.mem_finsuppAntidiag.mp hα).1
      rw [this]
    exact (intervalIntegrable_multiIndexDeriv_remainder n α hu hdeg).smul _
  rw [intervalIntegral.integral_finsetSum hint, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg : α.degree = n + 1 := by
    rw [Finsupp.degree_eq_sum]
    exact (Finset.mem_finsuppAntidiag.mp hα).1
  rw [intervalIntegral.integral_smul, smul_smul, ← mul_assoc,
    inv_factorial_mul_multinomial_succ hdeg, smul_smul]

/-- **Multi-index Taylor's formula with subtracted integral remainder (`C^k` form, `k ≥ 1`)**:
`u (x + v) - taylorPoly k u x (x + v)` equals
`∑_{|α|=k} (k/α!) • v^α • ∫₀¹ (1-t)^{k-1} • (∂^α u(x+tv) - ∂^α u(x)) dt`. -/
theorem sub_taylorPoly_eq_sum_integral_sub_multiIndexDeriv {d k : ℕ} (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin d) → F} {x v : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (k : WithTop ℕ∞) u (x + t • v)) :
    u (x + v) - taylorPoly k u x (x + v) =
      ∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag k,
        ((k : ℝ) / (α.prod fun _ m => m ! : ℝ)) •
          (∏ j : Fin d, (v j) ^ (α j)) •
          ∫ t in (0 : ℝ)..1,
            (1 - t) ^ (k - 1) • (multiIndexDeriv α u (x + t • v) - multiIndexDeriv α u x) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hux : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) u x := by
    simpa using hu 0 (left_mem_Icc.mpr zero_le_one)
  have hform := sub_taylorPoly_eq_sum_integral_multiIndexDeriv (n := m) hu
  have hsplit : taylorPoly (m + 1) u x (x + v) =
      taylorPoly m u x (x + v) +
        ∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag (m + 1),
          ((α.prod fun _ m => m ! : ℝ))⁻¹ • (∏ j : Fin d, (v j) ^ (α j)) •
            multiIndexDeriv α u x := by
    rw [taylorPoly_add, taylorPoly_add, Finset.sum_range_succ,
      iteratedFDeriv_diag_eq_sum_multiIndexDeriv hux le_rfl v, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun α hα => ?_
    have hdeg : α.degree = m + 1 := by
      rw [Finsupp.degree_eq_sum]
      exact (Finset.mem_finsuppAntidiag.mp hα).1
    rw [smul_smul, inv_factorial_mul_multinomial hdeg]
  rw [hsplit, ← sub_sub, hform, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg : (α.degree : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by
    have : α.degree = m + 1 := by
      rw [Finsupp.degree_eq_sum]
      exact (Finset.mem_finsuppAntidiag.mp hα).1
    rw [this]
  have hi1 := intervalIntegrable_multiIndexDeriv_remainder m α hu hdeg
  have hi2 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ m • multiIndexDeriv α u x)
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have hc : (∫ t in (0 : ℝ)..1, (1 - t) ^ m • multiIndexDeriv α u x) =
      (1 / ((m : ℝ) + 1)) • multiIndexDeriv α u x := by
    rw [intervalIntegral.integral_smul_const, integral_one_sub_pow]
  have hmne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hscal : (((m + 1 : ℕ) : ℝ) / (α.prod fun _ j => j ! : ℝ)) * (1 / ((m : ℝ) + 1)) =
      (α.prod fun _ j => j ! : ℝ)⁻¹ := by push_cast; field_simp
  simp_rw [smul_sub]
  rw [intervalIntegral.integral_sub hi1 hi2, smul_sub, smul_sub]
  congr 1
  rw [hc]
  simp only [smul_smul]
  congr 1
  rw [← hscal]
  ring

/-- **Multi-index Taylor's formula (`u (x + v) - u x`) with `1 ≤ k` and subtracted integral
remainder** (`FollandRealAnalysis` §8.1, pp. 236, 239; `Die` §8.14). -/
theorem sub_self_eq_sum_add_integral_multiIndexDeriv {d k : ℕ} (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin d) → F} {x v : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (k : WithTop ℕ∞) u (x + t • v)) :
    u (x + v) - u x =
      (∑ α ∈ (Finset.Icc 1 k).biUnion
          (fun j => (Finset.univ : Finset (Fin d)).finsuppAntidiag j),
        ((α.prod fun _ m => m ! : ℝ))⁻¹ • (∏ j : Fin d, (v j) ^ (α j)) •
          multiIndexDeriv α u x) +
      ∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag k,
        ((k : ℝ) / (α.prod fun _ m => m ! : ℝ)) •
          (∏ j : Fin d, (v j) ^ (α j)) •
          ∫ t in (0 : ℝ)..1,
            (1 - t) ^ (k - 1) • (multiIndexDeriv α u (x + t • v) - multiIndexDeriv α u x) := by
  have hux : ContDiffAt ℝ (k : WithTop ℕ∞) u x := by
    simpa using hu 0 (left_mem_Icc.mpr zero_le_one)
  have hpoly := taylorPoly_add_eq_sum_multiIndexDeriv hux le_rfl v
  have hrng : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrng, Finset.biUnion_insert, Finset.finsuppAntidiag_zero, Finset.sum_union,
    Finset.sum_singleton] at hpoly
  · simp only [Finsupp.prod_zero_index, inv_one, Finsupp.coe_zero, Pi.zero_apply,
      pow_zero, Finset.prod_const_one, multiIndexDeriv_zero, one_smul] at hpoly
    have hrem := sub_taylorPoly_eq_sum_integral_sub_multiIndexDeriv hk hu
    rw [hpoly] at hrem
    calc u (x + v) - u x = (u (x + v) - (u x + ∑ α ∈ (Finset.Icc 1 k).biUnion
          (fun j => (Finset.univ : Finset (Fin d)).finsuppAntidiag j),
          ((α.prod fun _ m => m ! : ℝ))⁻¹ • (∏ j : Fin d, (v j) ^ (α j)) •
            multiIndexDeriv α u x)) +
          ∑ α ∈ (Finset.Icc 1 k).biUnion
            (fun j => (Finset.univ : Finset (Fin d)).finsuppAntidiag j),
            ((α.prod fun _ m => m ! : ℝ))⁻¹ • (∏ j : Fin d, (v j) ^ (α j)) •
              multiIndexDeriv α u x := by abel
      _ = _ := by rw [hrem]; abel
  · rw [Finset.disjoint_singleton_left, Finset.mem_biUnion]
    rintro ⟨j, hj, h0⟩
    have hdeg : (0 : Fin d →₀ ℕ).degree = j := by
      rw [Finsupp.degree_eq_sum]
      exact (Finset.mem_finsuppAntidiag.mp h0).1
    simp only [map_zero] at hdeg
    have := (Finset.mem_Icc.mp hj).1
    omega

/-! ### 8. Remainder bounds -/

/-- **Norm bound for the multi-index Taylor remainder** from a uniform bound `M α` on
`‖∂^α u(x + t • v) - ∂^α u(x)‖` along `t ∈ [0, 1]`. -/
theorem norm_sub_taylorPoly_le_sum_multiIndexDeriv_of_bound {d k : ℕ} (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin d) → F} {x v : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (k : WithTop ℕ∞) u (x + t • v))
    {M : (Fin d →₀ ℕ) → ℝ}
    (hM : ∀ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag k,
      ∀ t ∈ Icc (0 : ℝ) 1, ‖multiIndexDeriv α u (x + t • v) - multiIndexDeriv α u x‖ ≤ M α) :
    ‖u (x + v) - taylorPoly k u x (x + v)‖ ≤
      ∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag k,
        ((α.prod fun _ m => m ! : ℝ))⁻¹ * |∏ j : Fin d, (v j) ^ (α j)| * M α := by
  rw [sub_taylorPoly_eq_sum_integral_sub_multiIndexDeriv hk hu]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α hα => ?_)
  have hcoeff_nn : 0 ≤ (k : ℝ) / (α.prod fun _ m => m ! : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff_nn, Real.norm_eq_abs]
  have hint_le : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ (k - 1) •
      (multiIndexDeriv α u (x + t • v) - multiIndexDeriv α u x)‖ ≤
      ∫ t in (0 : ℝ)..1, (1 - t) ^ (k - 1) * M α := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ ?_
    · refine Filter.Eventually.of_forall fun t ht => ?_
      rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.2)]
      exact mul_le_mul_of_nonneg_left (hM α hα t ⟨ht.1.le, ht.2⟩) (pow_nonneg (sub_nonneg.2 ht.2) _)
    · exact (by fun_prop : Continuous fun t : ℝ => (1 - t) ^ (k - 1) * M α).intervalIntegrable _ _
  have hint_eq : ∫ t in (0 : ℝ)..1, (1 - t) ^ (k - 1) * M α = (1 / (k : ℝ)) * M α := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub_pow]
    congr 1; rw [Nat.cast_sub hk, Nat.cast_one, sub_add_cancel]
  rw [hint_eq] at hint_le
  have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  calc ((k : ℝ) / (α.prod fun _ m => m ! : ℝ)) * (|∏ j : Fin d, (v j) ^ (α j)| *
        ‖∫ t in (0 : ℝ)..1, (1 - t) ^ (k - 1) •
          (multiIndexDeriv α u (x + t • v) - multiIndexDeriv α u x)‖)
      ≤ ((k : ℝ) / (α.prod fun _ m => m ! : ℝ)) *
          (|∏ j : Fin d, (v j) ^ (α j)| * ((1 / (k : ℝ)) * M α)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)) hcoeff_nn
    _ = ((α.prod fun _ m => m ! : ℝ))⁻¹ * |∏ j : Fin d, (v j) ^ (α j)| * M α := by
        field_simp

/-- **Supremum norm bound for the multi-index Taylor remainder**:
`‖u (x + v) - taylorPoly k u x (x + v)‖ ≤`
`∑_{|α|=k} (α!)⁻¹ |v^α| sup_{t ∈ [0,1]} ‖∂^α u(x+tv) - ∂^α u(x)‖`. -/
theorem norm_sub_taylorPoly_le_sum_multiIndexDeriv_sSup {d k : ℕ} (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin d) → F} {x v : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (k : WithTop ℕ∞) u (x + t • v)) :
    ‖u (x + v) - taylorPoly k u x (x + v)‖ ≤
      ∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag k,
        ((α.prod fun _ m => m ! : ℝ))⁻¹ * |∏ j : Fin d, (v j) ^ (α j)| *
          sSup ((fun t : ℝ => ‖multiIndexDeriv α u (x + t • v) - multiIndexDeriv α u x‖) ''
            Icc 0 1) := by
  refine norm_sub_taylorPoly_le_sum_multiIndexDeriv_of_bound hk hu fun α hα t ht => ?_
  have hdeg : (α.degree : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by
    have : α.degree = k := by
      rw [Finsupp.degree_eq_sum]
      exact (Finset.mem_finsuppAntidiag.mp hα).1
    rw [this]
  have hcont : ContinuousOn
      (fun s : ℝ => ‖multiIndexDeriv α u (x + s • v) - multiIndexDeriv α u x‖) (Icc 0 1) := by
    refine ContinuousOn.norm (ContinuousOn.sub (fun s hs => ?_) continuousOn_const)
    have h1 : ContinuousAt (iteratedFDeriv ℝ α.degree u) (x + s • v) :=
      (hu s hs).continuousAt_iteratedFDeriv hdeg
    have h2 : ContinuousAt (fun r : ℝ => x + r • v) s := by fun_prop
    exact ((h1.comp_of_eq h2 rfl).eval_const _).continuousWithinAt
  exact le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove ⟨t, ht, rfl⟩

end Remainder

end AnalysisBase.Holder


