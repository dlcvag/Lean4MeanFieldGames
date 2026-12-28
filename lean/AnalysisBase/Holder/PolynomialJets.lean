/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Holder.TaylorJets
import AnalysisBase.Holder.MultiIndexTaylor

/-!
# Polynomials through their jets: polarization, rigidity and inverse estimates

For functions between real normed spaces `E` and `F`, a polynomial of degree at most `k` is
represented as a `C^{k+1}` map `S : E → F` with `D^{k+1}S ≡ 0` (equivalently matching its
order-`k` Taylor polynomial `taylorPoly k S x₀` from `AnalysisBase.Holder.TaylorJets` everywhere,
rather than requiring finite dimensionality via `MvPolynomial` or power series via
`FormalMultilinearSeries`). This file proves the following.

* `polarization_identity`, `opNorm_le_of_diag_bound`, `opNorm_le_ciSup_diag`,
  `eq_zero_iff_diag_eq_zero`, `eq_of_diag_eq`: a symmetric continuous `n`-linear map
  `T : E [×n]→L[ℝ] F` satisfies the polarization identity
  `((n ! : ℝ) * 2 ^ n) • T v = ∑ ε, (∏ i, ε i) • T (fun _ => ∑ j, ε j • v j)` and operator norm
  bound `‖T‖ ≤ (n^n / n!) * sup_{‖w‖ ≤ 1} ‖T (fun _ => w)‖`.
* `norm_iteratedFDeriv_le_of_diag_bound`,
  `norm_iteratedFDeriv_le_ciSup_diag`, `iteratedFDeriv_eq_zero_iff_diag`,
  `iteratedFDeriv_taylorPoly_eq`: if `u` is `Cⁿ` at `x`, then `Dⁿu(x)` is symmetric and controlled
  by its diagonal values, and all `i`-th derivatives (`i ≤ k`) of `taylorPoly k u x₀` at `x₀`
  equal `Dⁱu(x₀)`.
* `eq_taylorPoly_of_iteratedFDeriv_eq_zero_on`, `eq_taylorPoly_of_iteratedFDeriv_eq_zero`,
  `contDiff_of_iteratedFDeriv_eq_zero`, `eq_zero_of_iteratedFDeriv_diag_eq_zero`,
  `eq_zero_of_iteratedFDeriv_eq_zero`: polynomial rigidity; `D^{k+1}S ≡ 0` implies
  `S = taylorPoly k S x₀`, hence `S ≡ 0` if all diagonal jets up to order `k` vanish at `x₀`.
* `iteratedFDeriv_eq_zero_of_eventually_zero`, `iteratedFDeriv_eq_zero_of_eqOn_open`,
  `iteratedFDeriv_eq_zero_of_eqOn_ball`, `eq_zero_of_eqOn_nonempty_open`: vanishing on an open set
  or ball around `x₀` kills all iterated derivatives at `x₀`, hence a polynomial vanishing on a
  nonempty open subset vanishes identically.
* `norm_iteratedFDeriv_le_of_norm_le_on_ball_local`, `norm_iteratedFDeriv_le_of_norm_le_on_ball`:
  Markov-type inverse estimate; on a ball `ball z d`, `‖S‖ ≤ A` implies
  `‖DʲS(z)‖ ≤ C(k, j) * A / d^j`.

No finite-dimensionality assumption on `E` and no completeness assumption on `F` are needed
anywhere, even for the Markov inverse estimate (which uses one-dimensional Lagrange interpolation
along rays combined with polarization, avoiding equivalence of norms on finite-dimensional spaces).

Sources: L. C. Evans, *Partial Differential Equations*, Appendix C
(`evansPartialDifferentialEquations2010`); A. Kriegl and P. W. Michor, *The Convenient Setting of
Global Analysis*, Section 7.13; and S. Dineen, *Complex Analysis on Infinite Dimensional Spaces*,
Proposition 1.8.

The choice of results in this file was suggested by na0b/phigherorder-lean (commit 9ae7a4c,
Apache 2.0). This is an independent implementation, written without consulting that project's
code.
-/

open Filter Finset Set Topology
open scoped Nat

namespace AnalysisBase.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Polarization of symmetric continuous multilinear maps -/

private noncomputable def polarSign (b : Bool) : ℝ :=
  if b then 1 else -1

private theorem polar_sign_sum_eq {n : ℕ} (r : Fin n → Fin n) :
    (∑ ε : Fin n → Bool, (∏ i : Fin n, polarSign (ε i)) * ∏ k : Fin n, polarSign (ε (r k))) =
      if Function.Bijective r then (2 : ℝ) ^ n else 0 := by
  let c : Fin n → ℕ := fun i => (Finset.univ.filter fun k : Fin n => r k = i).card
  have h1 : ∀ ε : Fin n → Bool,
      (∏ i : Fin n, polarSign (ε i)) * (∏ k : Fin n, polarSign (ε (r k))) =
        ∏ i : Fin n, polarSign (ε i) ^ (c i + 1) := by
    intro ε
    have hfib : (∏ k : Fin n, polarSign (ε (r k))) = ∏ i : Fin n, polarSign (ε i) ^ c i := by
      rw [← Finset.prod_fiberwise' Finset.univ r (fun i => polarSign (ε i))]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [c]
    rw [hfib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pow_succ']
  have hprod :
      (∑ ε : Fin n → Bool, ∏ i : Fin n, polarSign (ε i) ^ (c i + 1)) =
        ∏ i : Fin n, ((1 : ℝ) ^ (c i + 1) + (-1 : ℝ) ^ (c i + 1)) := by
    rw [← Fintype.prod_sum fun (i : Fin n) (b : Bool) => polarSign b ^ (c i + 1)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [polarSign]
  simp_rw [h1]
  rw [hprod]
  split_ifs with hr
  · have hc : ∀ i : Fin n, c i = 1 := fun i => by
      obtain ⟨k₀, hk₀⟩ := hr.2 i
      have hfilt : (Finset.univ.filter fun k : Fin n => r k = i) = {k₀} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hk => hr.1 (hk.trans hk₀.symm), fun hk => hk ▸ hk₀⟩
      simp [c, hfilt]
    have hfac : ∀ i : Fin n, ((1 : ℝ) ^ (c i + 1) + (-1 : ℝ) ^ (c i + 1)) = 2 := fun i => by
      rw [hc i]
      norm_num
    rw [Finset.prod_congr rfl fun i _ => hfac i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · have hnsurj : ¬ Function.Surjective r :=
      fun h => hr ⟨Finite.injective_iff_surjective.2 h, h⟩
    rw [Function.Surjective, not_forall] at hnsurj
    obtain ⟨i₀, hi₀⟩ := hnsurj
    have hfilt : (Finset.univ.filter fun k : Fin n => r k = i₀) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun hk => hi₀ ⟨k, hk⟩
    have hc0 : c i₀ = 0 := by simp [c, hfilt]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [hc0]
    norm_num

/-- **Polarization identity.** A symmetric continuous `n`-linear map `T` satisfies
`n! · 2ⁿ • T v = ∑ ε, (∏ i, ε i) • T (fun _ => ∑ j, ε j • v j)`. -/
theorem polarization_identity {n : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (hT : ∀ (v : Fin n → E) (σ : Equiv.Perm (Fin n)), T (v ∘ σ) = T v) (v : Fin n → E) :
    ((n ! : ℝ) * 2 ^ n) • T v =
      ∑ ε : Fin n → Bool, (∏ i : Fin n, if ε i then (1 : ℝ) else -1) •
        T (fun _ => ∑ j : Fin n, (if ε j then (1 : ℝ) else -1) • v j) := by
  have hexp : ∀ ε : Fin n → Bool,
      T (fun _ => ∑ j : Fin n, polarSign (ε j) • v j) =
        ∑ r : Fin n → Fin n, (∏ k : Fin n, polarSign (ε (r k))) • T (fun k => v (r k)) := by
    intro ε
    rw [T.map_sum_finset (A := fun _ => Finset.univ) (g := fun _ j => polarSign (ε j) • v j)]
    rw [Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact T.map_smul_univ (fun k => polarSign (ε (r k))) (fun k => v (r k))
  have hrhs :
      (∑ ε : Fin n → Bool, (∏ i : Fin n, polarSign (ε i)) •
          T (fun _ => ∑ j : Fin n, polarSign (ε j) • v j)) =
        ∑ r : Fin n → Fin n,
          (∑ ε : Fin n → Bool,
            (∏ i : Fin n, polarSign (ε i)) * ∏ k : Fin n, polarSign (ε (r k))) •
              T (fun k => v (r k)) := by
    calc (∑ ε : Fin n → Bool, (∏ i : Fin n, polarSign (ε i)) •
            T (fun _ => ∑ j : Fin n, polarSign (ε j) • v j))
        = ∑ ε : Fin n → Bool, ∑ r : Fin n → Fin n,
            ((∏ i : Fin n, polarSign (ε i)) * ∏ k : Fin n, polarSign (ε (r k))) •
              T (fun k => v (r k)) := by
          refine Finset.sum_congr rfl fun ε _ => ?_
          rw [hexp ε, Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ => by rw [smul_smul]
      _ = ∑ r : Fin n → Fin n, ∑ ε : Fin n → Bool,
            ((∏ i : Fin n, polarSign (ε i)) * ∏ k : Fin n, polarSign (ε (r k))) •
              T (fun k => v (r k)) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_smul]
  change ((n ! : ℝ) * 2 ^ n) • T v =
    ∑ ε : Fin n → Bool, (∏ i : Fin n, polarSign (ε i)) •
      T (fun _ => ∑ j : Fin n, polarSign (ε j) • v j)
  rw [hrhs]
  simp_rw [polar_sign_sum_eq]
  have hsplit :
      (∑ r : Fin n → Fin n,
          (if Function.Bijective r then (2 : ℝ) ^ n else 0) • T (fun k => v (r k))) =
        ∑ r ∈ Finset.univ.filter Function.Bijective, (2 : ℝ) ^ n • T (fun k => v (r k)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [hsplit]
  have hperm :
      (∑ r ∈ Finset.univ.filter Function.Bijective, (2 : ℝ) ^ n • T (fun k => v (r k))) =
        ∑ _σ : Equiv.Perm (Fin n), (2 : ℝ) ^ n • T v := by
    refine (Finset.sum_bij (i := fun (σ : Equiv.Perm (Fin n)) _ => (σ : Fin n → Fin n))
      ?_ ?_ ?_ ?_).symm
    · intro σ _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, σ.bijective⟩
    · intro σ₁ _ σ₂ _ h; exact Equiv.ext fun i => congrFun h i
    · intro r hr
      refine ⟨Equiv.ofBijective r (Finset.mem_filter.1 hr).2, Finset.mem_univ _, ?_⟩
      ext i; rfl
    · intro σ _; rw [show (fun k => v (σ k)) = v ∘ σ from rfl, hT v σ]
  rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ (n !) ((2 : ℝ) ^ n • T v), smul_smul]

/-- **Polarization inequality.** For a symmetric continuous `n`-linear map `T`, if
`‖T (fun _ => w)‖ ≤ M` for all `‖w‖ ≤ 1`, then `‖T‖ ≤ (n^n / n!) * M`. -/
theorem opNorm_le_of_diag_bound {n : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (hT : ∀ (v : Fin n → E) (σ : Equiv.Perm (Fin n)), T (v ∘ σ) = T v)
    {M : ℝ} (hM : 0 ≤ M) (hdiag : ∀ w : E, ‖w‖ ≤ 1 → ‖T (fun _ => w)‖ ≤ M) :
    ‖T‖ ≤ ((n : ℝ) ^ n / (n ! : ℝ)) * M := by
  have hdiag_all : ∀ w : E, ‖T (fun _ => w)‖ ≤ M * ‖w‖ ^ n := by
    intro w
    by_cases hw : w = 0
    · subst hw
      cases n with
      | zero => simpa using hdiag 0 (by simp)
      | succ m =>
        rw [T.map_coord_zero (0 : Fin (m + 1)) rfl, norm_zero]
        positivity
    · have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw
      let u : E := ‖w‖⁻¹ • w
      have hu : ‖u‖ ≤ 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnw.ne']
      have hw_eq : (fun _ : Fin n => w) = fun _ => ‖w‖ • u := by
        ext i; simp [u, smul_smul, mul_inv_cancel₀ hnw.ne']
      rw [hw_eq, T.map_smul_univ (fun _ => ‖w‖) (fun _ => u), norm_smul]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hnw.le _)]
      calc ‖w‖ ^ n * ‖T (fun _ => u)‖ ≤ ‖w‖ ^ n * M := by gcongr; exact hdiag u hu
        _ = M * ‖w‖ ^ n := mul_comm _ _
  have hunit : ∀ u : Fin n → E, (∀ i, ‖u i‖ ≤ 1) →
      ‖T u‖ ≤ ((n : ℝ) ^ n / (n ! : ℝ)) * M := by
    intro u hu
    have hpol := congrArg norm (polarization_identity T hT u)
    have hpos : (0 : ℝ) < (n ! : ℝ) * 2 ^ n := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos.le] at hpol
    have hsum :
        ‖∑ ε : Fin n → Bool, (∏ i : Fin n, if ε i then (1 : ℝ) else -1) •
            T (fun _ => ∑ j : Fin n, (if ε j then (1 : ℝ) else -1) • u j)‖ ≤
          (2 : ℝ) ^ n * (M * (n : ℝ) ^ n) := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ ε : Fin n → Bool, ‖(∏ i : Fin n, if ε i then (1 : ℝ) else -1) •
              T (fun _ => ∑ j : Fin n, (if ε j then (1 : ℝ) else -1) • u j)‖)
          ≤ ∑ _ε : Fin n → Bool, M * (n : ℝ) ^ n := by
            refine Finset.sum_le_sum fun ε _ => ?_
            have hsign : ‖∏ i : Fin n, if ε i then (1 : ℝ) else (-1 : ℝ)‖ = 1 := by
              rw [Real.norm_eq_abs, Finset.abs_prod]
              refine Finset.prod_eq_one fun i _ => ?_
              cases ε i <;> simp
            have hw : ‖∑ j : Fin n, (if ε j then (1 : ℝ) else -1) • u j‖ ≤ n := by
              refine (norm_sum_le _ _).trans ?_
              calc (∑ j : Fin n, ‖(if ε j then (1 : ℝ) else (-1 : ℝ)) • u j‖)
                  = ∑ j : Fin n, ‖u j‖ := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [norm_smul, Real.norm_eq_abs]
                    cases ε j <;> simp
                _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => hu j
                _ = n := by simp
            rw [norm_smul, hsign, one_mul]
            refine (hdiag_all _).trans ?_
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw n) hM
        _ = (2 : ℝ) ^ n * (M * (n : ℝ) ^ n) := by simp [Finset.card_univ]
    have hpol' : ((n ! : ℝ) * 2 ^ n) * ‖T u‖ ≤ (2 : ℝ) ^ n * (M * (n : ℝ) ^ n) :=
      hpol.symm ▸ hsum
    have hdiv : ‖T u‖ ≤ ((2 : ℝ) ^ n * (M * (n : ℝ) ^ n)) / ((n ! : ℝ) * 2 ^ n) :=
      (le_div_iff₀ hpos).2 (by linarith)
    refine hdiv.trans_eq ?_
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    field_simp
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  by_cases hv : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := hv
    rw [T.map_coord_zero i hi, norm_zero]
    positivity
  · push Not at hv
    let u : Fin n → E := fun i => ‖v i‖⁻¹ • v i
    have hu : ∀ i, ‖u i‖ ≤ 1 := fun i => by
      have hpos : 0 < ‖v i‖ := norm_pos_iff.2 (hv i)
      simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hv_eq : v = fun i => ‖v i‖ • u i := by
      ext i
      have hpos : 0 < ‖v i‖ := norm_pos_iff.2 (hv i)
      simp [u, smul_smul, mul_inv_cancel₀ hpos.ne']
    conv_lhs => rw [hv_eq]
    rw [T.map_smul_univ (fun i => ‖v i‖) u, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg (v i))]
    calc (∏ i : Fin n, ‖v i‖) * ‖T u‖
        ≤ (∏ i : Fin n, ‖v i‖) * (((n : ℝ) ^ n / (n ! : ℝ)) * M) :=
          mul_le_mul_of_nonneg_left (hunit u hu)
            (Finset.prod_nonneg fun i _ => norm_nonneg (v i))
      _ = ((n : ℝ) ^ n / (n ! : ℝ)) * M * ∏ i : Fin n, ‖v i‖ := mul_comm _ _

/-- **Polarization bound with supremum over the unit ball.** For a symmetric continuous
`n`-linear map `T`, `‖T‖ ≤ (n^n / n!) * ⨆ w : Metric.closedBall (0 : E) 1, ‖T (fun _ => w)‖`. -/
theorem opNorm_le_ciSup_diag {n : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (hT : ∀ (v : Fin n → E) (σ : Equiv.Perm (Fin n)), T (v ∘ σ) = T v) :
    ‖T‖ ≤ ((n : ℝ) ^ n / (n ! : ℝ)) *
      ⨆ w : Metric.closedBall (0 : E) 1, ‖T (fun _ => (w : E))‖ := by
  have hbdd : BddAbove (Set.range fun w : Metric.closedBall (0 : E) 1 =>
      ‖T (fun _ => (w : E))‖) := by
    refine ⟨‖T‖, ?_⟩
    rintro _ ⟨w, rfl⟩
    refine (T.le_opNorm (fun _ => (w : E))).trans ?_
    have hw : ‖(w : E)‖ ≤ 1 := by
      rw [← dist_zero_right (w : E)]
      exact Metric.mem_closedBall.1 w.2
    calc ‖T‖ * ∏ _i : Fin n, ‖(w : E)‖ ≤ ‖T‖ * ∏ _i : Fin n, (1 : ℝ) := by gcongr
      _ = ‖T‖ := by simp
  have hnonneg : 0 ≤ ⨆ w : Metric.closedBall (0 : E) 1, ‖T (fun _ => (w : E))‖ := by
    let w0 : Metric.closedBall (0 : E) 1 := ⟨0, by simp⟩
    exact (norm_nonneg _).trans (le_ciSup hbdd w0)
  refine opNorm_le_of_diag_bound T hT hnonneg fun w hw => ?_
  let w' : Metric.closedBall (0 : E) 1 :=
    ⟨w, by rw [Metric.mem_closedBall, dist_zero_right]; exact hw⟩
  exact le_ciSup hbdd w'

/-- A symmetric continuous `n`-linear map vanishes iff it vanishes on the diagonal. -/
theorem eq_zero_iff_diag_eq_zero {n : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (hT : ∀ (v : Fin n → E) (σ : Equiv.Perm (Fin n)), T (v ∘ σ) = T v) :
    T = 0 ↔ ∀ w : E, T (fun _ => w) = 0 := by
  refine ⟨fun h w => by simp [h], fun h => ?_⟩
  have hnorm : ‖T‖ ≤ ((n : ℝ) ^ n / (n ! : ℝ)) * 0 :=
    opNorm_le_of_diag_bound T hT le_rfl fun w _ => by simp [h w]
  rw [mul_zero, norm_le_zero_iff] at hnorm
  exact hnorm

/-- Two symmetric continuous `n`-linear maps that agree on the diagonal are equal. -/
theorem eq_of_diag_eq {n : ℕ}
    {T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F}
    (hT₁ : ∀ (v : Fin n → E) (σ : Equiv.Perm (Fin n)), T₁ (v ∘ σ) = T₁ v)
    (hT₂ : ∀ (v : Fin n → E) (σ : Equiv.Perm (Fin n)), T₂ (v ∘ σ) = T₂ v)
    (hdiag : ∀ w : E, T₁ (fun _ => w) = T₂ (fun _ => w)) : T₁ = T₂ := by
  rw [← sub_eq_zero, eq_zero_iff_diag_eq_zero]
  · intro w
    simp [hdiag w]
  · intro v σ
    simp [hT₁ v σ, hT₂ v σ]

/-! ### Symmetry and diagonal bounds for iterated derivatives -/

/-- **Diagonal norm bound for iterated derivatives.** If `u` is `Cⁿ` at `x` and
`‖Dⁿu(x)[w]ⁿ‖ ≤ M` for all `‖w‖ ≤ 1`, then `‖Dⁿu(x)‖ ≤ (n^n / n!) * M`. -/
theorem norm_iteratedFDeriv_le_of_diag_bound {n : ℕ} {u : E → F} {x : E}
    (hu : ContDiffAt ℝ n u x) {M : ℝ} (hM : 0 ≤ M)
    (hdiag : ∀ w : E, ‖w‖ ≤ 1 → ‖iteratedFDeriv ℝ n u x (fun _ => w)‖ ≤ M) :
    ‖iteratedFDeriv ℝ n u x‖ ≤ ((n : ℝ) ^ n / (n ! : ℝ)) * M :=
  opNorm_le_of_diag_bound _ (fun v σ => iteratedFDeriv_comp_perm hu le_rfl v σ) hM hdiag

/-- **Operator norm via diagonal supremum.** If `u` is `Cⁿ` at `x`, then
`‖Dⁿu(x)‖ ≤ (n^n / n!) * ⨆ w : Metric.closedBall (0 : E) 1, ‖Dⁿu(x)[w]ⁿ‖`. -/
theorem norm_iteratedFDeriv_le_ciSup_diag {n : ℕ} {u : E → F} {x : E}
    (hu : ContDiffAt ℝ n u x) :
    ‖iteratedFDeriv ℝ n u x‖ ≤ ((n : ℝ) ^ n / (n ! : ℝ)) *
      ⨆ w : Metric.closedBall (0 : E) 1, ‖iteratedFDeriv ℝ n u x (fun _ => (w : E))‖ :=
  opNorm_le_ciSup_diag _ (fun v σ => iteratedFDeriv_comp_perm hu le_rfl v σ)

/-- The `n`-th derivative `Dⁿu(x)` of a `Cⁿ` function vanishes iff all diagonal values
`Dⁿu(x)[w]ⁿ` vanish. -/
theorem iteratedFDeriv_eq_zero_iff_diag {n : ℕ} {u : E → F} {x : E} (hu : ContDiffAt ℝ n u x) :
    iteratedFDeriv ℝ n u x = 0 ↔ ∀ w : E, iteratedFDeriv ℝ n u x (fun _ => w) = 0 :=
  eq_zero_iff_diag_eq_zero _ (fun v σ => iteratedFDeriv_comp_perm hu le_rfl v σ)

/-- For `i ≤ k` and `u` of class `Cⁱ` at `x₀`, the full `i`-th derivative of
`taylorPoly k u x₀` at `x₀` equals `Dⁱu(x₀)`. -/
theorem iteratedFDeriv_taylorPoly_eq {k i : ℕ} (hi : i ≤ k) {u : E → F} {x₀ : E}
    (hu : ContDiffAt ℝ i u x₀) :
    iteratedFDeriv ℝ i (taylorPoly k u x₀) x₀ = iteratedFDeriv ℝ i u x₀ := by
  refine eq_of_diag_eq
    (fun v σ => iteratedFDeriv_comp_perm
      ((contDiff_taylorPoly k u x₀ (n := (i : WithTop ℕ∞))).contDiffAt) le_rfl v σ)
    (fun v σ => iteratedFDeriv_comp_perm hu le_rfl v σ) ?_
  intro w
  exact iteratedFDeriv_taylorPoly_diag k u x₀ w hi

/-! ### Polynomial rigidity -/

private theorem eq_zero_of_iteratedDeriv_eq_zero_on {k : ℕ} {h : ℝ → F} {I : Set ℝ}
    (hI : IsOpen I) (hIp : IsPreconnected I) (h0 : (0 : ℝ) ∈ I)
    (hh : ContDiffOn ℝ (k + 1 : ℕ) h I)
    (hzero : ∀ t ∈ I, iteratedDeriv (k + 1) h t = 0)
    (hinit : ∀ j ≤ k, iteratedDeriv j h 0 = 0) :
    ∀ t ∈ I, h t = 0 := by
  induction k generalizing h with
  | zero =>
    intro t ht
    have hconst : h t = h 0 :=
      IsOpen.is_const_of_deriv_eq_zero hI hIp (hh.differentiableOn one_ne_zero)
        (fun s hs => by simpa [iteratedDeriv_one] using hzero s hs) ht h0
    have hz : h 0 = 0 := by simpa using hinit 0 le_rfl
    exact hconst.trans hz
  | succ m ih =>
    have hderiv_cd : ContDiffOn ℝ (m + 1 : ℕ) (deriv h) I :=
      hh.deriv_of_isOpen hI (by exact_mod_cast le_rfl)
    have hderiv_top : ∀ t ∈ I, iteratedDeriv (m + 1) (deriv h) t = 0 := fun t ht => by
      rw [← iteratedDeriv_succ']
      exact hzero t ht
    have hderiv_init : ∀ j ≤ m, iteratedDeriv j (deriv h) 0 = 0 := fun j hj => by
      rw [← iteratedDeriv_succ']
      exact hinit (j + 1) (Nat.succ_le_succ hj)
    have hderiv_zero : ∀ t ∈ I, deriv h t = 0 := ih hderiv_cd hderiv_top hderiv_init
    intro t ht
    have hconst : h t = h 0 :=
      IsOpen.is_const_of_deriv_eq_zero hI hIp
        (hh.differentiableOn (by exact_mod_cast Nat.succ_ne_zero (m + 1)))
        hderiv_zero ht h0
    have hz : h 0 = 0 := by simpa using hinit 0 (Nat.zero_le _)
    exact hconst.trans hz

/-- **Local polynomial representation.** If `S` is `C^{k+1}` on a convex open set `U ∋ x₀` and
`D^{k+1}S = 0` on `U`, then `S` coincides on `U` with its order-`k` Taylor polynomial at `x₀`. -/
theorem eq_taylorPoly_of_iteratedFDeriv_eq_zero_on {k : ℕ} {S : E → F} {U : Set E}
    {x₀ x : E} (hU : IsOpen U) (hconv : Convex ℝ U) (hS : ContDiffOn ℝ (k + 1 : ℕ) S U)
    (hx₀ : x₀ ∈ U) (hx : x ∈ U) (hzero : ∀ y ∈ U, iteratedFDeriv ℝ (k + 1) S y = 0) :
    S x = taylorPoly k S x₀ x := by
  let w : E := x - x₀
  let γ : ℝ → E := fun t => x₀ + t • w
  let I : Set ℝ := γ ⁻¹' U
  let h : ℝ → F := fun t => S (γ t) - taylorPoly k S x₀ (γ t)
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_cd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) γ := by fun_prop
  have hI_open : IsOpen I := hU.preimage hγ_cont
  have hI_conv : Convex ℝ I := by
    intro s hs t ht a b ha hb hab
    change x₀ + (a • s + b • t) • w ∈ U
    have hlin : x₀ + (a • s + b • t) • w = a • (x₀ + s • w) + b • (x₀ + t • w) := by
      rw [smul_add, smul_add, add_smul, smul_assoc, smul_assoc]
      calc x₀ + (a • (s • w) + b • (t • w))
          = (1 : ℝ) • x₀ + (a • (s • w) + b • (t • w)) := by simp
        _ = (a + b) • x₀ + (a • (s • w) + b • (t • w)) := by rw [hab]
        _ = (a • x₀ + a • (s • w)) + (b • x₀ + b • (t • w)) := by
            rw [add_smul]; abel
    rw [hlin]
    exact hconv hs ht ha hb hab
  have h0I : (0 : ℝ) ∈ I := by simpa [I, γ] using hx₀
  have h1I : (1 : ℝ) ∈ I := by simpa [I, γ, w] using hx
  have htp_cd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun t : ℝ => taylorPoly k S x₀ (γ t)) :=
    (contDiff_taylorPoly k S x₀).comp hγ_cd
  have hh_cd : ContDiffOn ℝ (k + 1 : ℕ) h I :=
    (hS.comp hγ_cd.contDiffOn fun _ ht => ht).sub htp_cd.contDiffOn
  have hh_top : ∀ t ∈ I, iteratedDeriv (k + 1) h t = 0 := by
    intro t ht
    have h1 : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun s => S (γ s)) t :=
      (hS.comp hγ_cd.contDiffOn fun _ hs => hs).contDiffAt (hI_open.mem_nhds ht)
    have h2 : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun s => taylorPoly k S x₀ (γ s)) t :=
      htp_cd.contDiffAt
    change iteratedDeriv (k + 1) ((fun s => S (γ s)) - fun s => taylorPoly k S x₀ (γ s)) t = 0
    rw [iteratedDeriv_sub h1 h2]
    have hS_at : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) S (x₀ + t • w) :=
      hS.contDiffAt (hU.mem_nhds ht)
    have hT_at : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (taylorPoly k S x₀) (x₀ + t • w) :=
      (contDiff_taylorPoly k S x₀).contDiffAt
    rw [iteratedDeriv_comp_add_smul hS_at, iteratedDeriv_comp_add_smul hT_at]
    rw [hzero _ ht, iteratedFDeriv_taylorPoly_succ]
    simp
  have hh_init : ∀ j ≤ k, iteratedDeriv j h 0 = 0 := by
    intro j hj
    have hjm : ((j : ℕ) : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.le_succ_of_le hj
    have h1 : ContDiffAt ℝ (j : ℕ) (fun s => S (γ s)) 0 :=
      ((hS.comp hγ_cd.contDiffOn fun _ hs => hs).of_le hjm).contDiffAt (hI_open.mem_nhds h0I)
    have h2 : ContDiffAt ℝ (j : ℕ) (fun s => taylorPoly k S x₀ (γ s)) 0 :=
      (htp_cd.of_le hjm).contDiffAt
    change iteratedDeriv j ((fun s => S (γ s)) - fun s => taylorPoly k S x₀ (γ s)) 0 = 0
    rw [iteratedDeriv_sub h1 h2]
    have hS_at : ContDiffAt ℝ (j : ℕ) S (x₀ + (0 : ℝ) • w) :=
      (hS.of_le hjm).contDiffAt (hU.mem_nhds (by simpa using hx₀))
    have hT_at : ContDiffAt ℝ (j : ℕ) (taylorPoly k S x₀) (x₀ + (0 : ℝ) • w) :=
      ((contDiff_taylorPoly k S x₀).of_le hjm).contDiffAt
    rw [iteratedDeriv_comp_add_smul hS_at, iteratedDeriv_comp_add_smul hT_at]
    simp only [zero_smul, add_zero]
    rw [iteratedFDeriv_taylorPoly_diag k S x₀ w hj, sub_self]
  have hh1 : h 1 = 0 :=
    eq_zero_of_iteratedDeriv_eq_zero_on hI_open hI_conv.isPreconnected
      h0I hh_cd hh_top hh_init 1 h1I
  have hx' : γ 1 = x := by simp [γ, w]
  simpa [h, hx', sub_eq_zero] using hh1

/-- **Global polynomial representation.** If `S` is `C^{k+1}` on `E` and `D^{k+1}S ≡ 0`, then
`S = taylorPoly k S x₀` for every basepoint `x₀`. -/
theorem eq_taylorPoly_of_iteratedFDeriv_eq_zero {k : ℕ} {S : E → F}
    (hS : ContDiff ℝ (k + 1 : ℕ) S) (hzero : ∀ y : E, iteratedFDeriv ℝ (k + 1) S y = 0)
    (x₀ x : E) : S x = taylorPoly k S x₀ x :=
  eq_taylorPoly_of_iteratedFDeriv_eq_zero_on isOpen_univ convex_univ hS.contDiffOn
    (Set.mem_univ x₀) (Set.mem_univ x) fun y _ => hzero y

/-- A `C^{k+1}` function with `D^{k+1}S ≡ 0` is smooth of every order `n : WithTop ℕ∞`. -/
theorem contDiff_of_iteratedFDeriv_eq_zero {k : ℕ} {S : E → F}
    (hS : ContDiff ℝ (k + 1 : ℕ) S) (hzero : ∀ y : E, iteratedFDeriv ℝ (k + 1) S y = 0)
    {n : WithTop ℕ∞} : ContDiff ℝ n S := by
  have heq : S = taylorPoly k S 0 := funext (eq_taylorPoly_of_iteratedFDeriv_eq_zero hS hzero 0)
  rw [heq]
  exact contDiff_taylorPoly k S 0

/-- **Polynomial rigidity.** If `D^{k+1}S ≡ 0` and `DʲS(x₀)[w]ʲ = 0` for all `j ≤ k` and
all `w : E`, then `S ≡ 0`. -/
theorem eq_zero_of_iteratedFDeriv_diag_eq_zero {k : ℕ} {S : E → F}
    (hS : ContDiff ℝ (k + 1 : ℕ) S) (hzero : ∀ y : E, iteratedFDeriv ℝ (k + 1) S y = 0)
    {x₀ : E} (hdiag : ∀ j ≤ k, ∀ w : E, iteratedFDeriv ℝ j S x₀ (fun _ => w) = 0)
    (x : E) : S x = 0 := by
  rw [eq_taylorPoly_of_iteratedFDeriv_eq_zero hS hzero x₀ x]
  unfold taylorPoly
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [hdiag j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) (x - x₀), smul_zero]

/-- If `D^{k+1}S ≡ 0` and all jets of `S` of order `≤ k` vanish at `x₀`, then `S ≡ 0`. -/
theorem eq_zero_of_iteratedFDeriv_eq_zero {k : ℕ} {S : E → F}
    (hS : ContDiff ℝ (k + 1 : ℕ) S) (hzero : ∀ y : E, iteratedFDeriv ℝ (k + 1) S y = 0)
    {x₀ : E} (hjet : ∀ j ≤ k, iteratedFDeriv ℝ j S x₀ = 0) (x : E) : S x = 0 :=
  eq_zero_of_iteratedFDeriv_diag_eq_zero hS hzero
    (fun j hj _ => by rw [hjet j hj, zero_apply]) x

/-! ### Vanishing on an open set or ball -/

/-- If `S` vanishes on a neighborhood of `x₀`, all iterated derivatives of `S` at `x₀` vanish. -/
theorem iteratedFDeriv_eq_zero_of_eventually_zero {S : E → F} {x₀ : E}
    (hS : ∀ᶠ y in 𝓝 x₀, S y = 0) (j : ℕ) : iteratedFDeriv ℝ j S x₀ = 0 := by
  have hev : iteratedFDeriv ℝ j S =ᶠ[𝓝 x₀] iteratedFDeriv ℝ j (0 : E → F) :=
    Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hS j
  simpa using hev.self_of_nhds

/-- If `S` vanishes on an open set `U ∋ x₀`, all iterated derivatives of `S` at `x₀` vanish. -/
theorem iteratedFDeriv_eq_zero_of_eqOn_open {S : E → F} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hS : ∀ y ∈ U, S y = 0) (j : ℕ) :
    iteratedFDeriv ℝ j S x₀ = 0 :=
  iteratedFDeriv_eq_zero_of_eventually_zero
    (Filter.eventually_of_mem (hU.mem_nhds hx₀) hS) j

/-- If `S` vanishes on a ball `Metric.ball z r` containing `x₀`, all jets of `S` at `x₀` vanish. -/
theorem iteratedFDeriv_eq_zero_of_eqOn_ball {S : E → F} {z x₀ : E} {r : ℝ}
    (hx₀ : x₀ ∈ Metric.ball z r) (hS : ∀ y ∈ Metric.ball z r, S y = 0) (j : ℕ) :
    iteratedFDeriv ℝ j S x₀ = 0 :=
  iteratedFDeriv_eq_zero_of_eqOn_open Metric.isOpen_ball hx₀ hS j

/-- A polynomial vanishing on a nonempty open set vanishes everywhere. -/
theorem eq_zero_of_eqOn_nonempty_open {k : ℕ} {S : E → F} {V : Set E}
    (hS : ContDiff ℝ (k + 1 : ℕ) S) (hzero : ∀ y : E, iteratedFDeriv ℝ (k + 1) S y = 0)
    (hV : IsOpen V) (hne : V.Nonempty) (hvan : ∀ y ∈ V, S y = 0) (x : E) : S x = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact eq_zero_of_iteratedFDeriv_eq_zero hS hzero
    (fun j _ => iteratedFDeriv_eq_zero_of_eqOn_open hV hx₀ hvan j) x

/-! ### Markov-type inverse estimate -/

private theorem abs_coeff_prod_X_sub_C_le {ι : Type*} (A : Finset ι)
    (a : ι → ℝ) (ha : ∀ s ∈ A, |a s| ≤ 1) (m : ℕ) :
    |(∏ s ∈ A, (Polynomial.X - Polynomial.C (a s))).coeff m| ≤ (2 : ℝ) ^ A.card := by
  classical
  induction A using Finset.induction_on generalizing m with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    rw [Polynomial.coeff_one]
    split_ifs <;> norm_num
  | @insert s A hs ih =>
    have hsA : ∀ t ∈ A, |a t| ≤ 1 := fun t ht => ha t (Finset.mem_insert_of_mem ht)
    have hP :
        ∏ t ∈ insert s A, (Polynomial.X - Polynomial.C (a t)) =
          Polynomial.X * (∏ t ∈ A, (Polynomial.X - Polynomial.C (a t))) -
            Polynomial.C (a s) * (∏ t ∈ A, (Polynomial.X - Polynomial.C (a t))) := by
      rw [Finset.prod_insert hs, sub_mul]
    rw [hP, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have h1 :
        |(Polynomial.X * ∏ t ∈ A, (Polynomial.X - Polynomial.C (a t))).coeff m| ≤
          (2 : ℝ) ^ A.card := by
      cases m with
      | zero =>
        rw [Polynomial.coeff_X_mul_zero, abs_zero]
        positivity
      | succ m' =>
        rw [Polynomial.coeff_X_mul]
        exact ih hsA m'
    have h2 :
        |a s * (∏ t ∈ A, (Polynomial.X - Polynomial.C (a t))).coeff m| ≤ (2 : ℝ) ^ A.card := by
      rw [abs_mul]
      calc |a s| * |(∏ t ∈ A, (Polynomial.X - Polynomial.C (a t))).coeff m|
          ≤ 1 * (2 : ℝ) ^ A.card :=
            mul_le_mul (ha s (Finset.mem_insert_self s A)) (ih hsA m) (abs_nonneg _) zero_le_one
        _ = (2 : ℝ) ^ A.card := one_mul _
    rw [Finset.card_insert_of_notMem hs, pow_succ]
    exact (abs_sub _ _).trans (by linarith)

private noncomputable def evalNodes (k : ℕ) (r : Fin (k + 1)) : ℝ :=
  (r : ℝ) / ((k : ℝ) + 1)

private theorem evalNodes_injOn (k : ℕ) :
    Set.InjOn (evalNodes k) (Finset.univ : Finset (Fin (k + 1))) := by
  intro r₁ _ r₂ _ h
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  exact Fin.ext (Nat.cast_injective (R := ℝ) (div_left_inj' hpos.ne' |>.1 h))

private theorem lagrange_coeff_orthogonality (k j m : ℕ) (hm : m ≤ k) :
    ∑ r : Fin (k + 1), (evalNodes k r) ^ m *
        (Lagrange.basis Finset.univ (evalNodes k) r).coeff j =
      if j = m then 1 else 0 := by
  have hdeg : ((Polynomial.X : Polynomial ℝ) ^ m).degree <
      #(Finset.univ : Finset (Fin (k + 1))) := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact Nat.cast_lt.2 (Nat.lt_succ_of_le hm)
  have heq := Lagrange.eq_interpolate (v := evalNodes k) (s := Finset.univ)
    (evalNodes_injOn k) hdeg
  have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff j) heq
  simp only [Polynomial.coeff_X_pow, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.eval_pow, Polynomial.eval_X] at hcoeff
  simpa [mul_comm] using hcoeff.symm

private theorem sum_abs_lagrange_basis_coeff_le (k j : ℕ) :
    ∑ r : Fin (k + 1), |(Lagrange.basis Finset.univ (evalNodes k) r).coeff j| ≤
      ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1)) ^ k := by
  have hterm : ∀ r : Fin (k + 1),
      |(Lagrange.basis Finset.univ (evalNodes k) r).coeff j| ≤ (2 * ((k : ℝ) + 1)) ^ k := by
    intro r
    let s : Finset (Fin (k + 1)) := Finset.univ.erase r
    have hcard : s.card = k := by simp [s]
    have hbasis : Lagrange.basis Finset.univ (evalNodes k) r =
        Polynomial.C (∏ q ∈ s, (evalNodes k r - evalNodes k q)⁻¹) *
          ∏ q ∈ s, (Polynomial.X - Polynomial.C (evalNodes k q)) := by
      unfold Lagrange.basis Lagrange.basisDivisor
      rw [Finset.prod_mul_distrib, map_prod]
    rw [hbasis, Polynomial.coeff_C_mul, abs_mul]
    have hinv : ∏ q ∈ s, |(evalNodes k r - evalNodes k q)⁻¹| ≤ ((k : ℝ) + 1) ^ k := by
      calc (∏ q ∈ s, |(evalNodes k r - evalNodes k q)⁻¹|)
          ≤ ∏ _q ∈ s, ((k : ℝ) + 1) := by
            refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun q hq => ?_
            have hqr : q ≠ r := (Finset.mem_erase.1 hq).1
            have hge1 : (1 : ℝ) ≤ |(r : ℝ) - (q : ℝ)| := by
              have hnat : r.val ≠ q.val := fun h => hqr (Fin.ext h).symm
              rcases lt_or_gt_of_ne hnat with hlt | hgt
              · have h1 : (q : ℝ) - (r : ℝ) ≥ 1 := by
                  have : (r.val + 1 : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
                  linarith
                rw [abs_sub_comm, abs_of_nonneg (by linarith)]
                exact h1
              · have h1 : (r : ℝ) - (q : ℝ) ≥ 1 := by
                  have : (q.val + 1 : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
                  linarith
                rw [abs_of_nonneg (by linarith)]
                exact h1
            have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have hdiff : evalNodes k r - evalNodes k q = ((r : ℝ) - (q : ℝ)) / ((k : ℝ) + 1) := by
              simp [evalNodes, sub_div]
            rw [hdiff, abs_inv, abs_div, inv_div, abs_of_pos hkpos]
            exact div_le_self hkpos.le hge1
        _ = ((k : ℝ) + 1) ^ k := by rw [Finset.prod_const, hcard]
    have hpoly : |(∏ q ∈ s, (Polynomial.X - Polynomial.C (evalNodes k q))).coeff j| ≤
        (2 : ℝ) ^ k := by
      conv_rhs => rw [← hcard]
      refine abs_coeff_prod_X_sub_C_le s (evalNodes k) (fun q _ => ?_) j
      have hq : (q : ℝ) ≤ (k : ℝ) + 1 := by
        exact_mod_cast (Fin.isLt q).le
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [evalNodes, abs_div, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hkpos]
      exact div_le_one_of_le₀ hq hkpos.le
    calc |∏ q ∈ s, (evalNodes k r - evalNodes k q)⁻¹| *
          |(∏ q ∈ s, (Polynomial.X - Polynomial.C (evalNodes k q))).coeff j|
        = (∏ q ∈ s, |(evalNodes k r - evalNodes k q)⁻¹|) *
            |(∏ q ∈ s, (Polynomial.X - Polynomial.C (evalNodes k q))).coeff j| := by
          rw [Finset.abs_prod]
      _ ≤ ((k : ℝ) + 1) ^ k * (2 : ℝ) ^ k := by gcongr
      _ = (2 * ((k : ℝ) + 1)) ^ k := by rw [← mul_pow, mul_comm]
  calc (∑ r : Fin (k + 1), |(Lagrange.basis Finset.univ (evalNodes k) r).coeff j|)
      ≤ ∑ _r : Fin (k + 1), (2 * ((k : ℝ) + 1)) ^ k := Finset.sum_le_sum fun r _ => hterm r
    _ = ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1)) ^ k := by
        simp [Finset.card_univ]

/-- **Local Markov-type inverse estimate.** If `S` is `C^{k+1}` on `Metric.ball z d` with `d > 0`,
`D^{k+1}S = 0` on `Metric.ball z d`, and `‖S y‖ ≤ A` on `Metric.ball z d`, then for every `j`,
`‖DʲS(z)‖ ≤ (j^j · (k + 1) · (2(k + 1))^k) · A / d^j`. -/
theorem norm_iteratedFDeriv_le_of_norm_le_on_ball_local {k j : ℕ} {S : E → F} {z : E}
    {d A : ℝ} (hd : 0 < d) (hS : ContDiffOn ℝ (k + 1 : ℕ) S (Metric.ball z d))
    (hzero : ∀ y ∈ Metric.ball z d, iteratedFDeriv ℝ (k + 1) S y = 0)
    (hbound : ∀ y ∈ Metric.ball z d, ‖S y‖ ≤ A) :
    ‖iteratedFDeriv ℝ j S z‖ ≤
      ((j : ℝ) ^ j * ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1)) ^ k) * A / d ^ j := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (hbound z (Metric.mem_ball_self hd))
  have heq : ∀ y ∈ Metric.ball z d, S y = taylorPoly k S z y := fun y hy =>
    eq_taylorPoly_of_iteratedFDeriv_eq_zero_on Metric.isOpen_ball (convex_ball z d) hS
      (Metric.mem_ball_self hd) hy hzero
  by_cases hjk : j ≤ k
  · have hS_at : ContDiffAt ℝ (j : ℕ) S z := by
      have hjm : ((j : ℕ) : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast Nat.le_succ_of_le hjk
      exact (hS.of_le hjm).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hd))
    let M : ℝ := ((j ! : ℝ) * ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1)) ^ k) * A / d ^ j
    have hM : 0 ≤ M := by positivity
    have hdiag : ∀ w : E, ‖w‖ ≤ 1 → ‖iteratedFDeriv ℝ j S z (fun _ => w)‖ ≤ M := by
      intro w hw
      let c : ℕ → F := fun m =>
        ((m ! : ℝ)⁻¹ * d ^ m) • iteratedFDeriv ℝ m S z (fun _ => w)
      have hr_mem : ∀ r : Fin (k + 1), z + (evalNodes k r * d) • w ∈ Metric.ball z d := by
        intro r
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have hr_nonneg : 0 ≤ evalNodes k r := by simp only [evalNodes]; positivity
        have hr_lt : evalNodes k r < 1 := by
          simp only [evalNodes]
          rw [div_lt_one (by positivity)]
          exact_mod_cast Fin.isLt r
        rw [abs_of_nonneg (mul_nonneg hr_nonneg hd.le)]
        calc evalNodes k r * d * ‖w‖ ≤ evalNodes k r * d * 1 := by gcongr
          _ = evalNodes k r * d := mul_one _
          _ < 1 * d := mul_lt_mul_of_pos_right hr_lt hd
          _ = d := one_mul d
      have hval : ∀ r : Fin (k + 1),
          S (z + (evalNodes k r * d) • w) =
            ∑ m ∈ range (k + 1), (evalNodes k r) ^ m • c m := by
        intro r
        rw [heq _ (hr_mem r), taylorPoly_add_smul]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [c, mul_pow, smul_smul]
        congr 1
        ring
      have hc_id :
          ∑ r : Fin (k + 1),
              (Lagrange.basis Finset.univ (evalNodes k) r).coeff j •
                S (z + (evalNodes k r * d) • w) = c j := by
        simp_rw [hval, Finset.smul_sum]
        rw [Finset.sum_comm]
        calc (∑ m ∈ range (k + 1), ∑ r : Fin (k + 1),
                (Lagrange.basis Finset.univ (evalNodes k) r).coeff j •
                  ((evalNodes k r) ^ m • c m))
            = ∑ m ∈ range (k + 1),
                (∑ r : Fin (k + 1), (evalNodes k r) ^ m *
                  (Lagrange.basis Finset.univ (evalNodes k) r).coeff j) • c m := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [smul_smul, mul_comm]
          _ = ∑ m ∈ range (k + 1), (if j = m then (1 : ℝ) else 0) • c m := by
              refine Finset.sum_congr rfl fun m hm => ?_
              rw [lagrange_coeff_orthogonality k j m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))]
          _ = c j := by
              rw [Finset.sum_eq_single j]
              · simp
              · intro m _ hmj
                simp [Ne.symm hmj]
              · intro hj'
                exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hjk)) hj'
      have hnorm_cj : ‖c j‖ ≤ (((k : ℝ) + 1) * (2 * ((k : ℝ) + 1)) ^ k) * A := by
        rw [← hc_id]
        refine (norm_sum_le _ _).trans ?_
        calc (∑ r : Fin (k + 1), ‖(Lagrange.basis Finset.univ (evalNodes k) r).coeff j •
                S (z + (evalNodes k r * d) • w)‖)
            ≤ ∑ r : Fin (k + 1),
                |(Lagrange.basis Finset.univ (evalNodes k) r).coeff j| * A := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hbound _ (hr_mem r)) (abs_nonneg _)
          _ = (∑ r : Fin (k + 1), |(Lagrange.basis Finset.univ (evalNodes k) r).coeff j|) * A := by
              rw [← Finset.sum_mul]
          _ ≤ (((k : ℝ) + 1) * (2 * ((k : ℝ) + 1)) ^ k) * A :=
              mul_le_mul_of_nonneg_right (sum_abs_lagrange_basis_coeff_le k j) hA
      have hscale : (0 : ℝ) < (j ! : ℝ)⁻¹ * d ^ j := by positivity
      have hcj_norm : ‖c j‖ = ((j ! : ℝ)⁻¹ * d ^ j) * ‖iteratedFDeriv ℝ j S z (fun _ => w)‖ := by
        simp only [c, norm_smul, Real.norm_eq_abs, abs_of_pos hscale]
      rw [hcj_norm] at hnorm_cj
      have hle : ‖iteratedFDeriv ℝ j S z (fun _ => w)‖ ≤
          ((((k : ℝ) + 1) * (2 * ((k : ℝ) + 1)) ^ k) * A) / ((j ! : ℝ)⁻¹ * d ^ j) :=
        (le_div_iff₀ hscale).2 (by linarith)
      refine hle.trans_eq ?_
      have hdj : d ^ j ≠ 0 := pow_ne_zero j hd.ne'
      have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
      simp only [M]
      field_simp
    have hpol := norm_iteratedFDeriv_le_of_diag_bound hS_at hM hdiag
    refine hpol.trans_eq ?_
    have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
    have hdj : d ^ j ≠ 0 := pow_ne_zero j hd.ne'
    simp only [M]
    field_simp
  · have hk_lt : k < j := Nat.lt_of_not_le hjk
    have hev : S =ᶠ[𝓝 z] taylorPoly k S z :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hd)) heq
    have hfderiv : iteratedFDeriv ℝ j S z = iteratedFDeriv ℝ j (taylorPoly k S z) z :=
      (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev j).self_of_nhds
    rw [hfderiv, iteratedFDeriv_taylorPoly_eq_zero k S z hk_lt z, norm_zero]
    positivity

/-- **Global Markov-type inverse estimate.** For a polynomial `S : E → F` of degree at most `k`
(`D^{k+1}S ≡ 0`), if `‖S y‖ ≤ A` on `Metric.ball z d` with `d > 0`, then for every `j`,
`‖DʲS(z)‖ ≤ (j^j · (k + 1) · (2(k + 1))^k) · A / d^j`. -/
theorem norm_iteratedFDeriv_le_of_norm_le_on_ball {k j : ℕ} {S : E → F} {z : E}
    {d A : ℝ} (hd : 0 < d) (hS : ContDiff ℝ (k + 1 : ℕ) S)
    (hzero : ∀ y : E, iteratedFDeriv ℝ (k + 1) S y = 0)
    (hbound : ∀ y ∈ Metric.ball z d, ‖S y‖ ≤ A) :
    ‖iteratedFDeriv ℝ j S z‖ ≤
      ((j : ℝ) ^ j * ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1)) ^ k) * A / d ^ j :=
  norm_iteratedFDeriv_le_of_norm_le_on_ball_local hd hS.contDiffOn (fun y _ => hzero y) hbound

end AnalysisBase.Holder
