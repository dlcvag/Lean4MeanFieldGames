/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Classical verification theorem for deterministic optimal control

This module proves the classical verification theorem for finite-horizon deterministic optimal
control problems associated with first-order backward Hamilton–Jacobi equations on
`EuclideanSpace ℝ (Fin d) × [t₀, T]`, following D. A. Gomes, E. A. Pimentel, and V. Voskanyan,
*Regularity Theory for Mean-Field Game Systems*, Springer, 2016, Section 1.1.1, Theorem 1.1
(pp. 10–11).

## Main declarations

* `PDEBase.Control.legendre_maximizer_eq_neg_gradient`: Section 1.1.1, eqs. (1.7)–(1.8) (p. 10)
  (`Legendre-Maximizer-Eq-Neg-Gradient`).
* `PDEBase.Control.verification_subsolution_action_le`: Section 1.1.1, Theorem 1.1 proof,
  eqs. (1.13)–(1.14) in classical subsolution form (p. 11)
  (`Verification-Subsolution-Action-Le`).
* `PDEBase.Control.verification_theorem`: Theorem 1.1, Verification Theorem (p. 11)
  (`Verification-Theorem`).
-/

open Filter Topology MeasureTheory

noncomputable section

namespace PDEBase.Control

/-! ### Private trajectory chain-rule and integrability helpers -/

private theorem continuousOn_trajectory {d : ℕ} {t T : ℝ}
    {x v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_ode : ∀ s ∈ Set.Icc t T, HasDerivWithinAt x (v s) (Set.Icc t T) s) :
    ContinuousOn x (Set.Icc t T) :=
  fun s hs => (hx_ode s hs).continuousWithinAt

private theorem intervalIntegrable_runningCost {d : ℕ}
    {L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {t₀ t T : ℝ} (ht : t ∈ Set.Icc t₀ T)
    (hL_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ =>
        L q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Icc t₀ T))
    {x v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv_cont : ContinuousOn v (Set.Icc t T))
    (hx_ode : ∀ s ∈ Set.Icc t T, HasDerivWithinAt x (v s) (Set.Icc t T) s) :
    IntervalIntegrable (fun s => L (x s) (v s) s) volume t T := by
  have hx_cont : ContinuousOn x (Set.Icc t T) := continuousOn_trajectory hx_ode
  have h_map : Set.MapsTo (fun s : ℝ => (x s, v s, s)) (Set.Icc t T)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Icc t₀ T) :=
    fun s hs => ⟨Set.mem_univ _, Set.mem_univ _, Set.Icc_subset_Icc_left ht.1 hs⟩
  have h_tuple_cont : ContinuousOn (fun s : ℝ => (x s, v s, s)) (Set.Icc t T) :=
    hx_cont.prodMk (hv_cont.prodMk continuousOn_id)
  exact (hL_cont.comp h_tuple_cont h_map).intervalIntegrable_of_Icc ht.2

private theorem integral_chain_rule_along_trajectory {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {t₀ t T : ℝ} (ht₀T : t₀ < T) (ht : t ∈ Set.Icc t₀ T)
    (hu_reg : ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc t₀ T))
    {x v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv_cont : ContinuousOn v (Set.Icc t T))
    (hx_ode : ∀ s ∈ Set.Icc t T, HasDerivWithinAt x (v s) (Set.Icc t T) s) :
    IntervalIntegrable
      (fun s => inner ℝ (gradient (fun y => u (y, s)) (x s)) (v s) +
        derivWithin (fun r => u (x s, r)) (Set.Icc t₀ T) s)
      volume t T ∧
    (∫ s in t..T,
      (inner ℝ (gradient (fun y => u (y, s)) (x s)) (v s) +
        derivWithin (fun r => u (x s, r)) (Set.Icc t₀ T) s)) =
      u (x T, T) - u (x t, t) := by
  set S : Set (EuclideanSpace ℝ (Fin d) × ℝ) := Set.univ ×ˢ Set.Icc t₀ T
  have hIcc_ud : UniqueDiffOn ℝ (Set.Icc t₀ T) := uniqueDiffOn_Icc ht₀T
  have hS_ud : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hIcc_ud
  have hu_diff : DifferentiableOn ℝ u S := hu_reg.differentiableOn (by decide)
  have hx_cont : ContinuousOn x (Set.Icc t T) := continuousOn_trajectory hx_ode
  have h_sub : Set.Icc t T ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc_left ht.1
  have h_decomp : ∀ y : EuclideanSpace ℝ (Fin d), ∀ s ∈ Set.Icc t₀ T,
      ∀ w : EuclideanSpace ℝ (Fin d),
      fderivWithin ℝ u S (y, s) (w, 1) =
        inner ℝ (gradient (fun z => u (z, s)) y) w +
          derivWithin (fun r => u (y, r)) (Set.Icc t₀ T) s := by
    intro y s hs w
    have hmem : (y, s) ∈ S := ⟨Set.mem_univ y, hs⟩
    have hDu : HasFDerivWithinAt u (fderivWithin ℝ u S (y, s)) S (y, s) :=
      (hu_diff (y, s) hmem).hasFDerivWithinAt
    have h_inl : HasFDerivWithinAt (fun z : EuclideanSpace ℝ (Fin d) => (z, s))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) Set.univ y :=
      ((hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)).hasFDerivWithinAt
    have h_ux : HasFDerivAt (fun z => u (z, s))
        ((fderivWithin ℝ u S (y, s)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) y := by
      rw [← hasFDerivWithinAt_univ]
      have hDu' : HasFDerivWithinAt u (fderivWithin ℝ u S (y, s)) S
          ((fun z : EuclideanSpace ℝ (Fin d) => (z, s)) y) := hDu
      exact HasFDerivWithinAt.comp (t := S) y hDu' h_inl (fun z _ => ⟨Set.mem_univ z, hs⟩)
    have h_grad : inner ℝ (gradient (fun z => u (z, s)) y) w =
        fderivWithin ℝ u S (y, s) (w, 0) := by
      rw [inner_gradient_left, h_ux.fderiv]
      rfl
    have h_inr : HasDerivWithinAt (fun r : ℝ => (y, r)) (0, 1) (Set.Icc t₀ T) s :=
      (hasDerivWithinAt_const s (Set.Icc t₀ T) y).prodMk (hasDerivWithinAt_id s (Set.Icc t₀ T))
    have h_ut : HasDerivWithinAt (fun r => u (y, r))
        (fderivWithin ℝ u S (y, s) (0, 1)) (Set.Icc t₀ T) s :=
      hDu.comp_hasDerivWithinAt s h_inr (fun r hr => ⟨Set.mem_univ y, hr⟩)
    have h_deriv : derivWithin (fun r => u (y, r)) (Set.Icc t₀ T) s =
        fderivWithin ℝ u S (y, s) (0, 1) :=
      h_ut.derivWithin (hIcc_ud s hs)
    rw [h_grad, h_deriv, ← (fderivWithin ℝ u S (y, s)).map_add]
    congr 1
    ext <;> simp
  have h_chain : ∀ s ∈ Set.Icc t T,
      HasDerivWithinAt (fun r => u (x r, r))
        (inner ℝ (gradient (fun y => u (y, s)) (x s)) (v s) +
          derivWithin (fun r => u (x s, r)) (Set.Icc t₀ T) s)
        (Set.Icc t T) s := by
    intro s hs
    have hs₀ : s ∈ Set.Icc t₀ T := h_sub hs
    have hDu : HasFDerivWithinAt u (fderivWithin ℝ u S (x s, s)) S (x s, s) :=
      (hu_diff (x s, s) ⟨Set.mem_univ _, hs₀⟩).hasFDerivWithinAt
    have h_curve : HasDerivWithinAt (fun r => (x r, r)) (v s, 1) (Set.Icc t T) s :=
      (hx_ode s hs).prodMk (hasDerivWithinAt_id s (Set.Icc t T))
    have h_comp : HasDerivWithinAt (fun r => u (x r, r))
        (fderivWithin ℝ u S (x s, s) (v s, 1)) (Set.Icc t T) s :=
      hDu.comp_hasDerivWithinAt_of_eq s h_curve (fun r hr => ⟨Set.mem_univ _, h_sub hr⟩) rfl
    rwa [h_decomp (x s) s hs₀ (v s)] at h_comp
  have h_fderiv_cont : ContinuousOn (fderivWithin ℝ u S) S :=
    hu_reg.continuousOn_fderivWithin hS_ud le_rfl
  have h_path_cont : ContinuousOn (fun s => (x s, s)) (Set.Icc t T) :=
    hx_cont.prodMk continuousOn_id
  have h_path_map : Set.MapsTo (fun s => (x s, s)) (Set.Icc t T) S :=
    fun s hs => ⟨Set.mem_univ _, h_sub hs⟩
  have h_rhs_cont_raw : ContinuousOn
      (fun s => fderivWithin ℝ u S (x s, s) (v s, 1)) (Set.Icc t T) :=
    (h_fderiv_cont.comp h_path_cont h_path_map).clm_apply (hv_cont.prodMk continuousOn_const)
  have h_rhs_cont : ContinuousOn
      (fun s => inner ℝ (gradient (fun y => u (y, s)) (x s)) (v s) +
        derivWithin (fun r => u (x s, r)) (Set.Icc t₀ T) s)
      (Set.Icc t T) :=
    h_rhs_cont_raw.congr (fun s hs => (h_decomp (x s) s (h_sub hs) (v s)).symm)
  have h_int : IntervalIntegrable
      (fun s => inner ℝ (gradient (fun y => u (y, s)) (x s)) (v s) +
        derivWithin (fun r => u (x s, r)) (Set.Icc t₀ T) s)
      volume t T :=
    h_rhs_cont.intervalIntegrable_of_Icc ht.2
  refine ⟨h_int, ?_⟩
  have hu_path_cont : ContinuousOn (fun r => u (x r, r)) (Set.Icc t T) :=
    (hu_reg.continuousOn.comp h_path_cont h_path_map)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2 hu_path_cont
    (fun s hs => (h_chain s (Set.Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    h_int

/-! ### Public results -/

/-- Characterization of an attained maximizer in the signed Legendre transform: if
`-⟪q, v⟫ - L(v) ≤ H(q)` for all `q, v`, equality holds at `(p, vStar)`, and `H` is
differentiable at `p`, then `vStar = -∇H(p)` and `L(-∇H(p)) = ⟪p, ∇H(p)⟫ - H(p)`
(Gomes, Pimentel, and Voskanyan 2016, Section 1.1.1, eqs. (1.7)–(1.8), p. 10).

Rather than writing `sSup` on `ℝ`, the hypotheses express `H(p) = max_v (-⟪p, v⟫ - L(v))`
through the pointwise upper bound `hH_le` and attainment `hH_att`, while `hH_diff` ensures
`gradient H p` is the genuine Fréchet gradient. -/
theorem legendre_maximizer_eq_neg_gradient {d : ℕ}
    {L H : EuclideanSpace ℝ (Fin d) → ℝ}
    {p vStar : EuclideanSpace ℝ (Fin d)}
    (hH_le : ∀ q v : EuclideanSpace ℝ (Fin d), -inner ℝ q v - L v ≤ H q)
    (hH_att : -inner ℝ p vStar - L vStar = H p)
    (hH_diff : DifferentiableAt ℝ H p) :
    vStar = -gradient H p ∧
      L (-gradient H p) = inner ℝ p (gradient H p) - H p := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun q => H q + inner ℝ vStar q + L vStar
  have hmin : IsLocalMin φ p := Filter.Eventually.of_forall fun q => by
    dsimp [φ]
    have hq := hH_le q vStar
    rw [real_inner_comm vStar q] at hq
    have hp := hH_att
    rw [real_inner_comm vStar p] at hp
    linarith
  have hφ_deriv : HasFDerivAt φ
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient H p + vStar)) p := by
    have h1 : HasFDerivAt H
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient H p)) p :=
      hasGradientAt_iff_hasFDerivAt.mp hH_diff.hasGradientAt
    have h2 : HasFDerivAt (fun q => inner ℝ vStar q)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) vStar) p :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) vStar).hasFDerivAt
    rw [map_add]
    exact (h1.add h2).add_const (L vStar)
  have hzero :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient H p + vStar) = 0 :=
    hmin.hasFDerivAt_eq_zero hφ_deriv
  have hsum : gradient H p + vStar = 0 :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective (by simpa using hzero)
  have hv : vStar = -gradient H p := eq_neg_of_add_eq_zero_right hsum
  refine ⟨hv, ?_⟩
  rw [hv, inner_neg_right] at hH_att
  linarith

/-- Lower-bound inequality in the classical verification theorem for subsolutions: if
`u ∈ C¹(ℝᵈ × [t₀, T])` satisfies `-∂_t u + H(x, D_x u, s) ≤ 0` and `u(x, T) ≤ u_T(x)`, and
`-⟪p, v⟫ - L(x, v, s) ≤ H(x, p, s)`, then `u(x₀, t)` bounds the Bolza action from below along
every `C¹` trajectory `x` on `[t, T]` with continuous velocity `v` and `x(t) = x₀`
(Gomes, Pimentel, and Voskanyan 2016, Section 1.1.1, Theorem 1.1 proof, eqs. (1.13)–(1.14),
p. 11).

Stating the lower bound for classical subsolutions and `C¹` trajectories isolates the half of
Theorem 1.1 that needs neither attainment in (1.7) nor differentiability of `H` in `p`, while
making both the chain-rule integrand and running-cost integral continuous and genuinely
`IntervalIntegrable`. -/
theorem verification_subsolution_action_le {d : ℕ}
    {L H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {uT : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {t₀ T : ℝ} (ht₀T : t₀ < T)
    (hL_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ =>
        L q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Icc t₀ T))
    (hH_le : ∀ x p v : EuclideanSpace ℝ (Fin d), ∀ s ∈ Set.Icc t₀ T,
      -inner ℝ p v - L x v s ≤ H x p s)
    (hu_reg : ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc t₀ T))
    (hu_sub : ∀ x : EuclideanSpace ℝ (Fin d), ∀ s ∈ Set.Icc t₀ T,
      -derivWithin (fun r => u (x, r)) (Set.Icc t₀ T) s +
        H x (gradient (fun y => u (y, s)) x) s ≤ 0)
    (hu_term : ∀ x : EuclideanSpace ℝ (Fin d), u (x, T) ≤ uT x)
    {x₀ : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : t ∈ Set.Icc t₀ T)
    {x v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_init : x t = x₀)
    (hv_cont : ContinuousOn v (Set.Icc t T))
    (hx_ode : ∀ s ∈ Set.Icc t T, HasDerivWithinAt x (v s) (Set.Icc t T) s) :
    u (x₀, t) ≤ (∫ s in t..T, L (x s) (v s) s) + uT (x T) := by
  obtain ⟨h_du_int, h_ftc⟩ :=
    integral_chain_rule_along_trajectory ht₀T ht hu_reg hv_cont hx_ode
  have hL_int : IntervalIntegrable (fun s => L (x s) (v s) s) volume t T :=
    intervalIntegrable_runningCost ht hL_cont hv_cont hx_ode
  have h_ptwise : ∀ s ∈ Set.Icc t T,
      -L (x s) (v s) s ≤
        inner ℝ (gradient (fun y => u (y, s)) (x s)) (v s) +
          derivWithin (fun r => u (x s, r)) (Set.Icc t₀ T) s := by
    intro s hs
    have hs₀ : s ∈ Set.Icc t₀ T := Set.Icc_subset_Icc_left ht.1 hs
    have h1 := hH_le (x s) (gradient (fun y => u (y, s)) (x s)) (v s) s hs₀
    have h2 := hu_sub (x s) s hs₀
    linarith
  have h_int_le :
      (∫ s in t..T, -L (x s) (v s) s) ≤
        ∫ s in t..T,
          (inner ℝ (gradient (fun y => u (y, s)) (x s)) (v s) +
            derivWithin (fun r => u (x s, r)) (Set.Icc t₀ T) s) :=
    intervalIntegral.integral_mono_on ht.2 hL_int.neg h_du_int h_ptwise
  rw [intervalIntegral.integral_neg, h_ftc, hx_init] at h_int_le
  linarith [hu_term (x T)]

/-- Classical verification theorem for deterministic optimal control (Gomes, Pimentel, and
Voskanyan 2016, Theorem 1.1, Section 1.1.1, p. 11): if `u ∈ C¹(ℝᵈ × [t₀, T])` solves the
backward Hamilton–Jacobi equation `-∂_t u + H(x, D_x u, s) = 0` with terminal condition
`u(x, T) = u_T(x)`, where `H` is the signed Legendre transform of `L` with attained maximizer
and differentiable momentum dependence, then along any `C¹` feedback trajectory `(xStar, vStar)`
starting at `xStar(t) = x₀` with `vStar(s) = -D_p H(xStar(s), D_x u(xStar(s), s), s)`,
`u(x₀, t)` equals the cost of `(xStar, vStar)`, `vStar` minimizes the action functional over
all `C¹` trajectories with continuous controls, and `u(x₀, t)` is the least element (hence the
`sInf` value function) of the admissible costs.

Section 1.1.1 introduces `L^∞` controls heuristically on p. 10 and applies the classical chain
rule and fundamental theorem of calculus pointwise in eq. (1.13) on p. 11; working with
continuous controls `v` and `C¹` trajectories `x` on `[t, T]` makes the pointwise chain rule and
interval integrals rigorous without vacuous integrals, contains the continuous feedback control
`vStar`, and proves both `IsLeast` and `u (x₀, t) = sInf ...`. -/
theorem verification_theorem {d : ℕ}
    {L H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {uT : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {t₀ T : ℝ} (ht₀T : t₀ < T)
    (hL_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ =>
        L q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Icc t₀ T))
    (hH_le : ∀ x p v : EuclideanSpace ℝ (Fin d), ∀ s ∈ Set.Icc t₀ T,
      -inner ℝ p v - L x v s ≤ H x p s)
    (hH_att : ∀ x p : EuclideanSpace ℝ (Fin d), ∀ s ∈ Set.Icc t₀ T,
      ∃ v : EuclideanSpace ℝ (Fin d), -inner ℝ p v - L x v s = H x p s)
    (hH_diff : ∀ x p : EuclideanSpace ℝ (Fin d), ∀ s ∈ Set.Icc t₀ T,
      DifferentiableAt ℝ (fun q => H x q s) p)
    (hu_reg : ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc t₀ T))
    (hu_hj : ∀ x : EuclideanSpace ℝ (Fin d), ∀ s ∈ Set.Icc t₀ T,
      -derivWithin (fun r => u (x, r)) (Set.Icc t₀ T) s +
        H x (gradient (fun y => u (y, s)) x) s = 0)
    (hu_term : ∀ x : EuclideanSpace ℝ (Fin d), u (x, T) = uT x)
    {x₀ : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : t ∈ Set.Icc t₀ T)
    {xStar vStar : ℝ → EuclideanSpace ℝ (Fin d)}
    (hxStar_init : xStar t = x₀)
    (hvStar_cont : ContinuousOn vStar (Set.Icc t T))
    (hxStar_ode : ∀ s ∈ Set.Icc t T, HasDerivWithinAt xStar (vStar s) (Set.Icc t T) s)
    (hvStar_fb : ∀ s ∈ Set.Icc t T,
      vStar s =
        -gradient (fun q => H (xStar s) q s) (gradient (fun y => u (y, s)) (xStar s))) :
    u (x₀, t) = (∫ s in t..T, L (xStar s) (vStar s) s) + uT (xStar T) ∧
      (∀ x v : ℝ → EuclideanSpace ℝ (Fin d),
        x t = x₀ →
        ContinuousOn v (Set.Icc t T) →
        (∀ s ∈ Set.Icc t T, HasDerivWithinAt x (v s) (Set.Icc t T) s) →
        (∫ s in t..T, L (xStar s) (vStar s) s) + uT (xStar T) ≤
          (∫ s in t..T, L (x s) (v s) s) + uT (x T)) ∧
      IsLeast
        { J : ℝ | ∃ x v : ℝ → EuclideanSpace ℝ (Fin d),
          x t = x₀ ∧ ContinuousOn v (Set.Icc t T) ∧
            (∀ s ∈ Set.Icc t T, HasDerivWithinAt x (v s) (Set.Icc t T) s) ∧
            J = (∫ s in t..T, L (x s) (v s) s) + uT (x T) }
        (u (x₀, t)) ∧
      u (x₀, t) =
        sInf { J : ℝ | ∃ x v : ℝ → EuclideanSpace ℝ (Fin d),
          x t = x₀ ∧ ContinuousOn v (Set.Icc t T) ∧
            (∀ s ∈ Set.Icc t T, HasDerivWithinAt x (v s) (Set.Icc t T) s) ∧
            J = (∫ s in t..T, L (x s) (v s) s) + uT (x T) } := by
  obtain ⟨_, h_ftc_star⟩ :=
    integral_chain_rule_along_trajectory ht₀T ht hu_reg hvStar_cont hxStar_ode
  have h_ptwise_eq : ∀ s ∈ Set.uIcc t T,
      inner ℝ (gradient (fun y => u (y, s)) (xStar s)) (vStar s) +
        derivWithin (fun r => u (xStar s, r)) (Set.Icc t₀ T) s =
      -L (xStar s) (vStar s) s := by
    intro s hs
    rw [Set.uIcc_of_le ht.2] at hs
    have hs₀ : s ∈ Set.Icc t₀ T := Set.Icc_subset_Icc_left ht.1 hs
    set px : EuclideanSpace ℝ (Fin d) := gradient (fun y => u (y, s)) (xStar s)
    obtain ⟨w, hw⟩ := hH_att (xStar s) px s hs₀
    have h_leg := (legendre_maximizer_eq_neg_gradient
      (L := fun v => L (xStar s) v s) (H := fun q => H (xStar s) q s)
      (p := px) (vStar := w)
      (fun q v => hH_le (xStar s) q v s hs₀) hw (hH_diff (xStar s) px s hs₀)).2
    have h_fb : vStar s = -gradient (fun q => H (xStar s) q s) px := hvStar_fb s hs
    have h_hj : -derivWithin (fun r => u (xStar s, r)) (Set.Icc t₀ T) s +
        H (xStar s) px s = 0 := hu_hj (xStar s) s hs₀
    rw [h_fb, h_leg, inner_neg_right]
    linarith
  have h_int_eq :
      (∫ s in t..T,
        (inner ℝ (gradient (fun y => u (y, s)) (xStar s)) (vStar s) +
          derivWithin (fun r => u (xStar s, r)) (Set.Icc t₀ T) s)) =
      ∫ s in t..T, -L (xStar s) (vStar s) s :=
    intervalIntegral.integral_congr h_ptwise_eq
  rw [h_ftc_star, intervalIntegral.integral_neg, hxStar_init, hu_term (xStar T)] at h_int_eq
  have h_fb_cost : u (x₀, t) = (∫ s in t..T, L (xStar s) (vStar s) s) + uT (xStar T) := by
    linarith
  have h_lower : ∀ x v : ℝ → EuclideanSpace ℝ (Fin d),
      x t = x₀ →
      ContinuousOn v (Set.Icc t T) →
      (∀ s ∈ Set.Icc t T, HasDerivWithinAt x (v s) (Set.Icc t T) s) →
      u (x₀, t) ≤ (∫ s in t..T, L (x s) (v s) s) + uT (x T) := by
    intro x v hx_init hv_cont hx_ode
    exact verification_subsolution_action_le ht₀T hL_cont hH_le hu_reg
      (fun y s hs => le_of_eq (hu_hj y s hs)) (fun y => le_of_eq (hu_term y))
      ht hx_init hv_cont hx_ode
  have h_opt : ∀ x v : ℝ → EuclideanSpace ℝ (Fin d),
      x t = x₀ →
      ContinuousOn v (Set.Icc t T) →
      (∀ s ∈ Set.Icc t T, HasDerivWithinAt x (v s) (Set.Icc t T) s) →
      (∫ s in t..T, L (xStar s) (vStar s) s) + uT (xStar T) ≤
        (∫ s in t..T, L (x s) (v s) s) + uT (x T) := by
    intro x v hx_init hv_cont hx_ode
    linarith [h_lower x v hx_init hv_cont hx_ode]
  have h_least : IsLeast
      { J : ℝ | ∃ x v : ℝ → EuclideanSpace ℝ (Fin d),
        x t = x₀ ∧ ContinuousOn v (Set.Icc t T) ∧
          (∀ s ∈ Set.Icc t T, HasDerivWithinAt x (v s) (Set.Icc t T) s) ∧
          J = (∫ s in t..T, L (x s) (v s) s) + uT (x T) }
      (u (x₀, t)) := by
    refine ⟨⟨xStar, vStar, hxStar_init, hvStar_cont, hxStar_ode, h_fb_cost⟩, ?_⟩
    rintro J ⟨x, v, hx_init, hv_cont, hx_ode, rfl⟩
    exact h_lower x v hx_init hv_cont hx_ode
  exact ⟨h_fb_cost, h_opt, h_least, h_least.csInf_eq.symm⟩

end PDEBase.Control
