/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.QuadraticBarrier
import PDEBase.SecondOrderTest

/-!
# Maximum and comparison principles on the whole space for viscous parabolic equations

This file proves the maximum principle for bounded classical solutions of linear parabolic
equations on `ℝⁿ × [0, T]`, the comparison principle for the viscous Hamilton–Jacobi equation
`wₜ + H(x, Dw) = ε Δw` that follows from it, and Step 1 of the proof of Theorem 1.25 of
H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`thm: gradient bounds by
Bernstein`, `chapter1-HJ.tex`, statement lines 1297 to 1304, Step 1 lines 1309 to 1336), where the
book uses "the comparison principle for parabolic equations" on `ℝⁿ × [0, ∞)` without stating it.

**Convention.** As in the other files of `PDEBase/Parabolic/`, a function of space and time is
written `u (x, t)`, space first (`PDEBase/HamiltonJacobi/VanishingViscosity.lean` writes `(t, x)`).
Regularity is classical, in the form of `WeakMaximumPrinciple.lean` and `HeatCauchyMaximum.lean`:
`C²` in `x` and `C¹` in `t` on `ℝⁿ × (0, T]` (in `t`, within `Ioc 0 T`), continuous on
`ℝⁿ × [0, T]`. The continuity of the derivatives, assumed in those files, is not needed here and is
not assumed. The Laplacian is `∑ i, D²w(eᵢ, eᵢ)`, as there, and `Dw` is `gradient`.

## The proof

The maximum principle is proved directly, without reducing to bounded cylinders. If `w` is bounded
above on `ℝⁿ × [0, T]` and exceeds `m` somewhere, then for small `δ > 0` the function
`w - δ e^{K t} (1 + |x|²)`, with `K = |B| + 2 ε n + 1` (`B` bounds the drift), attains its maximum
on `ℝⁿ × [0, T]`, because it tends to `-∞` as `|x| → ∞`, and the maximum is above `m`. It is not
at `t = 0`, so it is at a point with `t > 0` where `wₜ ≥ δ K e^{Kt}(1+|x|²)`, `Dw = 2 δ e^{Kt} x`
and `D²w(eᵢ, eᵢ) ≤ 2 δ e^{Kt}`; the equation then fails strictly by the choice of `K`. The drift
`b` is only assumed bounded, not continuous.

## Main declarations

* `PDEBase.Parabolic.whole_space_maximum_principle`
* `PDEBase.Parabolic.whole_space_maximum_principle_zeroth_order`
* `PDEBase.Parabolic.whole_space_maximum_principle_solution`
* `PDEBase.Parabolic.viscous_hj_comparison`, `viscous_hj_comparison_abs`, `viscous_hj_unique`
* `PDEBase.Parabolic.viscous_hj_comparison_of_deriv_bounds` (the book's hypothesis on `H`)
* `PDEBase.Parabolic.viscous_hj_initial_barrier`, `viscous_hj_time_translate`,
  `viscous_hj_time_derivative_bound` (Step 1 of Theorem 1.25)
-/

open Set Filter Topology InnerProductSpace Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

section Helpers

/-- If `ψ` attains its maximum on `[0, T]` at `t₀ ∈ (0, T]`, any derivative of `ψ` within
`(0, T]` at `t₀` is nonnegative. -/
private theorem nonneg_of_hasDerivWithinAt_Ioc_of_isMaxOn' {ψ : ℝ → ℝ} {T t₀ d' : ℝ}
    (ht₀ : t₀ ∈ Ioc (0 : ℝ) T) (hmax : ∀ s ∈ Icc (0 : ℝ) T, ψ s ≤ ψ t₀)
    (hd : HasDerivWithinAt ψ d' (Ioc 0 T) t₀) : 0 ≤ d' := by
  have hsub : Ioo (0 : ℝ) t₀ ⊆ Ioc 0 T \ {t₀} := fun s hs =>
    ⟨⟨hs.1, hs.2.le.trans ht₀.2⟩, ne_of_lt hs.2⟩
  have hIoo_mem : Ioo (0 : ℝ) t₀ ∈ 𝓝[<] t₀ :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Iio t₀) (Ioi_mem_nhds ht₀.1)) fun _ hs =>
      ⟨hs.2, hs.1⟩
  have hle_nhds : 𝓝[<] t₀ ≤ 𝓝[Ioc 0 T \ {t₀}] t₀ := by
    rw [nhdsWithin_le_iff]
    exact Filter.mem_of_superset hIoo_mem hsub
  have hslope : Tendsto (slope ψ t₀) (𝓝[<] t₀) (𝓝 d') :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left hle_nhds
  refine ge_of_tendsto hslope ?_
  filter_upwards [hIoo_mem] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax s ⟨hs.1.le, hs.2.le.trans ht₀.2⟩))
    (sub_nonpos.mpr hs.2.le)

end Helpers

section Core

/-- **Core of the whole-space maximum principle.** If `w` is bounded above on `ℝⁿ × [0, T]`, is
at most `m` at time `0`, and satisfies `wₜ - ε Δw + b · Dw ≤ 0` (`ε > 0`, `b` bounded) at every
point of `ℝⁿ × (0, T]` where `w > m`, then `w ≤ m` on `ℝⁿ × [0, T]`. -/
theorem core_max {n : ℕ} {T : ℝ} (_hT : 0 < T) {ε : ℝ} (hε : 0 < ε)
    {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (hb : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T, ‖b p‖ ≤ B)
    (hwx : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => w (x, t)))
    (hwt : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => w (x, t)) (Ioc 0 T))
    (hwc : ContinuousOn w (Set.univ ×ˢ Icc 0 T))
    (hbdd : BddAbove (w '' (Set.univ ×ˢ Icc (0 : ℝ) T)))
    {m : ℝ} (hm : ∀ x : EuclideanSpace ℝ (Fin n), w (x, 0) ≤ m)
    (hsub : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T, m < w p →
      derivWithin (fun s => w (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => w (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y => w (y, p.2)) p.1 (b p) ≤ 0) :
    ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, w p ≤ m := by
  intro p₁ hp₁
  by_contra hcon
  replace hcon := not_le.mp hcon
  obtain ⟨A, hA⟩ := hbdd
  have hAw : ∀ q ∈ Set.univ ×ˢ Icc (0 : ℝ) T, w q ≤ A := fun q hq => hA ⟨q, hq, rfl⟩
  set K : ℝ := |B| + 2 * ε * n + 1 with hK
  have hKpos : 1 ≤ K := by
    have : 0 ≤ 2 * ε * n := by positivity
    have := abs_nonneg B
    linarith
  let ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q => Real.exp (K * q.2) * (1 + ‖q.1‖ ^ 2)
  have hψpos : ∀ q, 0 < ψ q := fun q => by positivity
  have hψge : ∀ q ∈ Set.univ ×ˢ Icc (0 : ℝ) T, 1 + ‖q.1‖ ^ 2 ≤ ψ q := by
    intro q hq
    have h1 : 1 ≤ Real.exp (K * q.2) := Real.one_le_exp (mul_nonneg (by linarith) hq.2.1)
    have : 0 ≤ 1 + ‖q.1‖ ^ 2 := by positivity
    calc 1 + ‖q.1‖ ^ 2 = 1 * (1 + ‖q.1‖ ^ 2) := by ring
      _ ≤ ψ q := mul_le_mul_of_nonneg_right h1 this
  set η : ℝ := w p₁ - m with hη
  have hηpos : 0 < η := sub_pos.mpr hcon
  set δ : ℝ := η / (2 * ψ p₁) with hδ
  have hδpos : 0 < δ := div_pos hηpos (by have := hψpos p₁; positivity)
  have hδψ₁ : δ * ψ p₁ = η / 2 := by
    have := (hψpos p₁).ne'
    rw [hδ]; field_simp
  let g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q => w q - δ * ψ q
  have hg₁ : g p₁ = m + η / 2 := by
    change w p₁ - δ * ψ p₁ = _
    rw [hδψ₁, hη]; ring
  -- decay at infinity
  set R : ℝ := (|A| + |m| + η) / δ + 1 with hR
  have hRpos : 1 ≤ R := by
    have : 0 ≤ (|A| + |m| + η) / δ := by positivity
    linarith
  have hout : ∀ q ∈ Set.univ ×ˢ Icc (0 : ℝ) T, R < ‖q.1‖ → g q < g p₁ := by
    intro q hq hqR
    have h1 : (|A| + |m| + η) / δ < ‖q.1‖ := by linarith
    have h2 : |A| + |m| + η < ‖q.1‖ * δ := (div_lt_iff₀ hδpos).mp h1
    have hq1 : 1 < ‖q.1‖ := by linarith
    have h3 : ‖q.1‖ < ‖q.1‖ ^ 2 := by nlinarith
    have h4 : δ * ‖q.1‖ < δ * ‖q.1‖ ^ 2 := mul_lt_mul_of_pos_left h3 hδpos
    have h5 : δ * (1 + ‖q.1‖ ^ 2) ≤ δ * ψ q := mul_le_mul_of_nonneg_left (hψge q hq) hδpos.le
    have h6 := hAw q hq
    have h7 := abs_nonneg A
    have h8 := neg_abs_le m
    have h9 := le_abs_self A
    change w q - δ * ψ q < g p₁
    rw [hg₁]
    nlinarith
  have hp₁C : p₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (0 : ℝ) T := by
    refine ⟨?_, hp₁.2⟩
    rw [mem_closedBall_zero_iff]
    by_contra hh
    have := hout p₁ hp₁ (not_le.mp hh)
    exact lt_irrefl _ this
  have hCc : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (0 : ℝ) T) :=
    (isCompact_closedBall 0 R).prod isCompact_Icc
  have hψc : Continuous ψ := by
    change Continuous fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
      Real.exp (K * q.2) * (1 + ‖q.1‖ ^ 2)
    fun_prop
  have hgc : ContinuousOn g (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (0 : ℝ) T) :=
    (hwc.mono (prod_mono (subset_univ _) subset_rfl)).sub
      (continuous_const.mul hψc).continuousOn
  obtain ⟨r, hrC, hrmax⟩ := hCc.exists_isMaxOn ⟨p₁, hp₁C⟩ hgc
  have hrcyl : r ∈ Set.univ ×ˢ Icc (0 : ℝ) T := ⟨mem_univ _, hrC.2⟩
  have hglob : ∀ q ∈ Set.univ ×ˢ Icc (0 : ℝ) T, g q ≤ g r := by
    intro q hq
    by_cases hqR : ‖q.1‖ ≤ R
    · exact hrmax ⟨mem_closedBall_zero_iff.mpr hqR, hq.2⟩
    · have h1 := hout q hq (not_le.mp hqR)
      have h2 : g p₁ ≤ g r := hrmax hp₁C
      linarith
  have hgr : m + η / 2 ≤ g r := by rw [← hg₁]; exact hrmax hp₁C
  obtain ⟨x₀, t₀⟩ := r
  have hψr := hψpos (x₀, t₀)
  rcases eq_or_lt_of_le hrC.2.1 with ht0 | ht0
  · -- maximum at `t = 0`
    have ht0' : t₀ = 0 := ht0.symm
    have : g (x₀, t₀) ≤ m := by
      change w (x₀, t₀) - δ * ψ (x₀, t₀) ≤ m
      rw [ht0']
      have := hm x₀
      have := mul_pos hδpos hψr
      simp only [ht0'] at this
      nlinarith [hm x₀, mul_pos hδpos hψr]
    linarith
  · have ht₀ : t₀ ∈ Ioc (0 : ℝ) T := ⟨ht0, hrC.2.2⟩
    set κ : ℝ := δ * Real.exp (K * t₀) with hκ
    have hκpos : 0 < κ := by positivity
    have hκψ : δ * ψ (x₀, t₀) = κ * (1 + ‖x₀‖ ^ 2) := by
      change δ * (Real.exp (K * t₀) * (1 + ‖x₀‖ ^ 2)) = _
      rw [hκ]; ring
    have hwr : m < w (x₀, t₀) := by
      have : g (x₀, t₀) = w (x₀, t₀) - δ * ψ (x₀, t₀) := rfl
      have := mul_pos hδpos hψr
      linarith
    have hS := hsub (x₀, t₀) ⟨mem_univ _, ht₀⟩ hwr
    simp only at hS
    -- spatial information
    set f : EuclideanSpace ℝ (Fin n) → ℝ := fun y => w (y, t₀) with hf
    have hfc : ContDiff ℝ 2 f := hwx t₀ ht₀
    have hqc : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) => κ * (1 + ‖y‖ ^ 2)) :=
      contDiff_quad κ
    set G : EuclideanSpace ℝ (Fin n) → ℝ := fun y => f y - κ * (1 + ‖y‖ ^ 2) with hG
    have hGmax : IsLocalMax G x₀ := by
      refine Filter.Eventually.of_forall fun y => ?_
      have h1 := hglob (y, t₀) ⟨mem_univ _, ⟨ht0.le, hrC.2.2⟩⟩
      have e1 : g (y, t₀) = G y := by
        change w (y, t₀) - δ * (Real.exp (K * t₀) * (1 + ‖y‖ ^ 2)) = f y - κ * (1 + ‖y‖ ^ 2)
        rw [hκ]; ring
      have e2 : g (x₀, t₀) = G x₀ := by
        change w (x₀, t₀) - δ * (Real.exp (K * t₀) * (1 + ‖x₀‖ ^ 2)) =
          f x₀ - κ * (1 + ‖x₀‖ ^ 2)
        rw [hκ]; ring
      rw [e1, e2] at h1
      exact h1
    have hGc : ContDiffAt ℝ 2 G x₀ := (hfc.sub hqc).contDiffAt
    have hfd0 : fderiv ℝ G x₀ = 0 := hGmax.fderiv_eq_zero
    have hfd : fderiv ℝ f x₀ =
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => κ * (1 + ‖y‖ ^ 2)) x₀ := by
      have h1 : fderiv ℝ G x₀ = fderiv ℝ f x₀ -
          fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => κ * (1 + ‖y‖ ^ 2)) x₀ :=
        fderiv_sub (hfc.differentiable (by simp) x₀) (hqc.differentiable (by simp) x₀)
      rw [hfd0] at h1
      exact (sub_eq_zero.mp h1.symm)
    have hDw : ∀ v, fderiv ℝ f x₀ v = 2 * κ * ⟪x₀, v⟫ := fun v => by
      rw [hfd, fderiv_quad_apply]
    have hhess : ∀ e : EuclideanSpace ℝ (Fin n), fderiv ℝ (fderiv ℝ f) x₀ e e ≤ 2 * κ * ⟪e, e⟫ := by
      intro e
      have h1 := hessian_apply_self_nonpos_of_isLocalMax hGc hGmax e
      have h2 := fderiv_fderiv_sub_apply' hfc hqc x₀ e e
      rw [show G = fun z => f z - κ * (1 + ‖z‖ ^ 2) from rfl, h2, fderiv_fderiv_quad_apply] at h1
      linarith
    have hΔ : ∑ i : Fin n, fderiv ℝ (fderiv ℝ f) x₀ (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) ≤ 2 * κ * n := by
      calc _ ≤ ∑ _i : Fin n, 2 * κ := Finset.sum_le_sum fun i _ => by
            have := hhess (EuclideanSpace.single i 1)
            simpa using this
        _ = 2 * κ * n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hdrift : -(2 * κ * ‖x₀‖ * |B|) ≤ fderiv ℝ f x₀ (b (x₀, t₀)) := by
      rw [hDw]
      have h1 := abs_real_inner_le_norm x₀ (b (x₀, t₀))
      have h2 : ‖b (x₀, t₀)‖ ≤ |B| := (hb _ ⟨mem_univ _, ht₀⟩).trans (le_abs_self B)
      have h3 : |⟪x₀, b (x₀, t₀)⟫| ≤ ‖x₀‖ * |B| :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      have h4 := neg_abs_le ⟪x₀, b (x₀, t₀)⟫
      nlinarith
    -- time information
    have hdt : δ * (Real.exp (K * t₀) * K) * (1 + ‖x₀‖ ^ 2) ≤
        derivWithin (fun s => w (x₀, s)) (Ioc 0 T) t₀ := by
      have hd1 : HasDerivWithinAt (fun s => w (x₀, s))
          (derivWithin (fun s => w (x₀, s)) (Ioc 0 T) t₀) (Ioc 0 T) t₀ :=
        ((hwt x₀).differentiableOn one_ne_zero t₀ ht₀).hasDerivWithinAt
      have hd2 : HasDerivWithinAt (fun s : ℝ => δ * (Real.exp (K * s) * (1 + ‖x₀‖ ^ 2)))
          (δ * (Real.exp (K * t₀) * K) * (1 + ‖x₀‖ ^ 2)) (Ioc 0 T) t₀ := by
        have h : HasDerivAt (fun s : ℝ => Real.exp (K * s)) (Real.exp (K * t₀) * K) t₀ := by
          simpa using ((hasDerivAt_id t₀).const_mul K).exp
        have := ((h.mul_const (1 + ‖x₀‖ ^ 2)).const_mul δ).hasDerivWithinAt (s := Ioc 0 T)
        convert this using 1
        ring
      have hd3 := hd1.sub hd2
      have := nonneg_of_hasDerivWithinAt_Ioc_of_isMaxOn' ht₀
        (ψ := fun s => w (x₀, s) - δ * (Real.exp (K * s) * (1 + ‖x₀‖ ^ 2)))
        (fun s hs => hglob (x₀, s) ⟨mem_univ _, hs⟩) hd3
      linarith
    -- conclusion
    have hs0 := norm_nonneg x₀
    have key : 1 ≤ K * (1 + ‖x₀‖ ^ 2) - 2 * ε * n - 2 * ‖x₀‖ * |B| := by
      have : 0 ≤ |B| * (‖x₀‖ - 1) ^ 2 := mul_nonneg (abs_nonneg B) (sq_nonneg _)
      have : 0 ≤ 2 * ε * n * ‖x₀‖ ^ 2 := by positivity
      rw [hK]
      nlinarith [sq_nonneg ‖x₀‖]
    have hΔ' : fderiv ℝ f x₀ (b (x₀, t₀)) = fderiv ℝ (fun y => w (y, t₀)) x₀ (b (x₀, t₀)) := rfl
    have hexp : Real.exp (K * t₀) * δ = κ := by rw [hκ]; ring
    have hfin : κ * (K * (1 + ‖x₀‖ ^ 2) - 2 * ε * n - 2 * ‖x₀‖ * |B|) ≤ 0 := by
      have e1 : δ * (Real.exp (K * t₀) * K) * (1 + ‖x₀‖ ^ 2) = κ * (K * (1 + ‖x₀‖ ^ 2)) := by
        rw [hκ]; ring
      have hS' : derivWithin (fun s => w (x₀, s)) (Ioc 0 T) t₀ -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ f) x₀ (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) + fderiv ℝ f x₀ (b (x₀, t₀)) ≤ 0 := hS
      have hdt' : κ * (K * (1 + ‖x₀‖ ^ 2)) ≤
          derivWithin (fun s => w (x₀, s)) (Ioc 0 T) t₀ := e1 ▸ hdt
      linarith [mul_le_mul_of_nonneg_left hΔ hε.le]
    have := mul_le_mul_of_nonneg_left key hκpos.le
    linarith

end Core


section LinearPrinciples

/-- **Maximum principle on `ℝⁿ × [0, T]` for linear equations without zeroth-order term.**
Source: not stated in the book, which uses it as "the comparison principle for parabolic equations"
in Step 1 of the proof of Theorem 1.25 (`thm: gradient bounds by Bernstein`, `chapter1-HJ.tex`,
lines 1309 to 1336).

Let `ε > 0`, `T > 0`, let `b` be a bounded vector field on `ℝⁿ × (0, T]` (no continuity assumed),
and let `w ∈ C²₁(ℝⁿ × (0, T]) ∩ C(ℝⁿ × [0, T])` be bounded above with
`wₜ - ε Δw + b · Dw ≤ 0` in `ℝⁿ × (0, T]`. If `w(·, 0) ≤ M`, then `w ≤ M` on `ℝⁿ × [0, T]`.

The book writes the equation with `wₜ + b · Dw = ε Δw` and a solution; the inequality form is the
subsolution case. The conclusion `w ≤ sup w(·, 0)` is the case `M = sup w(·, 0)`. -/
theorem whole_space_maximum_principle {n : ℕ} {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε)
    {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (hb : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T, ‖b p‖ ≤ B)
    (hwx : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => w (x, t)))
    (hwt : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => w (x, t)) (Ioc 0 T))
    (hwc : ContinuousOn w (Set.univ ×ˢ Icc 0 T))
    (hbdd : BddAbove (w '' (Set.univ ×ˢ Icc (0 : ℝ) T)))
    (hsub : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      derivWithin (fun s => w (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => w (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y => w (y, p.2)) p.1 (b p) ≤ 0)
    {M : ℝ} (hM : ∀ x : EuclideanSpace ℝ (Fin n), w (x, 0) ≤ M) :
    ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, w p ≤ M :=
  core_max hT hε hb hwx hwt hwc hbdd hM fun p hp _ => hsub p hp

/-- **Maximum principle on `ℝⁿ × [0, T]` with a nonnegative zeroth-order coefficient.**
The same as `whole_space_maximum_principle` with an added term `c w`, `c ≥ 0` on `ℝⁿ × (0, T]`
(`c` need be neither continuous nor bounded): if `wₜ - ε Δw + b · Dw + c w ≤ 0` and
`w(·, 0) ≤ M` then `w ≤ max M 0`. Source: as for `whole_space_maximum_principle`; this is the
form of the library's `weak_maximum_principle_nonneg_zeroth_order` on `ℝⁿ × [0, T]`. -/
theorem whole_space_maximum_principle_zeroth_order {n : ℕ} {T : ℝ} (hT : 0 < T) {ε : ℝ}
    (hε : 0 < ε)
    {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)} {B : ℝ}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hb : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T, ‖b p‖ ≤ B)
    (hc : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T, 0 ≤ c p)
    (hwx : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => w (x, t)))
    (hwt : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => w (x, t)) (Ioc 0 T))
    (hwc : ContinuousOn w (Set.univ ×ˢ Icc 0 T))
    (hbdd : BddAbove (w '' (Set.univ ×ˢ Icc (0 : ℝ) T)))
    (hsub : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      derivWithin (fun s => w (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => w (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y => w (y, p.2)) p.1 (b p) + c p * w p ≤ 0)
    {M : ℝ} (hM : ∀ x : EuclideanSpace ℝ (Fin n), w (x, 0) ≤ M) :
    ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, w p ≤ max M 0 := by
  refine core_max hT hε hb hwx hwt hwc hbdd (m := max M 0)
    (fun x => (hM x).trans (le_max_left _ _)) fun p hp hlt => ?_
  have h1 := hsub p hp
  have h2 : 0 ≤ c p * w p := mul_nonneg (hc p hp) ((le_max_right M 0).trans hlt.le)
  linarith

/-- **Two-sided maximum principle for a bounded solution.** If `w` is bounded, continuous on
`ℝⁿ × [0, T]`, classical on `ℝⁿ × (0, T]`, solves `wₜ - ε Δw + b · Dw = 0` with `b` bounded, and
`m ≤ w(·, 0) ≤ M`, then `m ≤ w ≤ M` on `ℝⁿ × [0, T]`. With `m = inf w(·, 0)` and
`M = sup w(·, 0)` this is the two-sided estimate of the book's Step 1 for the linear equation of
`φ = uₜ`. -/
theorem whole_space_maximum_principle_solution {n : ℕ} {T : ℝ} (hT : 0 < T) {ε : ℝ}
    (hε : 0 < ε)
    {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (hb : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T, ‖b p‖ ≤ B)
    (hwx : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => w (x, t)))
    (hwt : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => w (x, t)) (Ioc 0 T))
    (hwc : ContinuousOn w (Set.univ ×ˢ Icc 0 T))
    (hbdd : BddAbove (w '' (Set.univ ×ˢ Icc (0 : ℝ) T)) ∧
      BddBelow (w '' (Set.univ ×ˢ Icc (0 : ℝ) T)))
    (heq : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      derivWithin (fun s => w (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => w (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y => w (y, p.2)) p.1 (b p) = 0)
    {m M : ℝ} (hm : ∀ x : EuclideanSpace ℝ (Fin n), m ≤ w (x, 0))
    (hM : ∀ x : EuclideanSpace ℝ (Fin n), w (x, 0) ≤ M) :
    ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, m ≤ w p ∧ w p ≤ M := by
  have hup := whole_space_maximum_principle hT hε hb hwx hwt hwc hbdd.1
    (fun p hp => (heq p hp).le) hM
  have hdown : ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, -w p ≤ -m := by
    refine core_max (w := fun p => -w p) (b := b) (B := B) hT hε hb
      (fun t ht => (hwx t ht).neg) (fun x => (hwt x).neg) hwc.neg ?_
      (m := -m) (fun x => by simpa using hm x) fun p hp _ => ?_
    · obtain ⟨C, hC⟩ := hbdd.2
      refine ⟨-C, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      have := hC ⟨q, hq, rfl⟩
      simp only
      linarith
    · have h := heq p hp
      have hfn2 : fderiv ℝ (fun y => -w (y, p.2)) = -fderiv ℝ (fun y => w (y, p.2)) := by
        ext y v
        simp [fderiv_fun_neg]
      simp only [derivWithin.fun_neg, hfn2, fderiv_neg, neg_apply, fderiv_fun_neg, mul_neg,
        Finset.sum_neg_distrib]
      linarith
  exact fun p hp => ⟨by linarith [hdown p hp], hup p hp⟩

end LinearPrinciples

section ViscousHJ

/-- The operator `wₜ - ε Δw + c · Dw` is additive on differences. -/
private theorem operator_sub {n : ℕ} {T : ℝ} {ε : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hvx : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => v (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (hvt : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => v (x, t)) (Ioc 0 T))
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T)
    (c : EuclideanSpace ℝ (Fin n)) :
    derivWithin (fun s => u (p.1, s) - v (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2) - v (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y => u (y, p.2) - v (y, p.2)) p.1 c =
      (derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y => u (y, p.2)) p.1 c) -
      (derivWithin (fun s => v (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y => v (y, p.2)) p.1 c) := by
  have ht : p.2 ∈ Ioc (0 : ℝ) T := hp.2
  have hd1 : HasDerivWithinAt (fun s => u (p.1, s))
      (derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2) (Ioc 0 T) p.2 :=
    ((hut p.1).differentiableOn one_ne_zero p.2 ht).hasDerivWithinAt
  have hd2 : HasDerivWithinAt (fun s => v (p.1, s))
      (derivWithin (fun s => v (p.1, s)) (Ioc 0 T) p.2) (Ioc 0 T) p.2 :=
    ((hvt p.1).differentiableOn one_ne_zero p.2 ht).hasDerivWithinAt
  have hderiv : derivWithin (fun s => u (p.1, s) - v (p.1, s)) (Ioc 0 T) p.2 =
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        derivWithin (fun s => v (p.1, s)) (Ioc 0 T) p.2 :=
    (hd1.sub hd2).derivWithin (uniqueDiffOn_Ioc 0 T _ ht)
  have hf1 : fderiv ℝ (fun y => u (y, p.2) - v (y, p.2)) p.1 =
      fderiv ℝ (fun y => u (y, p.2)) p.1 - fderiv ℝ (fun y => v (y, p.2)) p.1 :=
    fderiv_fun_sub ((hux p.2 ht).differentiable (by simp) p.1)
      ((hvx p.2 ht).differentiable (by simp) p.1)
  have hsum : ∑ i : Fin n,
      fderiv ℝ (fderiv ℝ (fun y => u (y, p.2) - v (y, p.2))) p.1 (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) =
      (∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)) -
      ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1 (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      fderiv_fderiv_sub_apply' (hux p.2 ht) (hvx p.2 ht) p.1 _ _
  rw [hderiv, hsum, hf1, sub_apply]
  ring

/-- **Comparison principle for the viscous Hamilton–Jacobi equation on `ℝⁿ × [0, T]`.**
Source: the comparison principle for parabolic equations, used without statement in Step 1 of the
proof of Theorem 1.25 (`thm: gradient bounds by Bernstein`, `chapter1-HJ.tex`, lines 1309 to 1336;
the equation is (`Lec7-Cvarepsilon`), `uₜ + H(x, Du) = ε Δu`).

Let `ε > 0`, `T > 0`, and let `H(x, p)` be Lipschitz in `p` on `ℝⁿ × B̄(0, R)`, uniformly in `x`,
for every `R` (`H` is not assumed continuous). Let `u`, `v` be bounded, classical (`C²` in `x`,
`C¹` in `t` on `ℝⁿ × (0, T]`, continuous on `ℝⁿ × [0, T]`) with bounded gradient in `x`, `u` a
subsolution and `v` a supersolution of `wₜ + H(x, Dw) = ε Δw` on `ℝⁿ × (0, T]`. If
`u(·, 0) - v(·, 0) ≤ M` then `u - v ≤ M` on `ℝⁿ × [0, T]`. In particular
`sup (u - v) ≤ sup (u - v)⁺` at time `0`, which is the case `M = max (sup (u - v)(·, 0)) 0`.

The proof applies `whole_space_maximum_principle` to `w = u - v`, which satisfies a linear
inequality `wₜ - ε Δw + b · Dw ≤ 0` where `b` is a vector with `b · (Du - Dv) = H(x, Du) -
H(x, Dv)` and `|b| ≤ L`, built pointwise (no continuity of `b`). -/
theorem viscous_hj_comparison {n : ℕ} {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ∀ R : ℝ, ∃ L : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, |H x p - H x q| ≤ L * ‖p - q‖)
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (huc : ContinuousOn u (Set.univ ×ˢ Icc 0 T))
    (hvx : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => v (x, t)))
    (hvt : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => v (x, t)) (Ioc 0 T))
    (hvc : ContinuousOn v (Set.univ ×ˢ Icc 0 T))
    (hu_bdd : ∃ C : ℝ, ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, |u p| ≤ C)
    (hv_bdd : ∃ C : ℝ, ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, |v p| ≤ C)
    (hu_grad : ∃ G : ℝ, ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      ‖gradient (fun y => u (y, p.2)) p.1‖ ≤ G)
    (hv_grad : ∃ G : ℝ, ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      ‖gradient (fun y => v (y, p.2)) p.1‖ ≤ G)
    (hu_sub : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) +
        H p.1 (gradient (fun y => u (y, p.2)) p.1) ≤ 0)
    (hv_super : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      0 ≤ derivWithin (fun s => v (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) +
        H p.1 (gradient (fun y => v (y, p.2)) p.1))
    {M : ℝ} (hM : ∀ x : EuclideanSpace ℝ (Fin n), u (x, 0) - v (x, 0) ≤ M) :
    ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, u p - v p ≤ M := by
  obtain ⟨Cu, hCu⟩ := hu_bdd
  obtain ⟨Cv, hCv⟩ := hv_bdd
  obtain ⟨Gu, hGu⟩ := hu_grad
  obtain ⟨Gv, hGv⟩ := hv_grad
  obtain ⟨L, hL⟩ := hH (max Gu Gv)
  have hex : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T, ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ ≤ max L 0 ∧
      ⟪gradient (fun y => u (y, p.2)) p.1 - gradient (fun y => v (y, p.2)) p.1, c⟫ =
        H p.1 (gradient (fun y => u (y, p.2)) p.1) -
          H p.1 (gradient (fun y => v (y, p.2)) p.1) := by
    intro p hp
    refine exists_drift_vector _ _ _ L ?_
    exact hL p.1 _ (mem_closedBall_zero_iff.mpr ((hGu p hp).trans (le_max_left _ _))) _
      (mem_closedBall_zero_iff.mpr ((hGv p hp).trans (le_max_right _ _)))
  choose! b hb hbe using hex
  refine whole_space_maximum_principle (w := fun p => u p - v p) (b := b) (B := max L 0) hT hε hb
    (fun t ht => (hux t ht).sub (hvx t ht)) (fun x => (hut x).sub (hvt x)) (huc.sub hvc)
    ⟨Cu + Cv, ?_⟩ ?_ hM
  · rintro _ ⟨q, hq, rfl⟩
    have h1 := (abs_le.mp (hCu q hq)).2
    have h2 := (abs_le.mp (hCv q hq)).1
    simp only
    linarith
  · intro p hp
    rw [operator_sub hux hvx hut hvt hp (b p)]
    have h1 := hu_sub p hp
    have h2 := hv_super p hp
    have h3 : fderiv ℝ (fun y => u (y, p.2)) p.1 (b p) - fderiv ℝ (fun y => v (y, p.2)) p.1 (b p) =
        H p.1 (gradient (fun y => u (y, p.2)) p.1) -
          H p.1 (gradient (fun y => v (y, p.2)) p.1) := by
      rw [← hbe p hp, inner_sub_left, inner_gradient_eq, inner_gradient_eq]
    linarith

/-- **Two bounded solutions with bounded gradients stay as close as at time `0`.**
Source: as for `viscous_hj_comparison`. If `u`, `v` are bounded classical solutions of
`wₜ + H(x, Dw) = ε Δw` on `ℝⁿ × (0, T]` with bounded gradients and
`|u(·, 0) - v(·, 0)| ≤ M`, then `|u - v| ≤ M` on `ℝⁿ × [0, T]`, that is
`sup |u - v|(t) ≤ sup |u - v|(0)`. -/
theorem viscous_hj_comparison_abs {n : ℕ} {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ∀ R : ℝ, ∃ L : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, |H x p - H x q| ≤ L * ‖p - q‖)
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (huc : ContinuousOn u (Set.univ ×ˢ Icc 0 T))
    (hvx : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => v (x, t)))
    (hvt : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => v (x, t)) (Ioc 0 T))
    (hvc : ContinuousOn v (Set.univ ×ˢ Icc 0 T))
    (hu_bdd : ∃ C : ℝ, ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, |u p| ≤ C)
    (hv_bdd : ∃ C : ℝ, ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, |v p| ≤ C)
    (hu_grad : ∃ G : ℝ, ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      ‖gradient (fun y => u (y, p.2)) p.1‖ ≤ G)
    (hv_grad : ∃ G : ℝ, ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      ‖gradient (fun y => v (y, p.2)) p.1‖ ≤ G)
    (hu_eq : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) +
        H p.1 (gradient (fun y => u (y, p.2)) p.1) = 0)
    (hv_eq : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      derivWithin (fun s => v (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) +
        H p.1 (gradient (fun y => v (y, p.2)) p.1) = 0)
    {M : ℝ} (hM : ∀ x : EuclideanSpace ℝ (Fin n), |u (x, 0) - v (x, 0)| ≤ M) :
    ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, |u p - v p| ≤ M := by
  intro p hp
  have h1 := viscous_hj_comparison hT hε hH hux hut huc hvx hvt hvc hu_bdd hv_bdd hu_grad hv_grad
    (fun p hp => (hu_eq p hp).le) (fun p hp => (hv_eq p hp).ge) (M := M)
    (fun x => (abs_le.mp (hM x)).2) p hp
  have h2 := viscous_hj_comparison hT hε hH hvx hvt hvc hux hut huc hv_bdd hu_bdd hv_grad hu_grad
    (fun p hp => (hv_eq p hp).le) (fun p hp => (hu_eq p hp).ge) (M := M)
    (fun x => by have := (abs_le.mp (hM x)).1; linarith) p hp
  rw [abs_le]
  constructor <;> linarith

/-- **Uniqueness of bounded solutions with bounded gradient.** Source: as for
`viscous_hj_comparison`. Two bounded classical solutions with bounded gradients of
`wₜ + H(x, Dw) = ε Δw` on `ℝⁿ × (0, T]` with the same initial values coincide on
`ℝⁿ × [0, T]`. -/
theorem viscous_hj_unique {n : ℕ} {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ∀ R : ℝ, ∃ L : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, |H x p - H x q| ≤ L * ‖p - q‖)
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (huc : ContinuousOn u (Set.univ ×ˢ Icc 0 T))
    (hvx : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => v (x, t)))
    (hvt : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => v (x, t)) (Ioc 0 T))
    (hvc : ContinuousOn v (Set.univ ×ˢ Icc 0 T))
    (hu_bdd : ∃ C : ℝ, ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, |u p| ≤ C)
    (hv_bdd : ∃ C : ℝ, ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, |v p| ≤ C)
    (hu_grad : ∃ G : ℝ, ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      ‖gradient (fun y => u (y, p.2)) p.1‖ ≤ G)
    (hv_grad : ∃ G : ℝ, ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      ‖gradient (fun y => v (y, p.2)) p.1‖ ≤ G)
    (hu_eq : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) +
        H p.1 (gradient (fun y => u (y, p.2)) p.1) = 0)
    (hv_eq : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      derivWithin (fun s => v (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) +
        H p.1 (gradient (fun y => v (y, p.2)) p.1) = 0)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin n), u (x, 0) = v (x, 0)) :
    ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, u p = v p := by
  intro p hp
  have := viscous_hj_comparison_abs hT hε hH hux hut huc hvx hvt hvc hu_bdd hv_bdd hu_grad hv_grad
    hu_eq hv_eq (M := 0) (fun x => by simp [hinit x]) p hp
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

/-- **The comparison principle under the book's hypothesis on `H`.**
The book (`chapter1-HJ.tex`, line 1290, `Lec7-coercivity of H`) assumes `H ∈ C²(ℝⁿ × ℝⁿ)` and
`H, D_pH ∈ BUC(ℝⁿ × B(0, R))` for every `R`. All that `viscous_hj_comparison` uses is the
Lipschitz bound in `p`, which follows from a bound of `D_pH` on `ℝⁿ × B̄(0, R)`: here `H x` is
differentiable and `‖D_p H(x, p)‖ ≤ L` for `‖p‖ ≤ R`, by the mean value inequality on the convex
ball. -/
theorem viscous_hj_comparison_of_deriv_bounds {n : ℕ} {T : ℝ} (hT : 0 < T) {ε : ℝ}
    (hε : 0 < ε)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hHd : ∀ x, Differentiable ℝ (H x))
    (hHb : ∀ R : ℝ, ∃ L : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ‖fderiv ℝ (H x) p‖ ≤ L)
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (huc : ContinuousOn u (Set.univ ×ˢ Icc 0 T))
    (hvx : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => v (x, t)))
    (hvt : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => v (x, t)) (Ioc 0 T))
    (hvc : ContinuousOn v (Set.univ ×ˢ Icc 0 T))
    (hu_bdd : ∃ C : ℝ, ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, |u p| ≤ C)
    (hv_bdd : ∃ C : ℝ, ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, |v p| ≤ C)
    (hu_grad : ∃ G : ℝ, ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      ‖gradient (fun y => u (y, p.2)) p.1‖ ≤ G)
    (hv_grad : ∃ G : ℝ, ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      ‖gradient (fun y => v (y, p.2)) p.1‖ ≤ G)
    (hu_sub : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) +
        H p.1 (gradient (fun y => u (y, p.2)) p.1) ≤ 0)
    (hv_super : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      0 ≤ derivWithin (fun s => v (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) +
        H p.1 (gradient (fun y => v (y, p.2)) p.1))
    {M : ℝ} (hM : ∀ x : EuclideanSpace ℝ (Fin n), u (x, 0) - v (x, 0) ≤ M) :
    ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, u p - v p ≤ M := by
  refine viscous_hj_comparison hT hε ?_ hux hut huc hvx hvt hvc hu_bdd hv_bdd hu_grad hv_grad
    hu_sub hv_super hM
  intro R
  obtain ⟨L, hL⟩ := hHb R
  refine ⟨L, fun x p hp q hq => ?_⟩
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := H x) (s := closedBall 0 R)
    (fun y _ => (hHd x) y) (fun y hy => hL x y hy) (convex_closedBall 0 R) hq hp
  rwa [Real.norm_eq_abs] at this

end ViscousHJ

section Step1

/-- The barrier `u₀(x) + a t` and the operator `wₜ - ε Δw + H(x, Dw)` applied to it. -/
private theorem barrier_operator {n : ℕ} {T ε : ℝ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (a : ℝ) {p : EuclideanSpace ℝ (Fin n) × ℝ}
    (hp : p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T) :
    derivWithin (fun s => u₀ p.1 + a * s) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u₀ y + a * p.2)) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) +
        H p.1 (gradient (fun y => u₀ y + a * p.2) p.1) =
      a - ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ u₀) p.1 (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        H p.1 (gradient u₀ p.1) := by
  have hd : derivWithin (fun s => u₀ p.1 + a * s) (Ioc 0 T) p.2 = a := by
    have : HasDerivWithinAt (fun s : ℝ => u₀ p.1 + a * s) (a * 1) (Ioc 0 T) p.2 :=
      ((hasDerivWithinAt_id p.2 (Ioc 0 T)).const_mul a).const_add (u₀ p.1)
    rw [this.derivWithin (uniqueDiffOn_Ioc 0 T _ hp.2)]
    ring
  have h1 : fderiv ℝ (fun y => u₀ y + a * p.2) = fderiv ℝ u₀ :=
    funext fun y => fderiv_add_const (a * p.2)
  have hg : gradient (fun y => u₀ y + a * p.2) = gradient u₀ := by
    unfold gradient
    rw [h1]
  rw [hd, h1, hg]

/-- **Step 1 of Theorem 1.25: the barriers `u₀ ± C₀ t`.**
Source: Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.25
(`thm: gradient bounds by Bernstein`), statement `chapter1-HJ.tex` lines 1297 to 1304, Step 1 lines
1309 to 1336, barriers `ψ^±`.

Let `0 < ε < 1`, `T > 0`, `H` Lipschitz in `p` on balls uniformly in `x`, and `u` a bounded
classical solution of `uₜ + H(x, Du) = ε Δu` in `ℝⁿ × (0, T]` with bounded gradient and
`u(·, 0) = u₀`, where `u₀ ∈ C²` with `u₀`, `Du₀` bounded, and `C₀` bounds
`|H(x, Du₀)| + |Δu₀|` (this controls `Δu₀`, so no separate bound on `D²u₀` is needed). Then
`|u(x, t) - u₀(x)| ≤ C₀ t` on `ℝⁿ × [0, T]`.

This differs from the book's Step 1 in what is compared. The book differentiates the equation in
time and applies the comparison principle to `φ = uₜ`, which needs `φ ∈ C²` in `x`; its Step 1 is
the formal version of this statement and of `viscous_hj_time_translate`. Here the barriers
`u₀ ± C₀ t` are compared with `u` directly, by `viscous_hj_comparison`; the barriers are a
supersolution and a subsolution because `ε < 1` gives `ε |Δu₀| ≤ |Δu₀|`. -/
theorem viscous_hj_initial_barrier {n : ℕ} {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ∀ R : ℝ, ∃ L : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, |H x p - H x q| ≤ L * ‖p - q‖)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (huc : ContinuousOn u (Set.univ ×ˢ Icc 0 T))
    (hu_bdd : ∃ C : ℝ, ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, |u p| ≤ C)
    (hu_grad : ∃ G : ℝ, ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      ‖gradient (fun y => u (y, p.2)) p.1‖ ≤ G)
    (hu_eq : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) +
        H p.1 (gradient (fun y => u (y, p.2)) p.1) = 0)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀ : ContDiff ℝ 2 u₀)
    (hu₀_bdd : ∃ C : ℝ, ∀ x, |u₀ x| ≤ C)
    (hu₀_grad : ∃ G : ℝ, ∀ x, ‖gradient u₀ x‖ ≤ G)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin n), u (x, 0) = u₀ x)
    {C₀ : ℝ}
    (hC₀ : ∀ x : EuclideanSpace ℝ (Fin n),
      |H x (gradient u₀ x)| +
        |∑ i : Fin n, fderiv ℝ (fderiv ℝ u₀) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1)| ≤ C₀) :
    ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, |u p - u₀ p.1| ≤ C₀ * p.2 := by
  obtain ⟨C, hC⟩ := hu₀_bdd
  obtain ⟨G₀, hG₀⟩ := hu₀_grad
  have hC₀nn : 0 ≤ C₀ := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) (hC₀ 0)
  -- the two barriers `u₀ ± C₀ t`
  have hbx : ∀ a : ℝ, ∀ t ∈ Ioc (0 : ℝ) T,
      ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) => (fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
        u₀ q.1 + a * q.2) (x, t)) := fun a t _ => by
    change ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) => u₀ x + a * t)
    exact hu₀.add contDiff_const
  have hbt : ∀ a : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 1 (fun t => (fun q : EuclideanSpace ℝ (Fin n) × ℝ => u₀ q.1 + a * q.2) (x, t))
        (Ioc 0 T) := fun a x =>
    (show ContDiff ℝ 1 (fun t : ℝ => u₀ x + a * t) from
      contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  have hbc : ∀ a : ℝ, ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ => u₀ q.1 + a * q.2)
      (Set.univ ×ˢ Icc 0 T) := fun a =>
    ((hu₀.continuous.comp continuous_fst).add (continuous_const.mul continuous_snd)).continuousOn
  have hbb : ∀ a : ℝ, |a| ≤ C₀ → ∃ C' : ℝ, ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T,
      |u₀ p.1 + a * p.2| ≤ C' := by
    intro a ha
    refine ⟨C + C₀ * T, fun p hp => ?_⟩
    have h1 := hC p.1
    have h2 : |a * p.2| ≤ C₀ * T := by
      rw [abs_mul, abs_of_nonneg hp.2.1]
      exact mul_le_mul ha hp.2.2 hp.2.1 hC₀nn
    calc |u₀ p.1 + a * p.2| ≤ |u₀ p.1| + |a * p.2| := abs_add_le _ _
      _ ≤ C + C₀ * T := add_le_add h1 h2
  have hbg : ∀ a : ℝ, ∃ G : ℝ, ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      ‖gradient (fun y => u₀ y + a * p.2) p.1‖ ≤ G := by
    intro a
    refine ⟨G₀, fun p _ => ?_⟩
    have h1 : fderiv ℝ (fun y => u₀ y + a * p.2) = fderiv ℝ u₀ :=
      funext fun y => fderiv_add_const (a * p.2)
    have hg : gradient (fun y => u₀ y + a * p.2) = gradient u₀ := by
      unfold gradient
      rw [h1]
    rw [hg]
    exact hG₀ p.1
  have hcalc : ∀ x : EuclideanSpace ℝ (Fin n),
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ u₀) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) ≤
      |∑ i : Fin n, fderiv ℝ (fderiv ℝ u₀) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1)| := by
    intro x
    set S := ∑ i : Fin n, fderiv ℝ (fderiv ℝ u₀) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)
    have h1 : ε * S ≤ ε * |S| := mul_le_mul_of_nonneg_left (le_abs_self S) hε.le
    have h2 : ε * |S| ≤ 1 * |S| := mul_le_mul_of_nonneg_right hε1.le (abs_nonneg S)
    linarith
  have hcalc' : ∀ x : EuclideanSpace ℝ (Fin n),
      -|∑ i : Fin n, fderiv ℝ (fderiv ℝ u₀) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1)| ≤
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ u₀) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := by
    intro x
    set S := ∑ i : Fin n, fderiv ℝ (fderiv ℝ u₀) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)
    have h1 : -(ε * |S|) ≤ ε * S := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le S) hε.le
      linarith
    have h2 : ε * |S| ≤ 1 * |S| := mul_le_mul_of_nonneg_right hε1.le (abs_nonneg S)
    linarith
  have hupper := viscous_hj_comparison hT hε hH (u := u)
    (v := fun q => u₀ q.1 + C₀ * q.2) hux hut huc (hbx C₀) (hbt C₀) (hbc C₀) hu_bdd
    (hbb C₀ (by rw [abs_of_nonneg hC₀nn])) hu_grad (hbg C₀)
    (fun p hp => (hu_eq p hp).le)
    (fun p hp => by
      rw [barrier_operator u₀ C₀ hp]
      have h1 := hC₀ p.1
      have h2 := hcalc p.1
      have h3 := neg_abs_le (H p.1 (gradient u₀ p.1))
      have h4 := le_abs_self (H p.1 (gradient u₀ p.1))
      linarith [abs_nonneg (H p.1 (gradient u₀ p.1))])
    (M := 0) (fun x => by simp [hinit x])
  have hlower := viscous_hj_comparison hT hε hH (u := fun q => u₀ q.1 + (-C₀) * q.2)
    (v := u) (hbx (-C₀)) (hbt (-C₀)) (hbc (-C₀)) hux hut huc
    (hbb (-C₀) (by rw [abs_neg, abs_of_nonneg hC₀nn])) hu_bdd (hbg (-C₀)) hu_grad
    (fun p hp => by
      rw [barrier_operator u₀ (-C₀) hp]
      have h1 := hC₀ p.1
      have h2 := hcalc' p.1
      have h3 := neg_abs_le (H p.1 (gradient u₀ p.1))
      have h4 := le_abs_self (H p.1 (gradient u₀ p.1))
      linarith [abs_nonneg (H p.1 (gradient u₀ p.1))])
    (fun p hp => (hu_eq p hp).ge)
    (M := 0) (fun x => by simp [hinit x])
  intro p hp
  have h1 : u p - (u₀ p.1 + C₀ * p.2) ≤ 0 := hupper p hp
  have h2 : u₀ p.1 + (-C₀) * p.2 - u p ≤ 0 := hlower p hp
  rw [abs_le]
  constructor <;> linarith

end Step1

section Step1Translate

private theorem derivWithin_Ioc_mono {f : ℝ → ℝ} {T T' t : ℝ} (hTT : T ≤ T') (ht : t ∈ Ioc 0 T)
    (hf : DifferentiableWithinAt ℝ f (Ioc 0 T') t) :
    derivWithin f (Ioc 0 T) t = derivWithin f (Ioc 0 T') t :=
  (hf.hasDerivWithinAt.mono (Ioc_subset_Ioc_right hTT)).derivWithin (uniqueDiffOn_Ioc 0 T _ ht)

/-- **Step 1 of Theorem 1.25: comparison with the time translate.**
Source: Tran, Theorem 1.25 (`thm: gradient bounds by Bernstein`), `chapter1-HJ.tex`, Step 1,
lines 1309 to 1336 (the bound of `uₜ`).

Under the hypotheses of `viscous_hj_initial_barrier` on `ℝⁿ × (0, T]`, for `0 ≤ h < T` and
`0 ≤ t ≤ T - h`, `|u(x, t + h) - u(x, t)| ≤ C₀ h`.

The book proves `|uₜ| ≤ C₀` by differentiating the equation in `t` and applying the comparison
principle to `φ = uₜ` (its Step 1 is the formal version of this statement), which requires `φ` to
be `C²` in `x`. As `H` does not depend on `t`, the translate `u(·, · + h)` solves the same
equation, and `viscous_hj_comparison_abs` compares it with `u`; their difference at time `0`,
`u(·, h) - u₀`, is at most `C₀ h` by `viscous_hj_initial_barrier`. -/
theorem viscous_hj_time_translate {n : ℕ} {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ∀ R : ℝ, ∃ L : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, |H x p - H x q| ≤ L * ‖p - q‖)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (huc : ContinuousOn u (Set.univ ×ˢ Icc 0 T))
    (hu_bdd : ∃ C : ℝ, ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, |u p| ≤ C)
    (hu_grad : ∃ G : ℝ, ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      ‖gradient (fun y => u (y, p.2)) p.1‖ ≤ G)
    (hu_eq : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) +
        H p.1 (gradient (fun y => u (y, p.2)) p.1) = 0)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀ : ContDiff ℝ 2 u₀)
    (hu₀_bdd : ∃ C : ℝ, ∀ x, |u₀ x| ≤ C)
    (hu₀_grad : ∃ G : ℝ, ∀ x, ‖gradient u₀ x‖ ≤ G)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin n), u (x, 0) = u₀ x)
    {C₀ : ℝ}
    (hC₀ : ∀ x : EuclideanSpace ℝ (Fin n),
      |H x (gradient u₀ x)| +
        |∑ i : Fin n, fderiv ℝ (fderiv ℝ u₀) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1)| ≤ C₀)
    {h : ℝ} (hh : 0 ≤ h) (hhT : h < T) :
    ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc (0 : ℝ) (T - h),
      |u (x, t + h) - u (x, t)| ≤ C₀ * h := by
  have hS : 0 < T - h := by linarith
  have hbar := viscous_hj_initial_barrier hT hε hε1 hH hux hut huc hu_bdd hu_grad hu_eq hu₀
    hu₀_bdd hu₀_grad hinit hC₀
  -- membership facts for the shift
  have hmem : ∀ t ∈ Ioc (0 : ℝ) (T - h), t + h ∈ Ioc (0 : ℝ) T := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmemc : ∀ t ∈ Icc (0 : ℝ) (T - h), t + h ∈ Icc (0 : ℝ) T := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨Cb, hCb⟩ := hu_bdd
  obtain ⟨Gb, hGb⟩ := hu_grad
  have hsd : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) (T - h),
      derivWithin (fun s => u (p.1, s + h)) (Ioc 0 (T - h)) p.2 =
        derivWithin (fun s => u (p.1, s)) (Ioc 0 T) (p.2 + h) := by
    intro p hp
    have hp2 := hmem p.2 hp.2
    have hd0 : HasDerivWithinAt (fun s => u (p.1, s))
        (derivWithin (fun s => u (p.1, s)) (Ioc 0 T) (p.2 + h)) (Ioc 0 T) (p.2 + h) :=
      ((hut p.1).differentiableOn one_ne_zero (p.2 + h) hp2).hasDerivWithinAt
    have hshift : HasDerivWithinAt (fun s : ℝ => s + h) 1 (Ioc 0 (T - h)) p.2 :=
      (hasDerivWithinAt_id p.2 (Ioc 0 (T - h))).add_const h
    have hcomp := HasDerivWithinAt.comp p.2 hd0 hshift (fun s hs => hmem s hs)
    have e : (fun s => u (p.1, s + h)) = (fun s => u (p.1, s)) ∘ fun s => s + h := rfl
    rw [e, hcomp.derivWithin (uniqueDiffOn_Ioc 0 (T - h) _ hp.2)]
    simp
  have habs := viscous_hj_comparison_abs (T := T - h) hS hε hH
    (u := fun q => u (q.1, q.2 + h)) (v := u)
    (fun t ht => hux (t + h) (hmem t ht))
    (fun x => (hut x).comp (contDiffOn_id.add contDiffOn_const) (fun s hs => hmem s hs))
    (huc.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
      (fun q hq => ⟨mem_univ _, hmemc q.2 hq.2⟩))
    (fun t ht => hux t ⟨ht.1, ht.2.trans (by linarith)⟩)
    (fun x => (hut x).mono (Ioc_subset_Ioc_right (by linarith)))
    (huc.mono (prod_mono subset_rfl (Icc_subset_Icc_right (by linarith))))
    ⟨Cb, fun p hp => hCb _ ⟨mem_univ _, hmemc p.2 hp.2⟩⟩
    ⟨Cb, fun p hp => hCb p ⟨mem_univ _, hp.2.1, hp.2.2.trans (by linarith)⟩⟩
    ⟨Gb, fun p hp => hGb (p.1, p.2 + h) ⟨mem_univ _, hmem p.2 hp.2⟩⟩
    ⟨Gb, fun p hp => hGb p ⟨mem_univ _, hp.2.1, hp.2.2.trans (by linarith)⟩⟩
    (fun p hp => by
      have := hu_eq (p.1, p.2 + h) ⟨mem_univ _, hmem p.2 hp.2⟩
      simp only at this ⊢
      rw [hsd p hp]
      exact this)
    (fun p hp => by
      have hp' : p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T := ⟨mem_univ _, hp.2.1, hp.2.2.trans (by linarith)⟩
      have := hu_eq p hp'
      rw [derivWithin_Ioc_mono (T := T - h) (T' := T) (by linarith) hp.2
        (((hut p.1).differentiableOn one_ne_zero p.2 hp'.2))]
      exact this)
    (M := C₀ * h)
    (fun x => by
      have := hbar (x, h) ⟨mem_univ _, hh, hhT.le⟩
      simp only [zero_add, hinit x] at this ⊢
      exact this)
  intro x t ht
  exact habs (x, t) ⟨mem_univ _, ht⟩

/-- **Step 1 of Theorem 1.25: `|uₜ| ≤ C₀`.**
Source: as for `viscous_hj_time_translate`.
Under the same hypotheses on `ℝⁿ × (0, T]`, if `s ↦ u(x, s)` is differentiable at `t ∈ (0, T)`
with derivative `d`, then `|d| ≤ C₀`. -/
theorem viscous_hj_time_derivative_bound {n : ℕ} {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ∀ R : ℝ, ∃ L : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, |H x p - H x q| ≤ L * ‖p - q‖)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (huc : ContinuousOn u (Set.univ ×ˢ Icc 0 T))
    (hu_bdd : ∃ C : ℝ, ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, |u p| ≤ C)
    (hu_grad : ∃ G : ℝ, ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      ‖gradient (fun y => u (y, p.2)) p.1‖ ≤ G)
    (hu_eq : ∀ p ∈ Set.univ ×ˢ Ioc (0 : ℝ) T,
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) +
        H p.1 (gradient (fun y => u (y, p.2)) p.1) = 0)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀ : ContDiff ℝ 2 u₀)
    (hu₀_bdd : ∃ C : ℝ, ∀ x, |u₀ x| ≤ C)
    (hu₀_grad : ∃ G : ℝ, ∀ x, ‖gradient u₀ x‖ ≤ G)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin n), u (x, 0) = u₀ x)
    {C₀ : ℝ}
    (hC₀ : ∀ x : EuclideanSpace ℝ (Fin n),
      |H x (gradient u₀ x)| +
        |∑ i : Fin n, fderiv ℝ (fderiv ℝ u₀) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1)| ≤ C₀)
    {x : EuclideanSpace ℝ (Fin n)} {t d : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    (hd : HasDerivAt (fun s => u (x, s)) d t) : |d| ≤ C₀ := by
  have hslope : Tendsto (fun s => |slope (fun r => u (x, r)) t s|) (𝓝[>] t) (𝓝 |d|) :=
    ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono t fun y hy => ne_of_gt hy)).abs
  refine le_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
  have hh : 0 ≤ s - t := by linarith [hs.1]
  have hhT : s - t < T := by linarith [hs.2, ht.1]
  have key := viscous_hj_time_translate hT hε hε1 hH hux hut huc hu_bdd hu_grad hu_eq hu₀
    hu₀_bdd hu₀_grad hinit hC₀ hh hhT x t ⟨ht.1.le, by linarith [hs.2]⟩
  rw [slope_def_field, abs_div, abs_of_pos (by linarith [hs.1] : 0 < s - t),
    div_le_iff₀ (by linarith [hs.1] : 0 < s - t)]
  rw [show t + (s - t) = s by ring] at key
  linarith

end Step1Translate

end PDEBase.Parabolic
