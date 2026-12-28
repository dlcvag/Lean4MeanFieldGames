/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.QuadraticBarrier
import PDEBase.SecondOrderTest
import PDEBase.HamiltonJacobi.StaticViscousRateAux

/-!
# The penalized doubling estimate of Theorem 1.42

Packet `TRAN-STATIC-VISCOUS`, item B, second file.  This is Steps 1 to 5 of the proof of
Theorem 1.42 of H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter1-HJ.tex`, lines 2113 to 2240), for one direction, in a form that uses a viscosity
supersolution only through its test-function inequality.

## Statement (`static_rate_penalized`)

Let `w ∈ C²(ℝⁿ)` be bounded with `‖Dw‖ ≤ G` and `w + H(x, Dw) ≤ ε Δw`, let `v` be continuous,
bounded, and satisfy the supersolution test
`0 ≤ v(y) + H(y, Dφ(y))` for every `C¹` function `φ` such that `v - φ` has a local minimum at `y`.
Let `H` be `L`-Lipschitz in `x` and in `p` for `‖p‖ ≤ G + 1`.  Then for `α > 0` and
`0 < δ ≤ 1/2`, for all `x`,

`w(x) - v(x) ≤ ε n (1/α + δ) + L (G + 1) α + 2 L δ + 2 δ μ(x)`.

## The route (the book's, with the closing of its formal points)

* The penalized function `Φ(x, y) = w(x) - v(y) - |x - y|²/(2α) - δ (μ(x) + μ(y))`
  is continuous and `Φ ≤ C - δ ‖(x, y)‖` since `w`, `-v` are bounded above and `μ(x) ≥ |x| - 1`;
  hence it **attains its maximum** (`Continuous.exists_forall_ge`: this closes the formal "we can
  assume the maximum is attained" of the book).
* Step 1: `x ↦ Φ(x, y₀)` has a maximum at `x₀`, so `Dw(x₀) = (x₀ - y₀)/α + δ ∇μ(x₀)` and, by the
  second-order test `D²(w - Ψ)(x₀)(e, e) ≤ 0` summed over an orthonormal basis,
  `Δw(x₀) ≤ n (1/α + δ)` (`D²μ(e, e) ≤ 1`, so `Δμ ≤ n`, not `1` as printed).
* Step 2: `y ↦ v(y) + Ψ'(y)` has a minimum at `y₀`; the test function is `φ = -Ψ'`.
* Step 3 (the remark after the proof): `|x₀ - y₀| / α ≤ |Dw(x₀)| + δ ≤ G + 1`, so no Lipschitz
  bound for `v` is used.
* Steps 4 and 5: the Lipschitz bounds for `H` and `Φ(x, x) ≤ Φ(x₀, y₀) ≤ w(x₀) - v(y₀)`.
-/

open InnerProductSpace Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

section Core

variable {n : ℕ}

/-- **Steps 1 to 5 of the proof of Theorem 1.42 (one direction, penalized form).**
Source: `chapter1-HJ.tex`, lines 2146 to 2215 (proof of `Rate of convergence for static
problem`); the book works with `u^ε` and the viscosity solution `u` and states the final inequality
after `δ → 0` (see `static_rate_one_sided`).  Differences: no `BUC` or coercivity hypothesis;
`H` Lipschitz on `ℝⁿ × B(0, G + 1)` (the book: `ℝⁿ × B(0, R)` for each `R`), in `x` and `p`
separately; `Δμ ≤ n` (the book writes `Δμ ≤ 1`); the maximum point exists by the coercivity of
the penalization; `|x₀ - y₀|` is bounded by the remark after the book's proof (so no Lipschitz
bound on the viscosity solution is used); the supersolution enters through its test-function
formulation. -/
theorem static_rate_penalized {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {ε α δ L G Cw Cv : ℝ} (hε : 0 < ε) (hα : 0 < α) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hL : 0 ≤ L)
    (hHx : ∀ x y p : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ G + 1 → |H x p - H y p| ≤ L * ‖x - y‖)
    (hHp : ∀ x p q : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ G + 1 → ‖q‖ ≤ G + 1 →
      |H x p - H x q| ≤ L * ‖p - q‖)
    {w v : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ 2 w) (hwb : ∀ x, |w x| ≤ Cw)
    (hwg : ∀ x, ‖gradient w x‖ ≤ G)
    (hweq : ∀ x, w x + H x (gradient w x) ≤
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1))
    (hv : Continuous v) (hvb : ∀ y, |v y| ≤ Cv)
    (hvtest : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → ∀ y,
      IsLocalMin (fun z => v z - φ z) y → 0 ≤ v y + H y (gradient φ y)) :
    ∀ x, w x - v x ≤ ε * n * (1 / α + δ) + L * (G + 1) * α + 2 * L * δ + 2 * δ * rateMu x := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hwg 0)
  -- the penalized function and its maximum
  set Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun z =>
    w z.1 - v z.2 - (1 / (2 * α)) * ‖z.1 - z.2‖ ^ 2 - δ * (rateMu z.1 + rateMu z.2) with hΦ
  have hwc : Continuous w := hw.continuous
  have hmc : Continuous (rateMu (n := n)) := (contDiff_rateMu (k := 0)).continuous
  have hΦc : Continuous Φ := by
    simp only [hΦ]
    fun_prop
  have hΦbdd : ∀ z, Φ z ≤ (Cw + Cv + 2 * δ) - δ * ‖z‖ := by
    intro z
    have h1 := (abs_le.mp (hwb z.1)).2
    have h2 := (abs_le.mp (hvb z.2)).1
    have h3 := norm_sub_one_le_rateMu z.1
    have h4 := norm_sub_one_le_rateMu z.2
    have h5 : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
      rw [Prod.norm_def]
      exact max_le (by linarith [norm_nonneg z.2]) (by linarith [norm_nonneg z.1])
    have h6 : 0 ≤ (1 / (2 * α)) * ‖z.1 - z.2‖ ^ 2 := by positivity
    have h7 := mul_le_mul_of_nonneg_left h5 hδ.le
    have h8 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hδ.le
    simp only [hΦ]
    nlinarith
  have hlim : Tendsto Φ (cocompact _) atBot := by
    have h1 : Tendsto (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => ‖z‖)
        (cocompact _) atTop := tendsto_norm_cocompact_atTop
    have h2 := tendsto_atBot_add_const_left (cocompact _) (Cw + Cv + 2 * δ)
      (tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop hδ))
    exact tendsto_atBot_mono hΦbdd (by simpa [sub_eq_add_neg] using h2)
  obtain ⟨⟨x₀, y₀⟩, hz₀⟩ := hΦc.exists_forall_ge hlim
  have hmax : ∀ x y, Φ (x, y) ≤ Φ (x₀, y₀) := fun x y => hz₀ (x, y)
  -- the constants
  set c₁ : ℝ := 1 / (2 * α) with hc₁
  have h2c₁ : 2 * c₁ = 1 / α := by rw [hc₁]; field_simp
  set p₁ : EuclideanSpace ℝ (Fin n) := (1 / α) • (x₀ - y₀) with hp₁
  -- Step 1: the maximum in `x`
  set Ψ : EuclideanSpace ℝ (Fin n) → ℝ := quadMu y₀ c₁ δ with hΨ
  have hΨc : ContDiff ℝ 2 Ψ := contDiff_quadMu y₀ c₁ δ
  have hxmax : IsLocalMax (fun x => w x - Ψ x) x₀ := by
    refine Eventually.of_forall fun x => ?_
    have e : ∀ x, w x - Ψ x = Φ (x, y₀) + (v y₀ + δ * rateMu y₀) := by
      intro x
      simp only [hΦ, hΨ, quadMu]
      ring
    simp only [e]
    linarith [hmax x y₀]
  have hgd : DifferentiableAt ℝ (fun x => w x - Ψ x) x₀ :=
    (hw.sub hΨc).differentiable (by simp) x₀
  have hfd0 : fderiv ℝ (fun x => w x - Ψ x) x₀ = 0 := hxmax.fderiv_eq_zero
  have hfdwΨ : fderiv ℝ w x₀ = fderiv ℝ Ψ x₀ := by
    have := fderiv_fun_sub (hw.differentiable (by simp) x₀) (hΨc.differentiable (by simp) x₀)
    rw [this] at hfd0
    exact sub_eq_zero.mp hfd0
  have hgradw : gradient w x₀ = p₁ + δ • rateM x₀ := by
    have : gradient w x₀ = gradient Ψ x₀ := by simp [gradient, hfdwΨ]
    rw [this, hΨ, gradient_quadMu, h2c₁]
  -- the second-order test
  have hlap : ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x₀ (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) ≤ n * (1 / α + δ) := by
    have hc2 : ContDiffAt ℝ 2 (fun x => w x - Ψ x) x₀ := (hw.sub hΨc).contDiffAt
    have hn : ∀ i : Fin n, fderiv ℝ (fderiv ℝ w) x₀ (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) ≤ 1 / α + δ := by
      intro i
      have h1 := PDEBase.hessian_apply_self_nonpos_of_isLocalMax hc2 hxmax
        (EuclideanSpace.single i (1 : ℝ))
      rw [PDEBase.fderiv_fderiv_sub_apply' hw hΨc] at h1
      have h2 := fderiv_fderiv_quadMu_le y₀ x₀ (EuclideanSpace.single i (1 : ℝ)) c₁ hδ.le
      have h3 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
      rw [h3] at h2
      have : 2 * c₁ * 1 ^ 2 + δ * 1 ^ 2 = 1 / α + δ := by rw [one_pow, mul_one, mul_one, h2c₁]
      rw [hΨ] at h1
      linarith
    calc ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x₀ (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) ≤ ∑ _i : Fin n, (1 / α + δ) :=
        Finset.sum_le_sum fun i _ => hn i
      _ = n * (1 / α + δ) := by simp; ring
  have hstep1 : w x₀ + H x₀ (gradient w x₀) ≤ ε * n * (1 / α + δ) := by
    have := hweq x₀
    have h2 := mul_le_mul_of_nonneg_left hlap hε.le
    linarith
  -- Step 2: the minimum in `y`
  set Ψ' : EuclideanSpace ℝ (Fin n) → ℝ := quadMu x₀ c₁ δ with hΨ'
  have hΨ'c : ContDiff ℝ 1 (fun y => -Ψ' y) := (contDiff_quadMu x₀ c₁ δ).neg
  have hymin : IsLocalMin (fun z => v z - (-Ψ' z)) y₀ := by
    refine Eventually.of_forall fun y => ?_
    have e : ∀ y, v y - (-Ψ' y) = (w x₀ - δ * rateMu x₀) - Φ (x₀, y) := by
      intro y
      simp only [hΦ, hΨ', quadMu, sub_neg_eq_add]
      rw [norm_sub_rev y x₀]
      ring
    simp only [e]
    linarith [hmax x₀ y]
  have hstep2 := hvtest _ hΨ'c y₀ hymin
  have hgradφ : gradient (fun y => -Ψ' y) y₀ = p₁ - δ • rateM y₀ := by
    have h : ∀ v', fderiv ℝ (fun y => -Ψ' y) y₀ v' =
        ⟪p₁ - δ • rateM y₀, v'⟫ := by
      intro v'
      have hα' : α ≠ 0 := hα.ne'
      rw [hp₁, fderiv_fun_neg, ContinuousLinearMap.neg_apply, hΨ', fderiv_quadMu_apply]
      simp only [inner_sub_left, real_inner_smul_left, rateM, hc₁]
      field_simp
      ring
    exact gradient_eq_of_forall h
  -- Step 3 and 4: the bounds
  have hm0 := norm_rateM_le x₀
  have hm1 := norm_rateM_le y₀
  have hp₁n : ‖p₁‖ ≤ G + δ := by
    have h1 : p₁ = gradient w x₀ - δ • rateM x₀ := by
      rw [hgradw]; abel
    rw [h1]
    calc ‖gradient w x₀ - δ • rateM x₀‖ ≤ ‖gradient w x₀‖ + ‖δ • rateM x₀‖ := norm_sub_le _ _
      _ ≤ G + δ := by
        rw [norm_smul δ (rateM x₀), Real.norm_eq_abs, abs_of_pos hδ]
        nlinarith [hwg x₀]
  have hxy : ‖x₀ - y₀‖ ≤ α * (G + 1) := by
    have h1 : ‖p₁‖ = (1 / α) * ‖x₀ - y₀‖ := by
      rw [hp₁, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h2 : ‖x₀ - y₀‖ = α * ‖p₁‖ := by rw [h1]; field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left (by linarith) hα.le
  obtain ⟨qh, hqh⟩ : ∃ qh : EuclideanSpace ℝ (Fin n), qh = gradient w x₀ := ⟨_, rfl⟩
  obtain ⟨ph, hph⟩ : ∃ ph : EuclideanSpace ℝ (Fin n), ph = p₁ - δ • rateM y₀ := ⟨_, rfl⟩
  rw [← hqh] at hgradw hstep1
  have hphn : ‖ph‖ ≤ G + 1 := by
    rw [hph]
    calc ‖p₁ - δ • rateM y₀‖ ≤ ‖p₁‖ + ‖δ • rateM y₀‖ := norm_sub_le _ _
      _ ≤ G + 1 := by
        rw [norm_smul δ (rateM y₀), Real.norm_eq_abs, abs_of_pos hδ]
        nlinarith
  have hqhn : ‖qh‖ ≤ G + 1 := by
    rw [hqh]
    exact (hwg x₀).trans (by linarith)
  have hpq : ‖ph - qh‖ ≤ 2 * δ := by
    have h1 : ph - qh = -(δ • rateM y₀) - δ • rateM x₀ := by
      rw [hph, hgradw]
      abel
    rw [h1]
    calc ‖-(δ • rateM y₀) - δ • rateM x₀‖ ≤ ‖-(δ • rateM y₀)‖ + ‖δ • rateM x₀‖ := norm_sub_le _ _
      _ ≤ 2 * δ := by
        rw [norm_neg, norm_smul δ (rateM y₀), norm_smul δ (rateM x₀), Real.norm_eq_abs,
          abs_of_pos hδ]
        nlinarith
  have hH1 := hHx y₀ x₀ ph hphn
  have hH2 := hHp x₀ ph qh hphn hqhn
  have hH1' : |H y₀ ph - H x₀ ph| ≤ L * (α * (G + 1)) := by
    refine hH1.trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [norm_sub_rev]
    exact hxy
  have hH2' : |H x₀ ph - H x₀ qh| ≤ L * (2 * δ) :=
    hH2.trans (mul_le_mul_of_nonneg_left hpq hL)
  have hH12 : H y₀ ph - H x₀ qh ≤ L * (α * (G + 1)) + L * (2 * δ) := by
    have a1 := le_abs_self (H y₀ ph - H x₀ ph)
    have a2 := le_abs_self (H x₀ ph - H x₀ qh)
    linarith
  -- Step 5
  have hgradφ' : gradient (fun y => -Ψ' y) y₀ = ph := by rw [hgradφ, hph]
  rw [hgradφ'] at hstep2
  intro x
  have hch1 : Φ (x, x) ≤ Φ (x₀, y₀) := hmax x x
  have hch2 : Φ (x₀, y₀) ≤ w x₀ - v y₀ := by
    simp only [hΦ]
    have h1 : 0 ≤ (1 / (2 * α)) * ‖x₀ - y₀‖ ^ 2 := by positivity
    have h2 := rateMu_nonneg x₀
    have h3 := rateMu_nonneg y₀
    nlinarith
  have hΦxx : Φ (x, x) = w x - v x - 2 * δ * rateMu x := by
    simp only [hΦ, sub_self, norm_zero]
    ring
  linarith

end Core

end PDEBase.HamiltonJacobi

end
