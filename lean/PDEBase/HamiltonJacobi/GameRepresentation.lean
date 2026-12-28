/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.IsaacsEquation

/-!
# Solutions of Hamilton–Jacobi equations as lower values of differential games

Section 3.2 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter3-HJ.tex`): a Hamiltonian that is Lipschitz, but not necessarily convex, is written as a
max–min of affine functions (Lemma 3.10, `lipschitz_hamiltonian_eq_max_min`), and a solution of the
Hamilton–Jacobi equation is then the lower value of a differential game.

## Main declarations

* `PDEBase.HamiltonJacobi.terminalViscositySolution_eq_lowerGameValue`: **Theorem 3.11**, for the
  terminal value problem.
* `PDEBase.HamiltonJacobi.exists_measurable_ball_control_iff`: **Remark 3.12**, the controls of
  player I are the measurable maps of norm at most `R`.
* `PDEBase.HamiltonJacobi.viscositySolution_eq_lowerGameValue`: **Theorem 3.13**, for the initial
  value problem, through time reversal.

## The step the book leaves out

Lemma 3.10 gives `H⁻(x, p) = H(x, p)` only for `‖p‖ ≤ R`, where `H⁻` is the lower Hamiltonian of
the game, and the two differ for larger `p`. The book concludes from Theorem 3.4 (i) as if they
were equal. Here, as the solution `u` is `R`-Lipschitz in `x`, the space gradient of a test function
touching `u` at a point has norm at most `R`
(`norm_le_of_isLocalMax_sub`, `norm_le_of_isLocalMin_sub`), so `u` is a viscosity solution of the
equation with `H⁻` in place of `H`; it is bounded, uniformly continuous and has the right terminal
value, so `lowerGameValue_unique` identifies it with the lower value.

## What is weakened, on purpose

The book also assumes that `H` is coercive and takes `u` to be the unique viscosity solution, which
is Lipschitz by Chapter 1, with `R` a bound for its gradient. Coercivity is used only for that
Lipschitz bound. Here `u` and its Lipschitz constant `R` in `x` are hypotheses, so coercivity is
not needed, and the theorems apply wherever the library proves a bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Metric PDEBase.Control
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Gradients of test functions touching a Lipschitz function -/

private lemma neg_mul_norm_le_of_isLocalMax_sub {n : ℕ} {R : ℝ} {u ψ : E n → ℝ} {x₀ : E n}
    {L : E n →L[ℝ] ℝ} (hu : ∀ y z, |u y - u z| ≤ R * ‖y - z‖) (hψ : HasFDerivAt ψ L x₀)
    (hmax : IsLocalMax (fun y => u y - ψ y) x₀) (v : E n) : -(R * ‖v‖) ≤ L v := by
  have hd : HasDerivAt (fun s : ℝ => ψ (x₀ + s • v)) (L v) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => x₀ + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
    have h2 : HasFDerivAt ψ L (x₀ + (0 : ℝ) • v) := by simpa using hψ
    exact h2.comp_hasDerivAt 0 h1
  have hslope := hd.tendsto_slope_zero_right
  have hc : Tendsto (fun s : ℝ => x₀ + s • v) (𝓝 0) (𝓝 x₀) := by
    have : Continuous (fun s : ℝ => x₀ + s • v) := by fun_prop
    simpa using this.tendsto 0
  have hmax' : ∀ᶠ y in 𝓝 x₀, u y - ψ y ≤ u x₀ - ψ x₀ := hmax
  have hev0 : ∀ᶠ s in 𝓝 (0 : ℝ), u (x₀ + s • v) - ψ (x₀ + s • v) ≤ u x₀ - ψ x₀ :=
    hc.eventually hmax'
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      -(R * ‖v‖) ≤ s⁻¹ • (ψ (x₀ + (0 + s) • v) - ψ (x₀ + (0 : ℝ) • v)) := by
    filter_upwards [nhdsWithin_le_nhds hev0, self_mem_nhdsWithin] with s hs hspos
    have hspos' : 0 < s := hspos
    have h1 := hu (x₀ + s • v) x₀
    have hn : ‖x₀ + s • v - x₀‖ = s * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hspos']
    rw [hn] at h1
    have h2 := (abs_le.mp h1).1
    have h3 : -(R * (s * ‖v‖)) ≤ ψ (x₀ + s • v) - ψ x₀ := by linarith
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    have : -(R * ‖v‖) = s⁻¹ * (-(R * (s * ‖v‖))) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hspos'.le)
  have hlim : Tendsto (fun s : ℝ => s⁻¹ • (ψ (x₀ + (0 + s) • v) - ψ (x₀ + (0 : ℝ) • v)))
      (𝓝[>] 0) (𝓝 (L v)) := hslope
  exact ge_of_tendsto hlim hev

private lemma norm_le_of_isLocalMax_sub {n : ℕ} {R : ℝ} (hR : 0 ≤ R) {u ψ : E n → ℝ}
    {x₀ : E n} {L : E n →L[ℝ] ℝ} (hu : ∀ y z, |u y - u z| ≤ R * ‖y - z‖)
    (hψ : HasFDerivAt ψ L x₀) (hmax : IsLocalMax (fun y => u y - ψ y) x₀) : ‖L‖ ≤ R := by
  refine L.opNorm_le_bound hR fun v => ?_
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨by linarith [neg_mul_norm_le_of_isLocalMax_sub hu hψ hmax v], ?_⟩
  have := neg_mul_norm_le_of_isLocalMax_sub hu hψ hmax (-v)
  rw [norm_neg, map_neg] at this
  linarith

private lemma norm_le_of_isLocalMin_sub {n : ℕ} {R : ℝ} (hR : 0 ≤ R) {u ψ : E n → ℝ}
    {x₀ : E n} {L : E n →L[ℝ] ℝ} (hu : ∀ y z, |u y - u z| ≤ R * ‖y - z‖)
    (hψ : HasFDerivAt ψ L x₀) (hmin : IsLocalMin (fun y => u y - ψ y) x₀) : ‖L‖ ≤ R := by
  have hu' : ∀ y z, |(-u) y - (-u) z| ≤ R * ‖y - z‖ := fun y z => by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
    exact hu y z
  have e : (fun y => (-u) y - (-ψ) y) = -(fun y => u y - ψ y) := by
    funext y
    simp only [Pi.neg_apply]
    ring
  have hmax : IsLocalMax (fun y => (-u) y - (-ψ) y) x₀ := by
    rw [e]
    exact hmin.neg
  have := norm_le_of_isLocalMax_sub hR hu' hψ.neg hmax
  rwa [norm_neg] at this

private lemma hasFDerivAt_slice {n : ℕ} {φ : ℝ × E n → ℝ} (hφ : ContDiff ℝ 1 φ) (t₀ : ℝ)
    (x₀ : E n) :
    HasFDerivAt (fun x => φ (t₀, x))
      ((fderiv ℝ φ (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (E n))) x₀ :=
  ((hφ.differentiable one_ne_zero (t₀, x₀)).hasFDerivAt).comp x₀ (hasFDerivAt_prodMk_right t₀ x₀)

private lemma tendsto_slice {n : ℕ} (t₀ : ℝ) (x₀ : E n) :
    Tendsto (fun x : E n => (t₀, x)) (𝓝 x₀) (𝓝 (t₀, x₀)) :=
  (continuous_const.prodMk continuous_id).tendsto x₀

/-- If `u(t₀, ·)` is `R`-Lipschitz and a `C¹` test function `φ` touches `u` from above at
`(t₀, x₀)` (a local maximum of `u - φ`), then the space gradient of `φ` there has norm at most
`R`. This is the step that lets the Hamiltonian be replaced by the lower Isaacs Hamiltonian. -/
theorem norm_spaceGradient_le_of_isLocalMax {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {u φ : ℝ × E n → ℝ} (hφ : ContDiff ℝ 1 φ) {t₀ : ℝ} {x₀ : E n}
    (hu : ∀ y z, |u (t₀, y) - u (t₀, z)| ≤ R * ‖y - z‖)
    (hmax : IsLocalMax (fun p => u p - φ p) (t₀, x₀)) :
    ‖(fderiv ℝ φ (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (E n))‖ ≤ R :=
  norm_le_of_isLocalMax_sub hR (u := fun y => u (t₀, y)) hu (hasFDerivAt_slice hφ t₀ x₀)
    (by
      have h : ∀ᶠ p in 𝓝 (t₀, x₀), u p - φ p ≤ u (t₀, x₀) - φ (t₀, x₀) := hmax
      exact (tendsto_slice t₀ x₀).eventually h)

/-- The same bound when `φ` touches `u` from below (a local minimum of `u - φ`). -/
theorem norm_spaceGradient_le_of_isLocalMin {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {u φ : ℝ × E n → ℝ} (hφ : ContDiff ℝ 1 φ) {t₀ : ℝ} {x₀ : E n}
    (hu : ∀ y z, |u (t₀, y) - u (t₀, z)| ≤ R * ‖y - z‖)
    (hmin : IsLocalMin (fun p => u p - φ p) (t₀, x₀)) :
    ‖(fderiv ℝ φ (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (E n))‖ ≤ R :=
  norm_le_of_isLocalMin_sub hR (u := fun y => u (t₀, y)) hu (hasFDerivAt_slice hφ t₀ x₀)
    (by
      have h : ∀ᶠ p in 𝓝 (t₀, x₀), u (t₀, x₀) - φ (t₀, x₀) ≤ u p - φ p := hmin
      exact (tendsto_slice t₀ x₀).eventually h)

/-! ### The game with `f = C b` and `h = H(x, a) - C a · b` -/

/-- Lemma 3.10 in the form needed here: for `‖q‖ ≤ R`, the lower Isaacs Hamiltonian of the game
`f(x, a, b) = C b`, `h(x, a, b) = H(x, a) - C ⟪a, b⟫` on `A = closedBall 0 R`,
`B = closedBall 0 1` equals `H(x, q)`. -/
private lemma lowerIsaacs_eq_of_norm_le {n : ℕ} {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    {H : E n → E n → ℝ} (hLip : ∀ x p q, |H x p - H x q| ≤ C * ‖p - q‖) (x q : E n)
    (hq : ‖q‖ ≤ R) :
    lowerIsaacsHamiltonian (A := closedBall (0 : E n) R) (B := closedBall (0 : E n) 1)
      (fun _ _ b => C • (b : E n)) (fun x a b => H x a - C * inner ℝ (a : E n) (b : E n)) x q =
      H x q := by
  rw [lipschitz_hamiltonian_eq_max_min hC hR hLip x (mem_closedBall_zero_iff.mpr hq)]
  unfold lowerIsaacsHamiltonian
  refine iSup_congr fun a => iInf_congr fun b => ?_
  simp only [real_inner_smul_left, inner_sub_left]
  rw [real_inner_comm (b : E n) q]
  ring

/-- The data of the game of Theorem 3.11 satisfy the hypotheses of Section 3.1 with the constant
`C (1 + 2 R)`: `‖f‖ ≤ C`, `|h| ≤ C + 2 C R` on the ball, and both are Lipschitz in `x` with
constant `C`. -/
private lemma isGameData_lipschitz {n : ℕ} {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    {H : E n → E n → ℝ} (hH0 : ∀ x, |H x 0| ≤ C)
    (hHLip : ∀ x y p q, |H x p - H y q| ≤ C * (‖x - y‖ + ‖p - q‖))
    {g : E n → ℝ} (hg_bdd : ∀ x, |g x| ≤ C) (hg_lip : ∀ x y, |g x - g y| ≤ C * ‖x - y‖) :
    IsGameData (A := closedBall (0 : E n) R) (B := closedBall (0 : E n) 1)
      (fun _ _ b => C • (b : E n)) (fun x a b => H x a - C * inner ℝ (a : E n) (b : E n)) g
      (C * (1 + 2 * R)) := by
  have hK : C ≤ C * (1 + 2 * R) := by nlinarith [mul_nonneg hC hR]
  have hK0 : 0 ≤ C * (1 + 2 * R) := le_trans hC hK
  have hHc : Continuous (fun q : E n × E n => H q.1 q.2) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (2 * C)) fun q q' => ?_).continuous
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), Prod.dist_eq]
    have h1 := hHLip q.1 q'.1 q.2 q'.2
    have a := le_max_left (dist q.1 q'.1) (dist q.2 q'.2)
    have b := le_max_right (dist q.1 q'.1) (dist q.2 q'.2)
    simp only [dist_eq_norm] at a b ⊢
    nlinarith [mul_le_mul_of_nonneg_left a hC, mul_le_mul_of_nonneg_left b hC]
  refine ⟨hK0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Continuous fun p : E n × (closedBall (0 : E n) R × closedBall (0 : E n) 1) =>
      C • (p.2.2 : E n)
    exact (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).const_smul C
  · intro x a b
    show ‖C • (b : E n)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
    have : ‖(b : E n)‖ ≤ 1 := mem_closedBall_zero_iff.mp b.2
    nlinarith
  · intro x₁ x₂ a b
    show ‖C • (b : E n) - C • (b : E n)‖ ≤ _
    rw [sub_self, norm_zero]
    positivity
  · show Continuous fun p : E n × (closedBall (0 : E n) R × closedBall (0 : E n) 1) =>
      H p.1 (p.2.1 : E n) - C * inner ℝ (p.2.1 : E n) (p.2.2 : E n)
    have ha : Continuous fun p : E n × (closedBall (0 : E n) R × closedBall (0 : E n) 1) =>
        (p.2.1 : E n) := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have hb : Continuous fun p : E n × (closedBall (0 : E n) R × closedBall (0 : E n) 1) =>
        (p.2.2 : E n) := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    exact (hHc.comp (continuous_fst.prodMk ha)).sub (continuous_const.mul (ha.inner hb))
  · intro x a b
    show |H x (a : E n) - C * inner ℝ (a : E n) (b : E n)| ≤ _
    have haR : ‖(a : E n)‖ ≤ R := mem_closedBall_zero_iff.mp a.2
    have hb1 : ‖(b : E n)‖ ≤ 1 := mem_closedBall_zero_iff.mp b.2
    have h1 := hHLip x x (a : E n) 0
    rw [sub_self, norm_zero, zero_add, sub_zero] at h1
    have h2 : |H x (a : E n)| ≤ |H x 0| + |H x (a : E n) - H x 0| := by
      have := abs_sub_abs_le_abs_sub (H x (a : E n)) (H x 0)
      linarith [abs_nonneg (H x 0)]
    have h3 : |inner ℝ (a : E n) (b : E n)| ≤ R := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      nlinarith [norm_nonneg (a : E n), norm_nonneg (b : E n)]
    have h4 : |C * inner ℝ (a : E n) (b : E n)| ≤ C * R := by
      rw [abs_mul, abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_left h3 hC
    have h5 := abs_sub (H x (a : E n)) (C * inner ℝ (a : E n) (b : E n))
    nlinarith [hH0 x, mul_le_mul_of_nonneg_left haR hC]
  · intro x₁ x₂ a b
    show |(H x₁ (a : E n) - C * inner ℝ (a : E n) (b : E n)) -
      (H x₂ (a : E n) - C * inner ℝ (a : E n) (b : E n))| ≤ _
    have h1 := hHLip x₁ x₂ (a : E n) (a : E n)
    rw [sub_self, norm_zero, add_zero] at h1
    have e : (H x₁ (a : E n) - C * inner ℝ (a : E n) (b : E n)) -
        (H x₂ (a : E n) - C * inner ℝ (a : E n) (b : E n)) =
        H x₁ (a : E n) - H x₂ (a : E n) := by ring
    rw [e]
    refine h1.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  · exact fun x => (hg_bdd x).trans hK
  · exact fun x y => (hg_lip x y).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))

/-! ### Theorem 3.11 -/

/-- **Theorem 3.11** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter3-HJ.tex`, statement lines 572–589, proof lines 591–599): a Lipschitz solution of a
terminal value problem with a Lipschitz, possibly nonconvex, Hamiltonian is the lower value of a
differential game.

Let `H` satisfy `|H(x, 0)| ≤ C` and `|H(x, p) - H(y, q)| ≤ C (‖x - y‖ + ‖p - q‖)`, and let `g` be
bounded by `C` and `C`-Lipschitz. Let `u` be bounded, uniformly continuous on `[0, T] × ℝⁿ`, a
viscosity solution in the sense of Definition 3.1 (`IsTerminalViscositySolution`) of
`u_t + H(x, Du) = 0` in `(0, T) × ℝⁿ` with `u(T, ·) = g`, and `R`-Lipschitz in `x` at each time of
`(0, T)`. Then `u` is the lower value (`lowerGameValue`) of the game with
`A = closedBall 0 R`, `B = closedBall 0 1`, `f(x, a, b) = C b` and
`h(x, a, b) = H(x, a) - C ⟪a, b⟫`, at every `(t, x)` with `0 ≤ t ≤ T`; the book states it for
`0 < t < T`. The trajectory of the game solves `y' = C β[a]` and the payoff is
`∫_t^T (H(y(s), a(s)) - C a(s) · β[a](s)) ds + g(y(T))`, which is the displayed formula of the book.

The game of Section 3.1 requires its constant to bound `f`, `h` and `g` and to be a Lipschitz
constant of each in `x`. It is `C (1 + 2 R)` here, not the `C` of the Hamiltonian: `‖f‖ ≤ C`,
`|h| ≤ |H(x, a)| + C |⟪a, b⟫| ≤ C + C R + C R`, and `g` is bounded by `C`.

Differences from the book, all on purpose. Coercivity of `H` is not assumed: it serves only to make
the solution Lipschitz, and here `u` and `R` are hypotheses. And the book applies Theorem 3.4 (i)
as if the lower Hamiltonian of the game were `H`, while Lemma 3.10 gives that only for `‖p‖ ≤ R`:
here `u` is shown to solve the equation with the lower Hamiltonian, since a test function touching
an `R`-Lipschitz function has space gradient of norm at most `R`
(`norm_spaceGradient_le_of_isLocalMax`, `norm_spaceGradient_le_of_isLocalMin`), and the uniqueness
in Theorem 3.4 (i) (`lowerGameValue_unique`) identifies `u` with the lower value. -/
theorem terminalViscositySolution_eq_lowerGameValue {n : ℕ} {C R T : ℝ} (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hT : 0 < T) {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
        (hH0 : ∀ x, |H x 0| ≤ C)
    (hHLip : ∀ x y p q, |H x p - H y q| ≤ C * (‖x - y‖ + ‖p - q‖))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_bdd : ∀ x, |g x| ≤ C)
        (hg_lip : ∀ x y, |g x - g y| ≤ C * ‖x - y‖)
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
        (hu_bdd : Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sol : IsTerminalViscositySolution (Set.Ioo 0 T)
      (fun _ x p => H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p)) u)
    (hu_term : ∀ x, u (T, x) = g x)
    (hu_lip : ∀ t ∈ Set.Ioo 0 T, ∀ x y, |u (t, x) - u (t, y)| ≤ R * ‖x - y‖) :
    ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) = lowerGameValue (A := closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
          (B := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (fun _ _ b => C • (b : EuclideanSpace ℝ (Fin n)))
            (fun x a b
            => H x a - C * inner ℝ (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)))
        g T t x := by
  have : CompactSpace (closedBall (0 : E n) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace (closedBall (0 : E n) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : Nonempty (closedBall (0 : E n) R) := ⟨⟨0, mem_closedBall_self hR⟩⟩
  have : Nonempty (closedBall (0 : E n) 1) := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  have hdata := isGameData_lipschitz hC hR hH0 hHLip hg_bdd hg_lip
  have hpLip : ∀ x p q, |H x p - H x q| ≤ C * ‖p - q‖ := fun x p q => by
    simpa using hHLip x x p q
  have hnorm : ∀ p : E n →L[ℝ] ℝ, ‖p‖ ≤ R →
      ‖(InnerProductSpace.toDual ℝ (E n)).symm p‖ ≤ R := fun p hp => by
    rwa [LinearIsometryEquiv.norm_map]
  have hsol : IsTerminalViscositySolution (Set.Ioo 0 T)
      (fun _ x p => lowerIsaacsHamiltonian (A := closedBall (0 : E n) R)
        (B := closedBall (0 : E n) 1) (fun _ _ b => C • (b : E n))
        (fun x a b => H x a - C * inner ℝ (a : E n) (b : E n)) x
        ((InnerProductSpace.toDual ℝ (E n)).symm p)) u := by
    constructor
    · intro φ hφ t₀ ht₀ x₀ hmax
      have hgrad := norm_spaceGradient_le_of_isLocalMax hR hφ (hu_lip t₀ ht₀) hmax
      have h0 := hu_sol.1 φ hφ t₀ ht₀ x₀ hmax
      beta_reduce at h0 ⊢
      rwa [lowerIsaacs_eq_of_norm_le hC hR hpLip _ _ (hnorm _ hgrad)]
    · intro φ hφ t₀ ht₀ x₀ hmin
      have hgrad := norm_spaceGradient_le_of_isLocalMin hR hφ (hu_lip t₀ ht₀) hmin
      have h0 := hu_sol.2 φ hφ t₀ ht₀ x₀ hmin
      beta_reduce at h0 ⊢
      rwa [lowerIsaacs_eq_of_norm_le hC hR hpLip _ _ (hnorm _ hgrad)]
  have key := lowerGameValue_unique hdata hT hu_bdd hu_uc hsol hu_term
  exact fun t ht x => key (t, x) ⟨ht, trivial⟩

/-! ### Remark 3.12 -/

/-- **Remark 3.12** (`chapter3-HJ.tex`, lines 601–603): in the game of Theorem 3.11, whose control
set for player I is `A = closedBall 0 R`, the controls of player I on `[t, T]` are exactly the
measurable maps with values of norm at most `R`. The game takes controls `ℝ → A` that are
measurable (`lowerGameValue`); such a map is a measurable `a : ℝ → ℝⁿ` with `‖a s‖ ≤ R` for every
`s`, and conversely. The book speaks of the essentially bounded maps `[t, T] → ℝⁿ` with
`‖a‖_{L^∞} ≤ R`, that is, bounded by `R` almost everywhere: they are the same up to the
modification on a null set of the value of a control, which `gamePayoff_congr_ae` shows to change
nothing. -/
theorem exists_measurable_ball_control_iff {n : ℕ} {R : ℝ} {a : ℝ → EuclideanSpace ℝ (Fin n)} :
    (∃ α : ℝ → closedBall (0 : EuclideanSpace ℝ (Fin n)) R, Measurable α ∧ ∀ s,
        (α s : EuclideanSpace ℝ (Fin n)) = a s) ↔
      Measurable a ∧ ∀ s, ‖a s‖ ≤ R := by
  constructor
  · rintro ⟨α, hα, hαa⟩
    have : a = fun s => (α s : E n) := funext fun s => (hαa s).symm
    refine ⟨?_, fun s => ?_⟩
    · rw [this]
      exact measurable_subtype_coe.comp hα
    · rw [← hαa s]
      exact mem_closedBall_zero_iff.mp (α s).2
  · rintro ⟨ha, hR⟩
    exact ⟨fun s => ⟨a s, mem_closedBall_zero_iff.mpr (hR s)⟩, ha.subtype_mk, fun s => rfl⟩

/-! ### Theorem 3.13 -/

/-- **Theorem 3.13** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter3-HJ.tex`, statement lines 632–650, proof lines 654–672): the initial value problem.

Let `H` satisfy `|H(x, 0)| ≤ C` and `|H(x, p) - H(y, q)| ≤ C (‖x - y‖ + ‖p - q‖)`, and let `u₀` be
bounded by `C` and `C`-Lipschitz. Let `u` be bounded, uniformly continuous on `[0, T] × ℝⁿ`, a
viscosity solution in the library's sense for initial value problems (`IsViscositySolution`) of
`u_t + H(x, Du) = 0` in `(0, T) × ℝⁿ` with `u(0, ·) = u₀`, and `R`-Lipschitz in `x` at each time of
`(0, T)`. Then, for `0 ≤ t ≤ T`, `u(t, x)` is the lower value, at time `T - t`, of the game of
Theorem 3.11 for `f(x, a, b) = C b` and `h(x, a, b) = -H(x, a) - C ⟪a, b⟫`, with terminal payoff
`u₀`. The book states it for `0 < t < T`. As there, the proof is Theorem 3.11 for
`v(t, x) = u(T - t, x)` and `K = -H`, through the time reversal of `TerminalViscosity.lean`
(`isTerminalViscositySolution_iff_timeReverse`). The constant of the game is `C (1 + 2 R)`, and the
differences from the book are those of Theorem 3.11 (`terminalViscositySolution_eq_lowerGameValue`):
no coercivity, and `u` with its Lipschitz constant `R` are hypotheses. -/
theorem viscositySolution_eq_lowerGameValue {n : ℕ} {C R T : ℝ} (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hT : 0 < T) {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
        (hH0 : ∀ x, |H x 0| ≤ C)
    (hHLip : ∀ x y p q, |H x p - H y q| ≤ C * (‖x - y‖ + ‖p - q‖))
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_bdd : ∀ x, |u₀ x| ≤ C)
        (hu₀_lip : ∀ x y, |u₀ x - u₀ y| ≤ C * ‖x - y‖)
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
        (hu_bdd : Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sol : IsViscositySolution (Set.Ioo 0 T)
      (fun _ x p => H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p)) u)
    (hu_init : ∀ x, u (0, x) = u₀ x)
    (hu_lip : ∀ t ∈ Set.Ioo 0 T, ∀ x y, |u (t, x) - u (t, y)| ≤ R * ‖x - y‖) :
    ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (t, x) = lowerGameValue (A := closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
          (B := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (fun _ _ b => C • (b : EuclideanSpace ℝ (Fin n)))
            (fun x a b
            => -H x a - C * inner ℝ (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)))
        u₀ T (T - t) x := by
  set v : ℝ × E n → ℝ := fun z => u (T - z.1, z.2) with hv
  have hmaps : MapsTo (fun z : ℝ × E n => (T - z.1, z.2))
      (Set.Icc 0 T ×ˢ Set.univ) (Set.Icc 0 T ×ˢ Set.univ) := by
    rintro ⟨t, x⟩ ⟨⟨ht0, htT⟩, _⟩
    exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, trivial⟩
  have hv_bdd : Bornology.IsBounded (v '' (Set.Icc 0 T ×ˢ Set.univ)) :=
    hu_bdd.subset (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, hmaps hz, rfl⟩)
  have hv_uc : UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ) :=
    hu_uc.comp ((uniformContinuous_const.sub uniformContinuous_fst).prodMk
      uniformContinuous_snd).uniformContinuousOn hmaps
  have e : (fun z : ℝ × E n => v (T - z.1, z.2)) = u := by
    funext z
    simp [hv]
  have hv_sol : IsTerminalViscositySolution (Set.Ioo 0 T)
      (fun _ x p => -H x ((InnerProductSpace.toDual ℝ (E n)).symm p)) v := by
    refine (isTerminalViscositySolution_iff_timeReverse (T := T)
      (fun _ x p => -H x ((InnerProductSpace.toDual ℝ (E n)).symm p)) v).mpr ?_
    simpa only [e, neg_neg] using hu_sol
  have hv_term : ∀ x, v (T, x) = u₀ x := fun x => by simp [hv, hu_init]
  have hv_lip : ∀ t ∈ Set.Ioo 0 T, ∀ x y, |v (t, x) - v (t, y)| ≤ R * ‖x - y‖ :=
    fun t ht x y => hu_lip (T - t) (by
      simp only [Set.mem_Ioo] at ht ⊢
      constructor <;> linarith) x y
  have hK0 : ∀ x, |(-H x 0)| ≤ C := fun x => by rw [abs_neg]; exact hH0 x
  have hKLip : ∀ x y p q, |(-H x p) - (-H y q)| ≤ C * (‖x - y‖ + ‖p - q‖) := fun x y p q => by
    rw [neg_sub_neg, abs_sub_comm]
    exact hHLip x y p q
  have key := terminalViscositySolution_eq_lowerGameValue (H := fun x p => -H x p) hC hR hT hK0
    hKLip hu₀_bdd hu₀_lip hv_bdd hv_uc hv_sol hv_term hv_lip
  intro t ht x
  have h1 := key (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x
  have h2 : v (T - t, x) = u (t, x) := by simp [hv]
  rw [← h2]
  exact h1

end PDEBase.HamiltonJacobi

end
