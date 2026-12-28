/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.WholeSpaceComparison
import PDEBase.Parabolic.ViscousHJLocalForcing
import PDEBase.Parabolic.ViscousHJLocalSpace
import PDEBase.Parabolic.ViscousHJLocal
import PDEBase.Parabolic.ViscousHJLocalLambda

/-!
# Viscous Hamilton–Jacobi with a zeroth-order term: uniqueness and well-posedness

Second file of two (see `ViscousHJLocalLambda`).  Uniqueness for `u_t + λ u + H(x, Du) = ε Δu`,
`λ ≥ 0`, from `whole_space_maximum_principle_zeroth_order` (the private helper lemmas of
`WholeSpaceComparison` are repeated here, since that file may not be edited), the solutions
started at a time `t₀`, and local well-posedness.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators BoundedContinuousFunction

noncomputable section

namespace PDEBase.Parabolic

section UniqueLam

variable {n : ℕ} {ε lam : ℝ} {u₀ : Eucl n → ℝ} {H : Eucl n → Eucl n → ℝ}
  {A0 A1 A2 C0 C1 C2 τ : ℝ}

theorem lam_fderiv_fderiv_sub_apply' {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x ξ η : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun z => f z - g z)) x ξ η =
      fderiv ℝ (fderiv ℝ f) x ξ η - fderiv ℝ (fderiv ℝ g) x ξ η := by
  have hfd1 : fderiv ℝ (fun z => f z - g z) = fun z => fderiv ℝ f z - fderiv ℝ g z := by
    ext z v
    rw [fderiv_fun_sub (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  have df2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.contDiffAt.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have dg2 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.contDiffAt.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have h2 : HasFDerivAt (fun z => fderiv ℝ f z - fderiv ℝ g z)
      (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x) x :=
    df2.hasFDerivAt.sub dg2.hasFDerivAt
  rw [hfd1, h2.fderiv]
  rfl

theorem lam_inner_gradient_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) : ⟪gradient f x, v⟫ = fderiv ℝ f x v := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

/-- A vector `c` of norm at most `max L 0` with `⟪P - Q, c⟫ = d`, when `|d| ≤ L ‖P - Q‖`. -/
theorem lam_exists_drift_vector {n : ℕ} (P Q : EuclideanSpace ℝ (Fin n)) (d L : ℝ)
    (hd : |d| ≤ L * ‖P - Q‖) :
    ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ ≤ max L 0 ∧ ⟪P - Q, c⟫ = d := by
  by_cases hPQ : P = Q
  · subst hPQ
    refine ⟨0, by simp, ?_⟩
    have : |d| ≤ 0 := by simpa using hd
    simpa using (abs_nonpos_iff.mp this).symm
  · have hn : 0 < ‖P - Q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hPQ)
    refine ⟨(d / ‖P - Q‖ ^ 2) • (P - Q), ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ ‖P - Q‖ ^ 2)]
      have : |d| / ‖P - Q‖ ^ 2 * ‖P - Q‖ = |d| / ‖P - Q‖ := by field_simp
      rw [this, div_le_iff₀ hn]
      exact hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn.le)
    · rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp

/-- The operator `wₜ - ε Δw + c · Dw` is additive on differences. -/
theorem lam_operator_sub {n : ℕ} {T : ℝ} {ε : ℝ}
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
      lam_fderiv_fderiv_sub_apply' (hux p.2 ht) (hvx p.2 ht) p.1 _ _
  rw [hderiv, hsum, hf1, sub_apply]
  ring


/-- **Comparison for `wₜ + λ w + H(x, Dw) = ε Δw`, `λ ≥ 0`**: the analogue of
`viscous_hj_comparison` with a nonnegative zeroth-order term, by
`whole_space_maximum_principle_zeroth_order`.  If `u` is a subsolution, `v` a supersolution and
`u(·, 0) - v(·, 0) ≤ M`, then `u - v ≤ max M 0`. -/
theorem viscous_hj_comparison_lam {T : ℝ} (hT : 0 < T) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam)
    {H : Eucl n → Eucl n → ℝ}
    (hH : ∀ R : ℝ, ∃ L : ℝ, ∀ x : Eucl n, ∀ p ∈ closedBall (0 : Eucl n) R,
      ∀ q ∈ closedBall (0 : Eucl n) R, |H x p - H x q| ≤ L * ‖p - q‖)
    {u v : Eucl n × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : Eucl n, ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (huc : ContinuousOn u (univ ×ˢ Icc 0 T))
    (hvx : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => v (x, t)))
    (hvt : ∀ x : Eucl n, ContDiffOn ℝ 1 (fun t => v (x, t)) (Ioc 0 T))
    (hvc : ContinuousOn v (univ ×ˢ Icc 0 T))
    (hu_bdd : ∃ C : ℝ, ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, |u p| ≤ C)
    (hv_bdd : ∃ C : ℝ, ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, |v p| ≤ C)
    (hu_grad : ∃ G : ℝ, ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T,
      ‖gradient (fun y => u (y, p.2)) p.1‖ ≤ G)
    (hv_grad : ∃ G : ℝ, ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T,
      ‖gradient (fun y => v (y, p.2)) p.1‖ ≤ G)
    (hu_sub : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T,
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        lam * u p + H p.1 (gradient (fun y => u (y, p.2)) p.1) ≤ 0)
    (hv_super : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T,
      0 ≤ derivWithin (fun s => v (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        lam * v p + H p.1 (gradient (fun y => v (y, p.2)) p.1))
    {M : ℝ} (hM : ∀ x : Eucl n, u (x, 0) - v (x, 0) ≤ M) :
    ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, u p - v p ≤ max M 0 := by
  obtain ⟨Cu, hCu⟩ := hu_bdd
  obtain ⟨Cv, hCv⟩ := hv_bdd
  obtain ⟨Gu, hGu⟩ := hu_grad
  obtain ⟨Gv, hGv⟩ := hv_grad
  obtain ⟨L, hL⟩ := hH (max Gu Gv)
  have hex : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T, ∃ c : Eucl n, ‖c‖ ≤ max L 0 ∧
      ⟪gradient (fun y => u (y, p.2)) p.1 - gradient (fun y => v (y, p.2)) p.1, c⟫ =
        H p.1 (gradient (fun y => u (y, p.2)) p.1) -
          H p.1 (gradient (fun y => v (y, p.2)) p.1) := by
    intro p hp
    refine lam_exists_drift_vector _ _ _ L ?_
    exact hL p.1 _ (mem_closedBall_zero_iff.mpr ((hGu p hp).trans (le_max_left _ _))) _
      (mem_closedBall_zero_iff.mpr ((hGv p hp).trans (le_max_right _ _)))
  choose! b hb hbe using hex
  refine whole_space_maximum_principle_zeroth_order (w := fun p => u p - v p) (b := b)
    (B := max L 0) (c := fun _ => lam) hT hε hb (fun p _ => hlam)
    (fun t ht => (hux t ht).sub (hvx t ht)) (fun x => (hut x).sub (hvt x)) (huc.sub hvc)
    ⟨Cu + Cv, ?_⟩ ?_ hM
  · rintro _ ⟨q, hq, rfl⟩
    have h1 := (abs_le.mp (hCu q hq)).2
    have h2 := (abs_le.mp (hCv q hq)).1
    simp only
    linarith
  · intro p hp
    beta_reduce
    rw [lam_operator_sub hux hvx hut hvt hp (b p)]
    have h1 := hu_sub p hp
    have h2 := hv_super p hp
    have h3 : fderiv ℝ (fun y => u (y, p.2)) p.1 (b p) - fderiv ℝ (fun y => v (y, p.2)) p.1 (b p) =
        H p.1 (gradient (fun y => u (y, p.2)) p.1) -
          H p.1 (gradient (fun y => v (y, p.2)) p.1) := by
      rw [← hbe p hp, inner_sub_left, lam_inner_gradient_eq, lam_inner_gradient_eq]
    have h4 : lam * (u p - v p) = lam * u p - lam * v p := by ring
    linarith

/-- **Uniqueness for the equation with a zeroth-order term** (`λ ≥ 0`): two bounded classical
solutions with bounded gradients and the same initial values coincide. -/
theorem viscous_hj_local_uniqueL (hH : IsBoundedHamiltonian 2 H) (hε : 0 < ε) (hlam : 0 ≤ lam)
    {T : ℝ} (hT : 0 < T) {u v : Eucl n × ℝ → ℝ} (hu : IsViscousHJSolutionL ε lam H T u)
    (hv : IsViscousHJSolutionL ε lam H T v) (h0 : ∀ x, u (x, 0) = v (x, 0)) :
    ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, u p = v p := by
  have hLip : ∀ R : ℝ, ∃ L : ℝ, ∀ x : Eucl n, ∀ p ∈ closedBall (0 : Eucl n) R,
      ∀ q ∈ closedBall (0 : Eucl n) R, |H x p - H x q| ≤ L * ‖p - q‖ := by
    intro R
    obtain ⟨C0, C1, C2, -, -, -, hb⟩ :=
      hH.exists_hamBounds (le_refl 2) (R := max R 0) (le_max_right R 0)
    refine ⟨C1, fun x p hp q hq => ?_⟩
    exact abs_ham_sub_le (hH.contDiff_two.of_le (by norm_num)) hb x
      ((mem_closedBall_zero_iff.mp hp).trans (le_max_left _ _))
      ((mem_closedBall_zero_iff.mp hq).trans (le_max_left _ _))
  intro p hp
  have h1 := viscous_hj_comparison_lam hT hε hlam hLip hu.x_smooth hu.t_smooth hu.cont
    hv.x_smooth hv.t_smooth hv.cont hu.bdd hv.bdd hu.grad_bdd hv.grad_bdd
    (fun p hp => (hu.eq p hp).le) (fun p hp => (hv.eq p hp).ge) (M := 0)
    (fun x => by simp [h0 x]) p hp
  have h2 := viscous_hj_comparison_lam hT hε hlam hLip hv.x_smooth hv.t_smooth hv.cont
    hu.x_smooth hu.t_smooth hu.cont hv.bdd hu.bdd hv.grad_bdd hu.grad_bdd
    (fun p hp => (hv.eq p hp).le) (fun p hp => (hu.eq p hp).ge) (M := 0)
    (fun x => by simp [h0 x]) p hp
  simp only [max_self] at h1 h2
  linarith

/-- Solutions started at time `t₀`: the time translate `(x, t) ↦ u (x, t₀ + t)` is a solution
on `[0, T]` (the equation does not depend on `t`). -/
def IsViscousHJSolutionFromL (ε lam : ℝ) (H : Eucl n → Eucl n → ℝ) (t₀ T : ℝ)
    (u : Eucl n × ℝ → ℝ) : Prop :=
  IsViscousHJSolutionL ε lam H T (fun p => u (p.1, t₀ + p.2))

/-- **The existence time depends only on the bounds** (item 4, with a zeroth-order term): for every
`t₀` and every datum with the bounds `A₀, A₁, A₂` there is a solution on `ℝⁿ × [t₀, t₀ + τ]` with
`u(·, t₀) = u₀`, `‖u‖ ≤ A₀ + 1`, `‖Du‖ ≤ A₁ + 1`, `‖D²u‖ ≤ A₂ + 1`, with the same `τ`. -/
theorem viscous_hj_local_existence_fromL (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) (t₀ : ℝ) :
    ∃ u : Eucl n × ℝ → ℝ, IsViscousHJSolutionFromL ε lam H t₀ τ u ∧ (∀ x, u (x, t₀) = u₀ x) ∧
      (∀ x, ∀ t ∈ Icc t₀ (t₀ + τ), ‖u (x, t)‖ ≤ A0 + 1) ∧
      (∀ x, ∀ t ∈ Icc t₀ (t₀ + τ), ‖fderiv ℝ (fun y => u (y, t)) x‖ ≤ A1 + 1) ∧
      (∀ x, ∀ t ∈ Icc t₀ (t₀ + τ), ‖fderiv ℝ (fderiv ℝ (fun y => u (y, t))) x‖ ≤ A2 + 1) := by
  obtain ⟨u, -, h0, -, -, -, h1, h2, -, -, hsol, hinit, -⟩ := viscous_hj_local_existence_lam hL
  refine ⟨fun p => u (p.1, p.2 - t₀), ?_, fun x => by simpa using hinit x, fun x t ht => ?_,
    fun x t ht => ?_, fun x t ht => ?_⟩
  · unfold IsViscousHJSolutionFromL
    simpa using hsol
  · have := h0 (x, t - t₀) ⟨trivial, by linarith [ht.1], by linarith [ht.2]⟩
    simpa [Real.norm_eq_abs] using this
  · exact h1 x (t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · exact h2 x (t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem viscous_hj_local_unique_fromL (hH : IsBoundedHamiltonian 2 H) (hε : 0 < ε)
    (hlam : 0 ≤ lam) {t₀ T : ℝ} (hT : 0 < T) {u v : Eucl n × ℝ → ℝ}
    (hu : IsViscousHJSolutionFromL ε lam H t₀ T u) (hv : IsViscousHJSolutionFromL ε lam H t₀ T v)
    (h0 : ∀ x, u (x, t₀) = v (x, t₀)) :
    ∀ x, ∀ t ∈ Icc t₀ (t₀ + T), u (x, t) = v (x, t) := by
  intro x t ht
  have := viscous_hj_local_uniqueL hH hε hlam hT hu hv (fun x => by simpa using h0 x)
    (x, t - t₀) ⟨trivial, sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
  simpa using this

/-- **Local well-posedness with a zeroth-order term** (items 1 to 3): with `C₀, C₁, C₂` the bounds
of `H` and its first two derivatives on `ℝⁿ × B(0, A₁ + 1)` and `τ = lamTime …` the local time,
there is a solution on `[0, τ]`, and it is the only one, on every `[0, τ']` with `τ' ≤ τ`, among
bounded classical solutions with bounded gradient. -/
theorem viscous_hj_local_wellPosedL (hε : 0 < ε) (hlam : 0 ≤ lam) (hH : IsBoundedHamiltonian 2 H)
    (hu₀ : InitialDatum u₀ A0 A1 A2) :
    ∃ C0 C1 C2 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ HamBounds H (A1 + 1) C0 C1 C2 ∧
      0 < lamTime n ε lam A0 A1 A2 C0 C1 C2 ∧
      ∃ u : Eucl n × ℝ → ℝ, IsViscousHJSolutionL ε lam H (lamTime n ε lam A0 A1 A2 C0 C1 C2) u ∧
        (∀ x, u (x, 0) = u₀ x) ∧
        ∀ τ' ∈ Ioc 0 (lamTime n ε lam A0 A1 A2 C0 C1 C2), ∀ v : Eucl n × ℝ → ℝ,
          IsViscousHJSolutionL ε lam H τ' v → (∀ x, v (x, 0) = u₀ x) →
          ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) τ', v p = u p := by
  obtain ⟨C0, C1, C2, h0, h1, h2, hb⟩ :=
    hH.exists_hamBounds (le_refl 2) (R := A1 + 1) (by linarith [hu₀.nonneg.2.1])
  have hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 (lamTime n ε lam A0 A1 A2 C0 C1 C2) :=
    ⟨hε, hlam, hu₀, hH.contDiff_two, hb, h0, h1, h2, rfl⟩
  obtain ⟨u, -, -, -, -, -, -, -, -, -, hsol, hinit, -⟩ := viscous_hj_local_existence_lam hL
  refine ⟨C0, C1, C2, h0, h1, h2, hb, hL.tau_pos, u, hsol, hinit, fun τ' hτ' v hv hv0 p hp => ?_⟩
  exact viscous_hj_local_uniqueL hH hε hlam hτ'.1 hv (hsol.mono hτ'.2)
    (fun x => by rw [hv0, hinit]) p hp

end UniqueLam

end PDEBase.Parabolic

end
