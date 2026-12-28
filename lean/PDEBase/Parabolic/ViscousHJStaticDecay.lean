/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJStaticGlobal

/-!
# The static viscous equation: exponential decay and convergence of the discounted evolution

Second file of the packet `S5-EXIST` (plan in `ViscousHJStaticGlobal.lean`).  Let `U` be the global
solution of `U_t + λ U + H(x, DU) = ε ΔU`, `U(·, 0) = 0`, `λ > 0`, of
`viscous_hj_discounted_existence`.

* `IsViscousHJSolutionL.add_exp`: `U + c e^{-λ t}` is again a solution (the term cancels in the
  equation).  This is the zeroth-order barrier of the plan.
* `viscous_hj_orderL`: comparison of two solutions with ordered initial values
  (`viscous_hj_comparison_lam`).
* `discounted_decay`: `|U(x, t + h) - U(x, t)| ≤ c e^{-λ t}` whenever `|U(·, h)| ≤ c`.
* `discounted_time_bound`: `|U(x, s)| ≤ h₀ s` (barrier `h₀ t`).
* `discounted_time_decay`: `|U_t(x, t)| ≤ h₀ e^{-λ t}`.
* `discounted_converges`: `U(·, t)` converges uniformly, `|U(x, t) - u(x)| ≤ (h₀ / λ) e^{-λ t}`.

Not in the book (`λ = 0` there).
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

theorem gradient_add_const' (f : Eucl n → ℝ) (k : ℝ) (x : Eucl n) :
    gradient (fun y => f y + k) x = gradient f x := by
  simp [gradient, fderiv_add_const]

/-- **`U + c e^{-λ t}` is a solution.**  If `u` solves `u_t + λ u + H(x, Du) = ε Δu` on
`ℝⁿ × [0, T]` (in the class `IsViscousHJSolutionL`) and `λ ≥ 0`, so does `u + c e^{-λ t}`: the
time derivative of the exponential cancels the zeroth-order term. -/
theorem IsViscousHJSolutionL.add_exp {T : ℝ} {u : Eucl n × ℝ → ℝ} (hlam : 0 ≤ lam)
    (hu : IsViscousHJSolutionL ε lam H T u) (c : ℝ) :
    IsViscousHJSolutionL ε lam H T (fun p => u p + c * rexp (-(lam * p.2))) where
  x_smooth t ht := (hu.x_smooth t ht).add
    (contDiff_const : ContDiff ℝ 2 fun _ : Eucl n => c * rexp (-(lam * t)))
  t_smooth x := (hu.t_smooth x).add
    (contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).neg))).contDiffOn
  cont := hu.cont.add
    (by fun_prop : Continuous (fun p : Eucl n × ℝ => c * rexp (-(lam * p.2)))).continuousOn
  bdd := by
    obtain ⟨C, hC⟩ := hu.bdd
    refine ⟨C + |c|, fun p hp => ?_⟩
    have h1 := hC p hp
    have h2 : |c * rexp (-(lam * p.2))| ≤ |c| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have : rexp (-(lam * p.2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := hp.2.1
        nlinarith
      nlinarith [abs_nonneg c]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  grad_bdd := by
    obtain ⟨G, hG⟩ := hu.grad_bdd
    refine ⟨G, fun p hp => ?_⟩
    show ‖gradient (fun y => u (y, p.2) + c * rexp (-(lam * p.2))) p.1‖ ≤ G
    rw [gradient_add_const']
    exact hG p hp
  eq := fun p hp => by
    have hd1 : HasDerivWithinAt (fun s => u (p.1, s))
        (derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2)
        (Ioc 0 T) p.2 :=
      (((hu.t_smooth p.1).differentiableOn (by norm_num)) p.2 hp.2).hasDerivWithinAt
    have hd2 : HasDerivAt (fun s : ℝ => c * rexp (-(lam * s)))
        (-(lam * (c * rexp (-(lam * p.2))))) p.2 := by
      have h : HasDerivAt (fun s : ℝ => -(lam * s)) (-lam) p.2 := by
        have := ((hasDerivAt_id' p.2).const_mul lam).neg
        rwa [mul_one] at this
      have := (h.exp).const_mul c
      convert this using 1
      ring
    have e1 : derivWithin (fun s => u (p.1, s) + c * rexp (-(lam * s))) (Ioc 0 T) p.2 =
        derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 + -(lam * (c * rexp (-(lam * p.2)))) :=
      (hd1.add hd2.hasDerivWithinAt).derivWithin (uniqueDiffOn_Ioc 0 T _ hp.2)
    have e2 : fderiv ℝ (fun y : Eucl n => u (y, p.2) + c * rexp (-(lam * p.2))) =
        fderiv ℝ (fun y => u (y, p.2)) :=
      funext fun y => fderiv_add_const _
    have h := hu.eq p hp
    show derivWithin (fun s => u (p.1, s) + c * rexp (-(lam * s))) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2) + c * rexp (-(lam * p.2)))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        lam * (u p + c * rexp (-(lam * p.2))) +
        H p.1 (gradient (fun y => u (y, p.2) + c * rexp (-(lam * p.2))) p.1) = 0
    rw [e1, e2, gradient_add_const']
    linear_combination h

/-- **Comparison of solutions with ordered initial values** (consequence of
`viscous_hj_comparison_lam`): if `u(·, 0) ≤ v(·, 0)` then `u ≤ v` on `ℝⁿ × [0, T]`. -/
theorem viscous_hj_orderL {T : ℝ} (hT : 0 < T) (hε : 0 < ε) (hlam : 0 ≤ lam)
    (hH : ∀ R : ℝ, ∃ L : ℝ, ∀ x : Eucl n, ∀ p ∈ closedBall (0 : Eucl n) R,
      ∀ q ∈ closedBall (0 : Eucl n) R, |H x p - H x q| ≤ L * ‖p - q‖)
    {u v : Eucl n × ℝ → ℝ} (hu : IsViscousHJSolutionL ε lam H T u)
    (hv : IsViscousHJSolutionL ε lam H T v) (h0 : ∀ x, u (x, 0) ≤ v (x, 0)) :
    ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, u p ≤ v p := by
  intro p hp
  have := viscous_hj_comparison_lam hT hε hlam hH hu.x_smooth hu.t_smooth hu.cont hv.x_smooth
    hv.t_smooth hv.cont hu.bdd hv.bdd hu.grad_bdd hv.grad_bdd
    (fun p hp => (hu.eq p hp).le) (fun p hp => (hv.eq p hp).ge) (M := 0)
    (fun x => by linarith [h0 x]) p hp
  simp only [max_self] at this
  linarith

/-- The restriction of a global solution to `[0, T]` is in `IsViscousHJSolutionL`, and so is its
time translate. -/
theorem IsGlobalHJSolution.shift_solutionL (hH : IsBoundedHamiltonian 3 H) {u₀ : Eucl n → ℝ}
    {U : Eucl n × ℝ → ℝ} (hU : IsGlobalHJSolution ε lam H u₀ U) {h : ℝ} (hh : 0 ≤ h) {T : ℝ}
    (hT : 0 < T) : IsViscousHJSolutionL ε lam H T (fun p => U (p.1, h + p.2)) := by
  have hHc : Continuous (hamF H) := hH.contDiff.continuous
  obtain ⟨A0, A1, A2, hA⟩ := hU.closed (T + h) (by linarith)
  have hs := hA.shift0 hh (by linarith)
  have hT' : T + h - h = T := by ring
  rw [hT'] at hs
  exact hs.toSolutionL hHc hT

variable {U : Eucl n × ℝ → ℝ}

/-- **Exponential decay of time increments.**  Let `U` be a global solution with `U(·, 0) = 0`,
`λ > 0`, `h > 0` and `|U(·, h)| ≤ c`.  Then `|U(x, h + t) - U(x, t)| ≤ c e^{-λ t}` for `t ≥ 0`: the
time translate and `U + c e^{-λ t}` are both solutions, so the comparison principle applies.
Not in the book. -/
theorem discounted_decay (hε : 0 < ε) (hlam : 0 < lam) (hH : IsBoundedHamiltonian 3 H)
    (hU : IsGlobalHJSolution ε lam H (fun _ => 0) U) {c h : ℝ} (hh : 0 < h)
    (hbd : ∀ x, |U (x, h)| ≤ c) :
    ∀ x : Eucl n, ∀ t : ℝ, 0 ≤ t → |U (x, h + t) - U (x, t)| ≤ c * rexp (-(lam * t)) := by
  have hHc : Continuous (hamF H) := hH.contDiff.continuous
  have hLip := fun R => hH.lipschitz_ball R
  intro x t ht
  have hsol : ∀ T : ℝ, 0 < T → IsViscousHJSolutionL ε lam H T U := fun T hT => by
    obtain ⟨A0, A1, A2, hA⟩ := hU.closed T hT
    exact hA.toSolutionL hHc hT
  have hsh := fun T (hT : 0 < T) => hU.shift_solutionL hH hh.le hT
  have hp : (x, t) ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) (t + 1) := ⟨trivial, ht, by linarith⟩
  have hT1 : 0 < t + 1 := by linarith
  have i0 : U (x, 0) = 0 := hU.init x
  have hc : ∀ y, U (y, h) ≤ c := fun y => (le_abs_self _).trans (hbd y)
  have hc' : ∀ y, -c ≤ U (y, h) := fun y => by linarith [neg_abs_le (U (y, h)), hbd y]
  have up := viscous_hj_orderL hT1 hε hlam.le hLip (hsh _ hT1) ((hsol _ hT1).add_exp hlam.le c)
    (fun y => by simp [hU.init y]; exact hc y) (x, t) hp
  have lo := viscous_hj_orderL hT1 hε hlam.le hLip (hsol _ hT1) ((hsh _ hT1).add_exp hlam.le c)
    (fun y => by simp [hU.init y]; linarith [hc' y]) (x, t) hp
  simp only at up lo
  rw [abs_le]
  constructor <;> linarith

/-- **The barrier `h₀ t`.**  If `|H(x, 0)| ≤ h₀` then `|U(x, s)| ≤ h₀ s` for `s ≥ 0` (a global
solution with `U(·, 0) = 0` and bounded gradient on every `[0, T]`).  Not in the book. -/
theorem discounted_time_bound (hε : 0 < ε) (hlam : 0 < lam) (hH : IsBoundedHamiltonian 3 H)
    (hU : IsGlobalHJSolution ε lam H (fun _ => 0) U) {h0 : ℝ}
    (hh0 : ∀ x : Eucl n, |H x 0| ≤ h0) :
    ∀ x : Eucl n, ∀ s : ℝ, 0 ≤ s → |U (x, s)| ≤ h0 * s := by
  have hHc : Continuous (hamF H) := hH.contDiff.continuous
  have hLip := fun R => hH.lipschitz_ball R
  have h0nn : 0 ≤ h0 := (abs_nonneg _).trans (hh0 0)
  intro x s hs
  rcases eq_or_lt_of_le hs with h | h
  · subst h; simp [hU.init x]
  · obtain ⟨A0, A1, A2, hA⟩ := hU.closed s h
    have hL := hA.toSolutionL hHc h
    have := bd_barrier_bound h hε hlam.le hLip hL.x_smooth hL.t_smooth hL.cont hL.bdd hL.grad_bdd
      hL.eq (fun y => hU.init y) hh0 (a := 0) (b := h0) le_rfl h0nn (by simp) (x, s)
      ⟨trivial, hs, le_rfl⟩
    simpa using this

/-- **Decay of the time derivative**: `|U_t(x, t)| ≤ h₀ e^{-λ t}` for `t > 0`. -/
theorem discounted_time_decay (hε : 0 < ε) (hlam : 0 < lam) (hH : IsBoundedHamiltonian 3 H)
    (hU : IsGlobalHJSolution ε lam H (fun _ => 0) U) {h0 : ℝ}
    (hh0 : ∀ x : Eucl n, |H x 0| ≤ h0) :
    ∀ x : Eucl n, ∀ t : ℝ, 0 < t → |deriv (fun s => U (x, s)) t| ≤ h0 * rexp (-(lam * t)) := by
  have hHc : Continuous (hamF H) := hH.contDiff.continuous
  have h0nn : 0 ≤ h0 := (abs_nonneg _).trans (hh0 0)
  intro x t ht
  obtain ⟨A0, A1, A2, hA⟩ := hU.closed (t + 1) (by linarith)
  have hL := hA.toSolutionL hHc (by linarith)
  have hdiff : DifferentiableAt ℝ (fun s => U (x, s)) t :=
    ((hL.t_smooth x).contDiffAt (Ioc_mem_nhds ht (by linarith))).differentiableAt (by norm_num)
  have hlim := hdiff.hasDerivAt.tendsto_slope_zero_right
  have habs := hlim.abs
  refine le_of_tendsto habs ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  have hd := discounted_decay hε hlam hH hU hh'
    (c := h0 * h) (fun y => by simpa using discounted_time_bound hε hlam hH hU hh0 y h hh'.le) x t
    ht.le
  rw [add_comm] at hd
  rw [smul_eq_mul, abs_mul, abs_inv, abs_of_pos hh']
  rw [inv_mul_le_iff₀ hh']
  calc |U (x, t + h) - U (x, t)| ≤ h0 * h * rexp (-(lam * t)) := hd
    _ = h * (h0 * rexp (-(lam * t))) := by ring

/-- **Convergence of the discounted evolution.**  Let `U` be a global solution with
`U(·, 0) = 0`, `λ > 0`, and `|U| ≤ h₀ / λ`.  Then there is a function `u` with
`|U(x, t) - u(x)| ≤ (h₀ / λ) e^{-λ t}` for all `x` and `t ≥ 0`. -/
theorem discounted_converges (hε : 0 < ε) (hlam : 0 < lam) (hH : IsBoundedHamiltonian 3 H)
    (hU : IsGlobalHJSolution ε lam H (fun _ => 0) U) {h0 : ℝ}
    (hbd : ∀ x : Eucl n, ∀ t : ℝ, 0 ≤ t → |U (x, t)| ≤ h0 / lam) (h0nn : 0 ≤ h0) :
    ∃ u : Eucl n → ℝ, ∀ x : Eucl n, ∀ t : ℝ, 0 ≤ t →
      |U (x, t) - u x| ≤ h0 / lam * rexp (-(lam * t)) := by
  have hc : 0 ≤ h0 / lam := div_nonneg h0nn hlam.le
  -- increments, for all `0 ≤ t ≤ s`
  have hinc : ∀ x : Eucl n, ∀ t s : ℝ, 0 ≤ t → t ≤ s →
      |U (x, s) - U (x, t)| ≤ h0 / lam * rexp (-(lam * t)) := by
    intro x t s ht hts
    rcases eq_or_lt_of_le hts with h | h
    · subst h; simp; positivity
    · have := discounted_decay hε hlam hH hU (c := h0 / lam) (h := s - t) (by linarith)
        (fun y => hbd y _ (by linarith)) x t ht
      simpa using this
  have hex : ∀ x : Eucl n, ∃ L : ℝ, Tendsto (fun k : ℕ => U (x, (k : ℝ))) atTop (𝓝 L) := by
    intro x
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0
      (fun N : ℕ => h0 / lam * rexp (-(lam * N))) (fun a b N ha hb => ?_) ?_)
    · rw [Real.dist_eq]
      rcases le_total a b with hab | hab
      · have := hinc x a b (by positivity) (by exact_mod_cast hab)
        rw [abs_sub_comm] at this
        refine this.trans ?_
        gcongr
      · have := hinc x b a (by positivity) (by exact_mod_cast hab)
        refine this.trans ?_
        gcongr
    · have h1 : Tendsto (fun N : ℕ => rexp (-(lam * N))) atTop (𝓝 0) := by
        refine (Real.tendsto_exp_atBot).comp ?_
        exact tendsto_neg_atTop_atBot.comp
          ((tendsto_natCast_atTop_atTop).const_mul_atTop hlam)
      simpa using h1.const_mul (h0 / lam)
  choose u hu using hex
  refine ⟨u, fun x t ht => ?_⟩
  have hlim : Tendsto (fun k : ℕ => |U (x, t) - U (x, (k : ℝ))|) atTop
      (𝓝 (|U (x, t) - u x|)) :=
    (tendsto_const_nhds.sub (hu x)).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop ⌈t⌉₊] with k hk
  have : t ≤ (k : ℝ) := (Nat.le_ceil t).trans (by exact_mod_cast hk)
  rw [abs_sub_comm]
  exact hinc x t k ht this

end PDEBase.Parabolic

end
