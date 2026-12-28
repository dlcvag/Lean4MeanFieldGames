/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.SemiconcaveSupergradients
import PDEBase.Control.TrajectorySeparation

/-!
# Stability of optimal trajectories under perturbation of the running reward

Let `c, c'` be two running rewards of a Tonelli problem whose Lagrangian is the Legendre transform
of a `C²` Hamiltonian `H`, with the same constants. The value functions satisfy
`|u' t x - u t x| ≤ (T - t) ε` if `|c' - c| ≤ ε` (`value_stability`). At a point `y` where
`u 0 ·` is differentiable with gradient `D`, an optimal trajectory for `c'` stays close to the
optimal trajectory for `c`:
`‖γ' t - γ t‖ ≤ (‖p₀ - D‖ + ε T) exp (Λ T)`, where `p₀` is the initial momentum of `γ'` (a
supergradient of `u' 0 ·` at `y`) and `ε` bounds `‖∂ₓc' - ∂ₓc‖` (`path_stability`). This is
Gronwall's inequality for the canonical systems of `c` and `c'`; no compactness argument is used
(Cannarsa–Sinestrari, *Semiconcave Functions, Hamilton–Jacobi Equations, and Optimal Control*,
Chapter 6, Section 6.4, prove convergence of optimal trajectories by compactness). Since
supergradients of uniformly semiconcave functions converge to the gradient of the limit at a
differentiability point (`AnalysisBase.Convex.tendsto_supergradient`), optimal paths converge
uniformly (`optimal_path_tendsto`).

## Main declarations

* `PDEBase.Control.value_stability`: `|u' t x - u t x| ≤ (T - t) ε`.
* `PDEBase.Control.supergradient_tendsto_of_uniform`: supergradients of `uₙ 0 ·` at a
  differentiability point `y` of `u 0 ·` converge to the gradient.
* `PDEBase.Control.path_stability`: the Gronwall estimate for optimal paths.
* `PDEBase.Control.optimal_path_tendsto`: uniform convergence of optimal paths.

## Implementation notes

The gradient perturbation `‖∂ₓc' - ∂ₓc‖ ≤ ε` is genuinely needed: a uniformly small perturbation of
`c` can have a large gradient. The estimate of `path_stability` uses only this gradient bound (not
`|c' - c| ≤ ε`). The Lipschitz constant `Λ` of the canonical field is taken on the box
`{‖x‖ ≤ R₀ + Mv T} × {‖p‖ ≤ K + T (A + Ac)}`, so it depends on the radius `R₀` of the set of initial
points, as `H` is only locally Lipschitz.
-/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section

namespace PDEBase.Control

variable {d : ℕ}

/-! ### Stability of the value function -/

section ValueStab

variable {r T t ε : ℝ} {L : Euc d → Euc d → ℝ} {c c' : Euc d → ℝ → ℝ} {g : Euc d → ℝ}
  {a b B A M Ac : ℝ} {K : NNReal}

/-- One direction of the value estimate: `u t x ≤ u' t x + (T - t) ε`. -/
lemma value_le_add_eps (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac)
    (hc' : IsReward c' M Ac) (hg : LipschitzWith K g)
    (hε : ∀ x s, s ∈ Icc 0 T → |c' x s - c x s| ≤ ε) (ht : t ∈ Icc 0 T) (x : Euc d) :
    value r L c g T t x ≤ value r L c' g T t x + (T - t) * ε := by
  have key : value r L c g T t x - (T - t) * ε ≤ value r L c' g T t x := by
    refine le_value fun ω hω => ?_
    have hv := value_le_action hL hc hg ht.2 hω x
    have h1 := intervalIntegrable_running_path hL hc ht.2 hω x
    have h2 := intervalIntegrable_running_path hL hc' ht.2 hω x
    have h3 : ∫ s in t..T, (L (path x t ω s) (ω s) - c (path x t ω s) s) ≤
        ∫ s in t..T, ((L (path x t ω s) (ω s) - c' (path x t ω s) s) + ε) := by
      refine intervalIntegral.integral_mono_on ht.2 h1 (h2.add intervalIntegrable_const) ?_
      intro s hs
      have hb := (abs_le.1 (hε (path x t ω s) s ⟨ht.1.trans hs.1, hs.2⟩)).2
      linarith
    rw [intervalIntegral.integral_add h2 intervalIntegrable_const] at h3
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h3
    unfold action at hv ⊢
    linarith
  linarith

/-- **Value stability.** If `|c' - c| ≤ ε` on `[0, T]`, then `|u' t x - u t x| ≤ (T - t) ε`. -/
theorem value_stability (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac)
    (hc' : IsReward c' M Ac) (hg : LipschitzWith K g)
    (hε : ∀ x s, s ∈ Icc 0 T → |c' x s - c x s| ≤ ε) (ht : t ∈ Icc 0 T) (x : Euc d) :
    |value r L c' g T t x - value r L c g T t x| ≤ (T - t) * ε := by
  have h1 := value_le_add_eps hL hc hc' hg hε ht x
  have h2 := value_le_add_eps hL hc' hc hg
    (fun x s hs => by rw [abs_sub_comm]; exact hε x s hs) ht x
  rw [abs_le]
  constructor <;> linarith

end ValueStab

/-! ### Supergradients converge -/

section Supergradients

variable {r T : ℝ} {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ} {cn : ℕ → Euc d → ℝ → ℝ}
  {g : Euc d → ℝ} {a b B A M Ac : ℝ} {K : NNReal}

/-- **Convergence of supergradients.** If `cₙ → c` uniformly (all with the common constants), `y`
is a point where `u 0 ·` is differentiable with gradient `D`, and `pₙ` is a supergradient of
`uₙ 0 ·` at `y`, then `pₙ → D`. The `uₙ 0 ·` are semiconcave with the common constant
`T (BL + Bc) + Cg`. -/
theorem supergradient_tendsto_of_uniform (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac)
    (hcn : ∀ n, IsReward (cn n) M Ac) (hg : LipschitzWith K g) (hT : 0 < T) {BL Bc Cg : ℝ}
    (hBL : ∀ y k v, L (y + k) v - 2 * L y v + L (y - k) v ≤ BL * ‖k‖ ^ 2)
    (hBc : ∀ n y k s, -((cn n) (y + k) s - 2 * (cn n) y s + (cn n) (y - k) s) ≤ Bc * ‖k‖ ^ 2)
    (hCg : ∀ y k, g (y + k) - 2 * g y + g (y - k) ≤ Cg * ‖k‖ ^ 2)
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x s, s ∈ Icc 0 T → |cn n x s - c x s| ≤ ε)
    {y D : Euc d} (hD : HasGradientAt (fun z => value r L c g T 0 z) D y) {p : ℕ → Euc d}
    (hp : ∀ n, AnalysisBase.Convex.IsSupergradient (value r L (cn n) g T 0) y (p n)) :
    Tendsto p atTop (𝓝 D) := by
  refine AnalysisBase.Convex.tendsto_supergradient
    (C := (T - 0) * (BL + Bc) + Cg) (w := fun n => value r L (cn n) g T 0)
    (w' := fun z => value r L c g T 0 z) (fun n x h => ?_) hD hp ?_
  · exact value_semiconcave hL (hcn n) hg hBL (hBc n) hCg hT.le x h
  · intro ε hε
    obtain ⟨N, hN⟩ := hconv (ε / T) (by positivity)
    refine ⟨N, fun n hn x => ?_⟩
    have := value_stability hL hc (hcn n) hg (fun x s hs => hN n hn x s hs) (t := 0)
      ⟨le_rfl, hT.le⟩ x
    have e : (T - 0) * (ε / T) = ε := by field_simp; ring
    rw [e] at this
    exact this

end Supergradients

/-! ### Gronwall -/

/-- The closed form of the Gronwall bound, estimated by `(δ + ε x) exp (K x)`. -/
lemma gronwallBound_le' {δ K ε x : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound δ K ε x ≤ (δ + ε * x) * Real.exp (K * x) := by
  unfold gronwallBound
  split_ifs with h0
  · subst h0; simp
  · have hKp : 0 < K := lt_of_le_of_ne hK (Ne.symm h0)
    have h1 : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have := Real.add_one_le_exp (-(K * x))
      have h2 : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (K * x)]
    have h3 : ε / K * (Real.exp (K * x) - 1) ≤ ε * x * Real.exp (K * x) := by
      calc ε / K * (Real.exp (K * x) - 1) ≤ ε / K * (K * x * Real.exp (K * x)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ε * x * Real.exp (K * x) := by field_simp
    nlinarith

/-! ### The canonical field -/

section Field

variable {H L : Euc d → Euc d → ℝ} {q C : ℝ}

/-- The canonical vector field is Lipschitz on a compact box with a constant that depends only on
`H` and on the Lipschitz constant `Lc` of `∂ₓc`, uniformly in `c` and in time. -/
lemma exists_field_const (hH : IsHamiltonian H L q C) {Lc : ℝ} (hLc : 0 ≤ Lc) (R₁ R₂ : ℝ) :
    ∃ Λ : NNReal, ∀ (c : Euc d → ℝ → ℝ), (∀ x y s, ‖Dxc c x s - Dxc c y s‖ ≤ Lc * ‖x - y‖) →
      ∀ s : ℝ, LipschitzOnWith Λ
        (fun z : Euc d × Euc d => (-DvL H z.1 z.2, DxL H z.1 z.2 + Dxc c z.1 s))
        (Metric.closedBall (0 : Euc d) R₁ ×ˢ Metric.closedBall (0 : Euc d) R₂) := by
  have hconv : Convex ℝ (Metric.closedBall (0 : Euc d) R₁ ×ˢ Metric.closedBall (0 : Euc d) R₂) :=
    (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hcomp : IsCompact (Metric.closedBall (0 : Euc d) R₁ ×ˢ
      Metric.closedBall (0 : Euc d) R₂) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨K1, h1⟩ := exists_lipschitzOnWith_of_contDiff hH.contDiff_DvL hconv hcomp
  obtain ⟨K2, h2⟩ := exists_lipschitzOnWith_of_contDiff hH.contDiff_DxL hconv hcomp
  refine ⟨max K1 (K2 + Lc.toNNReal), fun c hcL s => ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
  have e1 : dist (DvL H z.1 z.2) (DvL H z'.1 z'.2) ≤ K1 * dist z z' := h1.dist_le_mul z hz z' hz'
  have e2 : dist (DxL H z.1 z.2) (DxL H z'.1 z'.2) ≤ K2 * dist z z' := h2.dist_le_mul z hz z' hz'
  have e3 : dist (Dxc c z.1 s) (Dxc c z'.1 s) ≤ Lc * dist z z' := by
    rw [dist_eq_norm]
    refine (hcL z.1 z'.1 s).trans ?_
    rw [← dist_eq_norm]
    have hf : dist z.1 z'.1 ≤ dist z z' := by rw [Prod.dist_eq]; exact le_max_left _ _
    exact mul_le_mul_of_nonneg_left hf hLc
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · simp only [dist_neg_neg]
    refine e1.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    exact_mod_cast le_max_left _ _
  · simp only
    calc dist (DxL H z.1 z.2 + Dxc c z.1 s) (DxL H z'.1 z'.2 + Dxc c z'.1 s)
        ≤ dist (DxL H z.1 z.2) (DxL H z'.1 z'.2) + dist (Dxc c z.1 s) (Dxc c z'.1 s) :=
          dist_add_add_le _ _ _ _
      _ ≤ (K2 + Lc) * dist z z' := by nlinarith
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
        have : ((K2 + Lc.toNNReal : NNReal) : ℝ) = K2 + Lc := by
          simp [Real.coe_toNNReal _ hLc]
        rw [← this]
        exact_mod_cast le_max_right _ _

end Field

/-! ### Stability of the optimal paths -/

section PathStab

variable {r T : ℝ} {L : Euc d → Euc d → ℝ} {g : Euc d → ℝ} {a b B A M Ac : ℝ} {K : NNReal}
  {H : Euc d → Euc d → ℝ} {q C : ℝ}

/-- **Stability of optimal paths.** Let `R₀ ≥ 0` and `Lc ≥ 0`. There is `Λ ≥ 0`, depending only on
`R₀`, `Lc`, `H` and the constants of the problem, such that: if `y` with `‖y‖ ≤ R₀` is a point
where `u 0 ·` (for `c`) is differentiable with gradient `D`, and `ω`, `ω'` are optimal from `(0, y)`
for `c`, `c'`, then the initial momentum `p₀` of `ω'` is a supergradient of `u' 0 ·` at `y`, and if
`‖∂ₓc' - ∂ₓc‖ ≤ ε` on `E × [0, T]`, then `‖γ' t - γ t‖ ≤ (‖p₀ - D‖ + ε T) exp (Λ T)` for
`t ∈ [0, T]`. -/
theorem path_stability (hL : IsTonelli r L a b B A) (hAc : 0 ≤ Ac)
    (hH : IsHamiltonian H L q C) (hg : LipschitzWith K g) (hT : 0 < T) {Lc : ℝ} (hLc : 0 ≤ Lc)
    (R₀ : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ c c' : Euc d → ℝ → ℝ, IsReward c M Ac → IsReward c' M Ac →
      IsSmooth L c → IsSmooth L c' →
      (∀ x y s, ‖Dxc c x s - Dxc c y s‖ ≤ Lc * ‖x - y‖) → ∀ y D : Euc d, ‖y‖ ≤ R₀ →
      HasGradientAt (fun z => value r L c g T 0 z) D y → ∀ ω ω' : ℝ → Euc d,
      Admissible r T 0 ω →
      (∀ ω'' : ℝ → Euc d, Admissible r T 0 ω'' →
        action L c g T 0 y ω ≤ action L c g T 0 y ω'') →
      Admissible r T 0 ω' →
      (∀ ω'' : ℝ → Euc d, Admissible r T 0 ω'' →
        action L c' g T 0 y ω' ≤ action L c' g T 0 y ω'') →
      ∃ p₀ : Euc d, AnalysisBase.Convex.IsSupergradient (value r L c' g T 0) y p₀ ∧
        ∀ ε : ℝ, (∀ x s, s ∈ Icc 0 T → ‖Dxc c' x s - Dxc c x s‖ ≤ ε) →
          ∀ t ∈ Icc 0 T,
            ‖path y 0 ω' t - path y 0 ω t‖ ≤ (‖p₀ - D‖ + ε * T) * Real.exp (Λ * T) := by
  have hr := hL.one_lt
  have hA0 := hL.A_nonneg
  set C0 : ℝ := K + T * (A + Ac) with hC0
  set Mv := speedConst r a b B C0 with hMv
  obtain ⟨Λ, hΛ⟩ := exists_field_const (L := L) hH hLc (R₀ + Mv * T) C0
  refine ⟨Λ, Λ.coe_nonneg, fun c c' hc hc' hs hs' hcL y D hy hD ω ω' hω hopt hω' hopt' => ?_⟩
  obtain ⟨p, hpc, hp0, hd, hbox⟩ := optimal_solves_canonical hL hc hAc hs hH hg hT hD hω hopt
  obtain ⟨p', hpc', hγ', hp'd, hsg', hdisp', hpb'⟩ :=
    optimal_pair hL hc' hAc hs' hH hg hT hω' hopt'
  refine ⟨p' 0, ?_, fun ε hε t ht => ?_⟩
  · have := hsg' 0 ⟨le_rfl, hT⟩
    rwa [path_self] at this
  · have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0 0 ⟨le_rfl, hT.le⟩)
    have hmemγ : ∀ w : Euc d, ‖w - y‖ ≤ Mv * T →
        w ∈ Metric.closedBall (0 : Euc d) (R₀ + Mv * T) := by
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right]
      have : ‖w‖ ≤ ‖w - y‖ + ‖y‖ := by
        have := norm_add_le (w - y) y
        rwa [sub_add_cancel] at this
      linarith
    have key := dist_le_of_approx_trajectories_ODE_of_mem (a := 0) (b := T)
      (v := fun s z => (-DvL H z.1 z.2, DxL H z.1 z.2 + Dxc c z.1 s))
      (s := fun _ => Metric.closedBall (0 : Euc d) (R₀ + Mv * T) ×ˢ
        Metric.closedBall (0 : Euc d) C0)
      (K := Λ)
      (f := fun s => (path y 0 ω' s, p' s)) (g := fun s => (path y 0 ω s, p s))
      (f' := fun s => (-DvL H (path y 0 ω' s) (p' s),
        DxL H (path y 0 ω' s) (p' s) + Dxc c' (path y 0 ω' s) s))
      (g' := fun s => (-DvL H (path y 0 ω s) (p s),
        DxL H (path y 0 ω s) (p s) + Dxc c (path y 0 ω s) s))
      (εf := ε) (εg := 0) (δ := ‖p' 0 - D‖)
      (fun s _ => hΛ c hcL s) ((continuousOn_path_Icc hr hT.le hω' y).prodMk hpc')
      (fun s hs' => (hγ' s hs').prodMk (hp'd s hs'))
      (fun s hs' => by
        rw [Prod.dist_eq]
        refine max_le (by simpa using hε0) ?_
        rw [dist_add_left, dist_eq_norm]
        exact hε _ s ⟨hs'.1, hs'.2.le⟩)
      (fun s hs' => ⟨hmemγ _ (hdisp' s hs'), by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hpb' s hs'⟩)
      ((continuousOn_path_Icc hr hT.le hω y).prodMk hpc) (fun s hs' => (hd s hs'))
      (fun s _ => by simp)
      (fun s hs' => ⟨hmemγ _ (by
        have := (hbox s hs').1
        rw [Metric.mem_closedBall, dist_eq_norm] at this
        exact this), (hbox s hs').2⟩)
      (by
        change dist (path y 0 ω' 0, p' 0) (path y 0 ω 0, p 0) ≤ _
        rw [path_self, path_self, hp0, Prod.dist_eq, dist_self, dist_eq_norm]
        exact max_le (norm_nonneg _) le_rfl) t ht
    have h1 : ‖path y 0 ω' t - path y 0 ω t‖ ≤
        dist (path y 0 ω' t, p' t) (path y 0 ω t, p t) := by
      rw [Prod.dist_eq, dist_eq_norm]; exact le_max_left _ _
    refine h1.trans (key.trans ?_)
    refine (gronwallBound_le' (δ := ‖p' 0 - D‖) (K := Λ) (ε := ε + 0) (x := t - 0)
      Λ.coe_nonneg (by linarith)).trans ?_
    have ht0 := ht.1
    have htT := ht.2
    have e1 : (ε + 0) * (t - 0) ≤ ε * T := by nlinarith
    have e2 : Real.exp (Λ * (t - 0)) ≤ Real.exp (Λ * T) :=
      Real.exp_le_exp.2 (by nlinarith [Λ.coe_nonneg])
    calc (‖p' 0 - D‖ + (ε + 0) * (t - 0)) * Real.exp (Λ * (t - 0))
        ≤ (‖p' 0 - D‖ + ε * T) * Real.exp (Λ * (t - 0)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ ≤ (‖p' 0 - D‖ + ε * T) * Real.exp (Λ * T) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)

/-- **Uniform convergence of optimal paths.** Let `cₙ → c` in the sense that both `|cₙ - c|` and
`‖∂ₓcₙ - ∂ₓc‖` tend to `0` uniformly on `E × [0, T]`, all with the common constants and the common
second-difference bounds. If `y` is a point where `u 0 ·` is differentiable and `ωₙ`, `ω` are
optimal from `(0, y)` for `cₙ`, `c`, then `path y 0 ωₙ → path y 0 ω` uniformly on `[0, T]`. -/
theorem optimal_path_tendsto (hL : IsTonelli r L a b B A) (hAc : 0 ≤ Ac)
    (hH : IsHamiltonian H L q C) (hg : LipschitzWith K g) (hT : 0 < T) {Lc : ℝ} (hLc : 0 ≤ Lc)
    {c : Euc d → ℝ → ℝ} {cn : ℕ → Euc d → ℝ → ℝ} (hc : IsReward c M Ac) (hs : IsSmooth L c)
    (hcL : ∀ x y s, ‖Dxc c x s - Dxc c y s‖ ≤ Lc * ‖x - y‖)
    (hcn : ∀ n, IsReward (cn n) M Ac) (hsn : ∀ n, IsSmooth L (cn n)) {BL Bc Cg : ℝ}
    (hBL : ∀ y k v, L (y + k) v - 2 * L y v + L (y - k) v ≤ BL * ‖k‖ ^ 2)
    (hBc : ∀ n y k s, -((cn n) (y + k) s - 2 * (cn n) y s + (cn n) (y - k) s) ≤ Bc * ‖k‖ ^ 2)
    (hCg : ∀ y k, g (y + k) - 2 * g y + g (y - k) ≤ Cg * ‖k‖ ^ 2)
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x s, s ∈ Icc 0 T →
      |cn n x s - c x s| ≤ ε ∧ ‖Dxc (cn n) x s - Dxc c x s‖ ≤ ε)
    {y D : Euc d} (hD : HasGradientAt (fun z => value r L c g T 0 z) D y)
    {ω : ℝ → Euc d} (hω : Admissible r T 0 ω)
    (hopt : ∀ ω'' : ℝ → Euc d, Admissible r T 0 ω'' →
      action L c g T 0 y ω ≤ action L c g T 0 y ω'')
    {ωn : ℕ → ℝ → Euc d} (hωn : ∀ n, Admissible r T 0 (ωn n))
    (hoptn : ∀ n, ∀ ω'' : ℝ → Euc d, Admissible r T 0 ω'' →
      action L (cn n) g T 0 y (ωn n) ≤ action L (cn n) g T 0 y ω'') :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      ‖path y 0 (ωn n) t - path y 0 ω t‖ ≤ δ := by
  obtain ⟨Λ, hΛ0, hΛ⟩ := path_stability (M := M) hL hAc hH hg hT hLc ‖y‖
  choose p0 hp0 hbd using fun n => hΛ c (cn n) hc (hcn n) hs (hsn n) hcL y D le_rfl hD ω (ωn n)
    hω hopt (hωn n) (hoptn n)
  have hptend : Tendsto p0 atTop (𝓝 D) :=
    supergradient_tendsto_of_uniform hL hc hcn hg hT hBL hBc hCg
      (fun ε hε => by
        obtain ⟨N, hN⟩ := hconv ε hε
        exact ⟨N, fun n hn x s hs' => (hN n hn x s hs').1⟩) hD hp0
  intro δ hδ
  set E : ℝ := Real.exp (Λ * T) with hE
  have hEp : 0 < E := Real.exp_pos _
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hptend (δ / (2 * E)) (by positivity)
  obtain ⟨N2, hN2⟩ := hconv (δ / (2 * E * T)) (by positivity)
  refine ⟨max N1 N2, fun n hn t ht => ?_⟩
  have h1 := hN1 n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_max_right _ _) hn)
  have h3 := hbd n (δ / (2 * E * T)) (fun x s hs' => (h2 x s hs').2) t ht
  refine h3.trans ?_
  rw [dist_eq_norm] at h1
  have e1 : δ / (2 * E * T) * T = δ / (2 * E) := by field_simp
  have e2 : δ / (2 * E) * E = δ / 2 := by field_simp
  have h4 : ‖p0 n - D‖ * E ≤ δ / (2 * E) * E := mul_le_mul_of_nonneg_right h1.le hEp.le
  rw [e1]
  nlinarith

end PathStab

end PDEBase.Control

end
