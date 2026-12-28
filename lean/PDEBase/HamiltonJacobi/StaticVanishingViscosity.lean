/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.SecondOrderTest
import PDEBase.HamiltonJacobi.StaticViscosityTest
import PDEBase.HamiltonJacobi.StrictExtremaStability
import PDEBase.HamiltonJacobi.StaticViscousRateAux

/-!
# The static vanishing viscosity limit (the stability half of Corollary 1.28)

Packet `TRAN-STATIC-VISCOUS`, item C.  Corollary 1.28 of H. V. Tran, *Hamilton–Jacobi Equations:
Theory and Applications* (`chapter1-HJ.tex`, lines 1441 to 1445) obtains a Lipschitz viscosity
solution of the static problem `u + H(x, Du) = 0` as a limit, by the Arzelà–Ascoli theorem, of the
bounded smooth solutions `uᵋ` of `u + H(x, Du) = ε Δu`, whose gradients are bounded independently
of `ε` (the exercise before it).  This file proves the limit half.

## Statement (`static_vanishing_viscosity`)

Let `H` be continuous on `ℝⁿ × ℝⁿ`, `εₖ > 0`, `εₖ → 0`, and `uₖ ∈ C²(ℝⁿ)` with
`uₖ + H(x, Duₖ) = εₖ Δuₖ` everywhere, `|uₖ| ≤ C` and `‖Duₖ‖ ≤ C`.  Then there are a strictly
increasing `σ` and a function `u` with `u_{σ j} → u` locally uniformly, `|u| ≤ C`,
`|u(x) - u(y)| ≤ C ‖x - y‖` and `u` a static viscosity solution of `u + H(x, Du) = 0` in `ℝⁿ`.

## The route (the static twin of `VanishingViscosity.lean`)

* Arzelà–Ascoli by balls and a diagonal extraction: `exists_subseq_tendstoLocallyUniformly`.
* Subsolution: with a `C^∞` test function `φ` and `g - φ` having a local maximum at `x₀`, add
  `‖x - x₀‖²` to make the maximum strict (`isStaticViscositySubsolution_iff_contDiff_infty`);
  `exists_isLocalMax_subseq_tendsto_of_strictLocalMax` gives local maxima `zₖ → x₀` of `uₖ - ψ`; at
  `zₖ`, `Duₖ = Dψ` and `Δuₖ ≤ Δψ`, so `uₖ + H(x, Dψ) ≤ εₖ Δψ`; let `k → ∞` (here `εₖ Δψ(zₖ) → 0`
  because `Δψ` is continuous, not because `εₖ Δuₖ` is small).
* Supersolution: the subsolution argument for `-uₖ` and `H̃(x, p) = -H(x, -p)`.

No time variable; `H` depends on `x`, as the book's equation does (the evolution file treats only
`H = H(p)`).
-/

open InnerProductSpace Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace PDEBase.HamiltonJacobi

variable {n : ℕ}

section Compactness

/-- **Arzelà–Ascoli with a diagonal extraction on `ℝⁿ`.**  A sequence of functions that is
uniformly bounded and uniformly Lipschitz has a subsequence converging locally uniformly. -/
theorem exists_subseq_tendstoLocallyUniformly (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {M L : ℝ}
    (hb : ∀ k x, |f k x| ≤ M) (hl : ∀ k x y, |f k x - f k y| ≤ L * ‖x - y‖) :
    ∃ (σ : ℕ → ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ), StrictMono σ ∧
      TendstoLocallyUniformly (fun j => f (σ j)) g atTop := by
  set B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun N => closedBall 0 (N : ℝ) with hB
  haveI : ∀ N : ℕ, CompactSpace (B N) := fun N =>
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hlip : ∀ N k, LipschitzWith L.toNNReal (fun p : B N => f k p.1) := by
    intro N k
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    have h := hl k p.1 q.1
    rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
    refine h.trans ?_
    calc L * ‖p.1 - q.1‖ ≤ ((L.toNNReal : ℝ)) * ‖(p : EuclideanSpace ℝ (Fin n)) - q‖ :=
          mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _)
      _ = _ := rfl
  let r : ∀ N, ℕ → BoundedContinuousFunction (B N) ℝ := fun N k =>
    BoundedContinuousFunction.mkOfCompact ⟨fun p => f k p.1, (hlip N k).continuous⟩
  have hr : ∀ N k p, r N k p = f k p.1 := fun N k p => rfl
  have hcl : ∀ N, IsCompact (closure (Set.range (r N))) := by
    intro N
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc
      (Set.range (r N)) ?_ ?_
    · rintro g x ⟨k, rfl⟩
      rw [hr]
      exact abs_le.mp (hb k x.1)
    · have hl' : ∀ g : Set.range (r N),
          LipschitzWith L.toNNReal ((g : BoundedContinuousFunction (B N) ℝ) : B N → ℝ) := by
        rintro ⟨_, k, rfl⟩
        exact hlip N k
      exact (LipschitzWith.uniformEquicontinuous _ _ hl').equicontinuous
  have hS : IsCompact (Set.pi univ (fun N => closure (Set.range (r N)))) :=
    isCompact_univ_pi hcl
  obtain ⟨a, -, σ, hσ, hlim⟩ := hS.tendsto_subseq (x := fun k N => r N k)
    (fun k N _ => subset_closure ⟨k, rfl⟩)
  have hlimN : ∀ N, Tendsto (fun k => r N (σ k)) atTop (𝓝 (a N)) :=
    fun N => tendsto_pi_nhds.mp hlim N
  have hex : ∀ x : EuclideanSpace ℝ (Fin n), ∃ N : ℕ, x ∈ B N := fun x =>
    ⟨⌈‖x‖⌉₊, by rw [hB]; simpa using Nat.le_ceil ‖x‖⟩
  have hpt : ∀ N (p : EuclideanSpace ℝ (Fin n)) (hp : p ∈ B N),
      Tendsto (fun k => f (σ k) p) atTop (𝓝 (a N ⟨p, hp⟩)) := by
    intro N p hp
    have hc : Continuous fun f : BoundedContinuousFunction (B N) ℝ => f ⟨p, hp⟩ :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun f g => by
        rw [NNReal.coe_one, one_mul]
        exact BoundedContinuousFunction.dist_coe_le_dist _).continuous
    exact (hc.tendsto (a N)).comp (hlimN N)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun p =>
    a (Classical.choose (hex p)) ⟨p, Classical.choose_spec (hex p)⟩
  have hg : ∀ N (p : EuclideanSpace ℝ (Fin n)) (hp : p ∈ B N), g p = a N ⟨p, hp⟩ := by
    intro N p hp
    exact tendsto_nhds_unique (hpt _ p _) (hpt N p hp)
  refine ⟨σ, g, hσ, ?_⟩
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hKN : K ⊆ B ⌈R⌉₊ := fun x hx => by
    have := hR hx
    rw [hB]
    simp only [mem_closedBall, dist_zero_right] at this ⊢
    exact this.trans (Nat.le_ceil R)
  refine TendstoUniformlyOn.mono ?_ hKN
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  filter_upwards [Metric.tendsto_nhds.mp (hlimN ⌈R⌉₊) e he] with k hk p hp
  rw [hg _ p hp]
  show dist (a _ ⟨p, hp⟩) (r _ (σ k) ⟨p, hp⟩) < e
  calc dist (a _ ⟨p, hp⟩) (r _ (σ k) ⟨p, hp⟩) ≤ dist (a _) (r _ (σ k)) :=
        BoundedContinuousFunction.dist_coe_le_dist _
    _ < e := by rw [dist_comm]; exact hk

end Compactness

section Limit

/-- Evaluating a locally uniformly convergent sequence along a convergent sequence of points. -/
theorem tendsto_apply_of_tendstoLocallyUniformly {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hlim : TendstoLocallyUniformly u g atTop)
    (hg : Continuous g) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    {w : ℕ → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hw : Tendsto w atTop (𝓝 x₀)) :
    Tendsto (fun m => u (σ m) (w m)) atTop (𝓝 (g x₀)) := by
  rw [Metric.tendsto_nhds]
  intro e he
  have hK : IsCompact (closedBall x₀ 1) := isCompact_closedBall _ _
  have hunif := (tendstoLocallyUniformly_iff_forall_isCompact.mp hlim) _ hK
  have h1 := Metric.tendstoUniformlyOn_iff.mp hunif (e / 2) (half_pos he)
  have h2 : ∀ᶠ m in atTop, w m ∈ closedBall x₀ 1 :=
    hw.eventually (closedBall_mem_nhds x₀ one_pos)
  have h3 : ∀ᶠ m in atTop, dist (g (w m)) (g x₀) < e / 2 :=
    ((hg.tendsto x₀).comp hw).eventually (Metric.ball_mem_nhds _ (half_pos he))
  filter_upwards [hσ.eventually h1, h2, h3] with m hm1 hm2 hm3
  have := hm1 (w m) hm2
  calc dist (u (σ m) (w m)) (g x₀) ≤ dist (u (σ m) (w m)) (g (w m)) + dist (g (w m)) (g x₀) :=
        dist_triangle _ _ _
    _ < e / 2 + e / 2 := by rw [dist_comm] at this; exact add_lt_add this hm3
    _ = e := by ring

/-- At a local maximum of `uₖ - ψ` the viscous inequality becomes
`uₖ + H(x, Dψ) ≤ εₖ Δψ`. -/
theorem static_viscous_ineq_at_localMax
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {ε : ℝ} (hε : 0 < ε) {u ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (hψ : ContDiff ℝ 2 ψ)
    (hineq : ∀ x, u x + H x (gradient u x) ≤
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1))
    {z : EuclideanSpace ℝ (Fin n)} (hmax : IsLocalMax (fun y => u y - ψ y) z) :
    u z + H z (gradient ψ z) ≤
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ ψ) z (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := by
  have hfd0 : fderiv ℝ (fun y => u y - ψ y) z = 0 := hmax.fderiv_eq_zero
  rw [fderiv_fun_sub (hu.differentiable (by simp) z) (hψ.differentiable (by simp) z)] at hfd0
  have hfd : fderiv ℝ u z = fderiv ℝ ψ z := sub_eq_zero.mp hfd0
  have hgrad : gradient u z = gradient ψ z := by simp [gradient, hfd]
  have hc2 : ContDiffAt ℝ 2 (fun y => u y - ψ y) z := (hu.sub hψ).contDiffAt
  have hn : ∀ i : Fin n, fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) ≤ fderiv ℝ (fderiv ℝ ψ) z (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := by
    intro i
    have h1 := PDEBase.hessian_apply_self_nonpos_of_isLocalMax hc2 hmax
      (EuclideanSpace.single i (1 : ℝ))
    rw [PDEBase.fderiv_fderiv_sub_apply' hu hψ] at h1
    linarith
  have h2 : ∑ i : Fin n, fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) ≤ ∑ i : Fin n, fderiv ℝ (fderiv ℝ ψ) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) :=
    Finset.sum_le_sum fun i _ => hn i
  have h3 := hineq z
  rw [hgrad] at h3
  have h4 := mul_le_mul_of_nonneg_left h2 hε.le
  linarith

/-- **The subsolution test for the limit.**  If `uₖ + H(x, Duₖ) ≤ εₖ Δuₖ` (`εₖ > 0`, `εₖ → 0`),
`uₖ ∈ C²`, and `uₖ → g` locally uniformly with `g` continuous, then for every `C^∞` function `φ`
such that `g - φ` has a local maximum at `x₀`, `g(x₀) + H(x₀, Dφ(x₀)) ≤ 0`.
Source: the static twin of the proof of Theorem 1.13, `chapter1-HJ.tex`, lines 677 to 700. -/
theorem static_limit_subsolution_test
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : Continuous fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => H q.1 q.2)
    {ε : ℕ → ℝ} (hεpos : ∀ k, 0 < ε k) (hεt : Tendsto ε atTop (𝓝 0))
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ k, ContDiff ℝ 2 (u k))
    (hineq : ∀ k x, u k x + H x (gradient (u k) x) ≤
      ε k * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (u k)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g)
    (hlim : TendstoLocallyUniformly u g atTop) :
    ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → ∀ x₀,
      IsLocalMax (fun y => g y - φ y) x₀ → g x₀ + H x₀ (gradient φ x₀) ≤ 0 := by
  intro φ hφ x₀ hmax
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun z => φ z + ‖z - x₀‖ ^ 2 with hψdef
  have hψ : ContDiff ℝ ∞ ψ := hφ.add (contDiff_sqDist x₀)
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have hgrad : gradient ψ x₀ = gradient φ x₀ := by
    refine gradient_eq_of_forall fun v => ?_
    have hd1 : DifferentiableAt ℝ φ x₀ := (hφ.differentiable (by simp)) x₀
    have hd2 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) => ‖z - x₀‖ ^ 2) x₀ :=
      ((contDiff_sqDist (n := n) x₀ (k := 1)).differentiable (by simp)) x₀
    rw [hψdef, fderiv_fun_add hd1 hd2, ContinuousLinearMap.add_apply, fderiv_sqDist_apply,
      sub_self, inner_zero_left, mul_zero, add_zero, PDEBase.inner_gradient_eq]
  have hstrict : ∀ᶠ y in 𝓝[≠] x₀, g y - ψ y < g x₀ - ψ x₀ := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hmax] with y hy hne
    have hpos : 0 < ‖y - x₀‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    simp only [hψdef, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at hy ⊢
    linarith
  obtain ⟨z, σ, hσ, hev, hzt⟩ := exists_isLocalMax_subseq_tendsto_of_strictLocalMax
    (fun k => (hu k).continuous) hψ.continuous hlim hstrict
  have hineqψ : ∀ᶠ m in atTop, u (σ m) (z (σ m)) + H (z (σ m)) (gradient ψ (z (σ m))) ≤
      ε (σ m) * ∑ i : Fin n, fderiv ℝ (fderiv ℝ ψ) (z (σ m)) (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := by
    filter_upwards [hσ.tendsto_atTop.eventually hev] with m hm
    exact static_viscous_ineq_at_localMax (hεpos _) (hu _) hψ2 (hineq _) hm
  -- limits
  have hzt' : Tendsto (fun m => z (σ m)) atTop (𝓝 x₀) := hzt
  have hgc : Continuous (gradient ψ) := by
    have : gradient ψ = fun y => (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ ψ y) := rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp
      (hψ.continuous_fderiv (by simp))
  have hL : Continuous fun w : EuclideanSpace ℝ (Fin n) =>
      ∑ i : Fin n, fderiv ℝ (fderiv ℝ ψ) w (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := by
    have h2 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ2.fderiv_right (m := 1) (by norm_num)
    have hc : Continuous (fderiv ℝ (fderiv ℝ ψ)) := h2.continuous_fderiv (by simp)
    refine continuous_finset_sum _ fun i _ => ?_
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.single i (1 : ℝ))).continuous.comp hc)
  have h1 := tendsto_apply_of_tendstoLocallyUniformly hlim hg hσ.tendsto_atTop hzt'
  have h2 : Tendsto (fun m => H (z (σ m)) (gradient ψ (z (σ m)))) atTop
      (𝓝 (H x₀ (gradient ψ x₀))) := by
    have := (hH.tendsto (x₀, gradient ψ x₀)).comp
      (hzt'.prodMk_nhds ((hgc.tendsto x₀).comp hzt'))
    exact this
  have h3 : Tendsto (fun m => ε (σ m) * ∑ i : Fin n, fderiv ℝ (fderiv ℝ ψ) (z (σ m))
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) atTop (𝓝 0) := by
    have := (hεt.comp hσ.tendsto_atTop).mul ((hL.tendsto x₀).comp hzt')
    simpa using this
  have := le_of_tendsto_of_tendsto (h1.add h2) h3 hineqψ
  rw [hgrad] at this
  exact this

end Limit

section Main

/-- **The static vanishing viscosity limit** (the stability half of Corollary 1.28 of Tran's book).
Source: `chapter1-HJ.tex`, Corollary `Lipschitz of u_varepsilon and u in Bernstein method`, lines
1441 to 1445 (the book says: let `ε → 0` and use Arzelà–Ascoli), with the static twin of the
proof of Theorem 1.13 (lines 677 to 700).

Let `H` be continuous, `εₖ > 0`, `εₖ → 0`, `uₖ ∈ C²(ℝⁿ)` with `uₖ + H(x, Duₖ) = εₖ Δuₖ` on `ℝⁿ`,
`|uₖ| ≤ C` and `‖Duₖ‖ ≤ C` for all `k`.  Then a subsequence converges locally uniformly to a
bounded `C`-Lipschitz static viscosity solution of `u + H(x, Du) = 0` in `ℝⁿ`.

Differences from the book: `H` is only continuous (the book's coercive `H` is `C²` with BUC
bounds); the solutions and the uniform bounds are hypotheses. -/
theorem static_vanishing_viscosity
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : Continuous fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => H q.1 q.2)
    {ε : ℕ → ℝ} (hεpos : ∀ k, 0 < ε k) (hεt : Tendsto ε atTop (𝓝 0))
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ k, ContDiff ℝ 2 (u k))
    (heq : ∀ k x, u k x + H x (gradient (u k) x) -
      ε k * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (u k)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) = 0)
    {C : ℝ} (hbd : ∀ k x, |u k x| ≤ C) (hgr : ∀ k x, ‖gradient (u k) x‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ), StrictMono σ ∧
      TendstoLocallyUniformly (fun j => u (σ j)) g atTop ∧ (∀ x, |g x| ≤ C) ∧
      (∀ x y, |g x - g y| ≤ C * ‖x - y‖) ∧
      IsStaticViscositySolution Set.univ (fun x r p => r + H x p) g := by
  -- uniform Lipschitz bound
  have hlip : ∀ k x y, |u k x - u k y| ≤ C * ‖x - y‖ := by
    intro k x y
    have hcv : Convex ℝ (univ : Set (EuclideanSpace ℝ (Fin n))) := convex_univ
    have h := hcv.norm_image_sub_le_of_norm_fderiv_le
      (f := u k) (C := C) (fun z _ => (hu k).differentiable (by simp) z)
      (fun z _ => by rw [← norm_gradient_eq]; exact hgr k z) (mem_univ y) (mem_univ x)
    rw [Real.norm_eq_abs] at h
    simpa [mul_comm] using h
  obtain ⟨σ, g, hσ, hlim⟩ := exists_subseq_tendstoLocallyUniformly u hbd hlip
  have hgc : Continuous g :=
    hlim.continuous (Eventually.of_forall fun j => (hu _).continuous).frequently
  have hpt : ∀ x, Tendsto (fun j => u (σ j) x) atTop (𝓝 (g x)) := fun x =>
    tendsto_apply_of_tendstoLocallyUniformly hlim hgc tendsto_id
      (tendsto_const_nhds (x := x))
  refine ⟨σ, g, hσ, hlim, fun x => ?_, fun x y => ?_, ?_⟩
  · exact le_of_tendsto (hpt x).abs (Eventually.of_forall fun j => hbd _ x)
  · exact le_of_tendsto ((hpt x).sub (hpt y)).abs (Eventually.of_forall fun j => hlip _ x y)
  have hεσ : Tendsto (fun j => ε (σ j)) atTop (𝓝 0) := hεt.comp hσ.tendsto_atTop
  have hF : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) =>
      q.2.1 + H q.1 q.2.2) (univ ×ˢ univ ×ˢ univ) := by
    refine Continuous.continuousOn ?_
    exact (continuous_fst.comp continuous_snd).add
      (hH.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  refine ⟨?_, ?_⟩
  · -- subsolution
    rw [isStaticViscositySubsolution_iff_contDiff_infty isOpen_univ hF hgc.continuousOn]
    intro φ hφ x₀ _ hmax
    exact static_limit_subsolution_test hH (fun j => hεpos _) hεσ (fun j => hu _)
      (fun j x => by linarith [heq (σ j) x]) hgc hlim φ hφ x₀ hmax
  · -- supersolution, by reflection
    rw [isStaticViscositySupersolution_iff_contDiff_infty isOpen_univ hF hgc.continuousOn]
    intro φ hφ x₀ _ hmin
    have hlim' : TendstoLocallyUniformly (fun j x => -u (σ j) x) (fun x => -g x) atTop :=
      uniformContinuous_neg.comp_tendstoLocallyUniformly hlim
    have hH' : Continuous fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        -H q.1 (-q.2) := by
      exact (hH.comp (continuous_fst.prodMk continuous_snd.neg)).neg
    have h := static_limit_subsolution_test (H := fun x p => -H x (-p)) hH' (fun j => hεpos _)
      hεσ (u := fun j x => -u (σ j) x) (fun j => (hu _).neg)
      (fun j x => by
        rw [gradient_neg_fun, neg_neg]
        simp only [fderiv_fderiv_neg_fun, Finset.sum_neg_distrib, mul_neg]
        linarith [heq (σ j) x])
      (g := fun x => -g x) (hgc.neg : Continuous fun x => -g x) hlim' (fun z => -φ z) hφ.neg x₀
      (by
        filter_upwards [hmin] with z hz
        beta_reduce at hz ⊢
        linarith)
    rw [gradient_neg_fun] at h
    beta_reduce at h ⊢
    simp only [neg_neg] at h
    linarith

end Main

end PDEBase.HamiltonJacobi

end
