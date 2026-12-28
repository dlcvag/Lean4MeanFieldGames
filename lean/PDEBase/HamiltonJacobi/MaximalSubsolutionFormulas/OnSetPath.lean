/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.MaximalSubsolutionFormulas
import PDEBase.HamiltonJacobi.StaticViscosityTest
import PDEBase.HamiltonJacobi.PerronStatic
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.LocalSmoothing
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.OnSetBasic

/-!
# Bounding a subsolution nonpositive on a closed set along a path that avoids the set

Step 1 of the proof of Theorem 2.47 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter2-HJ.tex`, lines 1740–1768), for a member `u` of
`constrainedSubsolutions H μ K` and an absolutely continuous path `γ` on `[a, b]` that stays in
`ℝⁿ \ K`: `u(γ(b)) - u(γ(a)) ≤ ∫ₐᵇ F` whenever `⟨q, γ'⟩ ≤ F + C η` for `H(γ, q) ≤ μ + η`.
This is the step of Theorems 2.53 and 2.54 (`chapter2-HJ.tex`, lines 1960–1985), which "follow
exactly" Theorems 2.47 and 2.49, applied after the last time the path is in `K`.

## Main declarations

* `PDEBase.HamiltonJacobi.subsolution_sub_le_integral_of_ac_ball`: the bound for a Lipschitz
  function that is a subsolution on a neighbourhood of the path.
* `PDEBase.HamiltonJacobi.constrained_sub_le_integral_of_ac`: the bound for a member of the
  class, along a path in `ℝⁿ \ K`.
* `PDEBase.HamiltonJacobi.exists_last_time_mem`: the last time a path is in a closed set.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- An absolutely continuous path `γ : ℝ → ℝⁿ` on `[a, b]` is differentiable at almost every point
of `(a, b)`. -/
theorem ae_differentiableAt_of_absolutelyContinuousOnInterval' {n : ℕ} {a b : ℝ} (hab : a < b)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ∀ᵐ s ∂(volume.restrict (Ioo a b)), DifferentiableAt ℝ γ s := by
  have hcoord : ∀ i : Fin n, ∀ᵐ s : ℝ, s ∈ uIcc a b → DifferentiableAt ℝ (fun s => γ s i) s := by
    intro i
    have hlip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) => x i) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      have := EuclideanSpace.norm_eq (x - y)
      calc |x i - y i| = ‖(x - y) i‖ := by simp
        _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
        _ = dist x y := (dist_eq_norm x y).symm
    exact (hlip.comp_absolutelyContinuousOnInterval hγ).ae_differentiableAt
  have hall : ∀ᵐ s : ℝ, ∀ i : Fin n, s ∈ uIcc a b → DifferentiableAt ℝ (fun s => γ s i) s :=
    ae_all_iff.mpr hcoord
  refine ae_restrict_of_ae_restrict_of_subset (s := Ioo a b) subset_rfl ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hall] with s hs hmem
  have hmem' : s ∈ uIcc a b := by
    rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hmem
  exact differentiableAt_euclidean.mpr fun i => hs i hmem'

/-- **Step 1 of Tran's Theorem 2.47 along a path in the set where `u` is a subsolution**
(`chapter2-HJ.tex`, lines 1740–1768): let `u` be a `K`-Lipschitz function that is a static
viscosity subsolution of `H(x, Du) - μ ≤ 0` on a set `N`, and `γ` an absolutely continuous path on
`[a, b]` with `closedBall (γ s) r₀ ⊆ N` for `s ∈ [a, b]`. If `⟨q, γ'(s)⟩ ≤ F(s) + C η` whenever
`H(γ(s), q) ≤ μ + η`, then `u(γ(b)) - u(γ(a)) ≤ ∫ₐᵇ F`. -/
theorem subsolution_sub_le_integral_of_ac_ball {n : ℕ} {K : NNReal}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LipschitzWith K u)
    {N : Set (EuclideanSpace ℝ (Fin n))}
    (hsub : IsStaticViscositySubsolution N (fun x _ p => H x p - μ) u)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {a b : ℝ} (hab : a < b) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hγN : ∀ s ∈ Icc a b, closedBall (γ s) r₀ ⊆ N)
    {F : ℝ → ℝ} (hF : IntervalIntegrable F volume a b) {C : ℝ}
    (hFγ : ∀ᵐ s ∂(volume.restrict (Ioo a b)), ∀ (q : EuclideanSpace ℝ (Fin n)) (η : ℝ),
      0 ≤ η → H (γ s) q ≤ μ + η → inner ℝ q (deriv γ s) ≤ F s + C * η) :
    u (γ b) - u (γ a) ≤ ∫ s in a..b, F s := by
  have hdiff := ae_differentiableAt_of_absolutelyContinuousOnInterval' hab hγ
  have hk : ∀ k : ℕ, u (γ b) - u (γ a) ≤
      (∫ s in a..b, F s) + (b - a) * (C * (1 / ((k : ℝ) + 1))) +
        2 * ((K : ℝ) * (1 / ((k : ℝ) + 1))) := by
    intro k
    obtain ⟨v, hv_smooth, hv_lip, hv_pde, hv_close⟩ :=
      exists_smooth_subsolution_approx_local hH_bdd hH_uc hH_conv hu hsub k hr₀
    have hvγ_ac : AbsolutelyContinuousOnInterval (v ∘ γ) a b :=
      hv_lip.comp_absolutelyContinuousOnInterval hγ
    have hFTC : ∫ s in a..b, deriv (v ∘ γ) s = v (γ b) - v (γ a) :=
      hvγ_ac.integral_deriv_eq_sub
    have hae_le : ∀ᵐ s ∂(volume.restrict (Ioo a b)),
        deriv (v ∘ γ) s ≤ F s + C * (1 / ((k : ℝ) + 1)) := by
      filter_upwards [hdiff, hFγ, ae_restrict_mem measurableSet_Ioo] with s hs hFs hsm
      have hv_diff : DifferentiableAt ℝ v (γ s) :=
        (hv_smooth.differentiable (by simp)) (γ s)
      have hcomp := hv_diff.hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt
      have hgrad_apply : fderiv ℝ v (γ s) (deriv γ s) =
          inner ℝ (gradient v (γ s)) (deriv γ s) := by
        rw [gradient]
        exact (InnerProductSpace.toDual_symm_apply).symm
      rw [hgrad_apply] at hcomp
      have hd : deriv (v ∘ γ) s = inner ℝ (gradient v (γ s)) (deriv γ s) := hcomp.deriv
      rw [hd]
      exact hFs _ _ (by positivity) (hv_pde (γ s) (hγN s (Ioo_subset_Icc_self hsm)))
    have hint_rhs : IntervalIntegrable (fun s => F s + C * (1 / ((k : ℝ) + 1))) volume a b :=
      hF.add intervalIntegrable_const
    have hae_Icc : ∀ᵐ s ∂(volume.restrict (Icc a b)),
        deriv (v ∘ γ) s ≤ F s + C * (1 / ((k : ℝ) + 1)) := by
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    have hmono := intervalIntegral.integral_mono_ae_restrict hab.le
      hvγ_ac.intervalIntegrable_deriv hint_rhs hae_Icc
    rw [hFTC, intervalIntegral.integral_add hF intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    have h1 := hv_close (γ b)
    have h2 := hv_close (γ a)
    have h1' := (abs_le.mp h1).1
    have h2' := (abs_le.mp h2).2
    linarith
  have hlim : Tendsto (fun k : ℕ => (∫ s in a..b, F s) +
      (b - a) * (C * (1 / ((k : ℝ) + 1))) + 2 * ((K : ℝ) * (1 / ((k : ℝ) + 1))))
      atTop (𝓝 ((∫ s in a..b, F s) + (b - a) * (C * 0) + 2 * ((K : ℝ) * 0))) := by
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact (tendsto_const_nhds.add (tendsto_const_nhds.mul (h0.const_mul C))).add
      ((h0.const_mul (K : ℝ)).const_mul 2)
  have := ge_of_tendsto' hlim hk
  simpa using this

section Constrained

variable {n : ℕ} {H : E n → E n → ℝ} {μ : ℝ} {K : Set (E n)}

/-- **Step 1 of Tran's Theorem 2.47 along a path in `ℝⁿ \ K`** (`chapter2-HJ.tex`,
lines 1740–1768, localized): a member `u` of `constrainedSubsolutions H μ K` satisfies
`u(γ(b)) - u(γ(a)) ≤ ∫ₐᵇ F` along an absolutely continuous path `γ` on `[a, b]` avoiding `K`,
whenever `⟨q, γ'⟩ ≤ F + C η` for `H(γ, q) ≤ μ + η`. -/
theorem constrained_sub_le_integral_of_ac {Cμ : ℝ≥0}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : E n) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hCμ : ∀ x p, H x p ≤ μ → ‖p‖ ≤ (Cμ : ℝ)) (hK : IsClosed K) {u : E n → ℝ}
    (hu : u ∈ constrainedSubsolutions H μ K) {a b : ℝ} (hab : a < b) {γ : ℝ → E n}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hγK : ∀ s ∈ Icc a b, γ s ∉ K) {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume a b) {C : ℝ}
    (hFγ : ∀ᵐ s ∂(volume.restrict (Ioo a b)), ∀ (q : E n) (η : ℝ),
      0 ≤ η → H (γ s) q ≤ μ + η → inner ℝ q (deriv γ s) ≤ F s + C * η) :
    u (γ b) - u (γ a) ≤ ∫ s in a..b, F s := by
  have hγc : ContinuousOn γ (Icc a b) := by
    have := hγ.continuousOn
    rwa [uIcc_of_le hab.le] at this
  set Γ : Set (E n) := γ '' Icc a b with hΓ
  have hΓc : IsCompact Γ := isCompact_Icc.image_of_continuousOn hγc
  have hΓne : Γ.Nonempty := ⟨γ a, mem_image_of_mem _ (left_mem_Icc.2 hab.le)⟩
  have hΓK : Γ ⊆ Kᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    exact hγK s hs
  obtain ⟨δ, hδ, hthick⟩ := hΓc.exists_thickening_subset_open hK.isOpen_compl hΓK
  set A : Set (E n) := cthickening (δ / 2) Γ with hA
  have hAc : IsCompact A := hΓc.cthickening
  have hAeq : A = ⋃ x ∈ Γ, closedBall x (δ / 2) :=
    hΓc.cthickening_eq_biUnion_closedBall (by positivity)
  have hΓA : Γ ⊆ A := self_subset_cthickening Γ
  have hball : ∀ b' ∈ A, ball b' (δ / 2) ⊆ Kᶜ := by
    intro b' hb' w hw
    rw [hAeq] at hb'
    obtain ⟨x, hx, hbx⟩ := mem_iUnion₂.mp hb'
    refine hthick (mem_thickening_iff.2 ⟨x, hx, ?_⟩)
    have h1 : dist w b' < δ / 2 := mem_ball.mp hw
    have h2 : dist b' x ≤ δ / 2 := mem_closedBall.mp hbx
    calc dist w x ≤ dist w b' + dist b' x := dist_triangle _ _ _
      _ < δ := by linarith
  obtain ⟨M, hM⟩ := (hAc.image_of_continuousOn hu.1.continuousOn).isBounded.exists_norm_le
  have hM' : ∀ x ∈ A, |u x| ≤ M := fun x hx => by
    simpa using hM (u x) (mem_image_of_mem u hx)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' _ (hΓA hΓne.some_mem))
  -- `u` is Lipschitz on `A`
  let C' : ℝ≥0 := max Cμ (4 * M / δ).toNNReal
  have hC'1 : (Cμ : ℝ) ≤ C' := NNReal.coe_le_coe.2 (le_max_left _ _)
  have hC'2 : 4 * M / δ ≤ C' := by
    have : (((4 * M / δ).toNNReal : ℝ≥0) : ℝ) ≤ C' := NNReal.coe_le_coe.2 (le_max_right _ _)
    exact le_trans (Real.le_coe_toNNReal _) this
  have hLip : LipschitzOnWith C' u A := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq]
    by_cases hxy : dist x y < δ / 2
    · have h1 := constrained_sub_le_of_ball hCμ hu (hball y hy) (mem_ball.2 hxy)
      have h2 := constrained_sub_le_of_ball hCμ hu (hball x hx) (mem_ball.2 (by
        rw [dist_comm]; exact hxy))
      rw [← dist_eq_norm] at h1 h2
      rw [dist_comm] at h2
      rw [abs_le]
      have hd := dist_nonneg (x := x) (y := y)
      have hm := mul_le_mul_of_nonneg_right hC'1 hd
      constructor <;> linarith
    · push Not at hxy
      have h1 := hM' x hx
      have h2 := hM' y hy
      have : |u x - u y| ≤ 2 * M := by
        calc |u x - u y| ≤ |u x| + |u y| := abs_sub _ _
          _ ≤ 2 * M := by linarith
      refine this.trans ?_
      have h3 : 2 * M ≤ (4 * M / δ) * dist x y := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        nlinarith [mul_le_mul_of_nonneg_left hxy hM0]
      exact h3.trans (mul_le_mul_of_nonneg_right hC'2 dist_nonneg)
  obtain ⟨g, hg, hgeq⟩ := hLip.extend_real
  -- `g` is a subsolution on the open neighbourhood `N` of the path
  set N : Set (E n) := thickening (δ / 2) Γ with hN
  have hNo : IsOpen N := isOpen_thickening
  have hNA : N ⊆ A := thickening_subset_cthickening _ _
  have hNK : N ⊆ Kᶜ := fun z hz => hball z (hNA hz) (mem_ball_self (by positivity))
  have hsubg : IsStaticViscositySubsolution N (fun x _ p => H x p - μ) g := by
    rw [isStaticViscositySubsolution_iff_of_isOpen hNo]
    intro z hz p hp
    have heq : g =ᶠ[𝓝 z] u := by
      filter_upwards [hNo.mem_nhds hz] with w hw
      exact (hgeq (hNA hw)).symm
    rw [frechetSuperdiff_congr_eventuallyEq heq] at hp
    have h := hu.2.2.1.le_zero (hNK hz) hp
    have hgz : g z = u z := (hgeq (hNA hz)).symm
    simpa [hgz] using h
  have hγN : ∀ s ∈ Icc a b, closedBall (γ s) (δ / 4) ⊆ N := by
    intro s hs w hw
    refine mem_thickening_iff.2 ⟨γ s, mem_image_of_mem γ hs, ?_⟩
    have := mem_closedBall.mp hw
    linarith
  have key := subsolution_sub_le_integral_of_ac_ball hH_bdd hH_uc hH_conv hg hsubg
    (r₀ := δ / 4) (by positivity) hab hγ hγN hF hFγ
  have hb : γ b ∈ A := hΓA (mem_image_of_mem γ (right_mem_Icc.2 hab.le))
  have ha : γ a ∈ A := hΓA (mem_image_of_mem γ (left_mem_Icc.2 hab.le))
  rwa [← hgeq hb, ← hgeq ha] at key

end Constrained

/-- **The last time a path is in a closed set**: if `γ` is continuous on `[0, t]`, `γ(0) ∈ K` and
`γ(t) ∉ K` for a closed `K`, there is `τ ∈ [0, t)` with `γ(τ) ∈ K` and `γ(s) ∉ K` for every
`s ∈ (τ, t]`. -/
theorem exists_last_time_mem {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    {t : ℝ} (ht : 0 < t) {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : ContinuousOn γ (Icc 0 t))
    (hγ0 : γ 0 ∈ K) (hγt : γ t ∉ K) :
    ∃ τ ∈ Ico (0 : ℝ) t, γ τ ∈ K ∧ ∀ s ∈ Ioc τ t, γ s ∉ K := by
  set T : Set ℝ := Icc 0 t ∩ γ ⁻¹' K with hT
  have hTc : IsClosed T := hγ.preimage_isClosed_of_isClosed isClosed_Icc hK
  have hTne : T.Nonempty := ⟨0, left_mem_Icc.2 ht.le, hγ0⟩
  have hTb : BddAbove T := ⟨t, fun s hs => hs.1.2⟩
  have hτ : sSup T ∈ T := hTc.csSup_mem hTne hTb
  have hτt : sSup T ≤ t := csSup_le hTne fun s hs => hs.1.2
  have hτne : sSup T ≠ t := fun h => by
    have := hτ.2
    rw [Set.mem_preimage, h] at this
    exact hγt this
  refine ⟨sSup T, ⟨hτ.1.1, lt_of_le_of_ne hτt hτne⟩, hτ.2, fun s hs hsK => ?_⟩
  have : s ≤ sSup T := le_csSup hTb ⟨⟨(hτ.1.1.trans hs.1.le), hs.2⟩, hsK⟩
  exact absurd hs.1 (not_lt.2 this)

end PDEBase.HamiltonJacobi

end
