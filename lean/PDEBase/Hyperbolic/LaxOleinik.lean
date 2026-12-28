/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The Lax–Oleinik Formula for 1D Scalar Conservation Laws

This file formalizes the Lax–Oleinik formula for the one-dimensional scalar conservation law
`u_t + F(u)_x = 0` with `u(x, 0) = g(x)`, following Evans, *Partial Differential Equations*,
second edition (2010), Section 3.4.2, Theorem 1 (printed p. 145; proof pp. 145–147).

We work directly on `ℝ` (rather than `EuclideanSpace ℝ (Fin 1)` via
`PDEBase.HamiltonJacobi.HopfLax`) so that the monotonicity of the minimizer `x ↦ y(x, t)` and the
1D Legendre transform `L(v) = sup_p (v p - F(p))` are stated with standard real intervals and
`Monotone`.

## Main definitions

* `PDEBase.Hyperbolic.legendreTransform1D`: the 1D Legendre transform `L(v) = sSup {v * p - F p}`.
* `PDEBase.Hyperbolic.hopfLax1D`: the 1D Hopf–Lax function for the primitive `h(y) = ∫₀ʸ g`.
* `PDEBase.Hyperbolic.laxOleinikMinimizer`: the smallest minimizer `y(x, t)` in `hopfLax1D`.
* `PDEBase.Hyperbolic.laxOleinikSol`: the Lax–Oleinik solution `u(x, t) = (F')⁻¹((x - y) / t)`.

## Main results

* `PDEBase.Hyperbolic.laxOleinik_theorem`: Evans §3.4.2 Theorem 1 (p. 145):
  (i) for each `t > 0`, `laxOleinikMinimizer F g x t` attains `hopfLax1D F g x t`, and the
      minimizer is unique for all but countably many `x ∈ ℝ`;
  (ii) `x ↦ laxOleinikMinimizer F g x t` is nondecreasing (`Monotone`);
  (iii) for a.e. `x ∈ ℝ` (in fact at every continuity point of `y(·, t)`),
        `HasDerivAt (fun z => hopfLax1D F g z t) (laxOleinikSol F g x t) x`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology

namespace PDEBase.Hyperbolic

/-- The one-dimensional Legendre transform `L(v) = sup_{p ∈ ℝ} (v * p - F(p))`. -/
def legendreTransform1D (F : ℝ → ℝ) (v : ℝ) : ℝ :=
  sSup (Set.range fun p : ℝ => v * p - F p)

/-- The one-dimensional Hopf–Lax function for the primitive `h(y) = ∫ s in 0..y, g s` of `g`:
`w(x, t) = inf_{y ∈ ℝ} (t * L((x - y) / t) + ∫ s in 0..y, g s)`. -/
def hopfLax1D (F g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  sInf (Set.range fun y : ℝ => t * legendreTransform1D F ((x - y) / t) + ∫ s in (0 : ℝ)..y, g s)

/-- The smallest minimizer `y(x, t)` attaining `hopfLax1D F g x t`. -/
def laxOleinikMinimizer (F g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  sInf {y : ℝ | t * legendreTransform1D F ((x - y) / t) + ∫ s in (0 : ℝ)..y, g s =
    hopfLax1D F g x t}

/-- The Lax–Oleinik formula `u(x, t) = (F')⁻¹((x - y(x, t)) / t)`. -/
def laxOleinikSol (F g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  Function.invFun (deriv F) ((x - laxOleinikMinimizer F g x t) / t)

section UniformlyConvexFlux

private lemma deriv_F_lower_bound {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ}
    (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p) {p q : ℝ} (hpq : p ≤ q) :
    θ * (q - p) ≤ deriv F q - deriv F p := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · simp
  · have hu2 : ContDiff ℝ (((1 : ℕ∞) : WithTop ℕ∞) + 1) F := by
      simpa [one_add_one_eq_two] using hF
    have hF'_c1 : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.mp hu2).2.2
    have hF'_diff : Differentiable ℝ (deriv F) := hF'_c1.differentiable one_ne_zero
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (deriv F) (deriv (deriv F)) hlt
      hF'_diff.continuous.continuousOn (fun z _ => (hF'_diff z).hasDerivAt)
    have hle := hF_conv c
    rw [hc, le_div_iff₀ (sub_pos.mpr hlt)] at hle
    exact hle

lemma deriv_F_strictMono {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ} (hθ : 0 < θ)
    (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p) :
    StrictMono (deriv F) := fun p q hlt => by
  have h := deriv_F_lower_bound hF hF_conv hlt.le
  have hpos : 0 < θ * (q - p) := mul_pos hθ (sub_pos.mpr hlt)
  linarith

lemma deriv_F_bijective {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ} (hθ : 0 < θ)
    (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p) :
    Function.Bijective (deriv F) := by
  have hstrict : StrictMono (deriv F) := deriv_F_strictMono hF hθ hF_conv
  refine ⟨hstrict.injective, fun v => ?_⟩
  have hu2 : ContDiff ℝ (((1 : ℕ∞) : WithTop ℕ∞) + 1) F := by
    simpa [one_add_one_eq_two] using hF
  have hF'_cont : Continuous (deriv F) := (contDiff_succ_iff_deriv.mp hu2).2.2.continuous
  let R : ℝ := (|v - deriv F 0| + 1) / θ
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hlo : deriv F (-R) ≤ v := by
    have h := deriv_F_lower_bound hF hF_conv (show -R ≤ 0 by linarith)
    have hmul : θ * (0 - -R) = |v - deriv F 0| + 1 := by
      dsimp only [R]; field_simp [hθ.ne']; ring
    have habs := neg_abs_le (v - deriv F 0)
    linarith
  have hhi : v ≤ deriv F R := by
    have h := deriv_F_lower_bound hF hF_conv (show 0 ≤ R by linarith)
    have hmul : θ * (R - 0) = |v - deriv F 0| + 1 := by
      dsimp only [R]; field_simp [hθ.ne']; ring
    have habs := le_abs_self (v - deriv F 0)
    linarith
  have hmem : v ∈ Icc (deriv F (-R)) (deriv F R) := ⟨hlo, hhi⟩
  obtain ⟨p, _, hp⟩ := intermediate_value_Icc (show -R ≤ R by linarith) hF'_cont.continuousOn hmem
  exact ⟨p, hp⟩

lemma deriv_invFun_deriv_F {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ} (hθ : 0 < θ)
    (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p) (v : ℝ) :
    deriv F (Function.invFun (deriv F) v) = v :=
  Function.rightInverse_invFun (deriv_F_bijective hF hθ hF_conv).2 v

lemma invFun_deriv_F_strictMono {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ} (hθ : 0 < θ)
    (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p) :
    StrictMono (Function.invFun (deriv F)) := by
  intro v₁ v₂ hlt
  by_contra hnot
  push Not at hnot
  have hle := (deriv_F_strictMono hF hθ hF_conv).monotone hnot
  rw [deriv_invFun_deriv_F hF hθ hF_conv v₂, deriv_invFun_deriv_F hF hθ hF_conv v₁] at hle
  linarith

lemma invFun_deriv_F_sub_le {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ} (hθ : 0 < θ)
    (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p) {v₁ v₂ : ℝ} (h : v₁ ≤ v₂) :
    Function.invFun (deriv F) v₂ - Function.invFun (deriv F) v₁ ≤ θ⁻¹ * (v₂ - v₁) := by
  have hmono : Function.invFun (deriv F) v₁ ≤ Function.invFun (deriv F) v₂ :=
    (invFun_deriv_F_strictMono hF hθ hF_conv).monotone h
  have hlb := deriv_F_lower_bound hF hF_conv hmono
  rw [deriv_invFun_deriv_F hF hθ hF_conv v₂, deriv_invFun_deriv_F hF hθ hF_conv v₁] at hlb
  have := mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr hθ.le)
  rw [← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul] at this
  exact this

private lemma invFun_deriv_F_continuous {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ} (hθ : 0 < θ)
    (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p) :
    Continuous (Function.invFun (deriv F)) := by
  have hlip : LipschitzWith (⟨θ⁻¹, inv_nonneg.mpr hθ.le⟩ : NNReal)
      (Function.invFun (deriv F)) := by
    refine LipschitzWith.of_dist_le_mul fun v₁ v₂ => ?_
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total v₁ v₂ with h | h
    · have h1 := (invFun_deriv_F_strictMono hF hθ hF_conv).monotone h
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact invFun_deriv_F_sub_le hF hθ hF_conv h
    · have h1 := (invFun_deriv_F_strictMono hF hθ hF_conv).monotone h
      rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr h)]
      exact invFun_deriv_F_sub_le hF hθ hF_conv h
  exact hlip.continuous

private lemma legendreTransform1D_eq {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ} (hθ : 0 < θ)
    (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p) (v : ℝ) :
    legendreTransform1D F v =
      v * Function.invFun (deriv F) v - F (Function.invFun (deriv F) v) := by
  let p₀ : ℝ := Function.invFun (deriv F) v
  have hp₀ : deriv F p₀ = v := deriv_invFun_deriv_F hF hθ hF_conv v
  have hu2 : ContDiff ℝ (((1 : ℕ∞) : WithTop ℕ∞) + 1) F := by
    simpa [one_add_one_eq_two] using hF
  have hF_diff : Differentiable ℝ F := (contDiff_succ_iff_deriv.mp hu2).1
  have hmax : ∀ p : ℝ, v * p - F p ≤ v * p₀ - F p₀ := fun p => by
    rcases lt_trichotomy p p₀ with hlt | rfl | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (deriv F) hlt
        hF_diff.continuous.continuousOn (fun z _ => (hF_diff z).hasDerivAt)
      have hFc : deriv F c ≤ deriv F p₀ :=
        (deriv_F_strictMono hF hθ hF_conv).monotone hc.2.le
      rw [hp₀, hslope, div_le_iff₀ (sub_pos.mpr hlt)] at hFc
      linarith
    · exact le_rfl
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (deriv F) hgt
        hF_diff.continuous.continuousOn (fun z _ => (hF_diff z).hasDerivAt)
      have hFc : deriv F p₀ ≤ deriv F c :=
        (deriv_F_strictMono hF hθ hF_conv).monotone hc.1.le
      rw [hp₀, hslope, le_div_iff₀ (sub_pos.mpr hgt)] at hFc
      linarith
  unfold legendreTransform1D
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨v * p₀ - F p₀, p₀, rfl⟩ ?_
    rintro _ ⟨p, rfl⟩
    exact hmax p
  · refine le_csSup ?_ ⟨p₀, rfl⟩
    refine ⟨v * p₀ - F p₀, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact hmax p

private lemma legendreTransform1D_ge {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ} (hθ : 0 < θ)
    (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p) (v p : ℝ) :
    v * p - F p ≤ legendreTransform1D F v := by
  have heq := legendreTransform1D_eq hF hθ hF_conv v
  unfold legendreTransform1D at heq ⊢
  refine le_csSup ?_ ⟨p, rfl⟩
  refine ⟨v * Function.invFun (deriv F) v - F (Function.invFun (deriv F) v), ?_⟩
  rintro _ ⟨q, rfl⟩
  rw [← heq]
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  let p₀ := Function.invFun (deriv F) v
  have hp₀ : deriv F p₀ = v := deriv_invFun_deriv_F hF hθ hF_conv v
  rw [heq]
  rcases lt_trichotomy q p₀ with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (deriv F) hlt
      hF_diff.continuous.continuousOn (fun z _ => (hF_diff z).hasDerivAt)
    have hFc := (deriv_F_strictMono hF hθ hF_conv).monotone hc.2.le
    rw [hp₀, hslope, div_le_iff₀ (sub_pos.mpr hlt)] at hFc
    linarith
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (deriv F) hgt
      hF_diff.continuous.continuousOn (fun z _ => (hF_diff z).hasDerivAt)
    have hFc := (deriv_F_strictMono hF hθ hF_conv).monotone hc.1.le
    rw [hp₀, hslope, le_div_iff₀ (sub_pos.mpr hgt)] at hFc
    linarith

private lemma legendreTransform1D_sub_bounds {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ}
    (hθ : 0 < θ) (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p) (v w : ℝ) :
    Function.invFun (deriv F) v * (w - v) ≤
      legendreTransform1D F w - legendreTransform1D F v ∧
    legendreTransform1D F w - legendreTransform1D F v ≤
      Function.invFun (deriv F) w * (w - v) := by
  have h1 : w * Function.invFun (deriv F) v - F (Function.invFun (deriv F) v) ≤
      legendreTransform1D F w :=
    legendreTransform1D_ge hF hθ hF_conv w (Function.invFun (deriv F) v)
  have h2 : v * Function.invFun (deriv F) w - F (Function.invFun (deriv F) w) ≤
      legendreTransform1D F v :=
    legendreTransform1D_ge hF hθ hF_conv v (Function.invFun (deriv F) w)
  have hv := legendreTransform1D_eq hF hθ hF_conv v
  have hw := legendreTransform1D_eq hF hθ hF_conv w
  constructor <;> linarith

private lemma hasDerivAt_legendreTransform1D {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ}
    (hθ : 0 < θ) (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p) (v : ℝ) :
    HasDerivAt (legendreTransform1D F) (Function.invFun (deriv F) v) v := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hG_cont := invFun_deriv_F_continuous hF hθ hF_conv
  have hlo : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      min (Function.invFun (deriv F) v) (Function.invFun (deriv F) (v + s)) ≤
        s⁻¹ • (legendreTransform1D F (v + s) - legendreTransform1D F v) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s ≠ 0 := hs
    obtain ⟨h1, h2⟩ := legendreTransform1D_sub_bounds hF hθ hF_conv v (v + s)
    simp only [add_sub_cancel_left] at h1 h2
    rw [smul_eq_mul]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiv := mul_le_mul_of_nonpos_left h2 (inv_nonpos.mpr hlt.le)
      have hmul : s⁻¹ * (Function.invFun (deriv F) (v + s) * s) =
          Function.invFun (deriv F) (v + s) := by field_simp [hne]
      rw [hmul] at hdiv
      exact (min_le_right _ _).trans hdiv
    · have hdiv := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hgt.le)
      have hmul : s⁻¹ * (Function.invFun (deriv F) v * s) =
          Function.invFun (deriv F) v := by field_simp [hne]
      rw [hmul] at hdiv
      exact (min_le_left _ _).trans hdiv
  have hhi : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      s⁻¹ • (legendreTransform1D F (v + s) - legendreTransform1D F v) ≤
        max (Function.invFun (deriv F) v) (Function.invFun (deriv F) (v + s)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s ≠ 0 := hs
    obtain ⟨h1, h2⟩ := legendreTransform1D_sub_bounds hF hθ hF_conv v (v + s)
    simp only [add_sub_cancel_left] at h1 h2
    rw [smul_eq_mul]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiv := mul_le_mul_of_nonpos_left h1 (inv_nonpos.mpr hlt.le)
      have hmul : s⁻¹ * (Function.invFun (deriv F) v * s) =
          Function.invFun (deriv F) v := by field_simp [hne]
      rw [hmul] at hdiv
      exact hdiv.trans (le_max_left _ _)
    · have hdiv := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hgt.le)
      have hmul : s⁻¹ * (Function.invFun (deriv F) (v + s) * s) =
          Function.invFun (deriv F) (v + s) := by field_simp [hne]
      rw [hmul] at hdiv
      exact hdiv.trans (le_max_right _ _)
  have htend_G : Tendsto (fun s : ℝ => Function.invFun (deriv F) (v + s)) (𝓝[≠] 0)
      (𝓝 (Function.invFun (deriv F) v)) := by
    have h1 : Tendsto (fun s : ℝ => v + s) (𝓝[≠] 0) (𝓝 (v + 0)) :=
      (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
    rw [add_zero] at h1
    exact hG_cont.continuousAt.tendsto.comp h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_ hlo hhi
  · simpa using (tendsto_const_nhds (x := Function.invFun (deriv F) v)).min htend_G
  · simpa using (tendsto_const_nhds (x := Function.invFun (deriv F) v)).max htend_G

private lemma strictConvexOn_legendreTransform1D {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ}
    (hθ : 0 < θ) (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p) :
    StrictConvexOn ℝ univ (legendreTransform1D F) := by
  have hderiv : ∀ v, HasDerivAt (legendreTransform1D F) (Function.invFun (deriv F) v) v :=
    hasDerivAt_legendreTransform1D hF hθ hF_conv
  have hcont : Continuous (legendreTransform1D F) :=
    continuous_iff_continuousAt.mpr fun v => (hderiv v).continuousAt
  have hG_strict : StrictMono (Function.invFun (deriv F)) :=
    invFun_deriv_F_strictMono hF hθ hF_conv
  refine ⟨convex_univ, fun v₁ _ v₂ _ hne a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  let w : ℝ := a * v₁ + b * v₂
  have hstep : ∀ u₁ u₂ : ℝ, u₁ < u₂ → ∀ α β : ℝ, 0 < α → 0 < β → α + β = 1 →
      legendreTransform1D F (α * u₁ + β * u₂) <
        α * legendreTransform1D F u₁ + β * legendreTransform1D F u₂ := by
    intro u₁ u₂ hlt α β hα hβ hαβ
    let m : ℝ := α * u₁ + β * u₂
    have hα_eq : α = 1 - β := by linarith
    have hβ_eq : β = 1 - α := by linarith
    have h1 : m - u₁ = β * (u₂ - u₁) := by dsimp only [m]; rw [hα_eq]; ring
    have h2 : u₂ - m = α * (u₂ - u₁) := by dsimp only [m]; rw [hβ_eq]; ring
    have hpos1 : 0 < β * (u₂ - u₁) := mul_pos hβ (sub_pos.mpr hlt)
    have hpos2 : 0 < α * (u₂ - u₁) := mul_pos hα (sub_pos.mpr hlt)
    have hm1 : u₁ < m := by linarith
    have hm2 : m < u₂ := by linarith
    obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope (legendreTransform1D F)
      (Function.invFun (deriv F)) hm1 hcont.continuousOn (fun z _ => hderiv z)
    obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope (legendreTransform1D F)
      (Function.invFun (deriv F)) hm2 hcont.continuousOn (fun z _ => hderiv z)
    have hGc : Function.invFun (deriv F) c₁ < Function.invFun (deriv F) c₂ :=
      hG_strict (lt_trans hc₁.2 hc₂.1)
    rw [hs₁, hs₂, h1, h2, div_lt_div_iff₀ hpos1 hpos2] at hGc
    have hfac : 0 < u₂ - u₁ := sub_pos.mpr hlt
    have hcancel : (legendreTransform1D F m - legendreTransform1D F u₁) * α <
        (legendreTransform1D F u₂ - legendreTransform1D F m) * β := by
      have hrew : ((legendreTransform1D F u₂ - legendreTransform1D F m) * β -
          (legendreTransform1D F m - legendreTransform1D F u₁) * α) * (u₂ - u₁) =
          (legendreTransform1D F u₂ - legendreTransform1D F m) * (β * (u₂ - u₁)) -
          (legendreTransform1D F m - legendreTransform1D F u₁) * (α * (u₂ - u₁)) := by ring
      have hpos : 0 < ((legendreTransform1D F u₂ - legendreTransform1D F m) * β -
          (legendreTransform1D F m - legendreTransform1D F u₁) * α) * (u₂ - u₁) := by linarith
      have := pos_of_mul_pos_left hpos hfac.le
      linarith
    have hsum : (α + β) * legendreTransform1D F m = legendreTransform1D F m := by
      rw [hαβ, one_mul]
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hstep v₁ v₂ hlt a b ha hb hab
  · have h := hstep v₂ v₁ hgt b a hb ha (by linarith)
    rw [add_comm (b * v₂) (a * v₁)] at h
    linarith

private lemma primitive_lipschitz {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    {M : ℝ} (_hM : 0 ≤ M) (hg_bdd : ∀ x, |g x| ≤ M) (y₁ y₂ : ℝ) :
    |(∫ s in (0 : ℝ)..y₂, g s) - (∫ s in (0 : ℝ)..y₁, g s)| ≤ M * |y₂ - y₁| := by
  have hint : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => by
    rw [intervalIntegrable_iff]
    refine Integrable.mono' (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne))
      (hg_meas.mono_measure Measure.restrict_le_self) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hg_bdd x
  have hsub : (∫ s in (0 : ℝ)..y₂, g s) - (∫ s in (0 : ℝ)..y₁, g s) = ∫ s in y₁..y₂, g s := by
    have h := intervalIntegral.integral_add_adjacent_intervals (hint 0 y₁) (hint y₁ y₂)
    linarith
  rw [hsub]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := y₁) (b := y₂) (C := M)
    (fun x _ => by rw [Real.norm_eq_abs]; exact hg_bdd x)
  simpa [Real.norm_eq_abs] using hle

private lemma exists_minimizer_hopfLax1D {F g : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ}
    (hθ : 0 < θ) (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p)
    (hg_meas : AEStronglyMeasurable g volume) {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ x, |g x| ≤ M)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    let S := {y : ℝ | t * legendreTransform1D F ((x - y) / t) + ∫ s in (0 : ℝ)..y, g s =
      hopfLax1D F g x t}
    S.Nonempty ∧ IsCompact S := by
  let L := legendreTransform1D F
  let h : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..y, g s
  let Φ : ℝ → ℝ := fun y => t * L ((x - y) / t) + h y
  have hL_cont : Continuous L :=
    continuous_iff_continuousAt.mpr fun v =>
      (hasDerivAt_legendreTransform1D hF hθ hF_conv v).continuousAt
  have hh_cont : Continuous h := by
    have hlip : LipschitzWith (⟨M, hM⟩ : NNReal) h := by
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (h y₁), abs_sub_comm y₁]
      exact primitive_lipschitz hg_meas hM hg_bdd y₁ y₂
    exact hlip.continuous
  have hΦ_cont : Continuous Φ :=
    (continuous_const.mul (hL_cont.comp ((continuous_const.sub continuous_id).div_const t))).add
      hh_cont
  -- Coercivity: for |y - x| > R, Φ y > Φ x
  let C_F : ℝ := max (F (M + 1)) (F (-(M + 1)))
  let R : ℝ := t * (L 0 + C_F) + 1
  have hcoerc : ∀ y : ℝ, |x - y| ≥ R → Φ y > Φ x := fun y hy => by
    have hL_lb : (M + 1) * |(x - y) / t| - C_F ≤ L ((x - y) / t) := by
      rcases le_total 0 ((x - y) / t) with hpos | hneg
      · rw [abs_of_nonneg hpos]
        have h1 := legendreTransform1D_ge hF hθ hF_conv ((x - y) / t) (M + 1)
        have h2 : F (M + 1) ≤ C_F := le_max_left _ _
        linarith
      · rw [abs_of_nonpos hneg]
        have h1 := legendreTransform1D_ge hF hθ hF_conv ((x - y) / t) (-(M + 1))
        have h2 : F (-(M + 1)) ≤ C_F := le_max_right _ _
        linarith
    have hL_t : (M + 1) * |x - y| - t * C_F ≤ t * L ((x - y) / t) := by
      have h1 := mul_le_mul_of_nonneg_left hL_lb ht.le
      have h2 : t * ((M + 1) * |(x - y) / t| - C_F) = (M + 1) * |x - y| - t * C_F := by
        rw [abs_div, abs_of_pos ht]
        field_simp [ht.ne']
      linarith
    have hh_lb : h x - M * |x - y| ≤ h y := by
      have h1 := primitive_lipschitz hg_meas hM hg_bdd x y
      rw [abs_sub_comm y x] at h1
      have h2 := neg_abs_le (h y - h x)
      linarith
    have hΦx : Φ x = t * L 0 + h x := by simp [Φ, L]
    dsimp only [Φ]
    linarith
  have hR_pos : 0 < R := by
    have hL0 : -C_F ≤ L 0 := by
      have h1 := legendreTransform1D_ge hF hθ hF_conv 0 (M + 1)
      have h2 : F (M + 1) ≤ C_F := le_max_left _ _
      simp only [zero_mul, zero_sub] at h1
      linarith
    dsimp only [R]
    nlinarith
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
    (isCompact_Icc (a := x - R) (b := x + R)).exists_isMinOn
      ⟨x, by constructor <;> linarith⟩ hΦ_cont.continuousOn
  have hy₀_glob : ∀ y : ℝ, Φ y₀ ≤ Φ y := fun y => by
    by_cases hy : y ∈ Icc (x - R) (x + R)
    · exact hy₀_min hy
    · have hge : R ≤ |x - y| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hy
        rcases hy with hlt | hgt
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)]; linarith
      have hgt := hcoerc y hge
      have hx_mem : x ∈ Icc (x - R) (x + R) := by constructor <;> linarith
      exact (hy₀_min hx_mem).trans hgt.le
  have hinf_eq : hopfLax1D F g x t = Φ y₀ := by
    unfold hopfLax1D
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨Φ y₀, ?_⟩ ⟨y₀, rfl⟩
      rintro _ ⟨y, rfl⟩
      exact hy₀_glob y
    · refine le_csInf ⟨Φ y₀, y₀, rfl⟩ ?_
      rintro _ ⟨y, rfl⟩
      exact hy₀_glob y
  refine ⟨⟨y₀, hinf_eq.symm⟩, ?_⟩
  have hsub : {y : ℝ | Φ y = hopfLax1D F g x t} ⊆ Icc (x - R) (x + R) := fun y hy => by
    by_contra hnot
    have hge : R ≤ |x - y| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)]; linarith
    have hgt := hcoerc y hge
    have hx_mem : x ∈ Icc (x - R) (x + R) := by constructor <;> linarith
    have hle : Φ y ≤ Φ x := by rw [hy, hinf_eq]; exact hy₀_min hx_mem
    linarith
  have hclosed : IsClosed {y : ℝ | Φ y = hopfLax1D F g x t} :=
    isClosed_eq hΦ_cont continuous_const
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

lemma laxOleinikMinimizer_attains {F g : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ}
    (hθ : 0 < θ) (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p)
    (hg_meas : AEStronglyMeasurable g volume) {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ x, |g x| ≤ M)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    t * legendreTransform1D F ((x - laxOleinikMinimizer F g x t) / t) +
      ∫ s in (0 : ℝ)..(laxOleinikMinimizer F g x t), g s = hopfLax1D F g x t := by
  obtain ⟨hne, hcomp⟩ := exists_minimizer_hopfLax1D hF hθ hF_conv hg_meas hM hg_bdd x ht
  exact hcomp.isClosed.csInf_mem hne hcomp.bddBelow

private lemma bddBelow_hopfLax1D_range {F g : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ}
    (hθ : 0 < θ) (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p)
    (hg_meas : AEStronglyMeasurable g volume) {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ x, |g x| ≤ M)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    BddBelow (Set.range fun y : ℝ =>
      t * legendreTransform1D F ((x - y) / t) + ∫ s in (0 : ℝ)..y, g s) := by
  let C_F : ℝ := max (F M) (F (-M))
  refine ⟨(∫ s in (0 : ℝ)..x, g s) - t * C_F, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hL_lb : M * |(x - y) / t| - C_F ≤ legendreTransform1D F ((x - y) / t) := by
    rcases le_total 0 ((x - y) / t) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      have h1 := legendreTransform1D_ge hF hθ hF_conv ((x - y) / t) M
      have h2 : F M ≤ C_F := le_max_left _ _
      linarith
    · rw [abs_of_nonpos hneg]
      have h1 := legendreTransform1D_ge hF hθ hF_conv ((x - y) / t) (-M)
      have h2 : F (-M) ≤ C_F := le_max_right _ _
      linarith
  have hL_t : M * |x - y| - t * C_F ≤ t * legendreTransform1D F ((x - y) / t) := by
    have h1 := mul_le_mul_of_nonneg_left hL_lb ht.le
    have h2 : t * (M * |(x - y) / t| - C_F) = M * |x - y| - t * C_F := by
      rw [abs_div, abs_of_pos ht]
      field_simp [ht.ne']
    linarith
  have hh_lb : (∫ s in (0 : ℝ)..x, g s) - M * |x - y| ≤ ∫ s in (0 : ℝ)..y, g s := by
    have h1 := primitive_lipschitz hg_meas hM hg_bdd x y
    rw [abs_sub_comm y x] at h1
    have h2 := neg_abs_le ((∫ s in (0 : ℝ)..y, g s) - ∫ s in (0 : ℝ)..x, g s)
    linarith
  linarith

private lemma hopfLax1D_le_eval {F g : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ}
    (hθ : 0 < θ) (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p)
    (hg_meas : AEStronglyMeasurable g volume) {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ x, |g x| ≤ M)
    (x : ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    hopfLax1D F g x t ≤
      t * legendreTransform1D F ((x - y) / t) + ∫ s in (0 : ℝ)..y, g s :=
  csInf_le (bddBelow_hopfLax1D_range hF hθ hF_conv hg_meas hM hg_bdd x ht) ⟨y, rfl⟩

/-- Monotonicity of minimizers (Evans §3.4.2, Step 2, pp. 145–146):
if `x₁ < x₂`, `y₁` minimizes `Φ(x₁, t, ·)`, and `y < y₁`, then `Φ(x₂, t, y₁) < Φ(x₂, t, y)`.
In particular, every minimizer at `x₂` is `≥` every minimizer at `x₁`. -/
private lemma minimizer_le_of_lt {F g : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ}
    (hθ : 0 < θ) (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p)
    (hg_meas : AEStronglyMeasurable g volume) {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ x, |g x| ≤ M)
    {t x₁ x₂ y₁ y₂ : ℝ} (ht : 0 < t) (hx : x₁ < x₂)
    (hy₁ : t * legendreTransform1D F ((x₁ - y₁) / t) + ∫ s in (0 : ℝ)..y₁, g s =
      hopfLax1D F g x₁ t)
    (hy₂ : t * legendreTransform1D F ((x₂ - y₂) / t) + ∫ s in (0 : ℝ)..y₂, g s =
      hopfLax1D F g x₂ t) :
    y₁ ≤ y₂ := by
  by_contra hnot
  push Not at hnot
  let τ : ℝ := (y₁ - y₂) / (x₂ - x₁ + (y₁ - y₂))
  have hden : 0 < x₂ - x₁ + (y₁ - y₂) := by linarith
  have hτ_pos : 0 < τ := div_pos (by linarith) hden
  have hτ_lt : τ < 1 := (div_lt_one hden).mpr (by linarith)
  have h1τ_pos : 0 < 1 - τ := by linarith
  have hcomb1 : (x₂ - y₁) / t = τ * ((x₁ - y₁) / t) + (1 - τ) * ((x₂ - y₂) / t) := by
    dsimp only [τ]
    field_simp [ht.ne', hden.ne']
    ring
  have hcomb2 : (x₁ - y₂) / t = (1 - τ) * ((x₁ - y₁) / t) + τ * ((x₂ - y₂) / t) := by
    dsimp only [τ]
    field_simp [ht.ne', hden.ne']
    ring
  have hne : (x₁ - y₁) / t ≠ (x₂ - y₂) / t := by
    intro h
    have : x₁ - y₁ = x₂ - y₂ := (div_left_inj' ht.ne').mp h
    linarith
  have hsc := strictConvexOn_legendreTransform1D hF hθ hF_conv
  have hc1 := hsc.2 (mem_univ ((x₁ - y₁) / t)) (mem_univ ((x₂ - y₂) / t)) hne hτ_pos h1τ_pos
    (by ring : τ + (1 - τ) = 1)
  have hc2 := hsc.2 (mem_univ ((x₁ - y₁) / t)) (mem_univ ((x₂ - y₂) / t)) hne h1τ_pos hτ_pos
    (by ring : (1 - τ) + τ = 1)
  simp only [smul_eq_mul] at hc1 hc2
  rw [← hcomb1] at hc1
  rw [← hcomb2] at hc2
  have hL_sum : legendreTransform1D F ((x₂ - y₁) / t) + legendreTransform1D F ((x₁ - y₂) / t) <
      legendreTransform1D F ((x₁ - y₁) / t) + legendreTransform1D F ((x₂ - y₂) / t) := by
    linarith
  have ht_sum := mul_lt_mul_of_pos_left hL_sum ht
  have hmin1 := hopfLax1D_le_eval hF hθ hF_conv hg_meas hM hg_bdd x₁ ht y₂
  have hmin2 := hopfLax1D_le_eval hF hθ hF_conv hg_meas hM hg_bdd x₂ ht y₁
  linarith

lemma laxOleinikMinimizer_monotone {F g : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ}
    (hθ : 0 < θ) (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p)
    (hg_meas : AEStronglyMeasurable g volume) {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ x, |g x| ≤ M)
    {t : ℝ} (ht : 0 < t) :
    Monotone (fun x => laxOleinikMinimizer F g x t) := fun x₁ x₂ hle => by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact minimizer_le_of_lt hF hθ hF_conv hg_meas hM hg_bdd ht hlt
      (laxOleinikMinimizer_attains hF hθ hF_conv hg_meas hM hg_bdd x₁ ht)
      (laxOleinikMinimizer_attains hF hθ hF_conv hg_meas hM hg_bdd x₂ ht)

private lemma unique_minimizer_of_continuousAt {F g : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ}
    (hθ : 0 < θ) (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p)
    (hg_meas : AEStronglyMeasurable g volume) {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ x, |g x| ≤ M)
    {t x : ℝ} (ht : 0 < t) (hcont : ContinuousAt (fun z => laxOleinikMinimizer F g z t) x) :
    ∃! y : ℝ, t * legendreTransform1D F ((x - y) / t) + ∫ s in (0 : ℝ)..y, g s =
      hopfLax1D F g x t := by
  refine ⟨laxOleinikMinimizer F g x t,
    laxOleinikMinimizer_attains hF hθ hF_conv hg_meas hM hg_bdd x ht, fun y hy => ?_⟩
  obtain ⟨hne, hcomp⟩ := exists_minimizer_hopfLax1D hF hθ hF_conv hg_meas hM hg_bdd x ht
  have hge : laxOleinikMinimizer F g x t ≤ y := csInf_le hcomp.bddBelow hy
  have hle : y ≤ laxOleinikMinimizer F g x t := by
    have hseq : ∀ n : ℕ, y ≤ laxOleinikMinimizer F g (x + 1 / ((n : ℝ) + 1)) t := fun n =>
      minimizer_le_of_lt hF hθ hF_conv hg_meas hM hg_bdd ht
        (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]) hy
        (laxOleinikMinimizer_attains hF hθ hF_conv hg_meas hM hg_bdd _ ht)
    have htend_x : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have htend_y := hcont.tendsto.comp htend_x
    exact ge_of_tendsto htend_y (Eventually.of_forall hseq)
  exact le_antisymm hle hge

private lemma hasDerivAt_hopfLax1D_of_continuousAt {F g : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {θ : ℝ}
    (hθ : 0 < θ) (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p)
    (hg_meas : AEStronglyMeasurable g volume) {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ x, |g x| ≤ M)
    {t x : ℝ} (ht : 0 < t) (hcont : ContinuousAt (fun z => laxOleinikMinimizer F g z t) x) :
    HasDerivAt (fun z => hopfLax1D F g z t) (laxOleinikSol F g x t) x := by
  let y : ℝ → ℝ := fun z => laxOleinikMinimizer F g z t
  let G : ℝ → ℝ := Function.invFun (deriv F)
  let L : ℝ → ℝ := legendreTransform1D F
  have hG_cont : Continuous G := invFun_deriv_F_continuous hF hθ hF_conv
  rw [hasDerivAt_iff_tendsto_slope_zero]
  -- Bounds on w(x + s, t) - w(x, t) for s ≠ 0
  have hupper : ∀ s : ℝ,
      hopfLax1D F g (x + s) t - hopfLax1D F g x t ≤ G ((x + s - y x) / t) * s := fun s => by
    have h1 := hopfLax1D_le_eval hF hθ hF_conv hg_meas hM hg_bdd (x + s) ht (y x)
    have h2 := laxOleinikMinimizer_attains hF hθ hF_conv hg_meas hM hg_bdd x ht
    have h3 := (legendreTransform1D_sub_bounds hF hθ hF_conv ((x - y x) / t) ((x + s - y x) / t)).2
    have hsub : (x + s - y x) / t - (x - y x) / t = s / t := by ring
    rw [hsub] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 ht.le
    have h5 : t * (G ((x + s - y x) / t) * (s / t)) = G ((x + s - y x) / t) * s := by
      field_simp [ht.ne']
    linarith
  have hlower : ∀ s : ℝ,
      G ((x - y (x + s)) / t) * s ≤ hopfLax1D F g (x + s) t - hopfLax1D F g x t := fun s => by
    have h1 := hopfLax1D_le_eval hF hθ hF_conv hg_meas hM hg_bdd x ht (y (x + s))
    have h2 := laxOleinikMinimizer_attains hF hθ hF_conv hg_meas hM hg_bdd (x + s) ht
    have h3 := (legendreTransform1D_sub_bounds hF hθ hF_conv
      ((x - y (x + s)) / t) ((x + s - y (x + s)) / t)).1
    have hsub : (x + s - y (x + s)) / t - (x - y (x + s)) / t = s / t := by ring
    rw [hsub] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 ht.le
    have h5 : t * (G ((x - y (x + s)) / t) * (s / t)) = G ((x - y (x + s)) / t) * s := by
      field_simp [ht.ne']
    linarith
  have hlo : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      min (G ((x - y (x + s)) / t)) (G ((x + s - y x) / t)) ≤
        s⁻¹ • (hopfLax1D F g (x + s) t - hopfLax1D F g x t) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s ≠ 0 := hs
    rw [smul_eq_mul]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiv := mul_le_mul_of_nonpos_left (hupper s) (inv_nonpos.mpr hlt.le)
      have hmul : s⁻¹ * (G ((x + s - y x) / t) * s) = G ((x + s - y x) / t) := by
        field_simp [hne]
      rw [hmul] at hdiv
      exact (min_le_right _ _).trans hdiv
    · have hdiv := mul_le_mul_of_nonneg_left (hlower s) (inv_nonneg.mpr hgt.le)
      have hmul : s⁻¹ * (G ((x - y (x + s)) / t) * s) = G ((x - y (x + s)) / t) := by
        field_simp [hne]
      rw [hmul] at hdiv
      exact (min_le_left _ _).trans hdiv
  have hhi : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      s⁻¹ • (hopfLax1D F g (x + s) t - hopfLax1D F g x t) ≤
        max (G ((x - y (x + s)) / t)) (G ((x + s - y x) / t)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s ≠ 0 := hs
    rw [smul_eq_mul]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiv := mul_le_mul_of_nonpos_left (hlower s) (inv_nonpos.mpr hlt.le)
      have hmul : s⁻¹ * (G ((x - y (x + s)) / t) * s) = G ((x - y (x + s)) / t) := by
        field_simp [hne]
      rw [hmul] at hdiv
      exact hdiv.trans (le_max_left _ _)
    · have hdiv := mul_le_mul_of_nonneg_left (hupper s) (inv_nonneg.mpr hgt.le)
      have hmul : s⁻¹ * (G ((x + s - y x) / t) * s) = G ((x + s - y x) / t) := by
        field_simp [hne]
      rw [hmul] at hdiv
      exact hdiv.trans (le_max_right _ _)
  have htend1 : Tendsto (fun s : ℝ => G ((x - y (x + s)) / t)) (𝓝[≠] (0 : ℝ))
      (𝓝 (laxOleinikSol F g x t)) := by
    have hadd : Tendsto (fun s : ℝ => x + s) (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
      have h1 : Tendsto (fun s : ℝ => x + s) (𝓝 (0 : ℝ)) (𝓝 (x + 0)) :=
        (tendsto_const_nhds (x := x)).add tendsto_id
      rw [add_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hy_t : Tendsto (fun s : ℝ => y (x + s)) (𝓝[≠] (0 : ℝ)) (𝓝 (y x)) :=
      hcont.tendsto.comp hadd
    have hq : Tendsto (fun s : ℝ => (x - y (x + s)) / t) (𝓝[≠] (0 : ℝ)) (𝓝 ((x - y x) / t)) :=
      ((tendsto_const_nhds (x := x)).sub hy_t).div_const t
    exact hG_cont.continuousAt.tendsto.comp hq
  have htend2 : Tendsto (fun s : ℝ => G ((x + s - y x) / t)) (𝓝[≠] (0 : ℝ))
      (𝓝 (laxOleinikSol F g x t)) := by
    have hq : Tendsto (fun s : ℝ => (x + s - y x) / t) (𝓝[≠] (0 : ℝ)) (𝓝 ((x - y x) / t)) := by
      have h1 : Tendsto (fun s : ℝ => (x + s - y x) / t) (𝓝 (0 : ℝ)) (𝓝 ((x + 0 - y x) / t)) :=
        (((tendsto_const_nhds (x := x)).add tendsto_id).sub
          (tendsto_const_nhds (x := y x))).div_const t
      rw [add_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    exact hG_cont.continuousAt.tendsto.comp hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_ hlo hhi
  · simpa using htend1.min htend2
  · simpa using htend1.max htend2

/-- **Lax–Oleinik formula** (Evans, *Partial Differential Equations*, 2nd ed., Section 3.4.2,
Theorem 1, printed p. 145):

Assume `F : ℝ → ℝ` is `C²`, uniformly convex (`∀ p, θ ≤ F''(p)` for some `θ > 0`), and
`F(0) = 0`, and `g : ℝ → ℝ` is measurable and bounded (`|g| ≤ M`). Then for every `t > 0`:
1. The smallest minimizer `y(x, t) = laxOleinikMinimizer F g x t` attains the minimum in
   `hopfLax1D F g x t` for every `x ∈ ℝ`, and the minimizer is unique for all but countably
   many `x ∈ ℝ`.
2. The map `x ↦ laxOleinikMinimizer F g x t` is nondecreasing (`Monotone`).
3. For almost every `x ∈ ℝ` (in fact at every continuity point of `y(·, t)`),
   `HasDerivAt (fun z => hopfLax1D F g z t) (laxOleinikSol F g x t) x`, and in particular
   `deriv (fun z => hopfLax1D F g z t) x = laxOleinikSol F g x t`. -/
theorem laxOleinik_theorem {F g : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (_hF0 : F 0 = 0)
    {θ : ℝ} (hθ : 0 < θ) (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p)
    (hg_meas : AEStronglyMeasurable g volume) {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ x, |g x| ≤ M)
    {t : ℝ} (ht : 0 < t) :
    (∀ x : ℝ, t * legendreTransform1D F ((x - laxOleinikMinimizer F g x t) / t) +
        ∫ s in (0 : ℝ)..(laxOleinikMinimizer F g x t), g s = hopfLax1D F g x t) ∧
      {x : ℝ | ¬ (∃! y : ℝ, t * legendreTransform1D F ((x - y) / t) +
        ∫ s in (0 : ℝ)..y, g s = hopfLax1D F g x t)}.Countable ∧
      Monotone (fun x => laxOleinikMinimizer F g x t) ∧
      ∀ᵐ x : ℝ ∂volume,
        HasDerivAt (fun z => hopfLax1D F g z t) (laxOleinikSol F g x t) x := by
  have hmono : Monotone (fun x => laxOleinikMinimizer F g x t) :=
    laxOleinikMinimizer_monotone hF hθ hF_conv hg_meas hM hg_bdd ht
  have hcount_disc : {x : ℝ | ¬ ContinuousAt (fun z => laxOleinikMinimizer F g z t) x}.Countable :=
    hmono.countable_not_continuousAt
  refine ⟨fun x => laxOleinikMinimizer_attains hF hθ hF_conv hg_meas hM hg_bdd x ht, ?_, hmono, ?_⟩
  · refine hcount_disc.mono fun x hx => ?_
    intro hcont
    exact hx (unique_minimizer_of_continuousAt hF hθ hF_conv hg_meas hM hg_bdd ht hcont)
  · have hzero : volume {x : ℝ | ¬ ContinuousAt (fun z => laxOleinikMinimizer F g z t) x} = 0 :=
      hcount_disc.measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
    have hcont : ContinuousAt (fun z => laxOleinikMinimizer F g z t) x := by
      simpa using hx
    exact hasDerivAt_hopfLax1D_of_continuousAt hF hθ hF_conv hg_meas hM hg_bdd ht hcont

end UniformlyConvexFlux

end PDEBase.Hyperbolic
