/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.ViscosityUniqueness
import AnalysisBase.Convex.SupergradientLipschitz
import PDEBase.HamiltonJacobi.DoublingDerivatives

/-!
# Lipschitz Estimates for the Cauchy Problem of Hamilton–Jacobi Equations

This file formalizes the time- and space-Lipschitz a priori estimates from the proof of
Theorem 1.36 (`priori estimate without Bernstein's method`, `chapter1-HJ.tex`, lines 1814–1869,
and Exercise `exe:step3` at lines 1922–1924) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, for a time-independent Hamiltonian `H₀`:

* `isViscositySolution_timeShift`, `isViscositySolution_add_const`: invariance of viscosity
  solutions under time translation (for autonomous `H₀`) and addition of constants.
* `cauchy_time_lipschitz_of_barriers` (**Steps 1 and 2**, `chapter1-HJ.tex`, lines 1832–1864):
  a bounded uniformly continuous viscosity solution on `[0, T] × ℝ^d` (for every `T > 0`) lying
  between the linear barriers `u₀(x) - C₀ t` and `u₀(x) + C₀ t` satisfies
  `|u(t + s, x) - u(t, x)| ≤ C₀ s` for all `t, s ≥ 0` and `x`. (Using the corrected upper barrier
  `u₀(x) + C₀ t` where `chapter1-HJ.tex` line 1836 prints `u₀(x) - C₀ t`.)
* `cauchy_space_lipschitz_of_time_lipschitz` (**Step 3 / Exercise `exe:step3`**, `chapter1-HJ.tex`,
  lines 1803–1810, 1866–1868, 1922–1924): under continuity and coercivity of `H₀`, any continuous
  viscosity subsolution that is Lipschitz in time with constant `C₀ ≥ 0` is globally Lipschitz in
  space with a constant `L` depending only on `C₀` and `H₀`, proved via
  `AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le` (Lemma 1.33).
* `cauchy_lipschitz_of_barriers_coercive`: combined space-time Lipschitz estimate.
* `cauchy_barriers_of_comparison`, `cauchy_lipschitz_of_bounded_C1_data`,
  `cauchy_unique_of_bounded_uc`: for `C¹` data `u₀` with bounded values and derivative, the barriers
  `u₀ ∓ C₀ t` are derived (by the comparison principle against these classical sub- and
  supersolutions) instead of assumed, so that every bounded uniformly continuous viscosity solution
  of the Cauchy problem is Lipschitz in time and space, and it is unique. Existence is not proved.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Invariance helpers: time translation and constant shifts -/

/-- **Time-translation invariance** for autonomous Hamilton–Jacobi equations: if `u` is a viscosity
solution on `(0, T + s) × ℝ^d` (`s ≥ 0`), then `(t, x) ↦ u (t + s, x)` is a viscosity solution on
`(0, T) × ℝ^d`. Used in Step 2 of Tran, Theorem 1.36 (`chapter1-HJ.tex`, lines 1845–1846). -/
theorem isViscositySolution_timeShift
    {d : ℕ} {T s : ℝ} (hs : 0 ≤ s)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsViscositySolution (Set.Ioo 0 (T + s)) (fun _ x p => H₀ p x) u) :
    IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) (fun p => u (p.1 + s, p.2)) := by
  have hback_c1 : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) => (q.1 - s, q.2)) :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  have hfderiv_comp : ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
      ∀ (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)),
        fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) => φ (q.1 - s, q.2)) (t₀ + s, x₀) =
          fderiv ℝ φ (t₀, x₀) := by
    intro φ hφ t₀ x₀
    have hφ_diff : DifferentiableAt ℝ φ (t₀, x₀) :=
      (hφ.differentiable one_ne_zero).differentiableAt
    have hshift := hasFDerivAt_timeShift s (t₀ + s, x₀)
    have hpt : ((t₀ + s, x₀).1 - s, (t₀ + s, x₀).2) = (t₀, x₀) := by simp
    have hcomp := (hpt ▸ hφ_diff.hasFDerivAt).comp (t₀ + s, x₀) hshift
    simpa [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp.fderiv
  constructor
  · intro φ hφ t₀ ht₀ x₀ hmax
    replace hmax := (isLocalMaxOn_prod_univ_iff isOpen_Ioo ht₀ x₀).mp hmax
    let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q => φ (q.1 - s, q.2)
    have hψ_c1 : ContDiff ℝ 1 ψ := hφ.comp hback_c1
    have hcont_back : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => (q.1 - s, q.2))
        (t₀ + s, x₀) :=
      (continuous_fst.sub continuous_const).prodMk continuous_snd |>.continuousAt
    have hmax' : IsLocalMax (fun q => u q - ψ q) (t₀ + s, x₀) := by
      have hT : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) => (q.1 - s, q.2))
          (𝓝 (t₀ + s, x₀)) (𝓝 (t₀, x₀)) := by
        simpa using hcont_back.tendsto
      filter_upwards [hT.eventually hmax] with q hq
      simpa [ψ, sub_add_cancel] using hq
    have ht₀' : t₀ + s ∈ Set.Ioo 0 (T + s) := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    have hineq := hu.1 ψ hψ_c1 (t₀ + s) ht₀' x₀ (hmax'.isLocalMaxOn _)
    rwa [hfderiv_comp φ hφ t₀ x₀] at hineq
  · intro φ hφ t₀ ht₀ x₀ hmin
    replace hmin := (isLocalMinOn_prod_univ_iff isOpen_Ioo ht₀ x₀).mp hmin
    let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q => φ (q.1 - s, q.2)
    have hψ_c1 : ContDiff ℝ 1 ψ := hφ.comp hback_c1
    have hcont_back : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => (q.1 - s, q.2))
        (t₀ + s, x₀) :=
      (continuous_fst.sub continuous_const).prodMk continuous_snd |>.continuousAt
    have hmin' : IsLocalMin (fun q => u q - ψ q) (t₀ + s, x₀) := by
      have hT : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) => (q.1 - s, q.2))
          (𝓝 (t₀ + s, x₀)) (𝓝 (t₀, x₀)) := by
        simpa using hcont_back.tendsto
      filter_upwards [hT.eventually hmin] with q hq
      simpa [ψ, sub_add_cancel] using hq
    have ht₀' : t₀ + s ∈ Set.Ioo 0 (T + s) := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    have hineq := hu.2 ψ hψ_c1 (t₀ + s) ht₀' x₀ (hmin'.isLocalMinOn _)
    rwa [hfderiv_comp φ hφ t₀ x₀] at hineq

/-- **Constant-shift invariance** of viscosity solutions: adding a real constant `c` to a viscosity
solution preserves the viscosity solution property. Used in Step 2 of Tran, Theorem 1.36
(`chapter1-HJ.tex`, lines 1848–1854). -/
theorem isViscositySolution_add_const
    {d : ℕ} {I : Set ℝ}
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (c : ℝ)
    (hu : IsViscositySolution I H u) :
    IsViscositySolution I H (fun p => u p + c) := by
  constructor
  · intro φ hφ t₀ ht₀ x₀ hmax
    have hmax' : IsLocalMaxOn (fun p => u p - φ p) (I ×ˢ Set.univ) (t₀, x₀) := by
      filter_upwards [hmax] with p hp
      linarith
    exact hu.1 φ hφ t₀ ht₀ x₀ hmax'
  · intro φ hφ t₀ ht₀ x₀ hmin
    have hmin' : IsLocalMinOn (fun p => u p - φ p) (I ×ˢ Set.univ) (t₀, x₀) := by
      filter_upwards [hmin] with p hp
      linarith
    exact hu.2 φ hφ t₀ ht₀ x₀ hmin'

/-! ### Steps 1 and 2: Time-Lipschitz estimate from linear barriers -/

/-- **Steps 1 and 2 of Theorem 1.36** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter1-HJ.tex`, lines 1814–1864):

Let `H₀` satisfy the two Lipschitz conditions of the comparison principle (`viscosity_comparison`),
and let `u` be a bounded uniformly continuous viscosity solution on `[0, T] × ℝ^d` for every
`T > 0`, with `u(0, x) = u₀(x)` and linear barrier bounds
`u₀(x) - C₀ t ≤ u(t, x) ≤ u₀(x) + C₀ t` for all `t ≥ 0` and `x` (using the corrected upper barrier
`u₀(x) + C₀ t`, where `chapter1-HJ.tex` line 1836 prints `u₀(x) - C₀ t`).
Then `|u(t + s, x) - u(t, x)| ≤ C₀ s` for all `t, s ≥ 0` and `x`. -/
theorem cauchy_time_lipschitz_of_barriers
    {d : ℕ} {C C₀ : ℝ} (hC : 0 ≤ C)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : ∀ T > 0, Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : ∀ T > 0, UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sol : ∀ T > 0, IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    (hu_init : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) = u₀ x)
    (hu_lower : ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), u₀ x - C₀ * t ≤ u (t, x))
    (hu_upper : ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), u (t, x) ≤ u₀ x + C₀ * t) :
    ∀ t ≥ 0, ∀ s ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), |u (t + s, x) - u (t, x)| ≤ C₀ * s := by
  intro t ht s hs x
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  let T : ℝ := t + 1
  have hT : 0 < T := by linarith
  have hTs : 0 < T + s := by linarith
  let v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p => u (p.1 + s, p.2)
  have hmaps : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1 + s, p.2))
      (Set.Icc 0 T ×ˢ Set.univ) (Set.Icc 0 (T + s) ×ˢ Set.univ) := by
    rintro ⟨τ, y⟩ ⟨⟨hτ0, hτT⟩, _⟩
    exact ⟨⟨by linarith, by linarith⟩, trivial⟩
  have hshift_uc : UniformContinuous
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1 + s, p.2)) :=
    (uniformContinuous_fst.add uniformContinuous_const).prodMk uniformContinuous_snd
  have hv_bdd : Bornology.IsBounded (v '' (Set.Icc 0 T ×ˢ Set.univ)) := by
    refine (hu_bdd (T + s) hTs).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(p.1 + s, p.2), hmaps hp, rfl⟩
  have hv_uc : UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ) :=
    (hu_uc (T + s) hTs).comp hshift_uc.uniformContinuousOn hmaps
  have hv_sol : IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) v :=
    isViscositySolution_timeShift hs (hu_sol (T + s) hTs)
  have hbdd_shift : ∀ c : ℝ,
      Bornology.IsBounded ((fun p => v p + c) '' (Set.Icc 0 T ×ˢ Set.univ)) := by
    intro c
    rw [Metric.isBounded_iff_subset_closedBall 0] at hv_bdd ⊢
    obtain ⟨M, hM⟩ := hv_bdd
    refine ⟨M + |c|, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hvp := hM ⟨p, hp, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hvp ⊢
    calc |v p + c| ≤ |v p| + |c| := abs_add_le _ _
      _ ≤ M + |c| := add_le_add hvp le_rfl
  have huc_shift : ∀ c : ℝ,
      UniformContinuousOn (fun p => v p + c) (Set.Icc 0 T ×ˢ Set.univ) := fun c =>
    (uniformContinuous_id.add uniformContinuous_const).comp_uniformContinuousOn hv_uc
  -- Compare v - C₀ s ≤ u and u ≤ v + C₀ s on [0, T] × ℝ^d
  have hpt_mem : (t, x) ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
    ⟨⟨ht, by dsimp [T]; linarith⟩, trivial⟩
  have hle1 : v (t, x) + (-(C₀ * s)) ≤ u (t, x) := by
    refine viscosity_comparison hT hC hHp hHx
      (hbdd_shift (-(C₀ * s))) (huc_shift (-(C₀ * s)))
      (hu_bdd T hT) (hu_uc T hT)
      (isViscositySolution_add_const (-(C₀ * s)) hv_sol).1 (hu_sol T hT).2
      (fun y => ?_) (t, x) hpt_mem
    have hup := hu_upper s hs y
    have hinit := hu_init y
    dsimp [v]
    rw [zero_add, hinit]
    linarith
  have hle2 : u (t, x) ≤ v (t, x) + (C₀ * s) := by
    refine viscosity_comparison hT hC hHp hHx
      (hu_bdd T hT) (hu_uc T hT)
      (hbdd_shift (C₀ * s)) (huc_shift (C₀ * s))
      (hu_sol T hT).1 (isViscositySolution_add_const (C₀ * s) hv_sol).2
      (fun y => ?_) (t, x) hpt_mem
    have hlo := hu_lower s hs y
    have hinit := hu_init y
    dsimp [v]
    rw [zero_add, hinit]
    linarith
  rw [abs_le]
  dsimp [v] at hle1 hle2
  constructor <;> linarith

/-! ### Step 3: Space-Lipschitz estimate under coercivity -/

private lemma contDiff_and_fderiv_smooth_cone
    {d : ℕ} (p x₀ : EuclideanSpace ℝ (Fin d)) (t₀ A B δ : ℝ) (hδ : 0 < δ)
    (t₁ : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) :
    let φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q =>
      inner ℝ p (q.2 - x₀) +
        A * Real.sqrt ((q.1 - t₀) ^ 2 + δ ^ 2) +
        B * Real.sqrt (‖q.2 - x₀‖ ^ 2 + δ ^ 2)
    ContDiff ℝ 1 φ ∧
      fderiv ℝ φ (t₁, x₁) (1, 0) = A * (t₁ - t₀) / Real.sqrt ((t₁ - t₀) ^ 2 + δ ^ 2) ∧
      (fderiv ℝ φ (t₁, x₁)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) =
        innerSL ℝ p +
          (B / Real.sqrt (‖x₁ - x₀‖ ^ 2 + δ ^ 2)) • innerSL ℝ (x₁ - x₀) := by
  intro φ
  have htime_pos : ∀ q : ℝ × EuclideanSpace ℝ (Fin d), (q.1 - t₀) ^ 2 + δ ^ 2 ≠ 0 :=
    fun q => (by positivity : (0 : ℝ) < (q.1 - t₀) ^ 2 + δ ^ 2).ne'
  have hspace_pos : ∀ q : ℝ × EuclideanSpace ℝ (Fin d), ‖q.2 - x₀‖ ^ 2 + δ ^ 2 ≠ 0 :=
    fun q => (by positivity : (0 : ℝ) < ‖q.2 - x₀‖ ^ 2 + δ ^ 2).ne'
  have hφ_c1 : ContDiff ℝ 1 φ := by
    have h1 : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) => inner ℝ p (q.2 - x₀)) :=
      (innerSL ℝ p).contDiff.comp (contDiff_snd.sub contDiff_const)
    have h2 : ContDiff ℝ 1
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) => A * Real.sqrt ((q.1 - t₀) ^ 2 + δ ^ 2)) :=
      contDiff_const.mul
        ((((contDiff_fst.sub contDiff_const).pow 2).add contDiff_const).sqrt htime_pos)
    have h3 : ContDiff ℝ 1
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) => B * Real.sqrt (‖q.2 - x₀‖ ^ 2 + δ ^ 2)) :=
      contDiff_const.mul
        (((((contDiff_norm_sq ℝ).of_le le_top).comp
          (contDiff_snd.sub contDiff_const)).add contDiff_const).sqrt hspace_pos)
    exact (h1.add h2).add h3
  let z₁ : ℝ × EuclideanSpace ℝ (Fin d) := (t₁, x₁)
  let fstL := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))
  let sndL := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))
  -- Derivative of ⟪p, q.2 - x₀⟫
  have hd1 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => inner ℝ p (q.2 - x₀))
      ((innerSL ℝ p).comp sndL) z₁ := by
    have hsub : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => q.2 - x₀) sndL z₁ :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d)) (p := z₁)).sub_const x₀
    exact (innerSL ℝ p).hasFDerivAt.comp z₁ hsub
  -- Derivative of A * √((q.1 - t₀)² + δ²)
  have hd2 : HasFDerivAt
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) => A * Real.sqrt ((q.1 - t₀) ^ 2 + δ ^ 2))
      ((A * (t₁ - t₀) / Real.sqrt ((t₁ - t₀) ^ 2 + δ ^ 2)) • fstL) z₁ := by
    have hsq_pos : 0 < (t₁ - t₀) ^ 2 + δ ^ 2 := by positivity
    have hsub : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => q.1 - t₀) fstL z₁ :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d)) (p := z₁)).sub_const t₀
    have hpow : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => (q.1 - t₀) ^ 2 + δ ^ 2)
        ((2 * (t₁ - t₀)) • fstL) z₁ := by
      have hp := ((hasDerivAt_pow 2 (t₁ - t₀)).comp_hasFDerivAt z₁ hsub).add_const (δ ^ 2)
      exact hp.congr_fderiv (by ext <;> simp [fstL])
    have hsqrt : HasDerivAt (fun s : ℝ => A * Real.sqrt s)
        (A * (2 * Real.sqrt ((t₁ - t₀) ^ 2 + δ ^ 2))⁻¹) ((t₁ - t₀) ^ 2 + δ ^ 2) := by
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_sqrt hsq_pos.ne').const_mul A
    have hcomp := hsqrt.comp_hasFDerivAt z₁ hpow
    refine hcomp.congr_fderiv ?_
    have hne : Real.sqrt ((t₁ - t₀) ^ 2 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
    ext <;> simp [fstL]
    field_simp [hne]
  -- Derivative of B * √(‖q.2 - x₀‖² + δ²)
  have hd3 : HasFDerivAt
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) => B * Real.sqrt (‖q.2 - x₀‖ ^ 2 + δ ^ 2))
      (((B / Real.sqrt (‖x₁ - x₀‖ ^ 2 + δ ^ 2)) • innerSL ℝ (x₁ - x₀)).comp sndL) z₁ := by
    have hsq_pos : 0 < ‖x₁ - x₀‖ ^ 2 + δ ^ 2 := by positivity
    have hsub : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => q.2 - x₀) sndL z₁ :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d)) (p := z₁)).sub_const x₀
    have hnsq : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => ‖q.2 - x₀‖ ^ 2 + δ ^ 2)
        (((2 : ℝ) • innerSL ℝ (x₁ - x₀)).comp sndL) z₁ :=
      (hsub.norm_sq.add_const (δ ^ 2)).congr_fderiv (by ext <;> simp [sndL, two_smul, z₁])
    have hsqrt : HasDerivAt (fun s : ℝ => B * Real.sqrt s)
        (B * (2 * Real.sqrt (‖x₁ - x₀‖ ^ 2 + δ ^ 2))⁻¹) (‖x₁ - x₀‖ ^ 2 + δ ^ 2) := by
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_sqrt hsq_pos.ne').const_mul B
    have hcomp := hsqrt.comp_hasFDerivAt z₁ hnsq
    refine hcomp.congr_fderiv ?_
    have hne : Real.sqrt (‖x₁ - x₀‖ ^ 2 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
    ext <;> simp [sndL]
    field_simp [hne]
  have hd_all : HasFDerivAt φ
      (((innerSL ℝ p).comp sndL +
        (A * (t₁ - t₀) / Real.sqrt ((t₁ - t₀) ^ 2 + δ ^ 2)) • fstL) +
        ((B / Real.sqrt (‖x₁ - x₀‖ ^ 2 + δ ^ 2)) • innerSL ℝ (x₁ - x₀)).comp sndL) (t₁, x₁) :=
    (hd1.add hd2).add hd3
  have hfderiv_eq := hd_all.fderiv
  refine ⟨hφ_c1, ?_, ?_⟩
  · rw [hfderiv_eq]
    simp [fstL, sndL]
  · ext v
    rw [hfderiv_eq]
    simp [fstL, sndL]

/-- **Step 3 of Theorem 1.36 / Exercise `exe:step3`** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, `chapter1-HJ.tex`, lines 1803–1810, 1866–1868, 1922–1924):

If `H₀` is continuous and coercive (`∀ M, ∃ R, ∀ p x, R ≤ ‖p‖ → M ≤ H₀ p x`), and `u` is
continuous on `[0, T] × ℝ^d` and a viscosity subsolution of `∂_t u + H₀(D_x u, x) = 0` on
`(0, T) × ℝ^d` for every `T > 0` with time-Lipschitz constant `C₀ ≥ 0`, then `u` is globally
Lipschitz in space with a constant `L` depending only on `C₀` and `H₀`.

Proved using `AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le` (Lemma 1.33). -/
theorem cauchy_space_lipschitz_of_time_lipschitz
    {d : ℕ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀_cont : Continuous (Function.uncurry H₀))
    (hH₀_coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ p x, R ≤ ‖p‖ → M ≤ H₀ p x)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ∀ T > 0, ContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sub : ∀ T > 0, IsViscositySubsolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    (hu_time : ∀ t ≥ 0, ∀ s ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      |u (t + s, x) - u (t, x)| ≤ C₀ * s) :
    ∃ L : NNReal, ∀ t ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u (t, x) - u (t, y)| ≤ (L : ℝ) * ‖x - y‖ := by
  obtain ⟨R₁, hR₁⟩ := hH₀_coercive (C₀ + 1)
  let L : NNReal := ⟨max R₁ 0, le_max_right _ _⟩
  have hcoerc : ∀ (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin d)),
      (L : ℝ) ≤ ‖p‖ → C₀ + 1 ≤ H₀ p x := fun p x hp =>
    hR₁ p x (le_trans (le_max_left R₁ 0) hp)
  have hu_time_sym : ∀ t₁ ≥ 0, ∀ t₂ ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      |u (t₁, x) - u (t₂, x)| ≤ C₀ * |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂ x
    rcases le_total t₁ t₂ with hle | hle
    · have hs : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hle
      have h := hu_time t₁ ht₁ (t₂ - t₁) hs x
      rw [add_sub_cancel, abs_sub_comm] at h
      rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    · have hs : 0 ≤ t₁ - t₂ := sub_nonneg.mpr hle
      have h := hu_time t₂ ht₂ (t₁ - t₂) hs x
      rw [add_sub_cancel] at h
      rw [abs_of_nonneg hs]
      exact h
  -- First prove space-Lipschitz for every t₀ > 0 via Lemma 1.33 (SupergradientLipschitz)
  have hpos_lip : ∀ t₀ > 0, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u (t₀, x) - u (t₀, y)| ≤ (L : ℝ) * ‖x - y‖ := by
    intro t₀ ht₀
    have hu_slice_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => u (t₀, x)) := by
      have hc := hu_cont (t₀ + 1) (by linarith)
      have hmaps : MapsTo (fun x : EuclideanSpace ℝ (Fin d) => (t₀, x)) Set.univ
          (Set.Icc 0 (t₀ + 1) ×ˢ Set.univ) :=
        fun x _ => ⟨⟨ht₀.le, by linarith⟩, trivial⟩
      exact continuousOn_univ.mp
        (hc.comp (continuous_const.prodMk continuous_id).continuousOn hmaps)
    have hsup_bound : ∀ x₀ p,
        AnalysisBase.Convex.IsSupergradient (fun x => u (t₀, x)) x₀ p → ‖p‖ ≤ (L : ℝ) := by
      intro x₀ p hp
      by_contra hgt
      push Not at hgt
      let pL : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ p
      have hpL_norm : ‖pL‖ = ‖p‖ := by
        change ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) p‖ = ‖p‖
        exact LinearIsometryEquiv.norm_map _ p
      have hH_ge : C₀ + 1 ≤ H₀ pL x₀ := hcoerc pL x₀ (hpL_norm ▸ hgt.le)
      -- Use continuity of H₀ at (pL, x₀)
      obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ :=
        Metric.continuous_iff.mp hH₀_cont (pL, x₀) (1 / 2) (by norm_num)
      have hH_near : ∀ (q : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (y : EuclideanSpace ℝ (Fin d)),
          ‖q - pL‖ < ρ₀ → ‖y - x₀‖ < ρ₀ → C₀ + 1 / 2 < H₀ q y := by
        intro q y hq hy
        have hdist : dist (q, y) (pL, x₀) < ρ₀ := by
          rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
          exact max_lt hq hy
        have hval := hρ₀ (q, y) hdist
        simp only [Function.uncurry_apply_pair, Real.dist_eq] at hval
        rw [abs_lt] at hval
        linarith
      let η : ℝ := min (1 / 4) (ρ₀ / 2)
      have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
      have hη_le14 : η ≤ 1 / 4 := min_le_left _ _
      have hη_lt_ρ₀ : η < ρ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      -- Supergradient inequality on a small ball around x₀
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp (hp (η / 2) (by positivity))
      let r : ℝ := min (t₀ / 2) (min (ρ₀ / 2) (r₁ / 2))
      have hr_pos : 0 < r := lt_min (by linarith) (lt_min (by linarith) (by linarith))
      have hr_lt_t₀ : r < t₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hr_lt_ρ₀ : r < ρ₀ :=
        lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
      have hr_lt_r₁ : r < r₁ :=
        lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
      have hsg_ball : ∀ x ∈ Metric.closedBall x₀ r,
          u (t₀, x) ≤ u (t₀, x₀) + inner ℝ p (x - x₀) + (η / 2) * ‖x - x₀‖ := by
        intro x hx
        have hdist : dist (x - x₀) 0 < r₁ := by
          rw [dist_zero_right]
          exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx) hr_lt_r₁
        have h := hr₁ hdist
        simpa [add_sub_cancel] using h
      -- Choose smoothing parameter δ > 0
      let δ : ℝ := (η * r) / (4 * (C₀ + 2 * η) + 1)
      have hδ_pos : 0 < δ := by positivity
      have hδ_small : (C₀ + 2 * η) * δ < (η / 2) * r := by
        have hden_pos : 0 < 4 * (C₀ + 2 * η) + 1 := by positivity
        dsimp only [δ]
        rw [mul_div_assoc', div_lt_iff₀ hden_pos]
        nlinarith [mul_pos hη_pos hr_pos]
      let φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q =>
        inner ℝ p (q.2 - x₀) +
          (C₀ + η) * Real.sqrt ((q.1 - t₀) ^ 2 + δ ^ 2) +
          η * Real.sqrt (‖q.2 - x₀‖ ^ 2 + δ ^ 2)
      let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
        Set.Icc (t₀ - r) (t₀ + r) ×ˢ Metric.closedBall x₀ r
      have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x₀ r)
      have hK_ne : K.Nonempty :=
        ⟨(t₀, x₀), ⟨by linarith, by linarith⟩, mem_closedBall_self hr_pos.le⟩
      have hK_sub : K ⊆ Set.Icc 0 (t₀ + r + 1) ×ˢ Set.univ := by
        rintro ⟨t, x⟩ ⟨⟨ht1, ht2⟩, _⟩
        exact ⟨⟨by linarith, by linarith⟩, trivial⟩
      have hφ_c1 : ContDiff ℝ 1 φ :=
        (contDiff_and_fderiv_smooth_cone p x₀ t₀ (C₀ + η) η δ hδ_pos t₀ x₀).1
      have hF_cont : ContinuousOn (fun q => u q - φ q) K :=
        ((hu_cont (t₀ + r + 1) (by linarith)).mono hK_sub).sub hφ_c1.continuous.continuousOn
      obtain ⟨⟨t₁, x₁⟩, h1_mem, h1_max⟩ := hK_compact.exists_isMaxOn hK_ne hF_cont
      -- Upper bound on u - φ over K
      have hF_le : ∀ q ∈ K,
          u q - φ q ≤ u (t₀, x₀) - η * |q.1 - t₀| - (η / 2) * ‖q.2 - x₀‖ := by
        rintro ⟨t, x⟩ ⟨⟨ht1, ht2⟩, hx⟩
        have ht_nn : 0 ≤ t := by linarith
        have htime := (abs_le.mp (hu_time_sym t ht_nn t₀ ht₀.le x)).2
        have hsg := hsg_ball x hx
        have hsq1 : |t - t₀| ≤ Real.sqrt ((t - t₀) ^ 2 + δ ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
        have hsq2 : ‖x - x₀‖ ≤ Real.sqrt (‖x - x₀‖ ^ 2 + δ ^ 2) :=
          calc ‖x - x₀‖ = Real.sqrt (‖x - x₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
            _ ≤ Real.sqrt (‖x - x₀‖ ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
        have hmul1 : (C₀ + η) * |t - t₀| ≤ (C₀ + η) * Real.sqrt ((t - t₀) ^ 2 + δ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq1 (by linarith)
        have hmul2 : η * ‖x - x₀‖ ≤ η * Real.sqrt (‖x - x₀‖ ^ 2 + δ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq2 hη_pos.le
        dsimp only [φ]
        linarith
      -- Lower bound at (t₀, x₀)
      have hF0_eq : u (t₀, x₀) - φ (t₀, x₀) = u (t₀, x₀) - (C₀ + 2 * η) * δ := by
        dsimp only [φ]
        simp only [sub_self, inner_zero_right, zero_pow two_ne_zero, zero_add, norm_zero,
          Real.sqrt_sq hδ_pos.le]
        ring
      have hF1_ge : u (t₀, x₀) - (C₀ + 2 * η) * δ ≤ u (t₁, x₁) - φ (t₁, x₁) := by
        rw [← hF0_eq]
        exact h1_max ⟨⟨by linarith, by linarith⟩, mem_closedBall_self hr_pos.le⟩
      have hF1_le := hF_le (t₁, x₁) h1_mem
      -- Deduce (t₁, x₁) is strictly inside the open cylinder (t₀ - r, t₀ + r) × ball x₀ r
      have ht₁_lt : |t₁ - t₀| < r := by
        by_contra hge
        push Not at hge
        have h1 : η * r ≤ η * |t₁ - t₀| := mul_le_mul_of_nonneg_left hge hη_pos.le
        have h2 : 0 ≤ (η / 2) * ‖x₁ - x₀‖ := mul_nonneg (by positivity) (norm_nonneg _)
        linarith [hF1_ge, hF1_le, hδ_small, mul_pos hη_pos hr_pos]
      have hx₁_lt : ‖x₁ - x₀‖ < r := by
        by_contra hge
        push Not at hge
        have h1 : (η / 2) * r ≤ (η / 2) * ‖x₁ - x₀‖ :=
          mul_le_mul_of_nonneg_left hge (by positivity)
        have h2 : 0 ≤ η * |t₁ - t₀| := mul_nonneg hη_pos.le (abs_nonneg _)
        linarith [hF1_ge, hF1_le, hδ_small]
      have hK_nhds : K ∈ 𝓝 (t₁, x₁) := by
        have hopen : IsOpen (Set.Ioo (t₀ - r) (t₀ + r) ×ˢ Metric.ball x₀ r) :=
          isOpen_Ioo.prod isOpen_ball
        have hmem_open : (t₁, x₁) ∈ Set.Ioo (t₀ - r) (t₀ + r) ×ˢ Metric.ball x₀ r := by
          rw [abs_lt] at ht₁_lt
          exact ⟨⟨by linarith, by linarith⟩, by simpa [Metric.mem_ball, dist_eq_norm] using hx₁_lt⟩
        have hsub : Set.Ioo (t₀ - r) (t₀ + r) ×ˢ Metric.ball x₀ r ⊆ K :=
          Set.prod_mono Ioo_subset_Icc_self ball_subset_closedBall
        exact Filter.mem_of_superset (hopen.mem_nhds hmem_open) hsub
      have hloc : IsLocalMax (fun q => u q - φ q) (t₁, x₁) :=
        Filter.mem_of_superset hK_nhds fun q hq => h1_max hq
      -- Apply the viscosity subsolution inequality at (t₁, x₁)
      have ht₁_mem : t₁ ∈ Set.Ioo 0 (t₀ + r + 1) := by
        rw [abs_lt] at ht₁_lt
        exact ⟨by linarith, by linarith⟩
      have hvisc := hu_sub (t₀ + r + 1) (by linarith) φ hφ_c1 t₁ ht₁_mem x₁ (hloc.isLocalMaxOn _)
      obtain ⟨_, hdt, hdx⟩ :=
        contDiff_and_fderiv_smooth_cone p x₀ t₀ (C₀ + η) η δ hδ_pos t₁ x₁
      rw [hdt, hdx] at hvisc
      -- Bound ∂_t φ (t₁, x₁) ≥ -(C₀ + η)
      have hdt_ge : -(C₀ + η) ≤
          (C₀ + η) * (t₁ - t₀) / Real.sqrt ((t₁ - t₀) ^ 2 + δ ^ 2) := by
        have hsq_pos : 0 < Real.sqrt ((t₁ - t₀) ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have habs_le : |t₁ - t₀| ≤ Real.sqrt ((t₁ - t₀) ^ 2 + δ ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
        have hneg : -Real.sqrt ((t₁ - t₀) ^ 2 + δ ^ 2) ≤ t₁ - t₀ := by
          have := (abs_le.mp habs_le).1; linarith
        rw [le_div_iff₀ hsq_pos]
        nlinarith [show 0 ≤ C₀ + η by linarith]
      -- Bound ‖D_x φ (t₁, x₁) - pL‖ < ρ₀
      have hdx_near :
          ‖(innerSL ℝ p + (η / Real.sqrt (‖x₁ - x₀‖ ^ 2 + δ ^ 2)) • innerSL ℝ (x₁ - x₀)) -
            pL‖ < ρ₀ := by
        have hdiff : (innerSL ℝ p + (η / Real.sqrt (‖x₁ - x₀‖ ^ 2 + δ ^ 2)) • innerSL ℝ (x₁ - x₀)) -
            pL = (η / Real.sqrt (‖x₁ - x₀‖ ^ 2 + δ ^ 2)) • innerSL ℝ (x₁ - x₀) := by
          dsimp [pL]; abel
        rw [hdiff, norm_smul, Real.norm_eq_abs]
        have hsq_pos : 0 < Real.sqrt (‖x₁ - x₀‖ ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
        rw [abs_of_pos (div_pos hη_pos hsq_pos)]
        have hnorm_inner : ‖innerSL ℝ (x₁ - x₀)‖ = ‖x₁ - x₀‖ := by
          change ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (x₁ - x₀)‖ = ‖x₁ - x₀‖
          exact LinearIsometryEquiv.norm_map _ (x₁ - x₀)
        rw [hnorm_inner]
        have hle_sqrt : ‖x₁ - x₀‖ ≤ Real.sqrt (‖x₁ - x₀‖ ^ 2 + δ ^ 2) :=
          calc ‖x₁ - x₀‖ = Real.sqrt (‖x₁ - x₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
            _ ≤ Real.sqrt (‖x₁ - x₀‖ ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
        have hle_η : η / Real.sqrt (‖x₁ - x₀‖ ^ 2 + δ ^ 2) * ‖x₁ - x₀‖ ≤ η := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hsq_pos]
          exact mul_le_mul_of_nonneg_left hle_sqrt hη_pos.le
        exact lt_of_le_of_lt hle_η hη_lt_ρ₀
      have hH_gt := hH_near _ x₁ hdx_near (lt_trans hx₁_lt hr_lt_ρ₀)
      linarith
    have hlip := AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le
      hu_slice_cont hsup_bound
    intro x y
    simpa [Real.dist_eq, dist_eq_norm] using hlip.dist_le_mul x y
  -- Extend from t > 0 to t ≥ 0 using time-Lipschitz continuity
  refine ⟨L, fun t ht x y => ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    let τ : ℝ := ε / (2 * C₀ + 1)
    have hτ_pos : 0 < τ := div_pos hε (by positivity)
    have h1 := hu_time 0 le_rfl τ hτ_pos.le x
    have h2 := hu_time 0 le_rfl τ hτ_pos.le y
    have h3 := hpos_lip τ hτ_pos x y
    rw [zero_add] at h1 h2
    have htri : |u (0, x) - u (0, y)| ≤
        |u (τ, x) - u (0, x)| + |u (τ, x) - u (τ, y)| + |u (τ, y) - u (0, y)| := by
      have heq : u (0, x) - u (0, y) =
          -(u (τ, x) - u (0, x)) + (u (τ, x) - u (τ, y)) + (u (τ, y) - u (0, y)) := by ring
      rw [heq]
      calc |-(u (τ, x) - u (0, x)) + (u (τ, x) - u (τ, y)) + (u (τ, y) - u (0, y))|
          ≤ |-(u (τ, x) - u (0, x)) + (u (τ, x) - u (τ, y))| + |u (τ, y) - u (0, y)| :=
            abs_add_le _ _
        _ ≤ |-(u (τ, x) - u (0, x))| + |u (τ, x) - u (τ, y)| + |u (τ, y) - u (0, y)| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = |u (τ, x) - u (0, x)| + |u (τ, x) - u (τ, y)| + |u (τ, y) - u (0, y)| := by
            rw [abs_neg]
    have h2C : 2 * (C₀ * τ) ≤ ε := by
      dsimp only [τ]
      have hden : 0 < 2 * C₀ + 1 := by positivity
      rw [← mul_assoc, mul_div_assoc', div_le_iff₀ hden]
      nlinarith
    linarith
  · exact hpos_lip t ht_pos x y

/-! ### Combined space-time Lipschitz estimate (Theorem 1.36, Steps 1–3) -/

private lemma continuous_uncurry_of_lipschitz'
    {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖)) :
    Continuous (Function.uncurry H₀) := by
  rw [Metric.continuous_iff]
  intro ⟨p₀, x₀⟩ ε hε
  let L : ℝ := C * (2 + ‖p₀‖) + 1
  have hL_pos : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL_pos, fun ⟨p, x⟩ hdist => ?_⟩
  rw [Real.dist_eq]
  have hp_lt : ‖p - p₀‖ < ε / L := by
    have h1 : dist p p₀ ≤ dist (p, x) (p₀, x₀) := by rw [Prod.dist_eq]; exact le_max_left _ _
    rw [dist_eq_norm] at h1
    exact lt_of_le_of_lt h1 hdist
  have hx_lt : ‖x - x₀‖ < ε / L := by
    have h1 : dist x x₀ ≤ dist (p, x) (p₀, x₀) := by rw [Prod.dist_eq]; exact le_max_right _ _
    rw [dist_eq_norm] at h1
    exact lt_of_le_of_lt h1 hdist
  have htri : |H₀ p x - H₀ p₀ x₀| ≤ |H₀ p x - H₀ p₀ x| + |H₀ p₀ x - H₀ p₀ x₀| := by
    have heq : H₀ p x - H₀ p₀ x₀ = (H₀ p x - H₀ p₀ x) + (H₀ p₀ x - H₀ p₀ x₀) := by ring
    rw [heq]; exact abs_add_le _ _
  have h1 : |H₀ p x - H₀ p₀ x| ≤ C * (ε / L) :=
    (hHp p p₀ x).trans (mul_le_mul_of_nonneg_left hp_lt.le hC)
  have h2 : |H₀ p₀ x - H₀ p₀ x₀| ≤ C * (ε / L) * (1 + ‖p₀‖) :=
    (hHx p₀ x x₀).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_lt.le hC) (by positivity))
  have hsum : C * (ε / L) + C * (ε / L) * (1 + ‖p₀‖) = C * (2 + ‖p₀‖) * (ε / L) := by ring
  have hlt : C * (2 + ‖p₀‖) * (ε / L) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hL_pos]
    dsimp [L]; nlinarith
  simp only [Function.uncurry_apply_pair]
  linarith

/-- **Steps 1–3 of Theorem 1.36 combined** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter1-HJ.tex`, lines 1814–1869):

Under the comparison-principle Lipschitz conditions and coercivity of `H₀`, any bounded uniformly
continuous viscosity solution on `[0, T] × ℝ^d` (for every `T > 0`) lying between the linear
barriers `u₀(x) - C₀ t` and `u₀(x) + C₀ t` with `u(0, ·) = u₀` is Lipschitz in both time (with
constant `C₀`) and space (with constant `L` depending only on `C₀` and `H₀`). -/
theorem cauchy_lipschitz_of_barriers_coercive
    {d : ℕ} {C C₀ : ℝ} (hC : 0 ≤ C)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    (hH₀_coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ p x, R ≤ ‖p‖ → M ≤ H₀ p x)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : ∀ T > 0, Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : ∀ T > 0, UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sol : ∀ T > 0, IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    (hu_init : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) = u₀ x)
    (hu_lower : ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), u₀ x - C₀ * t ≤ u (t, x))
    (hu_upper : ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), u (t, x) ≤ u₀ x + C₀ * t) :
    (∀ t ≥ 0, ∀ s ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), |u (t + s, x) - u (t, x)| ≤ C₀ * s) ∧
      ∃ L : NNReal, ∀ t ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin d),
        |u (t, x) - u (t, y)| ≤ (L : ℝ) * ‖x - y‖ := by
  have htime := cauchy_time_lipschitz_of_barriers hC hHp hHx hu_bdd hu_uc hu_sol
    hu_init hu_lower hu_upper
  have hC₀ : 0 ≤ C₀ := by
    have h := htime 0 le_rfl 1 zero_le_one 0
    have habs : 0 ≤ |u (0 + 1, 0) - u (0, 0)| := abs_nonneg _
    linarith
  have hH₀_cont := continuous_uncurry_of_lipschitz' hC hHp hHx
  have hspace := cauchy_space_lipschitz_of_time_lipschitz hC₀ hH₀_cont hH₀_coercive
    (fun T hT => (hu_uc T hT).continuousOn) (fun T hT => (hu_sol T hT).1) htime
  exact ⟨htime, hspace⟩

/-! ### Theorem 1.36 from the data: the barriers by comparison -/

/-- The functions `(t, x) ↦ u₀ x + c t` are bounded and uniformly continuous on slabs when `u₀`
is `C¹`, bounded and has bounded derivative. -/
private lemma barrier_bdd_uc {d : ℕ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : ContDiff ℝ 1 u₀) (hu₀_bdd : Bornology.IsBounded (Set.range u₀))
    (hK : ∃ K : ℝ, ∀ x, ‖fderiv ℝ u₀ x‖ ≤ K) (c T : ℝ) :
    Bornology.IsBounded ((fun z : ℝ × EuclideanSpace ℝ (Fin d) => u₀ z.2 + c * z.1) ''
        (Set.Icc 0 T ×ˢ Set.univ)) ∧
      UniformContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u₀ z.2 + c * z.1)
        (Set.Icc 0 T ×ˢ Set.univ) := by
  obtain ⟨K, hK⟩ := hK
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hu₀_bdd
  constructor
  · refine isBounded_iff_forall_norm_le.mpr ⟨B + |c| * |T|, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ‖u₀ z.2‖ ≤ B := hB _ ⟨z.2, rfl⟩
    have h2 : |z.1| ≤ |T| := by
      have := hz.1
      rw [abs_of_nonneg this.1]
      exact this.2.trans (le_abs_self T)
    calc ‖u₀ z.2 + c * z.1‖ ≤ ‖u₀ z.2‖ + ‖c * z.1‖ := norm_add_le _ _
      _ ≤ B + |c| * |T| := by
        have h3 : ‖c * z.1‖ = |c| * |z.1| := by rw [Real.norm_eq_abs, abs_mul]
        rw [h3]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg c))
  · have hlip : LipschitzWith (Real.toNNReal K) u₀ :=
      lipschitzWith_of_nnnorm_fderiv_le (hu₀.differentiable one_ne_zero) (fun x => by
        have := hK x
        rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact this.trans (Real.le_coe_toNNReal K))
    have h1 : UniformContinuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u₀ z.2) :=
      hlip.uniformContinuous.comp uniformContinuous_snd
    have h2 : UniformContinuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) => c * z.1) := by
      have := (c • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).uniformContinuous
      convert this using 1
      ext z
      simp
    exact (h1.add h2).uniformContinuousOn

/-- The classical function `(t, x) ↦ u₀ x + c t` has the derivatives `c` in time and `Du₀ x` in
space. -/
private lemma barrier_derivs {d : ℕ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : ContDiff ℝ 1 u₀) (c t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s => (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u₀ z.2 + c * z.1) (s, x)) t = c ∧
      fderiv ℝ (fun y => (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u₀ z.2 + c * z.1) (t, y)) x =
        fderiv ℝ u₀ x := by
  constructor
  · have hd : HasDerivAt (fun s : ℝ => u₀ x + c * s) c t := by
      simpa using (hasDerivAt_const t (u₀ x)).fun_add ((hasDerivAt_id t).const_mul c)
    exact hd.deriv
  · have hd : HasFDerivAt (fun y => u₀ y + c * t) (fderiv ℝ u₀ x) x := by
      simpa using (hu₀.differentiable one_ne_zero x).hasFDerivAt.add_const (c * t)
    exact hd.fderiv

private lemma barrier_contDiff {d : ℕ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : ContDiff ℝ 1 u₀) (c : ℝ) :
    ContDiff ℝ 1 (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u₀ z.2 + c * z.1) :=
  (hu₀.comp contDiff_snd).add (contDiff_const.mul contDiff_fst)

/-- **Barriers for the Cauchy problem, by comparison.** Let `H₀` be Lipschitz as in the comparison
principle and let `u₀` be `C¹` with bounded values and bounded derivative, and put
`C₀ ≥ sup_x |H₀(Du₀(x), x)|`. A bounded uniformly continuous viscosity solution `u` of the Cauchy
problem on every slab with `u(0, ·) = u₀` lies between the classical sub- and supersolutions
`u₀ x - C₀ t` and `u₀ x + C₀ t`. -/
theorem cauchy_barriers_of_comparison
    {d : ℕ} {C C₀ : ℝ} (hC : 0 ≤ C)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀)
    (hu₀_bdd : Bornology.IsBounded (Set.range u₀))
    (hu₀_grad : ∃ K : ℝ, ∀ x, ‖fderiv ℝ u₀ x‖ ≤ K)
    (hH_u₀ : ∀ x : EuclideanSpace ℝ (Fin d), |H₀ (fderiv ℝ u₀ x) x| ≤ C₀)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : ∀ T > 0, Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : ∀ T > 0, UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sol : ∀ T > 0, IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    (hu_init : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) = u₀ x) :
    (∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), u₀ x - C₀ * t ≤ u (t, x)) ∧
      ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), u (t, x) ≤ u₀ x + C₀ * t := by
  constructor
  · intro t ht x
    have hT : 0 < t + 1 := by linarith
    obtain ⟨hb, huc⟩ := barrier_bdd_uc hu₀ hu₀_bdd hu₀_grad (-C₀) (t + 1)
    have hsub : IsViscositySubsolution (Set.Ioo 0 (t + 1)) (fun _ x p => H₀ p x)
        (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u₀ z.2 + (-C₀) * z.1) := by
      refine isViscositySubsolution_of_classical isOpen_Ioo
        (fun s _ y => (barrier_contDiff hu₀ (-C₀)).differentiable one_ne_zero (s, y))
        fun s _ y => ?_
      rw [(barrier_derivs hu₀ (-C₀) s y).1, (barrier_derivs hu₀ (-C₀) s y).2]
      have := (abs_le.mp (hH_u₀ y)).2
      linarith
    have := viscosity_comparison hT hC hHp hHx hb huc (hu_bdd _ hT) (hu_uc _ hT) hsub
      (hu_sol _ hT).2 (fun y => by simp [hu_init y]) (t, x) ⟨⟨ht, by linarith⟩, trivial⟩
    simpa [sub_eq_add_neg] using this
  · intro t ht x
    have hT : 0 < t + 1 := by linarith
    obtain ⟨hb, huc⟩ := barrier_bdd_uc hu₀ hu₀_bdd hu₀_grad C₀ (t + 1)
    have hsup : IsViscositySupersolution (Set.Ioo 0 (t + 1)) (fun _ x p => H₀ p x)
        (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u₀ z.2 + C₀ * z.1) := by
      refine isViscositySupersolution_of_classical isOpen_Ioo
        (fun s _ y => (barrier_contDiff hu₀ C₀).differentiable one_ne_zero (s, y))
        fun s _ y => ?_
      rw [(barrier_derivs hu₀ C₀ s y).1, (barrier_derivs hu₀ C₀ s y).2]
      have := (abs_le.mp (hH_u₀ y)).1
      linarith
    have := viscosity_comparison hT hC hHp hHx (hu_bdd _ hT) (hu_uc _ hT) hb huc (hu_sol _ hT).1
      hsup (fun y => by simp [hu_init y]) (t, x) ⟨⟨ht, by linarith⟩, trivial⟩
    simpa using this

/-- **Theorem 1.36, a priori part** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter1-HJ.tex`, lines 1814–1869).

Let `H₀` satisfy the two Lipschitz conditions of the comparison principle, be coercive, and be
bounded where the momentum is bounded (`∀ R, ∃ M, ‖p‖ ≤ R → |H₀ p x| ≤ M` for all `x`, the
boundedness on `ℝⁿ × B(0, R)` of `(con:H-coercive)`). Let `u₀` be `C¹`, bounded, with bounded
derivative. Then every bounded uniformly continuous viscosity solution `u` of the Cauchy problem
`∂_t u + H₀(D_x u, x) = 0`, `u(0, ·) = u₀` (on `(0, T) × ℝ^d` for every `T > 0`) is Lipschitz in
time, with a constant `C₀ ≥ 0` depending only on `u₀` and `H₀`, and Lipschitz in space. The
barriers `u₀ ∓ C₀ t` of the book are not assumed but derived
(`cauchy_barriers_of_comparison`). -/
theorem cauchy_lipschitz_of_bounded_C1_data
    {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    (hH_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ p x, ‖p‖ ≤ R → |H₀ p x| ≤ M)
    (hH₀_coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ p x, R ≤ ‖p‖ → M ≤ H₀ p x)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀)
    (hu₀_bdd : Bornology.IsBounded (Set.range u₀))
    (hu₀_grad : ∃ K : ℝ, ∀ x, ‖fderiv ℝ u₀ x‖ ≤ K)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : ∀ T > 0, Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : ∀ T > 0, UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sol : ∀ T > 0, IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    (hu_init : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) = u₀ x) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      (∀ t ≥ 0, ∀ s ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), |u (t + s, x) - u (t, x)| ≤ C₀ * s) ∧
        ∃ L : NNReal, ∀ t ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin d),
          |u (t, x) - u (t, y)| ≤ (L : ℝ) * ‖x - y‖ := by
  obtain ⟨K, hK⟩ := hu₀_grad
  obtain ⟨M, hM⟩ := hH_bdd K
  have hH_u₀ : ∀ x, |H₀ (fderiv ℝ u₀ x) x| ≤ M := fun x => hM _ x (hK x)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hH_u₀ 0)
  obtain ⟨hlow, hup⟩ := cauchy_barriers_of_comparison hC hHp hHx hu₀ hu₀_bdd ⟨K, hK⟩ hH_u₀
    hu_bdd hu_uc hu_sol hu_init
  exact ⟨M, hM0, cauchy_lipschitz_of_barriers_coercive hC hHp hHx hH₀_coercive hu_bdd hu_uc
    hu_sol hu_init hlow hup⟩

/-- **Uniqueness of the bounded uniformly continuous viscosity solution of the Cauchy problem on
`[0, ∞) × ℝ^d`** (Tran, `chapter1-HJ.tex`, lines 1216–1219 and Theorem 1.36): under the two
Lipschitz conditions, two viscosity solutions that are bounded and uniformly continuous on every
slab `[0, T] × ℝ^d` and have the same initial values agree for all `t ≥ 0`. -/
theorem cauchy_unique_of_bounded_uc
    {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : ∀ T > 0, Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : ∀ T > 0, UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sol : ∀ T > 0, IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    (hu_init : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) = g x)
    (hv_bdd : ∀ T > 0, Bornology.IsBounded (v '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hv_uc : ∀ T > 0, UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
    (hv_sol : ∀ T > 0, IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) v)
    (hv_init : ∀ x : EuclideanSpace ℝ (Fin d), v (0, x) = g x) :
    ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), u (t, x) = v (t, x) := by
  intro t ht x
  have hT : 0 < t + 1 := by linarith
  exact viscositySolution_unique hT hC hHp hHx (hu_bdd _ hT) (hu_uc _ hT) (hv_bdd _ hT)
    (hv_uc _ hT) (hu_sol _ hT) (hv_sol _ hT) hu_init hv_init (t, x) ⟨⟨ht, by linarith⟩, trivial⟩

end PDEBase.HamiltonJacobi

end
