/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Perron
import PDEBase.HamiltonJacobi.ViscosityBasics
import PDEBase.HamiltonJacobi.ViscositySupremum
import PDEBase.HamiltonJacobi.ViscosityOpen
import PDEBase.HamiltonJacobi.DoublingDerivatives

/-!
# Existence for the Cauchy problem by Perron's method: the Lipschitz Perron family

This file starts the proof of the existence half of Theorem 1.36 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter1-HJ.tex`, lines 1814–1869, with
Theorem 1.34 at lines 1701–1714 and Remark 1.35 at lines 1774–1784): under coercivity of `H` and a
`C¹` initial datum `u₀` with bounded derivative, the Cauchy problem has a bounded uniformly
continuous viscosity solution taking the datum `u₀`.

## Plan (route chosen, and where it departs from the book)

What the book does. Theorem 1.34 is proved "for simplicity" assuming that the Perron supremum `u`
is continuous (line 1728). Remark 1.35 says that, under the Lipschitz condition `\eqref{con:H-Lip}`,
`u` is continuous because the upper envelope `u^*` is a subsolution, the lower envelope `u_*` is a
supersolution, and comparison gives `u^* ≤ u_*`. That uses a comparison principle for *bounded
semicontinuous* sub- and supersolutions, which the library does not have
(`viscosity_comparison` needs uniform continuity of both functions), and a Perron lemma for the
envelopes. Step 2 of the proof of Theorem 1.36 (lines 1840–1864) then gets the time-Lipschitz bound
from the comparison principle, again for a function that is already known to be a continuous
solution. The proof of Theorem 1.36 never proves that `u` is continuous, nor that `u(·, 0) = u₀`
(Theorem 1.34 only describes `u` for `t > 0`).

Route (i) (semicontinuous envelopes plus a semicontinuous comparison principle) was not taken: it
needs a new doubling-of-variables argument for semicontinuous functions, a sequence argument for
the upper envelope and a Perron bump for the lower envelope.

Route (ii) of the brief (a family of subsolutions that are Lipschitz in `(x, t)` with a fixed
constant) fails at the bump step: the test function `ψ` at the touching point `z₀` may have a time
derivative equal to the Lipschitz constant, and then `max(u, ψ + ε)` is no longer Lipschitz with
that constant.

Route taken (ii'): the family `F_L` of continuous viscosity subsolutions between the barriers
`u₀ ∓ C₀ t` that are `L`-Lipschitz **in `x` only** (`perronLipFamily`), with `L` at least the
Lipschitz constant of `u₀` and at least the coercivity radius for the level `C₀`. Then:

1. `F_L` is closed under time shifts, in both directions, after taking the maximum with the lower
   barrier (`shiftForward_mem`, `shiftBackward_mem`): if `v ∈ F_L` then
   `max (v(·+h, ·) - C₀ h, φ₁)` and `v(· - h, ·) - C₀ h` (glued to `φ₁` for `t ≤ h`) are in `F_L`.
   Hence, by maximality of the supremum `u = perronLipSupremum`, `|u(t+h, x) - u(t, x)| ≤ C₀ h`
   (`perronLipSupremum_time_lipschitz`). This replaces Step 2 of the book (which uses comparison)
   by Perron-maximality plus time-translation invariance, and needs no continuity of `u`.
2. `u` is `L`-Lipschitz in `x` (supremum of `L`-Lipschitz functions), hence jointly continuous on
   `(0, ∞) × ℝ^d` (`perronLipSupremum_continuousOn`). This replaces Remark 1.35.
3. `u` is a viscosity subsolution by `isViscositySubsolution_sSup` (its continuity hypothesis is now
   available), and a viscosity supersolution by the Perron bump, in
   `PDEBase.HamiltonJacobi.PerronCauchyExistenceBump`. The bump `max(u, ψ + ε)` stays in `F_L`
   because the touching test function has `ψ_t(z₀) ≥ -C₀` (time-Lipschitz bound of `u`), hence by
   the equation `H(x₀, D_xψ(z₀)) < C₀`, hence `‖D_xψ(z₀)‖ < R₀ ≤ L` by coercivity, hence
   `‖D_xψ‖ < L` near `z₀`.
4. Assembly, with the initial datum, boundedness and uniform continuity on strips, in
   `PDEBase.HamiltonJacobi.PerronCauchyExistence`.

The Lipschitz structure condition `\eqref{con:H-Lip}` is not used for existence in this route: only
continuity and coercivity of `H`. (It is used for uniqueness, `viscositySolution_unique`.)

## Main declarations

* `PDEBase.HamiltonJacobi.perronLipFamily`, `PDEBase.HamiltonJacobi.perronLipSupremum`.
* `PDEBase.HamiltonJacobi.shiftForward_mem`, `PDEBase.HamiltonJacobi.shiftBackward_mem`.
* `PDEBase.HamiltonJacobi.perronLipSupremum_time_lipschitz`,
  `PDEBase.HamiltonJacobi.perronLipSupremum_lipschitz_space`,
  `PDEBase.HamiltonJacobi.perronLipSupremum_continuousOn`.
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- The Perron family for the Cauchy problem restricted to subsolutions that are `L`-Lipschitz in
`x` (for each fixed `t > 0`): continuous viscosity subsolutions between `u₀(x) - C₀ t` and
`u₀(x) + C₀ t` (`perronSubsolutions`). See the module docstring for why this restriction. -/
def perronLipFamily {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (C₀ L : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :=
  {v | v ∈ perronSubsolutions H u₀ C₀ ∧
    ∀ t : ℝ, 0 < t → ∀ x y : EuclideanSpace ℝ (Fin d), |v (t, x) - v (t, y)| ≤ L * ‖x - y‖}

/-- The pointwise supremum of `perronLipFamily`. Finite at every point of `(0, ∞) × ℝ^d`
(`bddAbove_perronLipFamily`); outside that set the value is meaningless. -/
def perronLipSupremum {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (C₀ L : ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ | ∃ v ∈ perronLipFamily H u₀ C₀ L, v z = r}

/-! ### The barriers -/

/-- The lower barrier `u₀(x) - C₀ t` is a classical, hence viscosity, subsolution. -/
lemma perronLower_isViscositySubsolution {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀) {C₀ : ℝ}
    (hH_u₀ : ∀ x : EuclideanSpace ℝ (Fin d), |H x (fderiv ℝ u₀ x)| ≤ C₀) :
    IsViscositySubsolution (Set.Ioi 0) (fun _ x p => H x p)
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u₀ z.2 - C₀ * z.1) := by
  have hφ₁_cd : ContDiff ℝ 1 (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u₀ z.2 - C₀ * z.1) :=
    (hu₀.comp contDiff_snd).sub (contDiff_const.mul contDiff_fst)
  refine isViscositySubsolution_of_classical isOpen_Ioi
    (fun t _ x => hφ₁_cd.differentiable one_ne_zero (t, x)) fun t _ x => ?_
  have hdt : deriv (fun s : ℝ => u₀ x - C₀ * s) t = -C₀ := by
    have hd : HasDerivAt (fun s : ℝ => u₀ x - C₀ * s) (-C₀) t := by
      simpa using (hasDerivAt_const t (u₀ x)).fun_sub ((hasDerivAt_id t).const_mul C₀)
    exact hd.deriv
  have hdx : fderiv ℝ (fun y => u₀ y - C₀ * t) x = fderiv ℝ u₀ x := by
    have hd : HasFDerivAt (fun y => u₀ y - C₀ * t) (fderiv ℝ u₀ x) x := by
      simpa using (hu₀.differentiable one_ne_zero x).hasFDerivAt.sub_const (C₀ * t)
    exact hd.fderiv
  show deriv (fun s : ℝ => u₀ x - C₀ * s) t +
    H x (fderiv ℝ (fun y => u₀ y - C₀ * t) x) ≤ 0
  rw [hdt, hdx]
  have hbd := (abs_le.mp (hH_u₀ x)).2
  linarith

/-- The upper barrier `u₀(x) + C₀ t` is a classical, hence viscosity, supersolution. -/
lemma perronUpper_isViscositySupersolution {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀) {C₀ : ℝ}
    (hH_u₀ : ∀ x : EuclideanSpace ℝ (Fin d), |H x (fderiv ℝ u₀ x)| ≤ C₀) :
    IsViscositySupersolution (Set.Ioi 0) (fun _ x p => H x p)
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u₀ z.2 + C₀ * z.1) := by
  have hφ₂_cd : ContDiff ℝ 1 (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u₀ z.2 + C₀ * z.1) :=
    (hu₀.comp contDiff_snd).add (contDiff_const.mul contDiff_fst)
  refine isViscositySupersolution_of_classical isOpen_Ioi
    (fun t _ x => hφ₂_cd.differentiable one_ne_zero (t, x)) fun t _ x => ?_
  have hdt : deriv (fun s : ℝ => u₀ x + C₀ * s) t = C₀ := by
    have hd : HasDerivAt (fun s : ℝ => u₀ x + C₀ * s) C₀ t := by
      simpa using (hasDerivAt_const t (u₀ x)).fun_add ((hasDerivAt_id t).const_mul C₀)
    exact hd.deriv
  have hdx : fderiv ℝ (fun y => u₀ y + C₀ * t) x = fderiv ℝ u₀ x := by
    have hd : HasFDerivAt (fun y => u₀ y + C₀ * t) (fderiv ℝ u₀ x) x := by
      simpa using (hu₀.differentiable one_ne_zero x).hasFDerivAt.add_const (C₀ * t)
    exact hd.fderiv
  show 0 ≤ deriv (fun s : ℝ => u₀ x + C₀ * s) t +
    H x (fderiv ℝ (fun y => u₀ y + C₀ * t) x)
  rw [hdt, hdx]
  have hbd := (abs_le.mp (hH_u₀ x)).1
  linarith

/-- The lower barrier belongs to the Lipschitz Perron family as soon as `u₀` is `L`-Lipschitz. -/
lemma perronLower_mem_perronLipFamily {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀) {C₀ L : ℝ} (hC₀ : 0 ≤ C₀)
    (hH_u₀ : ∀ x : EuclideanSpace ℝ (Fin d), |H x (fderiv ℝ u₀ x)| ≤ C₀)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin d), |u₀ x - u₀ y| ≤ L * ‖x - y‖) :
    (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u₀ z.2 - C₀ * z.1) ∈
      perronLipFamily H u₀ C₀ L := by
  have hφ₁_cd : ContDiff ℝ 1 (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u₀ z.2 - C₀ * z.1) :=
    (hu₀.comp contDiff_snd).sub (contDiff_const.mul contDiff_fst)
  refine ⟨⟨hφ₁_cd.continuous.continuousOn, fun z hz => ?_,
    perronLower_isViscositySubsolution hu₀ hH_u₀⟩, fun t _ x y => ?_⟩
  · have hpos : 0 ≤ C₀ * z.1 := mul_nonneg hC₀ (le_of_lt hz.1)
    exact ⟨le_rfl, by linarith⟩
  · show |u₀ x - C₀ * t - (u₀ y - C₀ * t)| ≤ L * ‖x - y‖
    rw [show u₀ x - C₀ * t - (u₀ y - C₀ * t) = u₀ x - u₀ y by ring]
    exact hLip x y

/-! ### Subsolutions: maximum of two, and time translation -/

/-- The maximum of two viscosity subsolutions is a viscosity subsolution. -/
lemma isViscositySubsolution_max {d : ℕ} {I : Set ℝ}
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsViscositySubsolution I H f) (hg : IsViscositySubsolution I H g) :
    IsViscositySubsolution I H (fun z => max (f z) (g z)) := by
  intro η hη t₀ ht₀ x₀ hmax
  rcases le_total (g (t₀, x₀)) (f (t₀, x₀)) with h | h
  · refine hf η hη t₀ ht₀ x₀ ?_
    filter_upwards [hmax] with p hp
    have h1 : f p ≤ max (f p) (g p) := le_max_left _ _
    have h2 : max (f (t₀, x₀)) (g (t₀, x₀)) = f (t₀, x₀) := max_eq_left h
    linarith
  · refine hg η hη t₀ ht₀ x₀ ?_
    filter_upwards [hmax] with p hp
    have h1 : g p ≤ max (f p) (g p) := le_max_right _ _
    have h2 : max (f (t₀, x₀)) (g (t₀, x₀)) = g (t₀, x₀) := max_eq_right h
    linarith

/-- **Time translation, pointwise test form.** If `v` is a viscosity subsolution on `(0, ∞)` of an
autonomous equation and `t₀ + a > 0`, then `(t, x) ↦ v (t + a, x)` satisfies the subsolution
inequality at every local maximum point `(t₀, x₀)` of its difference with a `C¹` function. -/
lemma subsolution_test_shift {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : IsViscositySubsolution (Set.Ioi 0) (fun _ x p => H x p) v)
    (a : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀ + a) (x₀ : EuclideanSpace ℝ (Fin d))
    {η : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hη : ContDiff ℝ 1 η)
    (hmax : IsLocalMax (fun z : ℝ × EuclideanSpace ℝ (Fin d) => v (z.1 + a, z.2) - η z)
      (t₀, x₀)) :
    fderiv ℝ η (t₀, x₀) (1, 0) +
      H x₀ ((fderiv ℝ η (t₀, x₀)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) ≤ 0 := by
  have hback_c1 : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) => (q.1 - a, q.2)) :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q => η (q.1 - a, q.2)
  have hψ_c1 : ContDiff ℝ 1 ψ := hη.comp hback_c1
  have hfderiv : fderiv ℝ ψ (t₀ + a, x₀) = fderiv ℝ η (t₀, x₀) := by
    have hη_diff : DifferentiableAt ℝ η (t₀, x₀) :=
      (hη.differentiable one_ne_zero).differentiableAt
    have hshift := hasFDerivAt_timeShift a (t₀ + a, x₀)
    have hpt : ((t₀ + a, x₀).1 - a, (t₀ + a, x₀).2) = (t₀, x₀) := by simp
    have hcomp := (hpt ▸ hη_diff.hasFDerivAt).comp (t₀ + a, x₀) hshift
    simpa [ψ, Function.comp_def, ContinuousLinearMap.comp_id] using hcomp.fderiv
  have hcont_back : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => (q.1 - a, q.2))
      (t₀ + a, x₀) :=
    ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousAt
  have hmax' : IsLocalMax (fun q => v q - ψ q) (t₀ + a, x₀) := by
    have hT : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) => (q.1 - a, q.2))
        (𝓝 (t₀ + a, x₀)) (𝓝 (t₀, x₀)) := by
      simpa using hcont_back.tendsto
    filter_upwards [hT.eventually hmax] with q hq
    simpa [ψ, sub_add_cancel] using hq
  have hineq := hv ψ hψ_c1 (t₀ + a) ht₀ x₀ (hmax'.isLocalMaxOn _)
  rwa [hfderiv] at hineq

/-- A forward time shift of a viscosity subsolution on `(0, ∞)`, minus a constant, is a viscosity
subsolution on `(0, ∞)`. -/
lemma isViscositySubsolution_shift {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : IsViscositySubsolution (Set.Ioi 0) (fun _ x p => H x p) v)
    {h : ℝ} (hh : 0 ≤ h) (c : ℝ) :
    IsViscositySubsolution (Set.Ioi 0) (fun _ x p => H x p)
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) => v (z.1 + h, z.2) - c) := by
  intro η hη t₀ ht₀ x₀ hmax
  replace hmax := (isLocalMaxOn_prod_univ_iff isOpen_Ioi ht₀ x₀).mp hmax
  have ht₀' : 0 < t₀ := ht₀
  refine subsolution_test_shift hv h (by linarith) x₀ hη ?_
  filter_upwards [hmax] with z hz
  linarith

/-! ### Closure of the family under time shifts -/

/-- **Forward shift.** If `v` is in the Lipschitz Perron family then so is
`max (v(· + h, ·) - C₀ h, u₀ - C₀ t)`, for every `h ≥ 0`. -/
lemma shiftForward_mem {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀) {C₀ L : ℝ} (hC₀ : 0 ≤ C₀)
    (hH_u₀ : ∀ x : EuclideanSpace ℝ (Fin d), |H x (fderiv ℝ u₀ x)| ≤ C₀)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin d), |u₀ x - u₀ y| ≤ L * ‖x - y‖)
    {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ perronLipFamily H u₀ C₀ L)
    {h : ℝ} (hh : 0 ≤ h) :
    (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      max (v (z.1 + h, z.2) - C₀ * h) (u₀ z.2 - C₀ * z.1)) ∈ perronLipFamily H u₀ C₀ L := by
  have hφ₁ := perronLower_mem_perronLipFamily hu₀ hC₀ hH_u₀ hLip
  have hφ₁_cd : ContDiff ℝ 1 (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u₀ z.2 - C₀ * z.1) :=
    (hu₀.comp contDiff_snd).sub (contDiff_const.mul contDiff_fst)
  have hcont1 : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) => v (z.1 + h, z.2))
      (Set.Ioi 0 ×ˢ Set.univ) :=
    hv.1.1.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
      (fun z hz => ⟨by have := hz.1; simp only [mem_Ioi] at this ⊢; linarith, trivial⟩)
  refine ⟨⟨continuous_max.comp_continuousOn
      ((hcont1.sub continuousOn_const).prodMk hφ₁_cd.continuous.continuousOn),
    fun z hz => ?_, ?_⟩, fun t ht x y => ?_⟩
  · have hz1 : 0 < z.1 := hz.1
    have hb := hv.1.2.1 (z.1 + h, z.2) ⟨by simp only [mem_Ioi]; linarith, trivial⟩
    have hmul : 0 ≤ C₀ * z.1 := mul_nonneg hC₀ hz1.le
    obtain ⟨hb1, hb2⟩ := hb
    simp only at hb1 hb2
    have hCh : 0 ≤ C₀ * h := mul_nonneg hC₀ hh
    refine ⟨le_max_of_le_right le_rfl, max_le ?_ ?_⟩
    · linarith
    · linarith
  · exact isViscositySubsolution_max (isViscositySubsolution_shift hv.1.2.2 hh (C₀ * h))
      (perronLower_isViscositySubsolution hu₀ hH_u₀)
  · have h1 := hv.2 (t + h) (by linarith) x y
    have h2 : |u₀ x - C₀ * t - (u₀ y - C₀ * t)| ≤ L * ‖x - y‖ := by
      rw [show u₀ x - C₀ * t - (u₀ y - C₀ * t) = u₀ x - u₀ y by ring]
      exact hLip x y
    have h3 : |v (t + h, x) - C₀ * h - (v (t + h, y) - C₀ * h)| ≤ L * ‖x - y‖ := by
      rw [show v (t + h, x) - C₀ * h - (v (t + h, y) - C₀ * h) =
        v (t + h, x) - v (t + h, y) by ring]
      exact h1
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le h3 h2)

/-- **Backward shift.** If `v` is in the Lipschitz Perron family then so is the function equal to
`v(t - h, x) - C₀ h` for `t > h` and to the lower barrier `u₀(x) - C₀ t` for `t ≤ h`
(`h ≥ 0`). The two pieces agree in the limit `t ↓ h` because `v(s, x) → u₀(x)` as `s ↓ 0`. -/
lemma shiftBackward_mem {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀) {C₀ L : ℝ} (hC₀ : 0 ≤ C₀)
    (hH_u₀ : ∀ x : EuclideanSpace ℝ (Fin d), |H x (fderiv ℝ u₀ x)| ≤ C₀)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin d), |u₀ x - u₀ y| ≤ L * ‖x - y‖)
    {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ perronLipFamily H u₀ C₀ L)
    {h : ℝ} (hh : 0 ≤ h) :
    (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      if h < z.1 then v (z.1 + -h, z.2) - C₀ * h else u₀ z.2 - C₀ * z.1) ∈
        perronLipFamily H u₀ C₀ L := by
  have hφ₁_cd : ContDiff ℝ 1 (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u₀ z.2 - C₀ * z.1) :=
    (hu₀.comp contDiff_snd).sub (contDiff_const.mul contDiff_fst)
  -- the difference with the lower barrier is nonnegative and at most `2 C₀ max (t - h) 0`
  have hk : ∀ z : ℝ × EuclideanSpace ℝ (Fin d), 0 < z.1 →
      0 ≤ (if h < z.1 then v (z.1 + -h, z.2) - C₀ * h else u₀ z.2 - C₀ * z.1) -
        (u₀ z.2 - C₀ * z.1) ∧
      (if h < z.1 then v (z.1 + -h, z.2) - C₀ * h else u₀ z.2 - C₀ * z.1) -
        (u₀ z.2 - C₀ * z.1) ≤ 2 * C₀ * max (z.1 - h) 0 := by
    intro z hz
    by_cases hzh : h < z.1
    · rw [if_pos hzh]
      have hb := hv.1.2.1 (z.1 + -h, z.2) ⟨by simp only [mem_Ioi]; linarith, trivial⟩
      obtain ⟨hb1, hb2⟩ := hb
      simp only at hb1 hb2
      have hm : max (z.1 - h) 0 = z.1 - h := max_eq_left (by linarith)
      rw [hm]
      constructor <;> linarith
    · rw [if_neg hzh]
      have hm : 0 ≤ max (z.1 - h) 0 := le_max_right _ _
      have := mul_nonneg hC₀ hm
      constructor <;> linarith
  refine ⟨⟨?_, fun z hz => ?_, ?_⟩, fun t ht x y => ?_⟩
  · -- continuity
    intro z₀ hz₀
    obtain ⟨t₀, x₀⟩ := z₀
    have ht₀ : 0 < t₀ := hz₀.1
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hth : h < t₀
    · have hev : ∀ᶠ z in 𝓝 (t₀, x₀), (if h < z.1 then v (z.1 + -h, z.2) - C₀ * h
          else u₀ z.2 - C₀ * z.1) = v (z.1 + -h, z.2) - C₀ * h := by
        have : ∀ᶠ z in 𝓝 (t₀, x₀), h < z.1 :=
          continuous_fst.continuousAt.eventually (Ioi_mem_nhds hth)
        filter_upwards [this] with z hz
        simp [hz]
      refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hev)
      have hopen : Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ∈
          𝓝 (t₀ + -h, x₀) :=
        (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨by simp only [mem_Ioi]; linarith, trivial⟩
      have hvc : ContinuousAt v (t₀ + -h, x₀) := hv.1.1.continuousAt hopen
      have hmap : ContinuousAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (z.1 + -h, z.2))
          (t₀, x₀) :=
        ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousAt
      exact (hvc.comp_of_eq hmap rfl).sub continuousAt_const
    · -- `t₀ ≤ h`: squeeze the difference with the lower barrier
      have hz₀val : (if h < (t₀, x₀).1 then v ((t₀, x₀).1 + -h, (t₀, x₀).2) - C₀ * h
          else u₀ (t₀, x₀).2 - C₀ * (t₀, x₀).1) = u₀ x₀ - C₀ * t₀ := by
        simp [hth]
      have hmax0 : max (t₀ - h) 0 = 0 := max_eq_right (by linarith [not_lt.mp hth])
      have hsq : Tendsto (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          (if h < z.1 then v (z.1 + -h, z.2) - C₀ * h else u₀ z.2 - C₀ * z.1) -
            (u₀ z.2 - C₀ * z.1)) (𝓝 (t₀, x₀)) (𝓝 0) := by
        have hbound : Tendsto (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
            2 * C₀ * max (z.1 - h) 0) (𝓝 (t₀, x₀)) (𝓝 0) := by
          have hc : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
              2 * C₀ * max (z.1 - h) 0) :=
            continuous_const.mul ((continuous_fst.sub continuous_const).max continuous_const)
          have := (hc.continuousAt (x := (t₀, x₀))).tendsto
          simpa [hmax0] using this
        have hev : ∀ᶠ z in 𝓝 (t₀, x₀), 0 < z.1 :=
          continuous_fst.continuousAt.eventually (Ioi_mem_nhds ht₀)
        refine squeeze_zero' ?_ ?_ hbound
        · filter_upwards [hev] with z hz using (hk z hz).1
        · filter_upwards [hev] with z hz using (hk z hz).2
      have hφc : ContinuousAt
          (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u₀ z.2 - C₀ * z.1) (t₀, x₀) :=
        hφ₁_cd.continuous.continuousAt
      have hsum := hφc.tendsto.add hsq
      have hsum' : Tendsto (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          (u₀ z.2 - C₀ * z.1) + ((if h < z.1 then v (z.1 + -h, z.2) - C₀ * h
            else u₀ z.2 - C₀ * z.1) - (u₀ z.2 - C₀ * z.1))) (𝓝 (t₀, x₀))
          (𝓝 (u₀ x₀ - C₀ * t₀)) := by
        simpa only [add_zero] using hsum
      have key : Tendsto (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          if h < z.1 then v (z.1 + -h, z.2) - C₀ * h else u₀ z.2 - C₀ * z.1) (𝓝 (t₀, x₀))
          (𝓝 (u₀ x₀ - C₀ * t₀)) := Tendsto.congr (fun z => by ring) hsum'
      have key' : Tendsto (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          if h < z.1 then v (z.1 + -h, z.2) - C₀ * h else u₀ z.2 - C₀ * z.1) (𝓝 (t₀, x₀))
          (𝓝 (if h < (t₀, x₀).1 then v ((t₀, x₀).1 + -h, (t₀, x₀).2) - C₀ * h
            else u₀ (t₀, x₀).2 - C₀ * (t₀, x₀).1)) := by
        rw [hz₀val]
        exact key
      exact key'
  · -- barriers
    have hz1 : 0 < z.1 := hz.1
    have hmul : 0 ≤ C₀ * z.1 := mul_nonneg hC₀ hz1.le
    have hCh : 0 ≤ C₀ * h := mul_nonneg hC₀ hh
    show u₀ z.2 - C₀ * z.1 ≤
        (if h < z.1 then v (z.1 + -h, z.2) - C₀ * h else u₀ z.2 - C₀ * z.1) ∧
      (if h < z.1 then v (z.1 + -h, z.2) - C₀ * h else u₀ z.2 - C₀ * z.1) ≤
        u₀ z.2 + C₀ * z.1
    by_cases hzh : h < z.1
    · have hb := hv.1.2.1 (z.1 + -h, z.2) ⟨by simp only [mem_Ioi]; linarith, trivial⟩
      obtain ⟨hb1, hb2⟩ := hb
      simp only at hb1 hb2
      rw [if_pos hzh]
      constructor <;> linarith
    · rw [if_neg hzh]
      exact ⟨le_rfl, by linarith⟩
  · -- subsolution
    intro η hη t₀ ht₀ x₀ hmax
    replace hmax := (isLocalMaxOn_prod_univ_iff isOpen_Ioi ht₀ x₀).mp hmax
    have ht₀' : 0 < t₀ := ht₀
    by_cases hth : h < t₀
    · have hev : ∀ᶠ z in 𝓝 (t₀, x₀), (if h < z.1 then v (z.1 + -h, z.2) - C₀ * h
          else u₀ z.2 - C₀ * z.1) = v (z.1 + -h, z.2) - C₀ * h := by
        have : ∀ᶠ z in 𝓝 (t₀, x₀), h < z.1 :=
          continuous_fst.continuousAt.eventually (Ioi_mem_nhds hth)
        filter_upwards [this] with z hz
        simp [hz]
      refine subsolution_test_shift hv.1.2.2 (-h) (by linarith) x₀ hη ?_
      have hc := hev.self_of_nhds
      filter_upwards [hmax, hev] with z hz hz'
      linarith
    · have hΩ : ∀ᶠ z in 𝓝 (t₀, x₀), z ∈ Set.Ioi (0 : ℝ) ×ˢ
          (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
        (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht₀, trivial⟩
      have hz₀val : (if h < (t₀, x₀).1 then v ((t₀, x₀).1 + -h, (t₀, x₀).2) - C₀ * h
          else u₀ (t₀, x₀).2 - C₀ * (t₀, x₀).1) = u₀ x₀ - C₀ * t₀ := by
        simp [hth]
      have hloc : IsLocalMax (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          (u₀ z.2 - C₀ * z.1) - η z) (t₀, x₀) := by
        filter_upwards [hmax, hΩ] with z hz hzΩ
        obtain ⟨hk1, -⟩ := hk z hzΩ.1
        linarith
      exact perronLower_isViscositySubsolution hu₀ hH_u₀ η hη t₀ ht₀ x₀ (hloc.isLocalMaxOn _)
  · -- Lipschitz in `x`
    show |(if h < t then v (t + -h, x) - C₀ * h else u₀ x - C₀ * t) -
      (if h < t then v (t + -h, y) - C₀ * h else u₀ y - C₀ * t)| ≤ L * ‖x - y‖
    by_cases hzh : h < t
    · rw [if_pos hzh, if_pos hzh]
      have h1 := hv.2 (t + -h) (by linarith) x y
      rw [show v (t + -h, x) - C₀ * h - (v (t + -h, y) - C₀ * h) =
        v (t + -h, x) - v (t + -h, y) by ring]
      exact h1
    · rw [if_neg hzh, if_neg hzh]
      rw [show u₀ x - C₀ * t - (u₀ y - C₀ * t) = u₀ x - u₀ y by ring]
      exact hLip x y

/-! ### Properties of the supremum -/

section Supremum

variable {d : ℕ}
  {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
  {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {C₀ L : ℝ}

/-- The values of the family at a point of `(0, ∞) × ℝ^d` are bounded above by the upper barrier. -/
lemma bddAbove_perronLipFamily {z : ℝ × EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :
    BddAbove {r : ℝ | ∃ v ∈ perronLipFamily H u₀ C₀ L, v z = r} :=
  ⟨u₀ z.2 + C₀ * z.1, fun _ ⟨v, hv, hveq⟩ => hveq ▸ (hv.1.2.1 z hz).2⟩

lemma le_perronLipSupremum {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ perronLipFamily H u₀ C₀ L) {z : ℝ × EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :
    v z ≤ perronLipSupremum H u₀ C₀ L z :=
  le_csSup (bddAbove_perronLipFamily hz) ⟨v, hv, rfl⟩

lemma perronLipSupremum_le {z : ℝ × EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hne : (perronLipFamily H u₀ C₀ L).Nonempty)
    (hc : ∀ v ∈ perronLipFamily H u₀ C₀ L, v z ≤ c) :
    perronLipSupremum H u₀ C₀ L z ≤ c := by
  obtain ⟨v₀, hv₀⟩ := hne
  exact csSup_le ⟨v₀ z, v₀, hv₀, rfl⟩ fun r ⟨v, hv, hveq⟩ => hveq ▸ hc v hv

/-- The supremum lies between the barriers. -/
lemma perronLipSupremum_bounds (hu₀ : ContDiff ℝ 1 u₀) (hC₀ : 0 ≤ C₀)
    (hH_u₀ : ∀ x : EuclideanSpace ℝ (Fin d), |H x (fderiv ℝ u₀ x)| ≤ C₀)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin d), |u₀ x - u₀ y| ≤ L * ‖x - y‖)
    {z : ℝ × EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :
    u₀ z.2 - C₀ * z.1 ≤ perronLipSupremum H u₀ C₀ L z ∧
      perronLipSupremum H u₀ C₀ L z ≤ u₀ z.2 + C₀ * z.1 := by
  have hφ₁ := perronLower_mem_perronLipFamily hu₀ hC₀ hH_u₀ hLip
  exact ⟨le_perronLipSupremum hφ₁ hz,
    perronLipSupremum_le ⟨_, hφ₁⟩ fun v hv => (hv.1.2.1 z hz).2⟩

/-- **Time-Lipschitz bound by Perron-maximality and time-translation invariance.**
For `t > 0`, `h ≥ 0`: `|u(t + h, x) - u(t, x)| ≤ C₀ h`. Replaces Step 2 of the proof of Theorem 1.36
(`chapter1-HJ.tex`, lines 1840–1864), which uses the comparison principle for a continuous
solution. -/
lemma perronLipSupremum_time_lipschitz (hu₀ : ContDiff ℝ 1 u₀) (hC₀ : 0 ≤ C₀)
    (hH_u₀ : ∀ x : EuclideanSpace ℝ (Fin d), |H x (fderiv ℝ u₀ x)| ≤ C₀)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin d), |u₀ x - u₀ y| ≤ L * ‖x - y‖)
    {t : ℝ} (ht : 0 < t) {h : ℝ} (hh : 0 ≤ h) (x : EuclideanSpace ℝ (Fin d)) :
    |perronLipSupremum H u₀ C₀ L (t + h, x) - perronLipSupremum H u₀ C₀ L (t, x)| ≤ C₀ * h := by
  have hφ₁ := perronLower_mem_perronLipFamily hu₀ hC₀ hH_u₀ hLip
  have hne : (perronLipFamily H u₀ C₀ L).Nonempty := ⟨_, hφ₁⟩
  have hzt : ((t, x) : ℝ × EuclideanSpace ℝ (Fin d)) ∈ Set.Ioi (0 : ℝ) ×ˢ
      (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := ⟨ht, trivial⟩
  have hzth : ((t + h, x) : ℝ × EuclideanSpace ℝ (Fin d)) ∈ Set.Ioi (0 : ℝ) ×ˢ
      (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := ⟨by simp only [mem_Ioi]; linarith, trivial⟩
  rw [abs_le]
  constructor
  · -- `u(t) - C₀ h ≤ u(t + h)`: backward shift of every member
    have : perronLipSupremum H u₀ C₀ L (t, x) ≤
        perronLipSupremum H u₀ C₀ L (t + h, x) + C₀ * h := by
      refine perronLipSupremum_le hne fun v hv => ?_
      have hmem := shiftBackward_mem hu₀ hC₀ hH_u₀ hLip hv hh
      have hle := le_perronLipSupremum hmem hzth
      have hpos : h < t + h := by linarith
      simp only [if_pos hpos] at hle
      rw [show t + h + -h = t by ring] at hle
      linarith
    linarith
  · -- `u(t + h) - C₀ h ≤ u(t)`: forward shift of every member
    have : perronLipSupremum H u₀ C₀ L (t + h, x) ≤
        perronLipSupremum H u₀ C₀ L (t, x) + C₀ * h := by
      refine perronLipSupremum_le hne fun v hv => ?_
      have hmem := shiftForward_mem hu₀ hC₀ hH_u₀ hLip hv hh
      have hle := le_perronLipSupremum hmem hzt
      simp only at hle
      have := le_max_left (v (t + h, x) - C₀ * h) (u₀ x - C₀ * t)
      linarith
    linarith

/-- The supremum is `L`-Lipschitz in `x`, being a supremum of `L`-Lipschitz functions. -/
lemma perronLipSupremum_lipschitz_space (hu₀ : ContDiff ℝ 1 u₀) (hC₀ : 0 ≤ C₀)
    (hH_u₀ : ∀ x : EuclideanSpace ℝ (Fin d), |H x (fderiv ℝ u₀ x)| ≤ C₀)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin d), |u₀ x - u₀ y| ≤ L * ‖x - y‖)
    {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    |perronLipSupremum H u₀ C₀ L (t, x) - perronLipSupremum H u₀ C₀ L (t, y)| ≤
      L * ‖x - y‖ := by
  have hφ₁ := perronLower_mem_perronLipFamily hu₀ hC₀ hH_u₀ hLip
  have hne : (perronLipFamily H u₀ C₀ L).Nonempty := ⟨_, hφ₁⟩
  have hone : ∀ a b : EuclideanSpace ℝ (Fin d),
      perronLipSupremum H u₀ C₀ L (t, a) ≤ perronLipSupremum H u₀ C₀ L (t, b) + L * ‖a - b‖ := by
    intro a b
    refine perronLipSupremum_le hne fun v hv => ?_
    have h1 := (abs_le.mp (hv.2 t ht a b)).2
    have h2 := le_perronLipSupremum hv (z := (t, b)) ⟨ht, trivial⟩
    linarith
  rw [abs_le]
  constructor
  · have := hone y x
    rw [norm_sub_rev] at this
    linarith
  · have := hone x y
    linarith

/-- Two-sided time-Lipschitz bound for the supremum, for any two positive times. -/
lemma perronLipSupremum_time_lipschitz_abs (hu₀ : ContDiff ℝ 1 u₀) (hC₀ : 0 ≤ C₀)
    (hH_u₀ : ∀ x : EuclideanSpace ℝ (Fin d), |H x (fderiv ℝ u₀ x)| ≤ C₀)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin d), |u₀ x - u₀ y| ≤ L * ‖x - y‖)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    |perronLipSupremum H u₀ C₀ L (s, x) - perronLipSupremum H u₀ C₀ L (t, x)| ≤
      C₀ * |s - t| := by
  rcases le_total t s with hts | hst
  · have := perronLipSupremum_time_lipschitz hu₀ hC₀ hH_u₀ hLip ht (sub_nonneg.mpr hts) x
    rw [show t + (s - t) = s by ring] at this
    rwa [abs_of_nonneg (sub_nonneg.mpr hts)]
  · have := perronLipSupremum_time_lipschitz hu₀ hC₀ hH_u₀ hLip hs (sub_nonneg.mpr hst) x
    rw [show s + (t - s) = t by ring] at this
    rw [abs_sub_comm (perronLipSupremum H u₀ C₀ L (s, x)), abs_sub_comm s t,
      abs_of_nonneg (sub_nonneg.mpr hst)]
    exact this

/-- Joint Lipschitz bound for the supremum: `L` in space and `C₀` in time. -/
lemma perronLipSupremum_lipschitz_joint (hu₀ : ContDiff ℝ 1 u₀) (hC₀ : 0 ≤ C₀)
    (hH_u₀ : ∀ x : EuclideanSpace ℝ (Fin d), |H x (fderiv ℝ u₀ x)| ≤ C₀)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin d), |u₀ x - u₀ y| ≤ L * ‖x - y‖)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    |perronLipSupremum H u₀ C₀ L (t, x) - perronLipSupremum H u₀ C₀ L (s, y)| ≤
      L * ‖x - y‖ + C₀ * |t - s| := by
  have h1 := perronLipSupremum_lipschitz_space hu₀ hC₀ hH_u₀ hLip ht x y
  have h2 := perronLipSupremum_time_lipschitz_abs hu₀ hC₀ hH_u₀ hLip ht hs y
  have := abs_add_le (perronLipSupremum H u₀ C₀ L (t, x) - perronLipSupremum H u₀ C₀ L (t, y))
    (perronLipSupremum H u₀ C₀ L (t, y) - perronLipSupremum H u₀ C₀ L (s, y))
  rw [sub_add_sub_cancel] at this
  linarith

/-- The supremum is continuous on `(0, ∞) × ℝ^d`: it is `L`-Lipschitz in `x` and `C₀`-Lipschitz
in `t`. This replaces Remark 1.35 (`chapter1-HJ.tex`, lines 1774–1784), which gets continuity from
a comparison principle for semicontinuous functions. -/
lemma perronLipSupremum_continuousOn (hu₀ : ContDiff ℝ 1 u₀) (hC₀ : 0 ≤ C₀)
    (hH_u₀ : ∀ x : EuclideanSpace ℝ (Fin d), |H x (fderiv ℝ u₀ x)| ≤ C₀)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin d), |u₀ x - u₀ y| ≤ L * ‖x - y‖) (hL : 0 ≤ L) :
    ContinuousOn (perronLipSupremum H u₀ C₀ L)
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [Metric.continuousOn_iff]
  intro z₀ hz₀ ε hε
  obtain ⟨t₀, x₀⟩ := z₀
  have ht₀ : 0 < t₀ := hz₀.1
  refine ⟨ε / (L + C₀ + 1), by positivity, fun z hz hdist => ?_⟩
  obtain ⟨t, x⟩ := z
  have ht : 0 < t := hz.1
  rw [Prod.dist_eq, max_lt_iff] at hdist
  obtain ⟨h1, h2⟩ := hdist
  have h1' : |t - t₀| < ε / (L + C₀ + 1) := by simpa [Real.dist_eq] using h1
  have h2' : ‖x - x₀‖ < ε / (L + C₀ + 1) := by simpa [dist_eq_norm] using h2
  rw [Real.dist_eq]
  have hsplit := perronLipSupremum_lipschitz_joint hu₀ hC₀ hH_u₀ hLip ht₀ ht x x₀
  have hlt : L * ‖x - x₀‖ + C₀ * |t - t₀| < ε := by
    have hden : 0 < L + C₀ + 1 := by positivity
    have e1 : L * ‖x - x₀‖ ≤ L * (ε / (L + C₀ + 1)) :=
      mul_le_mul_of_nonneg_left h2'.le hL
    have e2 : C₀ * |t - t₀| ≤ C₀ * (ε / (L + C₀ + 1)) :=
      mul_le_mul_of_nonneg_left h1'.le hC₀
    have e3 : L * (ε / (L + C₀ + 1)) + C₀ * (ε / (L + C₀ + 1)) < ε := by
      rw [← add_mul, mul_div_assoc', div_lt_iff₀ hden]
      nlinarith
    linarith
  exact lt_of_le_of_lt hsplit hlt

end Supremum

end PDEBase.HamiltonJacobi

end
