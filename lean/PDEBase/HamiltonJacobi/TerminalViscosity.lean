/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.ViscosityBasics
import PDEBase.HamiltonJacobi.ViscosityUniqueness
import PDEBase.HamiltonJacobi.IsaacsHamiltonians
import PDEBase.Spec.HamiltonJacobi.TerminalViscosity

/-!
# Viscosity solutions of terminal value problems and a game with a value

Following Chapter 3 (`chapter3-HJ.tex`) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, we formalize:

* **Definition 3.1** (`chapter3-HJ.tex`, lines 118–133; Remark 3.2, lines 137–139):
  `IsTerminalViscositySubsolution`, `IsTerminalViscositySupersolution`, and
  `IsTerminalViscositySolution` for the terminal value problem `u_t + H(t, x, Du) = 0` on
  `I × ℝ^d` (using the corrected reading of row 8 of `paper_registry/misprints/Tran2021.md`,
  finding `TRAN-DEF-TEST-GRADIENT`, where the gradient inside `H` is that of the test function).
* **Time reversal** (`isTerminalViscositySubsolution_iff_timeReverse`,
  `isTerminalViscositySupersolution_iff_timeReverse`,
  `isTerminalViscositySolution_iff_timeReverse`): not stated explicitly in the book (Section 3.3,
  lines 605–640, passes between terminal and initial value problems without writing out the
  equivalence), proved here to connect Definition 3.1 to the library's initial-value predicates
  `IsViscositySubsolution`, `IsViscositySupersolution`, and `IsViscositySolution`.
* **Comparison and uniqueness** (`terminalViscosity_comparison`,
  `terminalViscositySolution_unique`): derived from time reversal and `viscosity_comparison`
  (`PDEBase.HamiltonJacobi.ViscosityUniqueness`), used in `chapter3-HJ.tex`, line 206.
* **Definition 3.5 and Example 3.7** (`chapter3-HJ.tex`, lines 207–213 and 233–245):
  `IsaacsMinimaxCondition` and the 2D example `A = B = [-1, 1]`, `f(x, a, b) = (a, b)`, `h = 0`,
  where `H⁻(x, p) = H⁺(x, p) = |p₁| - |p₂|`.

This file is not `PDEBase.HamiltonJacobi.ViscosityTerminal`: that file proves Evans's lemma that
the viscosity inequalities for an initial-value problem extend to local extrema at the terminal
time `t₀ = T`, while this file defines viscosity solutions of the terminal-value problem itself
(Tran, Definition 3.1), relates them to the initial-value predicates by time reversal, and proves
comparison, uniqueness and the Isaacs example.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Item 1: Definition 3.1 (Viscosity solutions of terminal value problems)

`IsTerminalViscositySubsolution`, `IsTerminalViscositySupersolution` and
`IsTerminalViscositySolution` are in `PDEBase.Spec.HamiltonJacobi.TerminalViscosity`. -/

/-! ### Item 2: Time reversal between terminal-value and initial-value problems -/

private def timeRev {d : ℕ} (T : ℝ) :
    ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) :=
  fun z => (T - z.1, z.2)

private def timeRevL {d : ℕ} :
    (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) :=
  ContinuousLinearMap.prod
    (-ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)))
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))

private lemma timeRev_involutive {d : ℕ} (T : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    timeRev T (timeRev T z) = z := by
  rcases z with ⟨t, x⟩
  simp [timeRev]

private lemma contDiff_timeRev {d : ℕ} (T : ℝ) :
    ContDiff ℝ 1 (timeRev (d := d) T) :=
  (contDiff_const.sub contDiff_fst).prodMk contDiff_snd

private lemma uniformContinuous_timeRev {d : ℕ} (T : ℝ) :
    UniformContinuous (timeRev (d := d) T) :=
  (uniformContinuous_const.sub uniformContinuous_fst).prodMk uniformContinuous_snd

private lemma hasFDerivAt_timeRev {d : ℕ} (T : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (timeRev T) timeRevL z := by
  have h1 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => T - p.1)
      (-ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) z := by
    have h := (hasFDerivAt_const T z).sub
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d)) (p := z))
    exact h.congr_fderiv (by simp)
  exact h1.prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d)) (p := z))

private lemma fderiv_comp_timeRev_time {d : ℕ} (T : ℝ)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z => φ (timeRev T z)) z₀ (1, 0) =
      -fderiv ℝ φ (timeRev T z₀) (1, 0) := by
  have hd : HasFDerivAt (fun z => φ (timeRev T z))
      ((fderiv ℝ φ (timeRev T z₀)).comp timeRevL) z₀ :=
    (hφ.differentiable one_ne_zero (timeRev T z₀)).hasFDerivAt.comp z₀ (hasFDerivAt_timeRev T z₀)
  rw [hd.fderiv]
  have hvec :
      timeRevL (1, (0 : EuclideanSpace ℝ (Fin d))) = -(1, (0 : EuclideanSpace ℝ (Fin d))) := by
    ext <;> simp [timeRevL]
  rw [ContinuousLinearMap.comp_apply, hvec, map_neg]

private lemma fderiv_comp_timeRev_space {d : ℕ} (T : ℝ)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (fun z => φ (timeRev T z)) z₀).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) =
      (fderiv ℝ φ (timeRev T z₀)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
  have hd : HasFDerivAt (fun z => φ (timeRev T z))
      ((fderiv ℝ φ (timeRev T z₀)).comp timeRevL) z₀ :=
    (hφ.differentiable one_ne_zero (timeRev T z₀)).hasFDerivAt.comp z₀ (hasFDerivAt_timeRev T z₀)
  rw [hd.fderiv]
  ext v
  simp [timeRevL]

private lemma mem_Ioo_sub_iff {T t : ℝ} : T - t ∈ Set.Ioo 0 T ↔ t ∈ Set.Ioo 0 T := by
  simp only [Set.mem_Ioo]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Time reversal for viscosity subsolutions** (not stated explicitly in Tran; Section 3.3,
`chapter3-HJ.tex`, lines 605–640, passes between terminal and initial value problems implicitly).

`u` is a terminal-value viscosity subsolution of `u_t + H(t, x, Du) = 0` on `(0, T) × ℝ^d`
(Definition 3.1) if and only if `(t, x) ↦ u(T - t, x)` is an initial-value viscosity subsolution
of `v_t - H(T - t, x, Dv) = 0` on `(0, T) × ℝ^d` (`IsViscositySubsolution`). Note that at `t = 0`,
`u(T - 0, x) = u(T, x)`, so the terminal inequality `u(T, ·) ≤ g` becomes `v(0, ·) ≤ g`. -/
theorem isTerminalViscositySubsolution_iff_timeReverse
    {d : ℕ} {T : ℝ}
    (H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsTerminalViscositySubsolution (Set.Ioo 0 T) H u ↔
      IsViscositySubsolution (Set.Ioo 0 T)
        (fun t x p => -H (T - t) x p)
        (fun z => u (T - z.1, z.2)) := by
  constructor
  · intro hu φ hφ t₀ ht₀ x₀ hmax
    replace hmax := (isLocalMaxOn_prod_univ_iff isOpen_Ioo ht₀ x₀).mp hmax
    let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => φ (timeRev T z)
    have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_timeRev T)
    have ht₀' : T - t₀ ∈ Set.Ioo 0 T := mem_Ioo_sub_iff.mpr ht₀
    have hmax' : IsLocalMax (fun z => u z - ψ z) (T - t₀, x₀) := by
      have hcont : ContinuousAt (timeRev T) (T - t₀, x₀) :=
        (uniformContinuous_timeRev T).continuous.continuousAt
      have hev : ∀ᶠ w in 𝓝 (timeRev T (T - t₀, x₀)),
          u (T - w.1, w.2) - φ w ≤ u (T - t₀, x₀) - φ (t₀, x₀) := by
        rw [show timeRev T (T - t₀, x₀) = (t₀, x₀) by simp [timeRev]]
        exact hmax
      filter_upwards [hcont.eventually hev] with z hz
      simpa only [ψ, timeRev, sub_sub_cancel] using hz
    have hineq := hu ψ hψ (T - t₀) ht₀' x₀ hmax'
    have hdt : fderiv ℝ ψ (T - t₀, x₀) (1, 0) = -fderiv ℝ φ (t₀, x₀) (1, 0) := by
      simpa only [ψ, timeRev, sub_sub_cancel] using fderiv_comp_timeRev_time T hφ (T - t₀, x₀)
    have hdx : (fderiv ℝ ψ (T - t₀, x₀)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) =
        (fderiv ℝ φ (t₀, x₀)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
      simpa only [ψ, timeRev, sub_sub_cancel] using fderiv_comp_timeRev_space T hφ (T - t₀, x₀)
    rw [hdt, hdx] at hineq
    dsimp only
    linarith
  · intro hv φ hφ t₀ ht₀ x₀ hmax
    let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => φ (timeRev T z)
    have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_timeRev T)
    have ht₀' : T - t₀ ∈ Set.Ioo 0 T := mem_Ioo_sub_iff.mpr ht₀
    have hmax' : IsLocalMax (fun z => u (T - z.1, z.2) - ψ z) (T - t₀, x₀) := by
      have hcont : ContinuousAt (timeRev T) (T - t₀, x₀) :=
        (uniformContinuous_timeRev T).continuous.continuousAt
      have hev : ∀ᶠ w in 𝓝 (timeRev T (T - t₀, x₀)),
          u w - φ w ≤ u (t₀, x₀) - φ (t₀, x₀) := by
        rw [show timeRev T (T - t₀, x₀) = (t₀, x₀) by simp [timeRev]]
        exact hmax
      filter_upwards [hcont.eventually hev] with z hz
      simpa only [ψ, timeRev, sub_sub_cancel] using hz
    have hineq := hv ψ hψ (T - t₀) ht₀' x₀ (hmax'.isLocalMaxOn _)
    have hdt : fderiv ℝ ψ (T - t₀, x₀) (1, 0) = -fderiv ℝ φ (t₀, x₀) (1, 0) := by
      simpa only [ψ, timeRev, sub_sub_cancel] using fderiv_comp_timeRev_time T hφ (T - t₀, x₀)
    have hdx : (fderiv ℝ ψ (T - t₀, x₀)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) =
        (fderiv ℝ φ (t₀, x₀)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
      simpa only [ψ, timeRev, sub_sub_cancel] using fderiv_comp_timeRev_space T hφ (T - t₀, x₀)
    dsimp only at hineq
    rw [sub_sub_cancel, hdt, hdx] at hineq
    linarith

/-- **Time reversal for viscosity supersolutions** (not stated explicitly in Tran; connects
Definition 3.1 (b) to `IsViscositySupersolution`).

`u` is a terminal-value viscosity supersolution of `u_t + H(t, x, Du) = 0` on `(0, T) × ℝ^d`
if and only if `(t, x) ↦ u(T - t, x)` is an initial-value viscosity supersolution of
`v_t - H(T - t, x, Dv) = 0` on `(0, T) × ℝ^d`. -/
theorem isTerminalViscositySupersolution_iff_timeReverse
    {d : ℕ} {T : ℝ}
    (H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsTerminalViscositySupersolution (Set.Ioo 0 T) H u ↔
      IsViscositySupersolution (Set.Ioo 0 T)
        (fun t x p => -H (T - t) x p)
        (fun z => u (T - z.1, z.2)) := by
  constructor
  · intro hu φ hφ t₀ ht₀ x₀ hmin
    replace hmin := (isLocalMinOn_prod_univ_iff isOpen_Ioo ht₀ x₀).mp hmin
    let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => φ (timeRev T z)
    have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_timeRev T)
    have ht₀' : T - t₀ ∈ Set.Ioo 0 T := mem_Ioo_sub_iff.mpr ht₀
    have hmin' : IsLocalMin (fun z => u z - ψ z) (T - t₀, x₀) := by
      have hcont : ContinuousAt (timeRev T) (T - t₀, x₀) :=
        (uniformContinuous_timeRev T).continuous.continuousAt
      have hev : ∀ᶠ w in 𝓝 (timeRev T (T - t₀, x₀)),
          u (T - t₀, x₀) - φ (t₀, x₀) ≤ u (T - w.1, w.2) - φ w := by
        rw [show timeRev T (T - t₀, x₀) = (t₀, x₀) by simp [timeRev]]
        exact hmin
      filter_upwards [hcont.eventually hev] with z hz
      simpa only [ψ, timeRev, sub_sub_cancel] using hz
    have hineq := hu ψ hψ (T - t₀) ht₀' x₀ hmin'
    have hdt : fderiv ℝ ψ (T - t₀, x₀) (1, 0) = -fderiv ℝ φ (t₀, x₀) (1, 0) := by
      simpa only [ψ, timeRev, sub_sub_cancel] using fderiv_comp_timeRev_time T hφ (T - t₀, x₀)
    have hdx : (fderiv ℝ ψ (T - t₀, x₀)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) =
        (fderiv ℝ φ (t₀, x₀)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
      simpa only [ψ, timeRev, sub_sub_cancel] using fderiv_comp_timeRev_space T hφ (T - t₀, x₀)
    rw [hdt, hdx] at hineq
    dsimp only
    linarith
  · intro hv φ hφ t₀ ht₀ x₀ hmin
    let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => φ (timeRev T z)
    have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_timeRev T)
    have ht₀' : T - t₀ ∈ Set.Ioo 0 T := mem_Ioo_sub_iff.mpr ht₀
    have hmin' : IsLocalMin (fun z => u (T - z.1, z.2) - ψ z) (T - t₀, x₀) := by
      have hcont : ContinuousAt (timeRev T) (T - t₀, x₀) :=
        (uniformContinuous_timeRev T).continuous.continuousAt
      have hev : ∀ᶠ w in 𝓝 (timeRev T (T - t₀, x₀)),
          u (t₀, x₀) - φ (t₀, x₀) ≤ u w - φ w := by
        rw [show timeRev T (T - t₀, x₀) = (t₀, x₀) by simp [timeRev]]
        exact hmin
      filter_upwards [hcont.eventually hev] with z hz
      simpa only [ψ, timeRev, sub_sub_cancel] using hz
    have hineq := hv ψ hψ (T - t₀) ht₀' x₀ (hmin'.isLocalMinOn _)
    have hdt : fderiv ℝ ψ (T - t₀, x₀) (1, 0) = -fderiv ℝ φ (t₀, x₀) (1, 0) := by
      simpa only [ψ, timeRev, sub_sub_cancel] using fderiv_comp_timeRev_time T hφ (T - t₀, x₀)
    have hdx : (fderiv ℝ ψ (T - t₀, x₀)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) =
        (fderiv ℝ φ (t₀, x₀)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
      simpa only [ψ, timeRev, sub_sub_cancel] using fderiv_comp_timeRev_space T hφ (T - t₀, x₀)
    dsimp only at hineq
    rw [sub_sub_cancel, hdt, hdx] at hineq
    linarith

/-- **Time reversal for viscosity solutions** (not stated explicitly in Tran; connects
Definition 3.1 (c) to `IsViscositySolution`). -/
theorem isTerminalViscositySolution_iff_timeReverse
    {d : ℕ} {T : ℝ}
    (H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsTerminalViscositySolution (Set.Ioo 0 T) H u ↔
      IsViscositySolution (Set.Ioo 0 T)
        (fun t x p => -H (T - t) x p)
        (fun z => u (T - z.1, z.2)) :=
  and_congr
    (isTerminalViscositySubsolution_iff_timeReverse H u)
    (isTerminalViscositySupersolution_iff_timeReverse H u)

/-! ### Item 3: Comparison and uniqueness for the terminal value problem -/

private lemma mapsTo_timeRev_Icc {d : ℕ} (T : ℝ) :
    MapsTo (timeRev (d := d) T) (Set.Icc 0 T ×ˢ Set.univ) (Set.Icc 0 T ×ˢ Set.univ) := by
  rintro ⟨t, x⟩ ⟨⟨ht0, htT⟩, _⟩
  exact ⟨⟨by dsimp [timeRev] at ht0 htT ⊢; linarith,
    by dsimp [timeRev] at ht0 htT ⊢; linarith⟩, trivial⟩

/-- **Comparison principle for terminal-value viscosity solutions** (used in Tran, Chapter 3,
`chapter3-HJ.tex`, line 206; proved from time reversal and `viscosity_comparison`).

Under the two Lipschitz conditions on `H₀(p, x)` of `viscosity_comparison`, if `u` and `v` are
bounded and uniformly continuous on `[0, T] × ℝ^d`, `u` is a terminal-value viscosity subsolution
and `v` is a terminal-value viscosity supersolution of `u_t + H₀(D_x u, x) = 0` on `(0, T) × ℝ^d`,
and `u(T, x) ≤ v(T, x)` for all `x ∈ ℝ^d`, then `u ≤ v` on `[0, T] × ℝ^d`. -/
theorem terminalViscosity_comparison
    {d : ℕ} {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hv_bdd : Bornology.IsBounded (v '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hv_uc : UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sub : IsTerminalViscositySubsolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    (hv_sup : IsTerminalViscositySupersolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) v)
    (hterm : ∀ x : EuclideanSpace ℝ (Fin d), u (T, x) ≤ v (T, x)) :
    ∀ p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), u p ≤ v p := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc 0 T ×ˢ Set.univ
  have hmaps : MapsTo (timeRev (d := d) T) S S := mapsTo_timeRev_Icc T
  have hHp' : ∀ p q x, |(-H₀ p x) - (-H₀ q x)| ≤ C * ‖p - q‖ := by
    intro p q x
    rw [neg_sub_neg, abs_sub_comm]
    exact hHp p q x
  have hHx' : ∀ p x y, |(-H₀ p x) - (-H₀ p y)| ≤ C * ‖x - y‖ * (1 + ‖p‖) := by
    intro p x y
    rw [neg_sub_neg, abs_sub_comm]
    exact hHx p x y
  have hu_bdd' : Bornology.IsBounded ((fun z => u (T - z.1, z.2)) '' S) :=
    hu_bdd.subset (by
      rw [show (fun z => u (T - z.1, z.2)) = u ∘ timeRev T from rfl, Set.image_comp]
      exact Set.image_mono hmaps.image_subset)
  have hv_bdd' : Bornology.IsBounded ((fun z => v (T - z.1, z.2)) '' S) :=
    hv_bdd.subset (by
      rw [show (fun z => v (T - z.1, z.2)) = v ∘ timeRev T from rfl, Set.image_comp]
      exact Set.image_mono hmaps.image_subset)
  have hu_uc' : UniformContinuousOn (fun z => u (T - z.1, z.2)) S :=
    hu_uc.comp (uniformContinuous_timeRev T).uniformContinuousOn hmaps
  have hv_uc' : UniformContinuousOn (fun z => v (T - z.1, z.2)) S :=
    hv_uc.comp (uniformContinuous_timeRev T).uniformContinuousOn hmaps
  have hu_sub' : IsViscositySubsolution (Set.Ioo 0 T) (fun _ x p => -H₀ p x)
      (fun z => u (T - z.1, z.2)) :=
    (isTerminalViscositySubsolution_iff_timeReverse (fun _ x p => H₀ p x) u).mp hu_sub
  have hv_sup' : IsViscositySupersolution (Set.Ioo 0 T) (fun _ x p => -H₀ p x)
      (fun z => v (T - z.1, z.2)) :=
    (isTerminalViscositySupersolution_iff_timeReverse (fun _ x p => H₀ p x) v).mp hv_sup
  have hinit' : ∀ x : EuclideanSpace ℝ (Fin d), u (T - 0, x) ≤ v (T - 0, x) := by
    intro x
    simpa only [sub_zero] using hterm x
  have hcmp := viscosity_comparison hT hC hHp' hHx' hu_bdd' hu_uc' hv_bdd' hv_uc' hu_sub' hv_sup'
    hinit'
  intro p hp
  have hle := hcmp (timeRev T p) (hmaps hp)
  simpa only [timeRev, sub_sub_cancel] using hle

/-- **Uniqueness of terminal-value viscosity solutions** (consequence of
`terminalViscosity_comparison`, corresponding to `viscositySolution_unique`). -/
theorem terminalViscositySolution_unique
    {d : ℕ} {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hv_bdd : Bornology.IsBounded (v '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hv_uc : UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sol : IsTerminalViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    (hv_sol : IsTerminalViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) v)
    (hu_term : ∀ x : EuclideanSpace ℝ (Fin d), u (T, x) = g x)
    (hv_term : ∀ x : EuclideanSpace ℝ (Fin d), v (T, x) = g x) :
    ∀ p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), u p = v p := fun p hp =>
  le_antisymm
    (terminalViscosity_comparison hT hC hHp hHx hu_bdd hu_uc hv_bdd hv_uc hu_sol.1 hv_sol.2
      (fun x => by rw [hu_term x, hv_term x]) p hp)
    (terminalViscosity_comparison hT hC hHp hHx hv_bdd hv_uc hu_bdd hu_uc hv_sol.1 hu_sol.2
      (fun x => by rw [hv_term x, hu_term x]) p hp)

/-! ### Item 4: Definition 3.5 (Minimax condition) and Example 3.7

`IsaacsMinimaxCondition` is in `PDEBase.Spec.HamiltonJacobi.IsaacsHamiltonians`. -/

private lemma inner_pair_fin2 (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (WithLp.toLp 2 ![a, b]) p = a * p 0 + b * p 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma mul_le_abs_of_mem_Icc {a c : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    a * c ≤ |c| := by
  have habs : |a| ≤ 1 := abs_le.mpr ha
  calc a * c ≤ |a * c| := le_abs_self _
    _ = |a| * |c| := abs_mul a c
    _ ≤ 1 * |c| := mul_le_mul_of_nonneg_right habs (abs_nonneg c)
    _ = |c| := one_mul _

private lemma neg_abs_le_mul_of_mem_Icc {b c : ℝ} (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    -|c| ≤ b * c := by
  have h := mul_le_abs_of_mem_Icc (a := -b) (c := c)
    ⟨by linarith [hb.2], by linarith [hb.1]⟩
  linarith

private lemma exists_mem_Icc_mul_eq_abs (c : ℝ) :
    ∃ a : Set.Icc (-1 : ℝ) 1, a.1 * c = |c| := by
  by_cases hc : 0 ≤ c
  · exact ⟨⟨1, by norm_num, by norm_num⟩, by simp [abs_of_nonneg hc]⟩
  · exact ⟨⟨-1, by norm_num, by norm_num⟩, by simp [abs_of_neg (not_le.mp hc)]⟩

private lemma exists_mem_Icc_mul_eq_neg_abs (c : ℝ) :
    ∃ b : Set.Icc (-1 : ℝ) 1, b.1 * c = -|c| := by
  obtain ⟨a, ha⟩ := exists_mem_Icc_mul_eq_abs c
  exact ⟨⟨-a.1, by linarith [a.2.2], by linarith [a.2.1]⟩, by simp [neg_mul, ha]⟩

/-- **Example 3.7 (lower Isaacs Hamiltonian)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Chapter 3, Example 3.7, `chapter3-HJ.tex`, lines 233–245): for `n = 2`,
`A = B = [-1, 1]`, `f(x, a, b) = (a, b)`, and `h = 0`, the lower Isaacs Hamiltonian is
`H⁻(x, p) = |p₁| - |p₂|`. -/
theorem example3_7_lowerIsaacsHamiltonian
    (x p : EuclideanSpace ℝ (Fin 2)) :
    lowerIsaacsHamiltonian
      (fun (_ : EuclideanSpace ℝ (Fin 2)) (a b : Set.Icc (-1 : ℝ) 1) =>
        WithLp.toLp 2 ![a.1, b.1])
      (fun _ _ _ => (0 : ℝ)) x p = |p 0| - |p 1| := by
  unfold lowerIsaacsHamiltonian
  have : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  have hinner : ∀ a : Set.Icc (-1 : ℝ) 1,
      (⨅ b : Set.Icc (-1 : ℝ) 1,
        (inner ℝ (WithLp.toLp 2 ![a.1, b.1]) p + (0 : ℝ))) = a.1 * p 0 - |p 1| := by
    intro a
    have hbdd : BddBelow (range fun b : Set.Icc (-1 : ℝ) 1 =>
        inner ℝ (WithLp.toLp 2 ![a.1, b.1]) p + (0 : ℝ)) := by
      refine ⟨a.1 * p 0 - |p 1|, ?_⟩
      rintro _ ⟨b, rfl⟩
      dsimp only
      rw [add_zero, inner_pair_fin2]
      linarith [neg_abs_le_mul_of_mem_Icc (c := p 1) b.2]
    apply le_antisymm
    · obtain ⟨b₀, hb₀⟩ := exists_mem_Icc_mul_eq_neg_abs (p 1)
      refine (ciInf_le hbdd b₀).trans ?_
      rw [add_zero, inner_pair_fin2, hb₀]
      linarith
    · refine le_ciInf fun b => ?_
      rw [add_zero, inner_pair_fin2]
      linarith [neg_abs_le_mul_of_mem_Icc (c := p 1) b.2]
  simp_rw [hinner]
  have hbdd : BddAbove (range fun a : Set.Icc (-1 : ℝ) 1 => a.1 * p 0 - |p 1|) := by
    refine ⟨|p 0| - |p 1|, ?_⟩
    rintro _ ⟨a, rfl⟩
    linarith [mul_le_abs_of_mem_Icc (c := p 0) a.2]
  apply le_antisymm
  · refine ciSup_le fun a => ?_
    linarith [mul_le_abs_of_mem_Icc (c := p 0) a.2]
  · obtain ⟨a₀, ha₀⟩ := exists_mem_Icc_mul_eq_abs (p 0)
    refine le_trans ?_ (le_ciSup hbdd a₀)
    rw [ha₀]

/-- **Example 3.7 (upper Isaacs Hamiltonian)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Chapter 3, Example 3.7, `chapter3-HJ.tex`, lines 233–245): for `n = 2`,
`A = B = [-1, 1]`, `f(x, a, b) = (a, b)`, and `h = 0`, the upper Isaacs Hamiltonian is
`H⁺(x, p) = |p₁| - |p₂|`. -/
theorem example3_7_upperIsaacsHamiltonian
    (x p : EuclideanSpace ℝ (Fin 2)) :
    upperIsaacsHamiltonian
      (fun (_ : EuclideanSpace ℝ (Fin 2)) (a b : Set.Icc (-1 : ℝ) 1) =>
        WithLp.toLp 2 ![a.1, b.1])
      (fun _ _ _ => (0 : ℝ)) x p = |p 0| - |p 1| := by
  unfold upperIsaacsHamiltonian
  have : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  have hinner : ∀ b : Set.Icc (-1 : ℝ) 1,
      (⨆ a : Set.Icc (-1 : ℝ) 1,
        (inner ℝ (WithLp.toLp 2 ![a.1, b.1]) p + (0 : ℝ))) = |p 0| + b.1 * p 1 := by
    intro b
    have hbdd : BddAbove (range fun a : Set.Icc (-1 : ℝ) 1 =>
        inner ℝ (WithLp.toLp 2 ![a.1, b.1]) p + (0 : ℝ)) := by
      refine ⟨|p 0| + b.1 * p 1, ?_⟩
      rintro _ ⟨a, rfl⟩
      dsimp only
      rw [add_zero, inner_pair_fin2]
      linarith [mul_le_abs_of_mem_Icc (c := p 0) a.2]
    apply le_antisymm
    · refine ciSup_le fun a => ?_
      rw [add_zero, inner_pair_fin2]
      linarith [mul_le_abs_of_mem_Icc (c := p 0) a.2]
    · obtain ⟨a₀, ha₀⟩ := exists_mem_Icc_mul_eq_abs (p 0)
      refine le_trans ?_ (le_ciSup hbdd a₀)
      rw [add_zero, inner_pair_fin2, ha₀]
  simp_rw [hinner]
  have hbdd : BddBelow (range fun b : Set.Icc (-1 : ℝ) 1 => |p 0| + b.1 * p 1) := by
    refine ⟨|p 0| - |p 1|, ?_⟩
    rintro _ ⟨b, rfl⟩
    linarith [neg_abs_le_mul_of_mem_Icc (c := p 1) b.2]
  apply le_antisymm
  · obtain ⟨b₀, hb₀⟩ := exists_mem_Icc_mul_eq_neg_abs (p 1)
    refine (ciInf_le hbdd b₀).trans ?_
    rw [hb₀]
    linarith
  · refine le_ciInf fun b => ?_
    linarith [neg_abs_le_mul_of_mem_Icc (c := p 1) b.2]

/-- **Example 3.7 (minimax condition)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Chapter 3, Example 3.7, `chapter3-HJ.tex`, lines 233–245): the two-player
zero-sum differential game with `n = 2`, `A = B = [-1, 1]`, `f(x, a, b) = (a, b)`, and `h = 0`
satisfies the minimax condition `H⁻ = H⁺`. -/
theorem example3_7_minimaxCondition :
    IsaacsMinimaxCondition
      (fun (_ : EuclideanSpace ℝ (Fin 2)) (a b : Set.Icc (-1 : ℝ) 1) =>
        WithLp.toLp 2 ![a.1, b.1])
      (fun _ _ _ => (0 : ℝ)) := fun x p => by
  rw [example3_7_lowerIsaacsHamiltonian, example3_7_upperIsaacsHamiltonian]

end PDEBase.HamiltonJacobi
