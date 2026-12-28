/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.PerronStatic
import PDEBase.HamiltonJacobi.StaticViscosity
import PDEBase.HamiltonJacobi.StaticViscosityTest
import PDEBase.HamiltonJacobi.StaticSupremum
import PDEBase.HamiltonJacobi.StaticLipschitz

/-!
# Perron's Method for the Static Hamilton–Jacobi Equation

This file formalizes Theorem 1.30 (`thm: Perron's method for static equation`,
`chapter1-HJ.tex`, lines 1519–1527; proof lines 1530–1579) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*: under the coercivity assumption
`\eqref{con:H-coercive}` (`IsCoerciveStaticHamiltonian H`), with `C₀` bounding `|H(x, 0)|` and
`C₁` bounding `‖p‖` on the sublevel set `H(x, p) ≤ C₀ + 1`, the pointwise supremum `u` of all
`C₁`-Lipschitz static viscosity subsolutions of `u + H(x, Du) = 0` on `ℝⁿ` taking values in
`[-C₀, C₀]` is a `C₁`-Lipschitz static viscosity solution of `u + H(x, Du) = 0` on `ℝⁿ`.

The proof follows Tran (`chapter1-HJ.tex`, lines 1530–1579) step by step:
1. The constant function `-C₀` is an admissible subsolution, so the Perron family is nonempty, and
   the pointwise supremum `u` lies in `[-C₀, C₀]` and is `C₁`-Lipschitz (hence continuous).
2. By Lemma 1.29 (`isStaticViscositySubsolution_sSup`), `u` is a static viscosity subsolution.
3. For the supersolution property, assume for contradiction that a `C¹` test function `φ` touches
   `u` strictly from below at `x₀` with `u(x₀) + H(x₀, Dφ(x₀)) < 0`.
   - Case 1 (`u(x₀) = C₀`): `φ` touches the constant supersolution `C₀` from below at `x₀`,
     contradicting `C₀ + H(x₀, Dφ(x₀)) ≥ 0`.
   - Case 2 (`u(x₀) < C₀`): on a small ball `B(x₀, r)` and for small `ε > 0`, `φ + ε` stays below
     `C₀`, satisfies `(φ + ε) + H(·, Dφ) < 0`, has `‖Dφ‖ ≤ C₁` (by coercivity on `H ≤ C₀ + 1`),
     and satisfies `φ + ε < u` on `∂B(x₀, r)`. The bump `ū = max(u, φ + ε)` on `B(x₀, r)` and
     `ū = u` outside `B(x₀, r)` belongs to the Perron family and strictly exceeds `u` at `x₀`,
     a contradiction.

## Main declarations

* `PDEBase.HamiltonJacobi.perronStaticSubsolutions`: admissible family of `C₁`-Lipschitz static
  viscosity subsolutions bounded in `[-C₀, C₀]`.
* `PDEBase.HamiltonJacobi.perronStaticSupremum`: pointwise supremum of `perronStaticSubsolutions`.
* `PDEBase.HamiltonJacobi.perronStaticSupremum_isStaticViscositySolution`: Theorem 1.30 for any
  valid constants `C₀, C₁`.
* `PDEBase.HamiltonJacobi.exists_lipschitz_staticViscositySolution_perron`: Theorem 1.30 with
  `C₀ = ⨆ y, |H y 0|` and existential `C₁`.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Helper lemmas -/

private lemma IsCoerciveStaticHamiltonian.continuous_uncurry {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H) :
    Continuous (Function.uncurry H) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x, p⟩
  have hR : 0 < ‖p‖ + 1 := by positivity
  have hopen : IsOpen ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (‖p‖ + 1)) :=
    isOpen_univ.prod isOpen_ball
  have hmem : (x, p) ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (‖p‖ + 1) := by
    refine ⟨trivial, ?_⟩
    rw [mem_ball_zero_iff]
    linarith
  exact (hH.uc_ball (‖p‖ + 1) hR).continuousOn.continuousAt (hopen.mem_nhds hmem)

private lemma const_neg_mem_perronStaticSubsolutions {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {C₀ : ℝ} (hC₀ : ∀ x : EuclideanSpace ℝ (Fin n), |H x 0| ≤ C₀) (C₁ : ℝ≥0) :
    (fun _ : EuclideanSpace ℝ (Fin n) => -C₀) ∈ perronStaticSubsolutions H C₀ C₁ := by
  have hC₀_nonneg : 0 ≤ C₀ := (abs_nonneg (H 0 0)).trans (hC₀ 0)
  refine ⟨fun _ => ⟨le_rfl, by linarith⟩, (LipschitzWith.const (-C₀)).weaken bot_le, ?_⟩
  refine isStaticViscositySubsolution_of_contDiffOn isOpen_univ contDiffOn_const fun x _ => ?_
  have hgrad : gradient (fun _ : EuclideanSpace ℝ (Fin n) => -C₀) x = 0 := by
    simp [gradient]
  rw [hgrad]
  linarith [(abs_le.mp (hC₀ x)).2]

private lemma const_isStaticViscositySupersolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {C₀ : ℝ} (hC₀ : ∀ x : EuclideanSpace ℝ (Fin n), |H x 0| ≤ C₀) :
    IsStaticViscositySupersolution Set.univ (fun x r p => r + H x p)
      (fun _ : EuclideanSpace ℝ (Fin n) => C₀) := by
  refine isStaticViscositySupersolution_of_contDiffOn isOpen_univ contDiffOn_const fun x _ => ?_
  have hgrad : gradient (fun _ : EuclideanSpace ℝ (Fin n) => C₀) x = 0 := by
    simp [gradient]
  rw [hgrad]
  linarith [(abs_le.mp (hC₀ x)).1]

private lemma perronStaticSupremum_bddAbove {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {C₀ : ℝ} {C₁ : ℝ≥0} (x : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v x) ''
      perronStaticSubsolutions H C₀ C₁) := by
  refine ⟨C₀, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (hv.1 x).2

private lemma le_perronStaticSupremum {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {C₀ : ℝ} {C₁ : ℝ≥0} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : v ∈ perronStaticSubsolutions H C₀ C₁) (x : EuclideanSpace ℝ (Fin n)) :
    v x ≤ perronStaticSupremum H C₀ C₁ x :=
  le_csSup (perronStaticSupremum_bddAbove x) ⟨v, hv, rfl⟩

private lemma perronStaticSupremum_bounds {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {C₀ : ℝ} (hC₀ : ∀ x : EuclideanSpace ℝ (Fin n), |H x 0| ≤ C₀) (C₁ : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin n)) :
    -C₀ ≤ perronStaticSupremum H C₀ C₁ x ∧ perronStaticSupremum H C₀ C₁ x ≤ C₀ := by
  have hne : ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v x) ''
      perronStaticSubsolutions H C₀ C₁).Nonempty :=
    ⟨-C₀, fun _ => -C₀, const_neg_mem_perronStaticSubsolutions hC₀ C₁, rfl⟩
  refine ⟨le_perronStaticSupremum (const_neg_mem_perronStaticSubsolutions hC₀ C₁) x, ?_⟩
  refine csSup_le hne ?_
  rintro _ ⟨v, hv, rfl⟩
  exact (hv.1 x).2

private lemma perronStaticSupremum_lipschitzWith {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {C₀ : ℝ} (hC₀ : ∀ x : EuclideanSpace ℝ (Fin n), |H x 0| ≤ C₀) (C₁ : ℝ≥0) :
    LipschitzWith C₁ (perronStaticSupremum H C₀ C₁) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hle : ∀ a b : EuclideanSpace ℝ (Fin n),
      perronStaticSupremum H C₀ C₁ a - perronStaticSupremum H C₀ C₁ b ≤
        (C₁ : ℝ) * dist a b := fun a b => by
    have hne : ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v a) ''
        perronStaticSubsolutions H C₀ C₁).Nonempty :=
      ⟨-C₀, fun _ => -C₀, const_neg_mem_perronStaticSubsolutions hC₀ C₁, rfl⟩
    have hsup : perronStaticSupremum H C₀ C₁ a ≤
        perronStaticSupremum H C₀ C₁ b + (C₁ : ℝ) * dist a b := by
      refine csSup_le hne ?_
      rintro _ ⟨v, hv, rfl⟩
      have hvb : v b ≤ perronStaticSupremum H C₀ C₁ b := le_perronStaticSupremum hv b
      have hlip : dist (v a) (v b) ≤ (C₁ : ℝ) * dist a b :=
        lipschitzWith_iff_dist_le_mul.mp hv.2.1 a b
      rw [Real.dist_eq] at hlip
      linarith [(abs_le.mp hlip).2]
    linarith
  rw [Real.dist_eq, abs_le]
  refine ⟨?_, hle x y⟩
  have hsym := hle y x
  rw [dist_comm] at hsym
  linarith

/-- The ambient Fréchet superdifferential depends only on the germ of the function at the point. -/
theorem frechetSuperdiff_congr_eventuallyEq {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (huv : u =ᶠ[𝓝 x] v) :
    AnalysisBase.Convex.frechetSuperdiff u x = AnalysisBase.Convex.frechetSuperdiff v x := by
  ext p
  simp only [AnalysisBase.Convex.mem_frechetSuperdiff, AnalysisBase.Convex.IsSupergradient]
  have h0 : u x = v x := huv.eq_of_nhds
  have htend : Tendsto (fun h : EuclideanSpace ℝ (Fin n) => x + h) (𝓝 0) (𝓝 x) := by
    simpa using (continuous_const_add x).tendsto (0 : EuclideanSpace ℝ (Fin n))
  have hshift : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), u (x + h) = v (x + h) :=
    htend.eventually huv
  constructor <;> intro hp ε hε
  · filter_upwards [hp ε hε, hshift] with h hh heq
    rwa [← h0, ← heq]
  · filter_upwards [hp ε hε, hshift] with h hh heq
    rwa [h0, heq]

/-- Gluing a `C₁`-Lipschitz function on `closedBall x₀ r` with a `C₁`-Lipschitz function on
`(ball x₀ r)ᶜ` that agree on `sphere x₀ r` yields a globally `C₁`-Lipschitz function. -/
theorem lipschitzWith_of_lipschitzOn_closedBall_and_compl {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} {C₁ : ℝ≥0}
    (h_in : LipschitzOnWith C₁ u (closedBall x₀ r))
    (h_out : LipschitzOnWith C₁ u (ball x₀ r)ᶜ) :
    LipschitzWith C₁ u := by
  rw [lipschitzWith_iff_dist_le_mul]
  have h_in' : ∀ a ∈ closedBall x₀ r, ∀ b ∈ closedBall x₀ r,
      dist (u a) (u b) ≤ (C₁ : ℝ) * dist a b := fun a ha b hb =>
    lipschitzOnWith_iff_dist_le_mul.mp h_in a ha b hb
  have h_out' : ∀ a ∈ (ball x₀ r)ᶜ, ∀ b ∈ (ball x₀ r)ᶜ,
      dist (u a) (u b) ≤ (C₁ : ℝ) * dist a b := fun a ha b hb =>
    lipschitzOnWith_iff_dist_le_mul.mp h_out a ha b hb
  have h_cross : ∀ a ∈ ball x₀ r, ∀ b ∉ closedBall x₀ r,
      dist (u a) (u b) ≤ (C₁ : ℝ) * dist a b := by
    intro a ha b hb
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => (1 - t) • a + t • b
    have hγ_cont : Continuous (fun t => dist (γ t) x₀) :=
      ((continuous_const.sub continuous_id).smul continuous_const |>.add
        (continuous_id.smul continuous_const)).dist continuous_const
    have h0 : dist (γ 0) x₀ < r := by simpa [γ] using mem_ball.mp ha
    have h1 : r < dist (γ 1) x₀ := by
      have : ¬ dist b x₀ ≤ r := by simpa [mem_closedBall] using hb
      simpa [γ] using lt_of_not_ge this
    have hr_mem : r ∈ Icc (dist (γ 0) x₀) (dist (γ 1) x₀) := ⟨h0.le, h1.le⟩
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      hγ_cont.continuousOn hr_mem
    let z : EuclideanSpace ℝ (Fin n) := γ t
    have hz_cb : z ∈ closedBall x₀ r := by rw [mem_closedBall]; exact ht_eq.le
    have hz_compl : z ∈ (ball x₀ r)ᶜ := by rw [mem_compl_iff, mem_ball]; exact not_lt.mpr ht_eq.ge
    have ha_cb : a ∈ closedBall x₀ r := ball_subset_closedBall ha
    have hb_compl : b ∈ (ball x₀ r)ᶜ := fun h => hb (ball_subset_closedBall h)
    have hdist_az : dist a z = t * dist a b := by
      rw [dist_eq_norm, dist_eq_norm]
      have heq : a - z = t • (a - b) := by
        dsimp only [z, γ]
        module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_mem.1]
    have hdist_zb : dist z b = (1 - t) * dist a b := by
      rw [dist_eq_norm, dist_eq_norm]
      have heq : z - b = (1 - t) • (a - b) := by
        dsimp only [z, γ]
        module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_mem.2)]
    calc
      dist (u a) (u b) ≤ dist (u a) (u z) + dist (u z) (u b) := dist_triangle _ _ _
      _ ≤ (C₁ : ℝ) * dist a z + (C₁ : ℝ) * dist z b :=
        add_le_add (h_in' a ha_cb z hz_cb) (h_out' z hz_compl b hb_compl)
      _ = (C₁ : ℝ) * (t * dist a b) + (C₁ : ℝ) * ((1 - t) * dist a b) := by
        rw [hdist_az, hdist_zb]
      _ = (C₁ : ℝ) * dist a b := by ring
  intro x y
  by_cases hx : x ∈ closedBall x₀ r
  · by_cases hy : y ∈ closedBall x₀ r
    · exact h_in' x hx y hy
    · by_cases hxb : x ∈ ball x₀ r
      · exact h_cross x hxb y hy
      · exact h_out' x hxb y (fun h => hy (ball_subset_closedBall h))
  · by_cases hy : y ∈ closedBall x₀ r
    · by_cases hyb : y ∈ ball x₀ r
      · rw [dist_comm (u x) (u y), dist_comm x y]
        exact h_cross y hyb x hx
      · exact h_out' x (fun h => hx (ball_subset_closedBall h)) y hyb
    · exact h_out' x (fun h => hx (ball_subset_closedBall h))
        y (fun h => hy (ball_subset_closedBall h))

/-! ### Theorem 1.30: Perron's method for the static equation -/

/-- **Theorem 1.30 (Perron's method for `u + H(x, Du) = 0`, explicit constants)** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, label `thm: Perron's method for static
equation`, `chapter1-HJ.tex`, lines 1519–1527; proof lines 1530–1579):

Under `IsCoerciveStaticHamiltonian H`, for any `C₀ : ℝ` bounding `|H(x, 0)|` and any `C₁ : ℝ≥0`
such that `H(x, p) ≤ C₀ + 1 → ‖p‖ ≤ C₁`, the pointwise supremum `u = perronStaticSupremum H C₀ C₁`
lies in `[-C₀, C₀]`, is globally `C₁`-Lipschitz, and is a static viscosity solution of
`u + H(x, Du) = 0` on `ℝⁿ`. -/
theorem perronStaticSupremum_isStaticViscositySolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    {C₀ : ℝ} (hC₀ : ∀ x : EuclideanSpace ℝ (Fin n), |H x 0| ≤ C₀)
    {C₁ : ℝ≥0} (hC₁ : ∀ x p, H x p ≤ C₀ + 1 → ‖p‖ ≤ (C₁ : ℝ)) :
    (∀ x, -C₀ ≤ perronStaticSupremum H C₀ C₁ x ∧ perronStaticSupremum H C₀ C₁ x ≤ C₀) ∧
      LipschitzWith C₁ (perronStaticSupremum H C₀ C₁) ∧
      IsStaticViscositySolution Set.univ (fun x r p => r + H x p)
        (perronStaticSupremum H C₀ C₁) := by
  let u := perronStaticSupremum H C₀ C₁
  have hu_bounds : ∀ x, -C₀ ≤ u x ∧ u x ≤ C₀ := perronStaticSupremum_bounds hC₀ C₁
  have hu_lip : LipschitzWith C₁ u := perronStaticSupremum_lipschitzWith hC₀ C₁
  have hu_cont : Continuous u := hu_lip.continuous
  have hH_cont : Continuous (Function.uncurry H) := hH.continuous_uncurry
  -- Step 1: u is a static viscosity subsolution by Lemma 1.29
  have hu_sub : IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) u := by
    have hF_cont : ContinuousOn
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) => q.2.1 + H q.1 q.2.2)
        (Set.univ ×ˢ Set.univ ×ˢ Set.univ) := by
      have h1 : Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) =>
          q.2.1) := continuous_fst.comp continuous_snd
      have h2 : Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) =>
          H q.1 q.2.2) :=
        hH_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      exact (h1.add h2).continuousOn
    exact isStaticViscositySubsolution_sSup isOpen_univ hF_cont
      ⟨fun _ => -C₀, const_neg_mem_perronStaticSubsolutions hC₀ C₁⟩
      (fun v hv => hv.2.1.continuous.continuousOn)
      (fun v hv => hv.2.2)
      (fun x _ => perronStaticSupremum_bddAbove x)
      hu_cont.continuousOn
  -- Step 2: u is a static viscosity supersolution by contradiction (bump construction)
  have hu_sup : IsStaticViscositySupersolution Set.univ (fun x r p => r + H x p) u := by
    rw [isStaticViscositySupersolution_iff_contDiff_strictLocalMin isOpen_univ hu_cont.continuousOn]
    intro φ₀ hφ₀ x₀ _ hstrict
    by_contra hnot
    push Not at hnot
    -- Shift φ₀ so that φ x₀ = u x₀ and φ y < u y near x₀ (y ≠ x₀)
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => φ₀ y + (u x₀ - φ₀ x₀)
    have hφ_cd : ContDiff ℝ 1 φ := hφ₀.add contDiff_const
    have hφ_x₀ : φ x₀ = u x₀ := by simp [φ]
    have hφ_grad : ∀ y, gradient φ y = gradient φ₀ y := fun y => by
      have hfd : fderiv ℝ φ y = fderiv ℝ φ₀ y := by
        simp [φ]
      simp [gradient, hfd]
    have hφ_neg : φ x₀ + H x₀ (gradient φ x₀) < 0 := by
      rwa [hφ_x₀, hφ_grad x₀]
    have hφ_strict : ∀ᶠ y in 𝓝[≠] x₀, φ y < u y := by
      filter_upwards [hstrict] with y hy
      dsimp only [φ]
      linarith
    -- Case 1: u x₀ = C₀
    rcases (hu_bounds x₀).2.eq_or_lt with htop | hlt
    · have hmin_C₀ : IsLocalMin (fun y => C₀ - φ y) x₀ := by
        rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem]
        rw [eventually_nhdsWithin_iff] at hφ_strict
        obtain ⟨U, hU_nhds, hU⟩ := eventually_iff_exists_mem.mp hφ_strict
        refine ⟨U, hU_nhds, fun y hy => ?_⟩
        by_cases hyx : y = x₀
        · subst hyx; exact le_rfl
        · have h1 : φ y < u y := hU y hy hyx
          have h2 : u y ≤ C₀ := (hu_bounds y).2
          linarith [hφ_x₀, htop]
      have hsup_C₀ := (isStaticViscositySupersolution_iff_contDiff isOpen_univ
        continuousOn_const).mp (const_isStaticViscositySupersolution hC₀) φ hφ_cd x₀ trivial hmin_C₀
      linarith [hφ_x₀, htop, hφ_neg]
    -- Case 2: u x₀ < C₀
    · rw [eventually_nhdsWithin_iff] at hφ_strict
      obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hφ_strict
      let η : ℝ := -(φ x₀ + H x₀ (gradient φ x₀))
      have hη_pos : 0 < η := by dsimp [η]; linarith
      have hgrad_cont : Continuous (gradient φ) := by
        have hfd : Continuous (fderiv ℝ φ) := hφ_cd.continuous_fderiv one_ne_zero
        exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp hfd
      have hpde_cont : Continuous (fun y => φ y + H y (gradient φ y)) :=
        hφ_cd.continuous.add (hH_cont.comp (continuous_id.prodMk hgrad_cont))
      -- Neighborhood where all local inequalities hold
      have h_ev : ∀ᶠ y in 𝓝 x₀,
          u y < (u x₀ + C₀) / 2 ∧
          φ y < (u x₀ + C₀) / 2 ∧
          φ y + H y (gradient φ y) < -η / 2 ∧
          -C₀ - 1 < φ y := by
        have h1 : ∀ᶠ y in 𝓝 x₀, u y < (u x₀ + C₀) / 2 :=
          hu_cont.continuousAt.eventually (Iio_mem_nhds (by linarith))
        have h2 : ∀ᶠ y in 𝓝 x₀, φ y < (u x₀ + C₀) / 2 :=
          hφ_cd.continuous.continuousAt.eventually (Iio_mem_nhds (by linarith [hφ_x₀]))
        have h3 : ∀ᶠ y in 𝓝 x₀, φ y + H y (gradient φ y) < -η / 2 :=
          hpde_cont.continuousAt.eventually (Iio_mem_nhds (by dsimp [η]; linarith))
        have h4 : ∀ᶠ y in 𝓝 x₀, -C₀ - 1 < φ y :=
          hφ_cd.continuous.continuousAt.eventually
            (Ioi_mem_nhds (by linarith [hφ_x₀, (hu_bounds x₀).1]))
        filter_upwards [h1, h2, h3, h4] with y hy1 hy2 hy3 hy4
        exact ⟨hy1, hy2, hy3, hy4⟩
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp h_ev
      let r : ℝ := min (r₀ / 2) (r₁ / 2)
      have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) (half_pos hr₁_pos)
      have hcb_lt_r₀ : ∀ y ∈ closedBall x₀ r, dist y x₀ < r₀ := fun y hy =>
        lt_of_le_of_lt (mem_closedBall.mp hy)
          (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos))
      have hcb_lt_r₁ : ∀ y ∈ closedBall x₀ r, dist y x₀ < r₁ := fun y hy =>
        lt_of_le_of_lt (mem_closedBall.mp hy)
          (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁_pos))
      -- Positive gap on sphere x₀ r (vacuous when n = 0)
      obtain ⟨δ_S, hδ_S_pos, hδ_S⟩ : ∃ δ_S > 0, ∀ y ∈ sphere x₀ r, φ y + δ_S < u y := by
        by_cases hs : (sphere x₀ r).Nonempty
        · have hcont_diff : ContinuousOn (fun y => u y - φ y) (sphere x₀ r) :=
            (hu_cont.sub hφ_cd.continuous).continuousOn
          obtain ⟨y₁, hy₁_mem, hy₁_min⟩ := (isCompact_sphere x₀ r).exists_isMinOn hs hcont_diff
          have hy₁_ne : y₁ ≠ x₀ := by
            intro heq
            have : dist y₁ x₀ = r := mem_sphere.mp hy₁_mem
            rw [heq, dist_self] at this
            linarith
          have hy₁_pos : 0 < u y₁ - φ y₁ := by
            have := hr₀ (hcb_lt_r₀ y₁ (sphere_subset_closedBall hy₁_mem)) hy₁_ne
            linarith
          refine ⟨(u y₁ - φ y₁) / 2, half_pos hy₁_pos, fun y hy => ?_⟩
          have hle : u y₁ - φ y₁ ≤ u y - φ y := hy₁_min hy
          linarith
        · refine ⟨1, one_pos, fun y hy => False.elim (hs ⟨y, hy⟩)⟩
      let ε : ℝ := min (min ((C₀ - u x₀) / 2) (η / 4)) δ_S
      have hε_pos : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) hδ_S_pos
      have hε_C₀ : ε ≤ (C₀ - u x₀) / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hε_η : ε ≤ η / 4 := (min_le_left _ _).trans (min_le_right _ _)
      have hε_S : ε ≤ δ_S := min_le_right _ _
      -- Gradient bound ‖gradient φ y‖ ≤ C₁ on closedBall x₀ r via coercivity
      have hgrad_le : ∀ y ∈ closedBall x₀ r, ‖gradient φ y‖ ≤ (C₁ : ℝ) := fun y hy => by
        have ⟨_, _, h3, h4⟩ := hr₁ (hcb_lt_r₁ y hy)
        exact hC₁ y (gradient φ y) (by linarith)
      -- Define the bump function ū
      classical
      let ubar : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun y => if y ∈ ball x₀ r then max (u y) (φ y + ε) else u y
      have hubar_eq_max_cb : ∀ y ∈ closedBall x₀ r, ubar y = max (u y) (φ y + ε) := by
        intro y hy
        dsimp only [ubar]
        by_cases hyb : y ∈ ball x₀ r
        · simp only [hyb, ↓reduceIte]
        · simp only [hyb, ↓reduceIte]
          have hys : y ∈ sphere x₀ r := by
            rw [mem_sphere]
            have h1 : dist y x₀ ≤ r := mem_closedBall.mp hy
            have h2 : ¬ dist y x₀ < r := by simpa [mem_ball] using hyb
            linarith
          have hlt_s : φ y + ε < u y := by linarith [hδ_S y hys, hε_S]
          exact (max_eq_left hlt_s.le).symm
      -- Verify ū ∈ perronStaticSubsolutions H C₀ C₁
      have hubar_bounds : ∀ y, -C₀ ≤ ubar y ∧ ubar y ≤ C₀ := by
        intro y
        dsimp only [ubar]
        split_ifs with hyb
        · have ⟨_, h2, _, _⟩ := hr₁ (hcb_lt_r₁ y (ball_subset_closedBall hyb))
          refine ⟨(hu_bounds y).1.trans (le_max_left _ _), max_le (hu_bounds y).2 ?_⟩
          linarith
        · exact hu_bounds y
      have hubar_lip : LipschitzWith C₁ ubar := by
        have hφ_lip_cb : LipschitzOnWith C₁ (fun y => φ y + ε) (closedBall x₀ r) := by
          refine (convex_closedBall x₀ r).lipschitzOnWith_of_nnnorm_fderiv_le
            (fun y _ => (hφ_cd.differentiable one_ne_zero y).add_const ε) fun y hy => ?_
          have hfd : fderiv ℝ (fun z => φ z + ε) y = fderiv ℝ φ y :=
            ((hφ_cd.differentiable one_ne_zero y).hasFDerivAt.add_const ε).fderiv
          rw [hfd, ← NNReal.coe_le_coe, coe_nnnorm]
          have hnorm_eq : ‖fderiv ℝ φ y‖ = ‖gradient φ y‖ := by
            rw [gradient, LinearIsometryEquiv.norm_map]
          rw [hnorm_eq]
          exact hgrad_le y hy
        have hmax_lip_cb : LipschitzOnWith C₁ ubar (closedBall x₀ r) := by
          rw [lipschitzOnWith_iff_dist_le_mul]
          intro a ha b hb
          rw [hubar_eq_max_cb a ha, hubar_eq_max_cb b hb]
          have h1 : dist (u a) (u b) ≤ (C₁ : ℝ) * dist a b :=
            lipschitzWith_iff_dist_le_mul.mp hu_lip a b
          have h2 : dist (φ a + ε) (φ b + ε) ≤ (C₁ : ℝ) * dist a b :=
            lipschitzOnWith_iff_dist_le_mul.mp hφ_lip_cb a ha b hb
          rw [Real.dist_eq] at h1 h2 ⊢
          rw [abs_le] at h1 h2 ⊢
          rcases le_total (u a) (φ a + ε) with ha' | ha' <;>
            rcases le_total (u b) (φ b + ε) with hb' | hb' <;>
            simp only [max_eq_left, max_eq_right, ha', hb'] <;>
            constructor <;> linarith
        have hout_lip : LipschitzOnWith C₁ ubar (ball x₀ r)ᶜ := by
          rw [lipschitzOnWith_iff_dist_le_mul]
          intro a ha b hb
          have ha' : ubar a = u a := by
            have hna : a ∉ ball x₀ r := ha
            simp only [ubar, hna, ↓reduceIte]
          have hb' : ubar b = u b := by
            have hnb : b ∉ ball x₀ r := hb
            simp only [ubar, hnb, ↓reduceIte]
          rw [ha', hb']
          exact lipschitzWith_iff_dist_le_mul.mp hu_lip a b
        exact lipschitzWith_of_lipschitzOn_closedBall_and_compl hmax_lip_cb hout_lip
      have hubar_sub : IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) ubar := by
        rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
        intro y _ p hp
        by_cases hyb : y ∈ ball x₀ r
        · -- Inside ball x₀ r, ubar agrees with max u (φ + ε) on a neighborhood of y
          have heq : ubar =ᶠ[𝓝 y] fun z => max (u z) (φ z + ε) := by
            filter_upwards [isOpen_ball.mem_nhds hyb] with z hz
            simp only [ubar, hz, ↓reduceIte]
          rw [frechetSuperdiff_congr_eventuallyEq heq] at hp
          have hφ_sub : IsStaticViscositySubsolution (ball x₀ r) (fun x r p => r + H x p)
              (fun z => φ z + ε) := by
            refine isStaticViscositySubsolution_of_contDiffOn isOpen_ball
              (hφ_cd.add contDiff_const).contDiffOn fun z hz => ?_
            have hgrad_z : gradient (fun w => φ w + ε) z = gradient φ z := by
              have hfd : fderiv ℝ (fun w => φ w + ε) z = fderiv ℝ φ z :=
                ((hφ_cd.differentiable one_ne_zero z).hasFDerivAt.add_const ε).fderiv
              simp [gradient, hfd]
            rw [hgrad_z]
            have ⟨_, _, h3, _⟩ := hr₁ (hcb_lt_r₁ z (ball_subset_closedBall hz))
            linarith
          have hu_sub_ball : IsStaticViscositySubsolution (ball x₀ r) (fun x r p => r + H x p) u :=
            (isStaticViscositySubsolution_iff_of_isOpen isOpen_ball).2
              fun z _ q hq => hu_sub.le_zero trivial hq
          have hmax_sub := isStaticViscositySubsolution_max hu_sub_ball hφ_sub
          have hval : ubar y = max (u y) (φ y + ε) := by simp only [ubar, hyb, ↓reduceIte]
          rw [hval]
          exact hmax_sub.le_zero hyb hp
        · -- Outside ball x₀ r, ubar agrees with u on a neighborhood of y
          have heq : ubar =ᶠ[𝓝 y] u := by
            by_cases hycb : y ∈ closedBall x₀ r
            · have hys : y ∈ sphere x₀ r := by
                rw [mem_sphere]
                have h1 : dist y x₀ ≤ r := mem_closedBall.mp hycb
                have h2 : ¬ dist y x₀ < r := by simpa [mem_ball] using hyb
                linarith
              have hlt_y : φ y + ε < u y := by linarith [hδ_S y hys, hε_S]
              have hcont_sub : Continuous (fun z => u z - (φ z + ε)) :=
                hu_cont.sub (hφ_cd.continuous.add continuous_const)
              have hnhds : ∀ᶠ z in 𝓝 y, φ z + ε < u z := by
                have := hcont_sub.continuousAt.eventually (Ioi_mem_nhds (sub_pos.mpr hlt_y))
                filter_upwards [this] with z hz
                linarith [hz]
              filter_upwards [hnhds] with z hz
              dsimp only [ubar]
              split_ifs
              · exact max_eq_left hz.le
              · rfl
            · have hopen : IsOpen (closedBall x₀ r)ᶜ := isClosed_closedBall.isOpen_compl
              filter_upwards [hopen.mem_nhds hycb] with z hz
              have hzb : z ∉ ball x₀ r := fun h => hz (ball_subset_closedBall h)
              simp only [ubar, hzb, ↓reduceIte]
          rw [frechetSuperdiff_congr_eventuallyEq heq] at hp
          have hval : ubar y = u y := by simp only [ubar, hyb, ↓reduceIte]
          rw [hval]
          exact hu_sub.le_zero trivial hp
      have hubar_mem : ubar ∈ perronStaticSubsolutions H C₀ C₁ :=
        ⟨hubar_bounds, hubar_lip, hubar_sub⟩
      have hle_u : ubar x₀ ≤ u x₀ := le_perronStaticSupremum hubar_mem x₀
      have hubar_x₀ : ubar x₀ = u x₀ + ε := by
        dsimp only [ubar]
        simp only [mem_ball_self hr_pos, ↓reduceIte, hφ_x₀]
        exact max_eq_right (by linarith)
      linarith
  exact ⟨hu_bounds, hu_lip, hu_sub, hu_sup⟩

/-- **Theorem 1.30 (Existence of a Lipschitz static viscosity solution via Perron's method)**
(Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: Perron's method for static equation`, `chapter1-HJ.tex`, lines 1519–1527; proof lines
1530–1579):

Under `IsCoerciveStaticHamiltonian H`, with `C₀ = ⨆ y, |H y 0|`, there exists `C₁ : ℝ≥0`
bounding `‖p‖` on `H(x, p) ≤ C₀ + 1` such that `u = perronStaticSupremum H C₀ C₁` lies in
`[-C₀, C₀]`, is `C₁`-Lipschitz, and is a static viscosity solution of `u + H(x, Du) = 0` on
`ℝⁿ`. -/
theorem exists_lipschitz_staticViscositySolution_perron {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H) :
    ∃ C₁ : ℝ≥0,
      (∀ x p, H x p ≤ (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) + 1 → ‖p‖ ≤ (C₁ : ℝ)) ∧
      (∀ x, -(⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) ≤
          perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁ x ∧
        perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁ x ≤
          ⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) ∧
      LipschitzWith C₁ (perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁) ∧
      IsStaticViscositySolution Set.univ (fun x r p => r + H x p)
        (perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁) := by
  have hC₀_bdd : BddAbove (Set.range fun y : EuclideanSpace ℝ (Fin n) => |H y 0|) := by
    obtain ⟨B, hB⟩ := (hH.bdd_ball 1 one_pos).subset_closedBall (0 : ℝ)
    refine ⟨B, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hmem : H y 0 ∈ closedBall (0 : ℝ) B :=
      hB ⟨(y, 0), ⟨trivial, mem_ball_self one_pos⟩, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
    exact hmem
  have hC₀ : ∀ x : EuclideanSpace ℝ (Fin n), |H x 0| ≤ ⨆ y : EuclideanSpace ℝ (Fin n), |H y 0| :=
    fun x => le_ciSup hC₀_bdd x
  obtain ⟨C₁, hC₁⟩ := hH.exists_norm_le_of_le ((⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) + 1)
  have ⟨hb, hl, hs⟩ := perronStaticSupremum_isStaticViscositySolution hH hC₀ hC₁
  exact ⟨C₁, hC₁, hb, hl, hs⟩

end PDEBase.HamiltonJacobi
