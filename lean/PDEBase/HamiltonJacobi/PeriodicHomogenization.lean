/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity
import PDEBase.HamiltonJacobi.ViscosityStability
import PDEBase.HamiltonJacobi.ViscosityBasics
import PDEBase.HamiltonJacobi.FrechetTouching
import PDEBase.HamiltonJacobi.EikonalExamples
import PDEBase.HamiltonJacobi.EffectiveHamiltonian
import PDEBase.HamiltonJacobi.ViscosityUniqueness

/-!
# Periodic homogenization of the Cauchy problem

This file formalizes Theorem 4.7 (`chapter-periodic.tex`, statement lines 430–447, proof lines
561–646) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*: Evans's perturbed
test function method for `u^ε_t + H(x/ε, Du^ε) = 0`.

## Proof outline (the book's, Steps 1 to 4)

Let `φ` be a `C¹` test function and `u - φ` a strict local maximum of the limit `u` at `(t₀, x₀)`,
`p = Dφ(t₀, x₀)`, and `v` a Lipschitz periodic solution of the cell problem at `p`. The book tests
`u^ε` against `φ(x, t) + ε v(y) + |y - x/ε|²/η`, with `y` a second variable. Here `η = 1`:

1. For each `ε`, `W_ε(z) = min_y (ε v(y) + |y - z|²)` is attained, `W_ε` is continuous and
   `|W_ε| ≤ ε ‖v‖∞`, so `u^ε - W_ε(x/ε)` still converges to `u` and `u - φ` is still a strict
   maximum (the book's Step 1 and the choice of the maximum point).
2. By stability of strict maxima in space-time, `u^ε - W_ε(x/ε) - φ` has a local maximum at a point
   `(t_ε, x_ε) → (t₀, x₀)`. With `y_ε` a minimizer for `z = x_ε/ε`, the function
   `φ + ε v(y_ε) + |y_ε - x/ε|²` is a `C¹` test function for `u^ε` at `(t_ε, x_ε)`, with
   `D_x` equal to `Dφ(t_ε, x_ε) + q_ε`, `q_ε = (2/ε)(x_ε/ε - y_ε)` (Step 2).
3. In the variable `y`, `v + |y - z|²/ε` has a minimum at `y_ε`, so `q_ε ∈ D⁻v(y_ε)` and the cell
   problem gives `H̄(p) ≤ H(y_ε, p + q_ε)` (Step 3).
4. `|y_ε - x_ε/ε| ≤ ε Lip(v) → 0`, `|q_ε| ≤ 2 Lip(v)`, and `H` is uniformly continuous on
   `ℝⁿ × B̄(0, R)`, so `H̄(p) + φ_t(t₀, x₀) ≤ 0` (Step 4).

The supersolution half is by negation.

## Main declarations

* `PDEBase.HamiltonJacobi.isViscositySolution_homogenization_limit`: item 1 of Theorem 4.7.
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### The inf-convolution of a Lipschitz function with a square -/

private lemma exists_min_inf_conv {n : ℕ} {v : Eu n → ℝ} (hv : Continuous v) {B : ℝ}
    (hB : ∀ y, |v y| ≤ B) {ε : ℝ} (hε : 0 < ε) (z : Eu n) :
    ∃ y : Eu n, ∀ y' : Eu n, ε * v y + ‖y - z‖ ^ 2 ≤ ε * v y' + ‖y' - z‖ ^ 2 := by
  have hcont : Continuous (fun y : Eu n => ε * v y + ‖y - z‖ ^ 2) := by fun_prop
  have hlim : Tendsto (fun y : Eu n => ε * v y + ‖y - z‖ ^ 2) (cocompact (Eu n)) atTop := by
    have h1 : Tendsto (fun y : Eu n => ‖y - z‖ ^ 2) (cocompact (Eu n)) atTop := by
      refine (tendsto_pow_atTop two_ne_zero).comp ?_
      exact tendsto_norm_cocompact_atTop.comp
        ((Homeomorph.subRight z).isClosedEmbedding.tendsto_cocompact)
    refine tendsto_atTop_mono (fun y => ?_) (tendsto_atTop_add_const_left _ (-(ε * B)) h1)
    have := (abs_le.mp (hB y)).1
    nlinarith
  obtain ⟨y, hy⟩ := hcont.exists_forall_le hlim
  exact ⟨y, hy⟩

private lemma exists_inf_conv {n : ℕ} {v : Eu n → ℝ} {K B : ℝ} (hK : 0 ≤ K)
    (hL : ∀ x y, |v x - v y| ≤ K * ‖x - y‖) (hB : ∀ y, |v y| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Eu n → ℝ) (Y : Eu n → Eu n), Continuous W ∧ (∀ z, ‖Y z - z‖ ≤ ε * K) ∧
      (∀ z y, W z ≤ ε * v y + ‖y - z‖ ^ 2) ∧ (∀ z, W z = ε * v (Y z) + ‖Y z - z‖ ^ 2) ∧
      (∀ z, |W z| ≤ ε * B) := by
  have hvc : Continuous v := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    rw [Metric.continuousAt_iff]
    intro e he
    refine ⟨e / (K + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq]
    have h1 := hL y x
    rw [dist_eq_norm] at hy
    have h2 : K * ‖y - x‖ ≤ K * (e / (K + 1)) := mul_le_mul_of_nonneg_left hy.le hK
    have h3 : K * (e / (K + 1)) < e := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  choose Y hY using exists_min_inf_conv hvc hB hε
  refine ⟨fun z => ε * v (Y z) + ‖Y z - z‖ ^ 2, Y, ?_, ?_, ?_, fun z => rfl, ?_⟩
  · -- estimate `|W z - W z'| ≤ ‖z - z'‖ (2 ε K + ‖z - z'‖)`
    have hd : ∀ z, ‖Y z - z‖ ≤ ε * K := by
      intro z
      have h1 := hY z z
      have h2 := hL (Y z) z
      simp only [sub_self, norm_zero] at h1
      have h3 : ‖Y z - z‖ ^ 2 ≤ ε * (K * ‖Y z - z‖) := by
        have := abs_le.mp h2
        nlinarith
      by_contra hcon
      push Not at hcon
      have hpos : 0 < ‖Y z - z‖ := lt_of_le_of_lt (by positivity) hcon
      nlinarith
    have key : ∀ z z', ε * v (Y z') + ‖Y z' - z'‖ ^ 2 ≤
        ε * v (Y z) + ‖Y z - z‖ ^ 2 + ‖z - z'‖ * (2 * (ε * K) + ‖z - z'‖) := by
      intro z z'
      have h1 := hY z' (Y z)
      have h2 : ‖Y z - z'‖ ≤ ‖Y z - z‖ + ‖z - z'‖ := by
        calc ‖Y z - z'‖ = ‖(Y z - z) + (z - z')‖ := by rw [sub_add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
      have h3 := hd z
      have h4 : ‖Y z - z'‖ ^ 2 ≤ (‖Y z - z‖ + ‖z - z'‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [norm_nonneg (z - z'), norm_nonneg (Y z - z)]
    rw [Metric.continuous_iff]
    intro z e he
    refine ⟨min 1 (e / (2 * (ε * K) + 1)), lt_min one_pos (by positivity), fun z' hz' => ?_⟩
    rw [Real.dist_eq, dist_eq_norm] at *
    have hz1 : ‖z' - z‖ < 1 := lt_of_lt_of_le hz' (min_le_left _ _)
    have hz2 : ‖z' - z‖ < e / (2 * (ε * K) + 1) := lt_of_lt_of_le hz' (min_le_right _ _)
    have hz3 : ‖z' - z‖ * (2 * (ε * K) + 1) < e := by
      rwa [lt_div_iff₀ (by positivity)] at hz2
    have e1 := key z z'
    have e2 := key z' z
    rw [norm_sub_rev z z'] at e1
    have hb : ‖z' - z‖ * (2 * (ε * K) + ‖z' - z‖) ≤ ‖z' - z‖ * (2 * (ε * K) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    rw [abs_lt]
    constructor <;> nlinarith
  · intro z
    have h1 := hY z z
    have h2 := hL (Y z) z
    simp only [sub_self, norm_zero] at h1
    have h3 : ‖Y z - z‖ ^ 2 ≤ ε * (K * ‖Y z - z‖) := by
      have := abs_le.mp h2
      nlinarith
    by_contra hcon
    push Not at hcon
    have hpos : 0 < ‖Y z - z‖ := lt_of_le_of_lt (by positivity) hcon
    nlinarith
  · intro z y
    exact hY z y
  · intro z
    have h1 := hY z z
    simp only [sub_self, norm_zero] at h1
    have a1 := (abs_le.mp (hB z)).2
    have a2 := (abs_le.mp (hB (Y z))).1
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ‖Y z - z‖]

private lemma exists_bound_periodic {n : ℕ} {v : Eu n → ℝ} (hc : Continuous v)
    (hp : IsPeriodic v) : ∃ B : ℝ, ∀ y, |v y| ≤ B := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_periodic hc hp)
  exact ⟨B, fun y => by simpa using hB (v y) ⟨y, rfl⟩⟩

private lemma toDual_symm_add_innerSL {n : ℕ} (a : Eu n →L[ℝ] ℝ) (q : Eu n) :
    (InnerProductSpace.toDual ℝ (Eu n)).symm (a + innerSL ℝ q) =
      (InnerProductSpace.toDual ℝ (Eu n)).symm a + q := by
  rw [LinearIsometryEquiv.symm_apply_eq, map_add, LinearIsometryEquiv.apply_symm_apply]
  congr 1

/-! ### The core lemma: oscillating Hamiltonians and cell supersolutions -/

/-- **Perturbed test function method, subsolution half** (Tran, Theorem 4.7, label
`Homogenization`, `chapter-periodic.tex`, statement lines 430–447, proof Steps 1–4 on
lines 561–646). Let `H` be continuous and `ℤⁿ`-periodic in the first variable. Suppose that for
every `p` there are a constant `c p` and a Lipschitz periodic function `v` that is a viscosity
supersolution of the cell problem `H(y, p + Dv) = c p`. If `u k` are viscosity subsolutions of
`∂ₜ u + H(x/εₖ, Du) = 0` on the open set `I × ℝⁿ`, continuous, and converge locally uniformly to
`ū`, with `εₖ → 0`, then `ū` is a viscosity subsolution of `∂ₜ u + c(Du) = 0`.

The Hamiltonian of the library takes the gradient as a linear functional, so `Du` is read as a
vector through the Riesz isomorphism `toDual`. The book's parameter `η` is fixed to `1`: the
minimizer `y_ε` of the doubled problem satisfies `|y_ε - x_ε/ε| ≤ ε Lip(v)` for every `η`, which
already tends to zero with `ε`, so `η → 0` is not needed. -/
theorem isViscositySubsolution_of_oscillating {n : ℕ}
    {H : Eu n → Eu n → ℝ} (hHc : Continuous (Function.uncurry H))
    (hHp : ∀ (k : Fin n → ℤ) (y p : Eu n),
      H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p)
    (c : Eu n → ℝ)
    (hcell : ∀ p : Eu n, ∃ (K : ℝ≥0) (v : Eu n → ℝ), LipschitzWith K v ∧ IsPeriodic v ∧
      IsStaticViscositySupersolution Set.univ (fun y _ q => H y (p + q) - c p) v)
    {I : Set ℝ} (hI : IsOpen I) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0))
    {u : ℕ → ℝ × Eu n → ℝ} {ū : ℝ × Eu n → ℝ}
    (hu_cont : ∀ k, ContinuousOn (u k) (I ×ˢ Set.univ))
    (hu : TendstoLocallyUniformlyOn u ū atTop (I ×ˢ Set.univ))
    (hsub : ∀ k, IsViscositySubsolution I
      (fun _ x ℓ => H ((ε k)⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)) (u k)) :
    IsViscositySubsolution I
      (fun _ _ ℓ => c ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)) ū := by
  intro φ hφ t₀ ht₀ x₀ hmax
  replace hmax := (isLocalMaxOn_prod_univ_iff hI ht₀ x₀).mp hmax
  set T := InnerProductSpace.toDual ℝ (Eu n) with hT
  -- Step 0: make the maximum strict
  let ψ : ℝ × Eu n → ℝ := fun z => φ z + (z.1 - t₀) ^ 2 + ‖z.2 - x₀‖ ^ 2
  have h1_cd : ContDiff ℝ 1 (fun z : ℝ × Eu n => (z.1 - t₀) ^ 2) :=
    (contDiff_fst.sub contDiff_const).pow 2
  have h2_cd : ContDiff ℝ 1 (fun z : ℝ × Eu n => ‖z.2 - x₀‖ ^ 2) :=
    (contDiff_snd.sub contDiff_const).norm_sq ℝ
  have hψ_cd : ContDiff ℝ 1 ψ := (hφ.add h1_cd).add h2_cd
  have hψ_cont : Continuous ψ := hψ_cd.continuous
  have hd1 : HasFDerivAt (fun z : ℝ × Eu n => (z.1 - t₀) ^ 2)
      (0 : (ℝ × Eu n) →L[ℝ] ℝ) (t₀, x₀) := by
    have hsub1 : HasFDerivAt (fun z : ℝ × Eu n => z.1 - t₀)
        (ContinuousLinearMap.fst ℝ ℝ (Eu n)) (t₀, x₀) := hasFDerivAt_fst.sub_const t₀
    simpa [sub_self] using hsub1.pow 2
  have hd2 : HasFDerivAt (fun z : ℝ × Eu n => ‖z.2 - x₀‖ ^ 2)
      (0 : (ℝ × Eu n) →L[ℝ] ℝ) (t₀, x₀) := by
    have hsub2 : HasFDerivAt (fun z : ℝ × Eu n => z.2 - x₀)
        (ContinuousLinearMap.snd ℝ ℝ (Eu n)) (t₀, x₀) := hasFDerivAt_snd.sub_const x₀
    simpa [sub_self] using hsub2.norm_sq
  have hfd_ψ : fderiv ℝ ψ (t₀, x₀) = fderiv ℝ φ (t₀, x₀) := by
    have hfd_φ : HasFDerivAt φ (fderiv ℝ φ (t₀, x₀)) (t₀, x₀) :=
      (hφ.differentiable one_ne_zero (t₀, x₀)).hasFDerivAt
    simpa using ((hfd_φ.fun_add hd1).fun_add hd2).fderiv
  have hstrict : ∀ᶠ z in 𝓝[≠] (t₀, x₀), ū z - ψ z < ū (t₀, x₀) - ψ (t₀, x₀) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hmax] with z hz hne
    have hquad_pos : 0 < (z.1 - t₀) ^ 2 + ‖z.2 - x₀‖ ^ 2 := by
      by_cases h1 : z.1 = t₀
      · have h2 : z.2 ≠ x₀ := fun h2 => hne (Prod.ext h1 h2)
        have hpos : 0 < ‖z.2 - x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h2))
        linarith [sq_nonneg (z.1 - t₀)]
      · have hpos : 0 < (z.1 - t₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
        linarith [sq_nonneg ‖z.2 - x₀‖]
    have hψ₀ : ψ (t₀, x₀) = φ (t₀, x₀) := by simp [ψ]
    dsimp only [ψ] at *
    linarith
  have hfd_cont : Continuous (fderiv ℝ ψ) := hψ_cd.continuous_fderiv one_ne_zero
  -- the cell function at `p = Dφ(t₀, x₀)`
  set p : Eu n := T.symm ((fderiv ℝ φ (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Eu n)))
    with hp_def
  obtain ⟨K, v, hvL, hvP, hvS⟩ := hcell p
  obtain ⟨B, hB⟩ := exists_bound_periodic hvL.continuous hvP
  have hLip : ∀ x y, |v x - v y| ≤ K * ‖x - y‖ := fun x y => by
    have := hvL.dist_le_mul x y
    rwa [Real.dist_eq, dist_eq_norm] at this
  choose W Y hWc hY hWle hWeq hWb using fun k => exists_inf_conv K.coe_nonneg hLip hB (hε k)
  -- Step 1: the shifted sequence
  let w : ℕ → ℝ × Eu n → ℝ := fun k z => W k ((ε k)⁻¹ • z.2)
  have hw_cont : ∀ k, Continuous (w k) := fun k =>
    (hWc k).comp (continuous_snd.const_smul (ε k)⁻¹)
  let U : ℕ → ℝ × Eu n → ℝ := fun k z => u k z - w k z
  have hU_cont : ∀ k, ContinuousOn (U k) (I ×ˢ Set.univ) := fun k =>
    (hu_cont k).sub (hw_cont k).continuousOn
  have hU_tend : TendstoLocallyUniformlyOn U ū atTop (I ×ˢ Set.univ) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro e he z hz
    obtain ⟨s, hs, hs'⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hu (e / 2) (half_pos he) z hz
    have hsmall : ∀ᶠ k in atTop, ε k * B < e / 2 := by
      have : Tendsto (fun k => ε k * B) atTop (𝓝 (0 * B)) := hε0.mul_const B
      rw [zero_mul] at this
      exact this.eventually (gt_mem_nhds (half_pos he))
    refine ⟨s, hs, ?_⟩
    filter_upwards [hs', hsmall] with k hk1 hk2 y hy
    have h1 := hk1 y hy
    rw [Real.dist_eq] at h1 ⊢
    have h3 := abs_le.mp (hWb k ((ε k)⁻¹ • y.2))
    rw [abs_lt] at h1 ⊢
    constructor <;> simp only [U, w] <;> linarith [h1.1, h1.2, h3.1, h3.2]
  obtain ⟨σ, z, hσ, hzI, hzmax, hztend⟩ :=
    exists_isLocalMax_subseq_tendsto_of_strictLocalMax_spacetime hI ht₀ hU_cont hψ_cont
      hU_tend hstrict
  -- the data at the `m`-th point
  let ε' : ℕ → ℝ := fun m => ε (σ m)
  let ζ : ℕ → Eu n := fun m => (ε' m)⁻¹ • (z m).2
  let y : ℕ → Eu n := fun m => Y (σ m) (ζ m)
  let q : ℕ → Eu n := fun m => (2 * (ε' m)⁻¹) • (ζ m - y m)
  let P : ℕ → Eu n := fun m => T.symm ((fderiv ℝ ψ (z m)).comp (ContinuousLinearMap.inr ℝ ℝ (Eu n)))
  have hε'pos : ∀ m, 0 < ε' m := fun m => hε (σ m)
  have hε'0 : Tendsto ε' atTop (𝓝 0) := hε0.comp hσ.tendsto_atTop
  have hyζ : ∀ m, ‖y m - ζ m‖ ≤ ε' m * K := fun m => hY (σ m) (ζ m)
  have hq_bound : ∀ m, ‖q m‖ ≤ 2 * K := by
    intro m
    have h1 : ‖q m‖ = 2 * (ε' m)⁻¹ * ‖ζ m - y m‖ := by
      simp only [q, norm_smul, Real.norm_eq_abs]
      rw [abs_of_pos (by have := hε'pos m; positivity)]
    rw [h1, norm_sub_rev]
    have h2 : 2 * (ε' m)⁻¹ * ‖y m - ζ m‖ ≤ 2 * (ε' m)⁻¹ * (ε' m * K) :=
      mul_le_mul_of_nonneg_left (hyζ m) (by have := hε'pos m; positivity)
    have h3 : 2 * (ε' m)⁻¹ * (ε' m * K) = 2 * K := by
      have := (hε'pos m).ne'
      field_simp
    linarith
  -- the test function
  obtain ⟨χ, hχ⟩ : ∃ χ : ℕ → ℝ × Eu n → ℝ, ∀ m z',
      χ m z' = ψ z' + (ε' m * v (y m) + ‖y m - (ε' m)⁻¹ • z'.2‖ ^ 2) :=
    ⟨fun m z' => ψ z' + (ε' m * v (y m) + ‖y m - (ε' m)⁻¹ • z'.2‖ ^ 2), fun _ _ => rfl⟩
  have hχfun : ∀ m, χ m = fun z' : ℝ × Eu n =>
      ψ z' + (ε' m * v (y m) + ‖y m - (ε' m)⁻¹ • z'.2‖ ^ 2) := fun m => funext (hχ m)
  have hχ_cd : ∀ m, ContDiff ℝ 1 (χ m) := by
    intro m
    have h1 : ContDiff ℝ 1 (fun z' : ℝ × Eu n => y m - (ε' m)⁻¹ • z'.2) :=
      contDiff_const.sub (contDiff_snd.const_smul _)
    have h2 : ContDiff ℝ 1 (fun z' : ℝ × Eu n => ‖y m - (ε' m)⁻¹ • z'.2‖ ^ 2) := h1.norm_sq ℝ
    rw [hχfun m]
    exact hψ_cd.add (contDiff_const.add h2)
  have hloc : ∀ m, IsLocalMax (fun z' => u (σ m) z' - χ m z') (z m) := by
    intro m
    filter_upwards [hzmax m] with z' hz'
    have h1 := hWle (σ m) ((ε' m)⁻¹ • z'.2) (y m)
    have h2 : W (σ m) (ζ m) = ε' m * v (y m) + ‖y m - ζ m‖ ^ 2 := hWeq (σ m) (ζ m)
    simp only [U, w, hχ] at hz' ⊢
    have h3 : ‖y m - (ε' m)⁻¹ • (z m).2‖ = ‖y m - ζ m‖ := rfl
    rw [h3, ← h2]
    linarith
  -- derivative of the test function
  have hderiv : ∀ m, fderiv ℝ (χ m) (z m) (1, 0) = fderiv ℝ ψ (z m) (1, 0) ∧
      (fderiv ℝ (χ m) (z m)).comp (ContinuousLinearMap.inr ℝ ℝ (Eu n)) =
        (fderiv ℝ ψ (z m)).comp (ContinuousLinearMap.inr ℝ ℝ (Eu n)) + innerSL ℝ (q m) := by
    intro m
    have hA : HasFDerivAt (fun z' : ℝ × Eu n => y m - (ε' m)⁻¹ • z'.2)
        (-((ε' m)⁻¹ • ContinuousLinearMap.snd ℝ ℝ (Eu n))) (z m) := by
      simpa using (hasFDerivAt_snd.const_smul (ε' m)⁻¹).const_sub (y m)
    have hG := hA.norm_sq
    have hχd : HasFDerivAt (fun z' : ℝ × Eu n =>
        ψ z' + (ε' m * v (y m) + ‖y m - (ε' m)⁻¹ • z'.2‖ ^ 2)) (fderiv ℝ ψ (z m) +
        (2 • (innerSL ℝ (y m - (ε' m)⁻¹ • (z m).2)).comp
          (-((ε' m)⁻¹ • ContinuousLinearMap.snd ℝ ℝ (Eu n))))) (z m) :=
      ((hψ_cd.differentiable one_ne_zero (z m)).hasFDerivAt).add (hG.const_add _)
    rw [hχfun m, hχd.fderiv]
    constructor
    · simp
    · ext h
      simp [q, ζ, inner_smul_right, inner_smul_left, real_inner_comm, inner_sub_left]
      ring
  -- the subsolution inequality of `u` at the test function
  have hineq : ∀ m, fderiv ℝ ψ (z m) (1, 0) + H (ζ m) (P m + q m) ≤ 0 := by
    intro m
    have h := hsub (σ m) (χ m) (hχ_cd m) (z m).1 (hzI m) (z m).2 ((hloc m).isLocalMaxOn _)
    simp only at h
    rw [(hderiv m).1, (hderiv m).2, toDual_symm_add_innerSL] at h
    exact h
  -- Step 3: `q m` is a subgradient of the cell function
  have hsubdiff : ∀ m, q m ∈ AnalysisBase.Convex.frechetSubdiff v (y m) := by
    intro m
    refine (mem_frechetSubdiff_iff_exists_contDiff_isLocalMin isOpen_univ
      hvL.continuous.continuousOn (mem_univ _) (q m)).mpr ?_
    refine ⟨fun y' => -(ε' m)⁻¹ * ‖y' - ζ m‖ ^ 2, ?_, ?_, ?_⟩
    · exact contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
    · have hd : HasFDerivAt (fun y' : Eu n => -(ε' m)⁻¹ * ‖y' - ζ m‖ ^ 2)
          (innerSL ℝ (q m)) (y m) := by
        have := (((hasFDerivAt_id (y m)).sub_const (ζ m)).norm_sq).const_mul (-(ε' m)⁻¹)
        have heq : (-(ε' m)⁻¹ • 2 • (innerSL ℝ (id (y m) - ζ m)).comp
            (ContinuousLinearMap.id ℝ (Eu n))) = innerSL ℝ (q m) := by
          ext h
          simp [q, inner_smul_left, inner_sub_left, real_inner_comm]
          ring
        rw [← heq]
        exact this
      have hg : HasGradientAt (fun y' : Eu n => -(ε' m)⁻¹ * ‖y' - ζ m‖ ^ 2) (q m) (y m) := by
        rw [hasGradientAt_iff_hasFDerivAt]
        first
          | exact hd
          | (convert hd using 1; ext h; simp)
      exact hg.gradient
    · refine Filter.Eventually.of_forall fun y' => ?_
      have h1 := hWle (σ m) (ζ m) y'
      have h2 : W (σ m) (ζ m) = ε' m * v (y m) + ‖y m - ζ m‖ ^ 2 := hWeq (σ m) (ζ m)
      have e : ∀ x a : ℝ, (ε' m)⁻¹ * (ε' m * x + a) = x + (ε' m)⁻¹ * a := fun x a => by
        have := (hε'pos m).ne'
        field_simp
      have key := mul_le_mul_of_nonneg_left (h2 ▸ h1) (inv_nonneg.mpr (hε'pos m).le)
      rw [e, e] at key
      show v (y m) - (-(ε' m)⁻¹ * ‖y m - ζ m‖ ^ 2) ≤ v y' - (-(ε' m)⁻¹ * ‖y' - ζ m‖ ^ 2)
      linarith
  have hcellineq : ∀ m, c p ≤ H (y m) (p + q m) := fun m => by
    have := hvS.nonneg (mem_univ _) (hsubdiff m)
    linarith
  -- Step 4: pass to the limit
  have hP : Tendsto P atTop (𝓝 p) := by
    have hc : Continuous (fun z' : ℝ × Eu n =>
        T.symm ((fderiv ℝ ψ z').comp (ContinuousLinearMap.inr ℝ ℝ (Eu n)))) :=
      T.symm.continuous.comp (hfd_cont.clm_comp continuous_const)
    have := (hc.tendsto (t₀, x₀)).comp hztend
    rw [hfd_ψ] at this
    exact this
  have ha : Tendsto (fun m => fderiv ℝ ψ (z m) (1, 0)) atTop
      (𝓝 (fderiv ℝ φ (t₀, x₀) (1, 0))) := by
    have hc : Continuous (fun z' : ℝ × Eu n => fderiv ℝ ψ z' (1, 0)) :=
      hfd_cont.clm_apply continuous_const
    have := (hc.tendsto (t₀, x₀)).comp hztend
    rw [hfd_ψ] at this
    exact this
  have hΔ : Tendsto (fun m => H (y m) (p + q m) - H (ζ m) (P m + q m)) atTop (𝓝 0) := by
    have huc := Metric.uniformContinuousOn_iff.mp
      (uniformContinuousOn_of_periodic_fst hHc hHp (‖p‖ + 1 + 2 * K))
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨δ, hδ, hδ'⟩ := huc e he
    have ev1 : ∀ᶠ m in atTop, ε' m * K < δ := by
      have : Tendsto (fun m => ε' m * K) atTop (𝓝 (0 * (K : ℝ))) := hε'0.mul_const _
      rw [zero_mul] at this
      exact this.eventually (gt_mem_nhds hδ)
    have ev2 : ∀ᶠ m in atTop, dist (P m) p < min δ 1 :=
      Metric.tendsto_nhds.mp hP _ (lt_min hδ one_pos)
    filter_upwards [ev1, ev2] with m h1 h2
    have hP1 : dist (P m) p < δ := lt_of_lt_of_le h2 (min_le_left _ _)
    have hP2 : ‖P m - p‖ < 1 := by
      have := lt_of_lt_of_le h2 (min_le_right _ _)
      rwa [dist_eq_norm] at this
    have hP3 : ‖P m‖ ≤ ‖p‖ + 1 := by
      calc ‖P m‖ = ‖p + (P m - p)‖ := by rw [add_sub_cancel]
        _ ≤ ‖p‖ + ‖P m - p‖ := norm_add_le _ _
        _ ≤ ‖p‖ + 1 := by linarith
    have hqm := hq_bound m
    have hmem1 : (y m, p + q m) ∈ (Set.univ : Set (Eu n)) ×ˢ closedBall (0 : Eu n)
        (‖p‖ + 1 + 2 * K) := by
      refine ⟨mem_univ _, mem_closedBall_zero_iff.mpr ?_⟩
      have := norm_add_le p (q m)
      linarith
    have hmem2 : (ζ m, P m + q m) ∈ (Set.univ : Set (Eu n)) ×ˢ closedBall (0 : Eu n)
        (‖p‖ + 1 + 2 * K) := by
      refine ⟨mem_univ _, mem_closedBall_zero_iff.mpr ?_⟩
      have := norm_add_le (P m) (q m)
      linarith
    have hd : dist (y m, p + q m) (ζ m, P m + q m) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm]
        have := hyζ m
        linarith
      · rw [dist_add_right, dist_comm]
        exact hP1
    have := hδ' _ hmem1 _ hmem2 hd
    simpa [Real.dist_eq] using this
  have hlim := hΔ.sub ha
  have hge : c p ≤ 0 - fderiv ℝ φ (t₀, x₀) (1, 0) := by
    refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun m => ?_)
    have h1 := hcellineq m
    have h2 := hineq m
    linarith
  show fderiv ℝ φ (t₀, x₀) (1, 0) + c p ≤ 0
  linarith

/-- **Perturbed test function method, supersolution half** (Tran, Theorem 4.7, `Homogenization`,
`chapter-periodic.tex`, statement lines 430–447; the book proves the subsolution half on lines
561–646 and says the other is similar). The mirror image of
`isViscositySubsolution_of_oscillating`: a Lipschitz periodic subsolution of the cell problem at
every `p` and supersolutions `u k` give a supersolution `ū` of `∂ₜ u + c(Du) = 0`. It is proved by
applying the subsolution half to `-u k`, `-H(y, -p)` and `-c(-p)`. -/
theorem isViscositySupersolution_of_oscillating {n : ℕ}
    {H : Eu n → Eu n → ℝ} (hHc : Continuous (Function.uncurry H))
    (hHp : ∀ (k : Fin n → ℤ) (y p : Eu n),
      H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p)
    (c : Eu n → ℝ)
    (hcell : ∀ p : Eu n, ∃ (K : ℝ≥0) (v : Eu n → ℝ), LipschitzWith K v ∧ IsPeriodic v ∧
      IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c p) v)
    {I : Set ℝ} (hI : IsOpen I) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0))
    {u : ℕ → ℝ × Eu n → ℝ} {ū : ℝ × Eu n → ℝ}
    (hu_cont : ∀ k, ContinuousOn (u k) (I ×ˢ Set.univ))
    (hu : TendstoLocallyUniformlyOn u ū atTop (I ×ˢ Set.univ))
    (hsup : ∀ k, IsViscositySupersolution I
      (fun _ x ℓ => H ((ε k)⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)) (u k)) :
    IsViscositySupersolution I
      (fun _ _ ℓ => c ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)) ū := by
  have hc' : Continuous (Function.uncurry (fun (y p : Eu n) => -H y (-p))) :=
    (hHc.comp (continuous_fst.prodMk continuous_snd.neg)).neg
  have hp' : ∀ (k : Fin n → ℤ) (y p : Eu n),
      (fun (y p : Eu n) => -H y (-p)) (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p =
        (fun (y p : Eu n) => -H y (-p)) y p := fun k y p => by
    simp only [hHp k y (-p)]
  have hcell' : ∀ p : Eu n, ∃ (K : ℝ≥0) (v : Eu n → ℝ), LipschitzWith K v ∧ IsPeriodic v ∧
      IsStaticViscositySupersolution Set.univ
        (fun y _ q => (fun (y p : Eu n) => -H y (-p)) y (p + q) - (fun p => -c (-p)) p) v := by
    intro p
    obtain ⟨K, v, hL, hP, hS⟩ := hcell (-p)
    refine ⟨K, -v, by simpa using hL.neg, fun k x => ?_, ?_⟩
    · simp only [Pi.neg_apply]
      rw [hP k x]
    · have h := (isStaticViscositySupersolution_neg_iff
        (F := fun y (_ : ℝ) q => H y (-p + q) - c (-p)) (u := v) (Ω := Set.univ)).mpr hS
      intro y hy q hq
      have h2 := h y hy q hq
      simp only [Pi.neg_apply, neg_neg] at h2 ⊢
      have e : -(p + q) = -p + -q := neg_add p q
      rw [e]
      linarith
  have htend : TendstoLocallyUniformlyOn (fun k => -u k) (-ū) atTop (I ×ˢ Set.univ) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hu ⊢
    intro e he z hz
    obtain ⟨s, hs, h⟩ := hu e he z hz
    exact ⟨s, hs, h.mono fun k hk y hy => by simpa [dist_neg_neg] using hk y hy⟩
  have hsub : ∀ k, IsViscositySubsolution I
      (fun _ x ℓ => (fun (y p : Eu n) => -H y (-p)) ((ε k)⁻¹ • x)
        ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)) (-u k) := by
    intro k
    have h := (isViscositySupersolution_iff_neg I _ (u k)).mp (hsup k)
    convert h using 3
    simp [map_neg]
  have key := isViscositySubsolution_of_oscillating hc' hp' (fun p => -c (-p)) hcell' hI hε hε0
    (u := fun k => -u k) (ū := -ū) (fun k => (hu_cont k).neg) htend hsub
  refine (isViscositySupersolution_iff_neg I _ ū).mpr ?_
  convert key using 3
  simp [map_neg]

/-! ### Item 1 of Theorem 4.7 -/

/-- **Theorem 4.7, item 1: the limit solves the effective equation** (Tran, label
`Homogenization`, `chapter-periodic.tex`, statement lines 430–447, proof lines 561–646). Let `H`
satisfy the basic assumptions of Chapter 4. If viscosity solutions `u k` of
`∂ₜ u + H(x/εₖ, Du) = 0` in `I × ℝⁿ`, continuous there, converge locally uniformly in `I × ℝⁿ`
to `ū`, with `εₖ → 0`, then `ū` is a viscosity solution of `∂ₜ u + H̄(Du) = 0` there. Take
`I = (0, ∞)` for the book's statement. `Du` is the linear functional of the library read as a
vector through the Riesz isomorphism, and `H(x/ε, ·)` is `H ((ε k)⁻¹ • x) ·`. Continuity of the
`u k` up to `t = 0` is not used. -/
theorem isViscositySolution_homogenization_limit {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    {I : Set ℝ} (hI : IsOpen I) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0))
    {u : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {ū : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ∀ k, ContinuousOn (u k) (I ×ˢ Set.univ))
    (hu : TendstoLocallyUniformlyOn u ū atTop (I ×ˢ Set.univ))
    (hsol : ∀ k, IsViscositySolution I
      (fun _ x ℓ => H ((ε k)⁻¹ • x)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) (u k)) :
    IsViscositySolution I
      (fun _ _ ℓ => effectiveHamiltonian hH
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) ū := by
  have hcell : ∀ p : Eu n, ∃ (K : ℝ≥0) (v : Eu n → ℝ), LipschitzWith K v ∧ IsPeriodic v ∧
      IsCellSolution H p (effectiveHamiltonian hH p) v := by
    intro p
    obtain ⟨c, v, K, hL, hP, -, hS⟩ := hH.exists_lipschitz_cell_solution p
    have hc : effectiveHamiltonian hH p = c :=
      effectiveHamiltonian_eq_of_isCellConstant hH p ⟨v, hL.continuous, hP, hS⟩
    exact ⟨K, v, hL, hP, by rw [hc]; exact hS⟩
  refine ⟨isViscositySubsolution_of_oscillating hH.continuous hH.periodic _
    (fun p => by obtain ⟨K, v, h1, h2, h3⟩ := hcell p; exact ⟨K, v, h1, h2, h3.2⟩)
    hI hε hε0 hu_cont hu (fun k => (hsol k).1),
    isViscositySupersolution_of_oscillating hH.continuous hH.periodic _
    (fun p => by obtain ⟨K, v, h1, h2, h3⟩ := hcell p; exact ⟨K, v, h1, h2, h3.1⟩)
    hI hε hε0 hu_cont hu (fun k => (hsol k).2)⟩

/-! ### Compactness: a locally uniformly convergent subsequence -/

/-- The compact set `[0, N] × B̄(0, N)` of space-time. -/
abbrev spaceTimeBox (n N : ℕ) : Set (ℝ × Eu n) := Icc (0 : ℝ) N ×ˢ closedBall (0 : Eu n) N

/-- The compact sets `spaceTimeBox n N` are compact. -/
lemma isCompact_spaceTimeBox (n N : ℕ) : IsCompact (spaceTimeBox n N) :=
  isCompact_Icc.prod (isCompact_closedBall (0 : Eu n) N)

instance instCompactSpaceTimeBox (n N : ℕ) : CompactSpace (spaceTimeBox n N) :=
  isCompact_iff_compactSpace.mp (isCompact_spaceTimeBox n N)

/-- The sets `spaceTimeBox n N` exhaust `[0, ∞) × ℝⁿ`. -/
lemma exists_mem_spaceTimeBox {n : ℕ} (p : ℝ × Eu n) (hp : 0 ≤ p.1) :
    ∃ N : ℕ, p ∈ spaceTimeBox n N := by
  refine ⟨⌈max p.1 ‖p.2‖⌉₊, ⟨hp, ?_⟩, ?_⟩
  · exact (le_max_left _ _).trans (Nat.le_ceil _)
  · rw [mem_closedBall_zero_iff]
    exact (le_max_right _ _).trans (Nat.le_ceil _)

/-- **Arzelà–Ascoli with a diagonal argument.** A sequence of functions on `[0, ∞) × ℝⁿ` that is
bounded and Lipschitz on each `[0, N] × ℝⁿ`, with constants independent of the index, has a
subsequence converging uniformly on each `[0, N] × B̄(0, N)`. -/
theorem exists_subseq_locally_uniform {n : ℕ} (f : ℕ → ℝ × Eu n → ℝ)
    (hbd : ∀ N : ℕ, ∃ M L : ℝ, ∀ k, ∀ p ∈ Icc (0 : ℝ) N ×ˢ (univ : Set (Eu n)),
      |f k p| ≤ M ∧ ∀ q ∈ Icc (0 : ℝ) N ×ˢ (univ : Set (Eu n)),
        |f k p - f k q| ≤ L * dist p q) :
    ∃ (σ : ℕ → ℕ) (g : ℝ × Eu n → ℝ), StrictMono σ ∧ ∀ N : ℕ,
      TendstoUniformlyOn (fun k => f (σ k)) g atTop (spaceTimeBox n N) := by
  choose M L hML using hbd
  have hsub : ∀ N, spaceTimeBox n N ⊆ Icc (0 : ℝ) N ×ˢ (univ : Set (Eu n)) :=
    fun N => Set.prod_mono Subset.rfl (Set.subset_univ _)
  have hlip : ∀ N k, LipschitzWith (L N).toNNReal (fun p : spaceTimeBox n N => f k p.1) := by
    intro N k
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    have h := (hML N k p.1 (hsub N p.2)).2 q.1 (hsub N q.2)
    rw [Real.dist_eq]
    refine h.trans ?_
    have : L N ≤ ((L N).toNNReal : ℝ) := Real.le_coe_toNNReal _
    calc L N * dist p.1 q.1 ≤ ((L N).toNNReal : ℝ) * dist p.1 q.1 :=
          mul_le_mul_of_nonneg_right this dist_nonneg
      _ = _ := rfl
  let r : ∀ N, ℕ → BoundedContinuousFunction (spaceTimeBox n N) ℝ := fun N k =>
    BoundedContinuousFunction.mkOfCompact ⟨fun p => f k p.1, (hlip N k).continuous⟩
  have hr : ∀ N k p, r N k p = f k p.1 := fun N k p => rfl
  have hcl : ∀ N, IsCompact (closure (Set.range (r N))) := by
    intro N
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-(M N)) (M N)) isCompact_Icc
      (Set.range (r N)) ?_ ?_
    · rintro g x ⟨k, rfl⟩
      rw [hr]
      exact abs_le.mp ((hML N k x.1 (hsub N x.2)).1)
    · have hl : ∀ g : Set.range (r N),
          LipschitzWith (L N).toNNReal ((g : BoundedContinuousFunction (spaceTimeBox n N) ℝ) :
            spaceTimeBox n N → ℝ) := by
        rintro ⟨_, k, rfl⟩
        exact hlip N k
      exact (LipschitzWith.uniformEquicontinuous _ _ hl).equicontinuous
  have hS : IsCompact (Set.pi univ (fun N => closure (Set.range (r N)))) :=
    isCompact_univ_pi hcl
  obtain ⟨a, -, σ, hσ, hlim⟩ := hS.tendsto_subseq (x := fun k N => r N k)
    (fun k N _ => subset_closure ⟨k, rfl⟩)
  have hlimN : ∀ N, Tendsto (fun k => r N (σ k)) atTop (𝓝 (a N)) :=
    fun N => tendsto_pi_nhds.mp hlim N
  have hpt : ∀ N (p : ℝ × Eu n) (hp : p ∈ spaceTimeBox n N),
      Tendsto (fun k => f (σ k) p) atTop (𝓝 (a N ⟨p, hp⟩)) := by
    intro N p hp
    have hc : Continuous fun f : BoundedContinuousFunction (spaceTimeBox n N) ℝ => f ⟨p, hp⟩ :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun f g => by
        rw [NNReal.coe_one, one_mul]
        exact BoundedContinuousFunction.dist_coe_le_dist _).continuous
    exact (hc.tendsto (a N)).comp (hlimN N)
  let g : ℝ × Eu n → ℝ := fun p =>
    if h : 0 ≤ p.1 then a (Classical.choose (exists_mem_spaceTimeBox p h))
      ⟨p, Classical.choose_spec (exists_mem_spaceTimeBox p h)⟩ else 0
  have hg : ∀ N (p : ℝ × Eu n) (hp : p ∈ spaceTimeBox n N), g p = a N ⟨p, hp⟩ := by
    intro N p hp
    have h0 : 0 ≤ p.1 := hp.1.1
    simp only [g, dif_pos h0]
    exact tendsto_nhds_unique (hpt _ p _) (hpt N p hp)
  refine ⟨σ, g, hσ, fun N => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  filter_upwards [Metric.tendsto_nhds.mp (hlimN N) e he] with k hk p hp
  rw [hg N p hp]
  show dist (a N ⟨p, hp⟩) (r N (σ k) ⟨p, hp⟩) < e
  calc dist (a N ⟨p, hp⟩) (r N (σ k) ⟨p, hp⟩) ≤ dist (a N) (r N (σ k)) :=
        BoundedContinuousFunction.dist_coe_le_dist _
    _ < e := by rw [dist_comm]; exact hk

/-! ### Functions bounded and Lipschitz on every strip `[0, T] × ℝⁿ` -/

/-- `w` is bounded and Lipschitz on every strip `[0, T] × ℝⁿ`. -/
private def BddLipOnStrips {n : ℕ} (w : ℝ × Eu n → ℝ) : Prop :=
  ∀ T : ℝ, ∃ M L : ℝ, ∀ p ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu n)),
    |w p| ≤ M ∧ ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu n)), |w p - w q| ≤ L * dist p q

private lemma BddLipOnStrips.isBounded_image {n : ℕ} {w : ℝ × Eu n → ℝ} (h : BddLipOnStrips w)
    (T : ℝ) : Bornology.IsBounded (w '' (Icc (0 : ℝ) T ×ˢ (univ : Set (Eu n)))) := by
  obtain ⟨M, L, hML⟩ := h T
  refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  simpa using (hML p hp).1

private lemma BddLipOnStrips.uniformContinuousOn {n : ℕ} {w : ℝ × Eu n → ℝ}
    (h : BddLipOnStrips w) (T : ℝ) :
    UniformContinuousOn w (Icc (0 : ℝ) T ×ˢ (univ : Set (Eu n))) := by
  obtain ⟨M, L, hML⟩ := h T
  have : LipschitzOnWith L.toNNReal w (Icc (0 : ℝ) T ×ˢ (univ : Set (Eu n))) := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
    rw [Real.dist_eq]
    refine ((hML p hp).2 q hq).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg
  exact this.uniformContinuousOn

private lemma BddLipOnStrips.continuousOn_Ioi {n : ℕ} {w : ℝ × Eu n → ℝ}
    (h : BddLipOnStrips w) : ContinuousOn w (Ioi (0 : ℝ) ×ˢ (univ : Set (Eu n))) := by
  rw [(isOpen_Ioi.prod isOpen_univ).continuousOn_iff]
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have hn : Icc (0 : ℝ) (t + 1) ×ˢ (univ : Set (Eu n)) ∈ 𝓝 (t, x) :=
    prod_mem_nhds (Icc_mem_nhds ht (by linarith)) univ_mem
  exact ((h.uniformContinuousOn (t + 1)).continuousOn).continuousAt hn

/-! ### Uniqueness for the effective equation -/

/-- **Uniqueness for the effective equation** (Tran, proof of Theorem 4.7, item 2,
`chapter-periodic.tex`, lines 640–646, where the book appeals to the comparison principle of
Theorem 1.36 for `u_t + H̄(Du) = 0`, here `viscositySolution_unique`). If `p ↦ H(y, p)` is
`C`-Lipschitz for every `y`, then `H̄` is `C`-Lipschitz (Theorem 4.9), and two viscosity solutions
of `∂ₜ u + H̄(Du) = 0` in `(0, ∞) × ℝⁿ` that are bounded and Lipschitz on every strip
`[0, T] × ℝⁿ` and have the same initial value coincide on `[0, ∞) × ℝⁿ`. -/
theorem effective_solution_unique {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {C : ℝ≥0}
    (hLip : ∀ y, LipschitzWith C (H y)) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {w₁ w₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hb₁ : ∀ T : ℝ, ∃ M L : ℝ, ∀ p ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
      |w₁ p| ≤ M ∧ ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
        |w₁ p - w₁ q| ≤ L * dist p q)
    (hb₂ : ∀ T : ℝ, ∃ M L : ℝ, ∀ p ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
      |w₂ p| ≤ M ∧ ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
        |w₂ p - w₂ q| ≤ L * dist p q)
    (hs₁ : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => effectiveHamiltonian hH
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) w₁)
    (hs₂ : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => effectiveHamiltonian hH
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) w₂)
    (hi₁ : ∀ x, w₁ (0, x) = u₀ x) (hi₂ : ∀ x, w₂ (0, x) = u₀ x) :
    ∀ p ∈ Ici (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))), w₁ p = w₂ p := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have hT : 0 < t + 1 := by have : (0 : ℝ) ≤ t := ht; linarith
  have hHb := hH.lipschitzWith_effectiveHamiltonian hLip
  have hmem : ((t, x) : ℝ × Eu n) ∈ Icc (0 : ℝ) (t + 1) ×ˢ (univ : Set (Eu n)) :=
    ⟨⟨ht, by linarith⟩, mem_univ _⟩
  have hHp : ∀ (p q : Eu n →L[ℝ] ℝ) (x : Eu n),
      |effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (Eu n)).symm p) -
        effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (Eu n)).symm q)| ≤ C * ‖p - q‖ := by
    intro p q x
    have h := hHb.dist_le_mul ((InnerProductSpace.toDual ℝ (Eu n)).symm p)
      ((InnerProductSpace.toDual ℝ (Eu n)).symm q)
    rw [Real.dist_eq, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map] at h
    exact h
  have hHx : ∀ (p : Eu n →L[ℝ] ℝ) (x y : Eu n),
      |effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (Eu n)).symm p) -
        effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (Eu n)).symm p)| ≤
        C * ‖x - y‖ * (1 + ‖p‖) := by
    intro p x y
    rw [sub_self, abs_zero]
    positivity
  have hb₁' : BddLipOnStrips w₁ := hb₁
  have hb₂' : BddLipOnStrips w₂ := hb₂
  exact viscositySolution_unique (T := t + 1) (C := (C : ℝ)) hT C.coe_nonneg
    (H₀ := fun ℓ _ => effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ))
    hHp hHx (hb₁'.isBounded_image _) (hb₁'.uniformContinuousOn _) (hb₂'.isBounded_image _)
    (hb₂'.uniformContinuousOn _)
    (isViscositySolution_mono isOpen_Ioo Ioo_subset_Ioi_self hs₁)
    (isViscositySolution_mono isOpen_Ioo Ioo_subset_Ioi_self hs₂) hi₁ hi₂ _ hmem

/-- Every compact subset of `[0, ∞) × ℝⁿ` lies in some `spaceTimeBox n N`. -/
lemma exists_subset_spaceTimeBox {n : ℕ} {K : Set (ℝ × Eu n)} (hK : IsCompact K)
    (h0 : ∀ p ∈ K, 0 ≤ p.1) : ∃ N : ℕ, K ⊆ spaceTimeBox n N := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  refine ⟨⌈R⌉₊, fun p hp => ⟨⟨h0 p hp, ?_⟩, ?_⟩⟩
  · calc p.1 ≤ ‖p.1‖ := Real.le_norm_self _
      _ ≤ ‖p‖ := norm_fst_le p
      _ ≤ R := hR p hp
      _ ≤ _ := Nat.le_ceil R
  · rw [mem_closedBall_zero_iff]
    calc ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
      _ ≤ R := hR p hp
      _ ≤ _ := Nat.le_ceil R

/-! ### Subsequences converge to a solution of the effective equation -/

private theorem exists_subseq_homogenization_limit {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {u₀ : Eu n → ℝ} {uE : ℝ → ℝ × Eu n → ℝ}
    (hsol : ∀ ε : ℝ, 0 < ε → IsViscositySolution (Ioi (0 : ℝ))
      (fun _ x ℓ => H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)) (uE ε))
    (hinit : ∀ ε : ℝ, 0 < ε → ∀ x, uE ε (0, x) = u₀ x)
    (hbd : ∀ T : ℝ, ∃ M L : ℝ, ∀ ε : ℝ, 0 < ε → ∀ p ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu n)),
      |uE ε p| ≤ M ∧ ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu n)),
        |uE ε p - uE ε q| ≤ L * dist p q)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (g : ℝ × Eu n → ℝ), StrictMono σ ∧
      (∀ N : ℕ, TendstoUniformlyOn (fun k => uE (ε (σ k))) g atTop (spaceTimeBox n N)) ∧
      IsViscositySolution (Ioi (0 : ℝ))
        (fun _ _ ℓ => effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)) g ∧
      (∀ x, g (0, x) = u₀ x) ∧ BddLipOnStrips g := by
  obtain ⟨σ, g, hσ, hconv⟩ := exists_subseq_locally_uniform (fun k => uE (ε k)) (fun N => by
    obtain ⟨M, L, h⟩ := hbd N
    exact ⟨M, L, fun k p hp => h (ε k) (hε k) p hp⟩)
  have hbdE : ∀ e : ℝ, 0 < e → BddLipOnStrips (uE e) := fun e he T => by
    obtain ⟨M, L, h⟩ := hbd T
    exact ⟨M, L, fun p hp => h e he p hp⟩
  have hpt : ∀ p : ℝ × Eu n, 0 ≤ p.1 →
      Tendsto (fun k => uE (ε (σ k)) p) atTop (𝓝 (g p)) := by
    intro p hp
    obtain ⟨N, hN⟩ := exists_mem_spaceTimeBox p hp
    exact (hconv N).tendsto_at hN
  have hbdg : BddLipOnStrips g := by
    intro T
    obtain ⟨M, L, h⟩ := hbd T
    refine ⟨M, L, fun p hp => ⟨?_, fun q hq => ?_⟩⟩
    · exact le_of_tendsto' ((hpt p hp.1.1).abs) fun k => (h _ (hε _) p hp).1
    · exact le_of_tendsto' (((hpt p hp.1.1).sub (hpt q hq.1.1)).abs) fun k =>
        (h _ (hε _) p hp).2 q hq
  have hinitg : ∀ x, g (0, x) = u₀ x := fun x =>
    tendsto_nhds_unique (hpt (0, x) le_rfl)
      (tendsto_const_nhds.congr fun k => (hinit _ (hε _) x).symm)
  have hlocal : TendstoLocallyUniformlyOn (fun k => uE (ε (σ k))) g atTop
      (Ioi (0 : ℝ) ×ˢ (univ : Set (Eu n))) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_Ioi.prod isOpen_univ)]
    intro K hK hKc
    obtain ⟨N, hN⟩ := exists_subset_spaceTimeBox hKc (fun p hp => (hK hp).1.le)
    exact (hconv N).mono hN
  refine ⟨σ, g, hσ, hconv, ?_, hinitg, hbdg⟩
  exact isViscositySolution_homogenization_limit hH isOpen_Ioi (ε := fun k => ε (σ k))
    (fun k => hε _) (hε0.comp hσ.tendsto_atTop) (u := fun k => uE (ε (σ k)))
    (fun k => (hbdE _ (hε _)).continuousOn_Ioi) hlocal (fun k => hsol _ (hε _))

/-! ### Item 2 of Theorem 4.7 -/

/-- **Theorem 4.7, item 2: convergence of the whole family** (Tran, `Homogenization`,
`chapter-periodic.tex`, statement lines 430–447, proof lines 640–646). Let `H` satisfy the basic
assumptions of Chapter 4 and let `p ↦ H(y, p)` be `C`-Lipschitz for every `y`, so that `H̄` is
Lipschitz (Theorem 4.9) and the effective equation has a comparison principle. Let `uE ε`, for
`ε > 0`, be viscosity solutions of `∂ₜ u + H(x/ε, Du) = 0` in `(0, ∞) × ℝⁿ` with the initial value
`u₀` (a bounded Lipschitz function), and suppose the family is bounded and equi-Lipschitz on every
strip `[0, T] × ℝⁿ`. Then there is a viscosity solution `ū` of `∂ₜ u + H̄(Du) = 0` in
`(0, ∞) × ℝⁿ` with `ū(0, ·) = u₀`, bounded and Lipschitz on every strip, and `uE ε → ū` locally
uniformly on `[0, ∞) × ℝⁿ` as `ε → 0⁺` (uniformly on every compact subset), not only along a
subsequence. By `effective_solution_unique` it is the only such solution.

The equi-Lipschitz hypothesis replaces the book's appeal to Theorem 1.36 for the estimates on
`u^ε`; the existence of `u^ε` is not asked. -/
theorem homogenization_cauchy {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {C : ℝ≥0} (hLip : ∀ y, LipschitzWith C (H y))
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (_hu₀b : ∃ M : ℝ, ∀ x, |u₀ x| ≤ M)
    (_hu₀L : ∃ L : ℝ, ∀ x y, |u₀ x - u₀ y| ≤ L * ‖x - y‖)
    {uE : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : ∀ ε : ℝ, 0 < ε → IsViscositySolution (Ioi (0 : ℝ))
      (fun _ x ℓ => H (ε⁻¹ • x)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) (uE ε))
    (hinit : ∀ ε : ℝ, 0 < ε → ∀ x, uE ε (0, x) = u₀ x)
    (hbd : ∀ T : ℝ, ∃ M L : ℝ, ∀ ε : ℝ, 0 < ε →
      ∀ p ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
      |uE ε p| ≤ M ∧ ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
        |uE ε p - uE ε q| ≤ L * dist p q) :
    ∃ ū : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
      IsViscositySolution (Ioi (0 : ℝ))
        (fun _ _ ℓ => effectiveHamiltonian hH
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) ū ∧
      (∀ x, ū (0, x) = u₀ x) ∧
      (∀ T : ℝ, ∃ M L : ℝ, ∀ p ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
        |ū p| ≤ M ∧ ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
          |ū p - ū q| ≤ L * dist p q) ∧
      ∀ K : Set (ℝ × EuclideanSpace ℝ (Fin n)), IsCompact K →
        K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) →
        TendstoUniformlyOn (fun ε => uE ε) ū (𝓝[>] 0) K := by
  obtain ⟨σ₀, ū, hσ₀, hconv₀, hsol₀, hinit₀, hbd₀⟩ := exists_subseq_homogenization_limit hH hsol
    hinit hbd (ε := fun k : ℕ => 1 / ((k : ℝ) + 1)) (fun k => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨ū, hsol₀, hinit₀, hbd₀, ?_⟩
  intro K hKc hKsub
  by_contra hcon
  rw [Metric.tendstoUniformlyOn_iff] at hcon
  push Not at hcon
  obtain ⟨e, he, hfreq⟩ := hcon
  have hfreq' := hfreq.and_eventually (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
  obtain ⟨ns, hns, hns'⟩ := Filter.exists_seq_forall_of_frequently hfreq'
  have hns0 : Tendsto ns atTop (𝓝 0) := (tendsto_nhdsWithin_iff.mp hns).1
  have hnspos : ∀ k, 0 < ns k := fun k => (hns' k).2
  obtain ⟨σ, g, hσ, hconv, hsolg, hinitg, hbdg⟩ :=
    exists_subseq_homogenization_limit hH hsol hinit hbd hnspos hns0
  have hgū : ∀ p ∈ Ici (0 : ℝ) ×ˢ (univ : Set (Eu n)), g p = ū p :=
    effective_solution_unique hH hLip hbdg hbd₀ hsolg hsol₀ hinitg hinit₀
  obtain ⟨N, hN⟩ := exists_subset_spaceTimeBox hKc (fun p hp => (hKsub hp).1)
  have hu := (hconv N).mono hN
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨k, hk⟩ := (hu e he).exists
  obtain ⟨y, hy, hdist⟩ := (hns' (σ k)).1
  have h1 := hk y hy
  rw [hgū y (hKsub hy)] at h1
  exact absurd h1 (not_lt.mpr hdist)

end PDEBase.HamiltonJacobi

end
