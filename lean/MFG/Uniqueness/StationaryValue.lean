/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Uniqueness.StationaryDensity

/-!
# Stationary HJB Comparison and Uniqueness of Value and Ergodic Constant

This module establishes the classical periodic extremum test, comparison and uniqueness principles
for stationary discounted and ergodic Hamilton–Jacobi–Bellman equations on the torus, and full
uniqueness of `(m, λ, Du, u mod ℝ)` for the stationary Mean-Field Game system (Group 3 of
`LASRY-LIONS-PLAN`):

* `MFG.Uniqueness.periodic_max_grad_zero_laplacian_nonpos`: a `C²` periodic function on `ℝ^d`
  attains its global maximum at a point of `euclideanCell d` where `Du = 0` and `Δu ≤ 0`.
* `MFG.Uniqueness.stationary_discounted_hjb_comparison` and
  `MFG.Uniqueness.stationary_discounted_hjb_unique`: comparison and uniqueness for classical
  solutions of `γ u - ν Δu + H(x, Du) = V(x)` with `γ > 0`, `ν ≥ 0` (Evans, *PDE*, 2nd ed.,
  §10.4, Problems 10–11, printed p. 605).
* `MFG.Uniqueness.stationary_ergodic_hjb_unique_lambda`: uniqueness of the ergodic constant `λ`
  for `-ν Δu + H(x, Du) + λ = V(x)` with `ν ≥ 0` (stationary counterpart of
  Gomes–Pimentel–Voskanyan 2016, eqs. (1.3) and (3.2), printed pp. 9, 19).
* `MFG.Uniqueness.stationary_mfg_unique_grad_and_u_mod_const`: full stationary MFG uniqueness
  (`m₁ = m₂`, `lam₁ = lam₂`, `spatialGrad u₁ = spatialGrad u₂`, and `u₁ - u₂` constant) under
  positive density and strict convexity of `H₀(x, ·)` (`plan.md` §14, Representative MFG Target).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.CylinderGreen

namespace MFG.Uniqueness

noncomputable section

/-! ### Private calculus and periodic helpers -/

private theorem deriv_deriv_nonpos_of_isLocalMax {φ : ℝ → ℝ}
    (hmax : IsLocalMax φ 0) (hc : ContinuousAt φ 0) :
    deriv (deriv φ) 0 ≤ 0 := by
  by_contra hpos
  replace hpos : 0 < deriv (deriv φ) 0 := lt_of_not_ge hpos
  have hmin : IsLocalMin φ 0 :=
    isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hc
  have heq : φ =ᶠ[𝓝 (0 : ℝ)] fun _ => φ 0 := by
    filter_upwards [hmax, hmin] with s hs1 hs2
    exact le_antisymm hs1 hs2
  have hdd0 : deriv (deriv φ) 0 = 0 := by
    simpa [deriv_const'] using heq.deriv.deriv_eq
  exact hpos.ne' hdd0

private theorem eq_zero_on_open_cell_of_integral_eq_zero {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_int : (∫ x in euclideanCell d, f x) = 0) :
    ∀ x : EuclideanSpace ℝ (Fin d), (∀ i : Fin d, x i ∈ Ioo (0 : ℝ) 1) → f x = 0 := by
  have hae : f =ᵐ[volume.restrict (euclideanCell d)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => hf_nonneg x)
      (integrableOn_euclideanCell hf_cont)).mp hf_int
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    (WithLp.ofLp) ⁻¹' Set.pi Set.univ (fun _ : Fin d => Ioo (0 : ℝ) 1)
  have hU_open : IsOpen U :=
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).preimage (PiLp.continuous_ofLp 2 _)
  have hU_sub : U ⊆ euclideanCell d :=
    fun x hx i => Ioo_subset_Ioc_self (hx i (mem_univ i))
  have hae_U : f =ᵐ[volume.restrict U] 0 :=
    ae_mono (Measure.restrict_mono hU_sub le_rfl) hae
  intro x hx
  have hxU : x ∈ U := fun i _ => hx i
  by_contra hne
  have hpos : 0 < f x := lt_of_le_of_ne (hf_nonneg x) (Ne.symm hne)
  let V : Set (EuclideanSpace ℝ (Fin d)) := U ∩ {y | 0 < f y}
  have hV_open : IsOpen V := hU_open.inter (isOpen_lt continuous_const hf_cont)
  have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨x, hxU, hpos⟩
  have hV_zero : volume V = 0 := by
    have hae_vol : ∀ᵐ y ∂volume, y ∈ U → f y = 0 :=
      (ae_restrict_iff' hU_open.measurableSet).mp hae_U
    refine measure_mono_null (fun y hy => ?_) hae_vol
    intro hy0
    exact (hy.2.ne' (hy0 hy.1)).elim
  exact hV_pos.ne' hV_zero

private theorem periodic_eq_zero_of_eq_zero_on_open_cell {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) (hg_per : IsPeriodic g)
    (hg_open : ∀ x : EuclideanSpace ℝ (Fin d), (∀ i : Fin d, x i ∈ Ioo (0 : ℝ) 1) → g x = 0) :
    ∀ x : EuclideanSpace ℝ (Fin d), g x = 0 := by
  intro x
  let seq : ℕ → EuclideanSpace ℝ (Fin d) := fun n =>
    WithLp.toLp 2 (fun i =>
      if x i = (⌊x i⌋ : ℝ) then x i + 1 / ((n : ℝ) + 2) else x i)
  have hseq_zero : ∀ n : ℕ, g (seq n) = 0 := by
    intro n
    let k : Fin d → ℤ := fun i => -⌊x i⌋
    have hmem : ∀ i : Fin d, (seq n + WithLp.toLp 2 (fun j => (k j : ℝ))) i ∈ Ioo (0 : ℝ) 1 := by
      intro i
      change (seq n) i + ((-⌊x i⌋ : ℤ) : ℝ) ∈ Ioo (0 : ℝ) 1
      dsimp only [seq]
      push_cast
      split_ifs with hxi
      · have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hn1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        constructor
        · have hpos_div : 0 < 1 / ((n : ℝ) + 2) := div_pos one_pos hn2
          linarith [hxi, hpos_div]
        · have hlt_div : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hn2).mpr hn1
          linarith [hxi, hlt_div]
      · exact ⟨by linarith [lt_of_le_of_ne (Int.floor_le (x i)) (Ne.symm hxi)],
          by linarith [Int.lt_floor_add_one (x i)]⟩
    rw [← hg_per k (seq n)]
    exact hg_open _ hmem
  have hseq_tendsto : Tendsto seq atTop (𝓝 x) := by
    let q : ℕ → Fin d → ℝ := fun n i =>
      if x i = (⌊x i⌋ : ℝ) then x i + 1 / ((n : ℝ) + 2) else x i
    have hq : Tendsto q atTop (𝓝 (WithLp.ofLp x)) := by
      rw [tendsto_pi_nhds]
      intro i
      dsimp only [q]
      split_ifs with hxi
      · have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have heq : (fun n : ℕ => 1 / ((n : ℝ) + 2)) =
              (fun n : ℕ => 1 / ((↑(n + 1) : ℝ) + 1)) := by
            ext n; push_cast; ring
          rw [heq]
          exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        simpa only [add_zero] using (tendsto_const_nhds (x := x i)).add h0
      · exact tendsto_const_nhds
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).tendsto (WithLp.ofLp x)).comp hq
  exact tendsto_nhds_unique (hg_cont.tendsto x |>.comp hseq_tendsto)
    (by simpa only [Function.comp_def, hseq_zero] using tendsto_const_nhds)

private theorem is_const_of_spatialGrad_eq_zero {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiff ℝ 1 w) (hgrad : ∀ x, spatialGrad w x = 0) :
    ∃ c : ℝ, ∀ x, w x = c := by
  have hfderiv : ∀ x, fderiv ℝ w x = 0 := by
    intro x
    ext v
    have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : partialDeriv i w x = 0 := by
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin d) => p i) (hgrad x)
      simpa [spatialGrad] using h0
    change v i * partialDeriv i w x = 0
    rw [hi, mul_zero]
  exact ⟨w 0, fun x => is_const_of_fderiv_eq_zero (hw.differentiable one_ne_zero) hfderiv x 0⟩

/-! ### Group 3 public theorems -/

/-- **Periodic global maximum test for `C²` functions** (used in Gomes–Pimentel–Voskanyan 2016,
Proposition 3.1, printed p. 19; a project lemma, not printed in Evans):
every `ℤ^d`-periodic `C²` function `w` on `ℝ^d` attains its global maximum at a point
`x₀ ∈ euclideanCell d` where `spatialGrad w x₀ = 0` and `spatialLaplacian w x₀ ≤ 0`. -/
theorem periodic_max_grad_zero_laplacian_nonpos {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (hw_per : IsPeriodic w) (hw_reg : ContDiff ℝ 2 w) :
    ∃ x₀ ∈ euclideanCell d,
      (∀ x, w x ≤ w x₀) ∧ spatialGrad w x₀ = 0 ∧ spatialLaplacian w x₀ ≤ 0 := by
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    (WithLp.toLp 2) '' Set.pi Set.univ (fun _ : Fin d => Icc (0 : ℝ) 1)
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))
  have hK_ne : K.Nonempty := ⟨0, 0, fun _ _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨x_max, hx_max_K, hmax_K⟩ :=
    hK_compact.exists_isMaxOn hK_ne hw_reg.continuous.continuousOn
  rcases hx_max_K with ⟨y_max, hy_max, rfl⟩
  let k₀ : Fin d → ℤ := fun i => if y_max i = 0 then 1 else 0
  let x₀ : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 y_max + WithLp.toLp 2 (fun i => (k₀ i : ℝ))
  have hx₀_cell : x₀ ∈ euclideanCell d := by
    intro i
    have hyi : y_max i ∈ Icc (0 : ℝ) 1 := hy_max i (mem_univ i)
    change y_max i + (k₀ i : ℝ) ∈ Ioc (0 : ℝ) 1
    dsimp only [k₀]
    split_ifs with h0
    · rw [h0]; norm_num
    · simp only [Int.cast_zero, add_zero]
      exact ⟨lt_of_le_of_ne hyi.1 (Ne.symm h0), hyi.2⟩
  have hwx₀ : w x₀ = w (WithLp.toLp 2 y_max) := hw_per k₀ (WithLp.toLp 2 y_max)
  have hglobal : ∀ x, w x ≤ w x₀ := by
    intro x
    let k : Fin d → ℤ := fun i => -⌊x i⌋
    let z : EuclideanSpace ℝ (Fin d) := x + WithLp.toLp 2 (fun i => (k i : ℝ))
    have hz_K : z ∈ K := by
      refine ⟨WithLp.ofLp z, fun i _ => ?_, rfl⟩
      change x i + ((-⌊x i⌋ : ℤ) : ℝ) ∈ Icc (0 : ℝ) 1
      push_cast
      exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
    rw [hwx₀, ← hw_per k x]
    exact hmax_K hz_K
  have hloc : IsLocalMax w x₀ := Eventually.of_forall hglobal
  have hgrad : spatialGrad w x₀ = 0 := by
    ext i
    simp [spatialGrad, partialDeriv, hloc.fderiv_eq_zero]
  have hlap : spatialLaplacian w x₀ ≤ 0 := by
    unfold spatialLaplacian
    refine Finset.sum_nonpos fun i _ => ?_
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    let φ : ℝ → ℝ := fun s => w (x₀ + s • e)
    have hline_cont : Continuous (fun s : ℝ => x₀ + s • e) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hφ_cont : Continuous φ := hw_reg.continuous.comp hline_cont
    have hφ_max : IsLocalMax φ 0 :=
      Eventually.of_forall fun s => by simpa [φ] using hglobal (x₀ + s • e)
    have hd1 : deriv φ = fun s => partialDeriv i w (x₀ + s • e) :=
      funext fun s => (hasDerivAt_line (hw_reg.of_le one_le_two) x₀ e s).deriv
    have hdw_c1 : ContDiff ℝ 1 (partialDeriv i w) :=
      (hw_reg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hd2 : deriv (deriv φ) 0 = partialDeriv i (partialDeriv i w) x₀ := by
      rw [hd1]
      simpa [partialDeriv] using (hasDerivAt_line hdw_c1 x₀ e 0).deriv
    rw [← hd2]
    exact deriv_deriv_nonpos_of_isLocalMax hφ_max hφ_cont.continuousAt
  exact ⟨x₀, hx₀_cell, hglobal, hgrad, hlap⟩

/-- **Comparison principle for stationary discounted HJB equations on the torus**
(Evans, *Partial Differential Equations*, 2nd ed., §10.4, Problems 10–11, printed p. 605):
if `γ > 0`, `ν ≥ 0`, and `u₁, u₂ ∈ C²_per(ℝ^d)` satisfy
`γ u₁ - ν Δu₁ + H(x, Du₁) ≤ γ u₂ - ν Δu₂ + H(x, Du₂)` everywhere, then `u₁ ≤ u₂` everywhere. -/
theorem stationary_discounted_hjb_comparison {d : ℕ}
    {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 ≤ ν)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hsub : ∀ x, γ * u₁ x - ν * spatialLaplacian u₁ x + H x (spatialGrad u₁ x) ≤
      γ * u₂ x - ν * spatialLaplacian u₂ x + H x (spatialGrad u₂ x)) :
    ∀ x, u₁ x ≤ u₂ x := by
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x => u₁ x - u₂ x
  have hw_per : IsPeriodic w := fun k x => by dsimp only [w]; rw [hu₁_per k x, hu₂_per k x]
  have hw_reg : ContDiff ℝ 2 w := hu₁_reg.sub hu₂_reg
  obtain ⟨x₀, _, hmax, hgrad, hlap⟩ := periodic_max_grad_zero_laplacian_nonpos w hw_per hw_reg
  have hgrad_eq : spatialGrad u₁ x₀ = spatialGrad u₂ x₀ := by
    ext i
    have hi : partialDeriv i w x₀ = 0 := by
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin d) => p i) hgrad
      simpa [spatialGrad] using h0
    rw [partialDeriv_fun_sub (hu₁_reg.of_le one_le_two) (hu₂_reg.of_le one_le_two) i x₀] at hi
    simpa [spatialGrad] using sub_eq_zero.mp hi
  have hlap_diff : spatialLaplacian u₁ x₀ - spatialLaplacian u₂ x₀ ≤ 0 := by
    rwa [spatialLaplacian_fun_sub hu₁_reg hu₂_reg x₀] at hlap
  have hdiff_nonneg : 0 ≤ -ν * (spatialLaplacian u₁ x₀ - spatialLaplacian u₂ x₀) := by
    nlinarith
  have hsub₀ := hsub x₀
  rw [hgrad_eq] at hsub₀
  have hγw : γ * (u₁ x₀ - u₂ x₀) ≤ 0 := by linarith
  have hw_le_zero : w x₀ ≤ 0 := nonpos_of_mul_nonpos_right hγw hγ
  intro x
  have hx := (hmax x).trans hw_le_zero
  dsimp only [w] at hx
  linarith

/-- **Uniqueness of classical solutions to stationary discounted HJB equations on the torus**
(Evans, *Partial Differential Equations*, 2nd ed., §10.4, Problems 10–11, printed p. 605):
for `γ > 0` and `ν ≥ 0`, `γ u - ν Δu + H(x, Du) = V(x)` admits at most one `C²` periodic
solution. -/
theorem stationary_discounted_hjb_unique {d : ℕ}
    {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 ≤ ν)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (V u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hHJB₁ : ∀ x, γ * u₁ x - ν * spatialLaplacian u₁ x + H x (spatialGrad u₁ x) = V x)
    (hHJB₂ : ∀ x, γ * u₂ x - ν * spatialLaplacian u₂ x + H x (spatialGrad u₂ x) = V x) :
    u₁ = u₂ := by
  have h₁₂ := stationary_discounted_hjb_comparison hγ hν H u₁ u₂ hu₁_per hu₂_per hu₁_reg hu₂_reg
    (fun x => by rw [hHJB₁ x, hHJB₂ x])
  have h₂₁ := stationary_discounted_hjb_comparison hγ hν H u₂ u₁ hu₂_per hu₁_per hu₂_reg hu₁_reg
    (fun x => by rw [hHJB₂ x, hHJB₁ x])
  exact funext fun x => le_antisymm (h₁₂ x) (h₂₁ x)

/-- **Uniqueness of the ergodic constant for stationary HJB equations on the torus**
(stationary counterpart of Gomes–Pimentel–Voskanyan 2016, eqs. (1.3) and (3.2), printed pp. 9, 19):
if `ν ≥ 0` and `(u₁, lam₁)`, `(u₂, lam₂)` are `C²` periodic solutions of
`-ν Δu + H(x, Du) + lam = V(x)`, then `lam₁ = lam₂`. -/
theorem stationary_ergodic_hjb_unique_lambda {d : ℕ}
    {ν : ℝ} (hν : 0 ≤ ν)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (V u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hHJB₁ : ∀ x, -ν * spatialLaplacian u₁ x + H x (spatialGrad u₁ x) + lam₁ = V x)
    (hHJB₂ : ∀ x, -ν * spatialLaplacian u₂ x + H x (spatialGrad u₂ x) + lam₂ = V x) :
    lam₁ = lam₂ := by
  have hle : ∀ (v₁ v₂ : EuclideanSpace ℝ (Fin d) → ℝ) (μ₁ μ₂ : ℝ),
      IsPeriodic v₁ → IsPeriodic v₂ → ContDiff ℝ 2 v₁ → ContDiff ℝ 2 v₂ →
      (∀ x, -ν * spatialLaplacian v₁ x + H x (spatialGrad v₁ x) + μ₁ = V x) →
      (∀ x, -ν * spatialLaplacian v₂ x + H x (spatialGrad v₂ x) + μ₂ = V x) →
      μ₁ ≤ μ₂ := by
    intro v₁ v₂ μ₁ μ₂ hv₁_per hv₂_per hv₁_reg hv₂_reg hv₁_eq hv₂_eq
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x => v₁ x - v₂ x
    have hw_per : IsPeriodic w := fun k x => by dsimp only [w]; rw [hv₁_per k x, hv₂_per k x]
    have hw_reg : ContDiff ℝ 2 w := hv₁_reg.sub hv₂_reg
    obtain ⟨x₀, _, _, hgrad, hlap⟩ := periodic_max_grad_zero_laplacian_nonpos w hw_per hw_reg
    have hgrad_eq : spatialGrad v₁ x₀ = spatialGrad v₂ x₀ := by
      ext i
      have hi : partialDeriv i w x₀ = 0 := by
        have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin d) => p i) hgrad
        simpa [spatialGrad] using h0
      rw [partialDeriv_fun_sub (hv₁_reg.of_le one_le_two) (hv₂_reg.of_le one_le_two) i x₀] at hi
      simpa [spatialGrad] using sub_eq_zero.mp hi
    have hlap_diff : spatialLaplacian v₁ x₀ - spatialLaplacian v₂ x₀ ≤ 0 := by
      rwa [spatialLaplacian_fun_sub hv₁_reg hv₂_reg x₀] at hlap
    have hdiff_nonneg : 0 ≤ -ν * (spatialLaplacian v₁ x₀ - spatialLaplacian v₂ x₀) := by
      nlinarith
    have h1 := hv₁_eq x₀
    have h2 := hv₂_eq x₀
    rw [hgrad_eq] at h1
    linarith
  exact le_antisymm
    (hle u₁ u₂ lam₁ lam₂ hu₁_per hu₂_per hu₁_reg hu₂_reg hHJB₁ hHJB₂)
    (hle u₂ u₁ lam₂ lam₁ hu₂_per hu₁_per hu₂_reg hu₁_reg hHJB₂ hHJB₁)

/-- **Full stationary MFG uniqueness of `(m, λ, Du, u mod ℝ)`** (`plan.md` §14, Representative MFG
Target; stationary counterpart of Gomes–Pimentel–Voskanyan 2016, Theorem 1.3, printed p. 13):
under `ν ≥ 0`, positive densities `m₁, m₂ > 0`, strict supporting-hyperplane convexity of
`H₀(x, ·)`, and strict coupling monotonicity of `F`, any two classical-HJB / weak-Fokker–Planck
solutions satisfy `m₁ = m₂`, `lam₁ = lam₂`, `spatialGrad u₁ = spatialGrad u₂`, and `u₁ - u₂` is
constant on `ℝ^d`. -/
theorem stationary_mfg_unique_grad_and_u_mod_const {d : ℕ}
    {ν : ℝ} (hν : 0 ≤ ν)
    (H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
    (hu₁_per : IsPeriodic u₁) (hu₂_per : IsPeriodic u₂)
    (hm₁_per : IsPeriodic m₁) (hm₂_per : IsPeriodic m₂)
    (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂)
    (hm₁_cont : Continuous m₁) (hm₂_cont : Continuous m₂)
    (hm₁_pos : ∀ x, 0 < m₁ x) (hm₂_pos : ∀ x, 0 < m₂ x)
    (hm₁_mass : ∫ x in euclideanCell d, m₁ x = 1)
    (hm₂_mass : ∫ x in euclideanCell d, m₂ x = 1)
    (hH₀_cont : ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 u →
      Continuous (fun x => H₀ x (spatialGrad u x)))
    (hDpH₀_cont : ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d), ContDiff ℝ 2 u →
      Continuous (fun x => DpH₀ x (spatialGrad u x) i))
    (hF_cont : ∀ m : EuclideanSpace ℝ (Fin d) → ℝ, Continuous m →
      Continuous (fun x => F x (m x)))
    (hH₀_strict_conv : ∀ x p q : EuclideanSpace ℝ (Fin d), p ≠ q →
      0 < H₀ x q - H₀ x p - ∑ i : Fin d, DpH₀ x p i * (q i - p i))
    (hF_strict : (∃ x, m₁ x ≠ m₂ x) →
      0 < ∫ x in euclideanCell d, (F x (m₁ x) - F x (m₂ x)) * (m₁ x - m₂ x))
    (hHJB₁ : ∀ x, -ν * spatialLaplacian u₁ x + H₀ x (spatialGrad u₁ x) + lam₁ = F x (m₁ x))
    (hHJB₂ : ∀ x, -ν * spatialLaplacian u₂ x + H₀ x (spatialGrad u₂ x) + lam₂ = F x (m₂ x))
    (hFP₁ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, m₁ x * (-ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH₀ x (spatialGrad u₁ x) i * partialDeriv i φ x) = 0)
    (hFP₂ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsPeriodic φ → ContDiff ℝ 2 φ →
      ∫ x in euclideanCell d, m₂ x * (-ν * spatialLaplacian φ x +
        ∑ i : Fin d, DpH₀ x (spatialGrad u₂ x) i * partialDeriv i φ x) = 0) :
    m₁ = m₂ ∧ lam₁ = lam₂ ∧ spatialGrad u₁ = spatialGrad u₂ ∧
      ∃ c : ℝ, ∀ x, u₁ x - u₂ x = c := by
  have hH₀_conv : ∀ x p q : EuclideanSpace ℝ (Fin d),
      0 ≤ H₀ x q - H₀ x p - ∑ i : Fin d, DpH₀ x p i * (q i - p i) := by
    intro x p q
    by_cases hpq : p = q
    · subst hpq; simp
    · exact (hH₀_strict_conv x p q hpq).le
  have hm_eq : m₁ = m₂ :=
    stationary_mfg_unique_density ν H₀ DpH₀ F u₁ u₂ m₁ m₂ lam₁ lam₂
      hu₁_per hu₂_per hm₁_per hm₂_per hu₁_reg hu₂_reg hm₁_cont hm₂_cont
      (fun x => (hm₁_pos x).le) (fun x => (hm₂_pos x).le) hm₁_mass hm₂_mass
      hH₀_cont hDpH₀_cont hF_cont hH₀_conv hF_strict hHJB₁ hHJB₂ hFP₁ hFP₂
  have hHJB₁' : ∀ x, -ν * spatialLaplacian u₁ x + H₀ x (spatialGrad u₁ x) + lam₁ = F x (m₂ x) := by
    simpa only [hm_eq] using hHJB₁
  have hlam_eq : lam₁ = lam₂ :=
    stationary_ergodic_hjb_unique_lambda hν H₀ (fun x => F x (m₂ x)) u₁ u₂ lam₁ lam₂
      hu₁_per hu₂_per hu₁_reg hu₂_reg hHJB₁' hHJB₂
  have hpair := stationary_lasryLions_pairing ν H₀ DpH₀ F u₁ u₂ m₁ m₂ lam₁ lam₂
    hu₁_per hu₂_per hm₁_per hm₂_per hu₁_reg hu₂_reg hm₁_cont hm₂_cont
    hH₀_cont hDpH₀_cont hF_cont (hm₁_mass.trans hm₂_mass.symm) hHJB₁ hHJB₂ hFP₁ hFP₂
  let B : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    (-H₀ x (spatialGrad u₁ x) + H₀ x (spatialGrad u₂ x)) * (m₁ x - m₂ x) +
      ∑ i : Fin d,
        (m₁ x * DpH₀ x (spatialGrad u₁ x) i - m₂ x * DpH₀ x (spatialGrad u₂ x) i) *
          (partialDeriv i u₁ x - partialDeriv i u₂ x)
  have hB_int : (∫ x in euclideanCell d, B x) = 0 := by
    simpa only [B, hm_eq, sub_self, mul_zero, zero_add] using hpair
  have hdu₁_cont (i : Fin d) : Continuous (partialDeriv i u₁) :=
    ((hu₁_reg.of_le one_le_two).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdu₂_cont (i : Fin d) : Continuous (partialDeriv i u₂) :=
    ((hu₂_reg.of_le one_le_two).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hB_cont : Continuous B :=
    (((hH₀_cont u₁ hu₁_reg).neg.add (hH₀_cont u₂ hu₂_reg)).mul (hm₁_cont.sub hm₂_cont)).add
      (continuous_finsetSum _ fun i _ =>
        (((hm₁_cont.mul (hDpH₀_cont u₁ i hu₁_reg)).sub
          (hm₂_cont.mul (hDpH₀_cont u₂ i hu₂_reg))).mul
          ((hdu₁_cont i).sub (hdu₂_cont i))))
  have hB_nonneg : ∀ x, 0 ≤ B x := fun x => by
    simpa [B, spatialGrad] using
      bregman_lasryLions_nonneg H₀ DpH₀ hH₀_conv x (spatialGrad u₁ x) (spatialGrad u₂ x)
        (hm₁_pos x).le (hm₂_pos x).le
  have hB_open := eq_zero_on_open_cell_of_integral_eq_zero hB_cont hB_nonneg hB_int
  have hgrad_open : ∀ x : EuclideanSpace ℝ (Fin d),
      (∀ i : Fin d, x i ∈ Ioo (0 : ℝ) 1) → spatialGrad u₁ x = spatialGrad u₂ x := by
    intro x hx
    by_contra hne
    have hB_eq : B x =
        m₁ x * (H₀ x (spatialGrad u₂ x) - H₀ x (spatialGrad u₁ x) -
            ∑ i : Fin d, DpH₀ x (spatialGrad u₁ x) i *
              (spatialGrad u₂ x i - spatialGrad u₁ x i)) +
          m₂ x * (H₀ x (spatialGrad u₁ x) - H₀ x (spatialGrad u₂ x) -
            ∑ i : Fin d, DpH₀ x (spatialGrad u₂ x) i *
              (spatialGrad u₁ x i - spatialGrad u₂ x i)) := by
      simpa [B, spatialGrad] using
        bregman_lasryLions_identity H₀ DpH₀ x (spatialGrad u₁ x) (spatialGrad u₂ x) (m₁ x) (m₂ x)
    have hpos1 : 0 < m₁ x * (H₀ x (spatialGrad u₂ x) - H₀ x (spatialGrad u₁ x) -
        ∑ i : Fin d, DpH₀ x (spatialGrad u₁ x) i *
          (spatialGrad u₂ x i - spatialGrad u₁ x i)) :=
      mul_pos (hm₁_pos x) (hH₀_strict_conv x (spatialGrad u₁ x) (spatialGrad u₂ x) hne)
    have hpos2 : 0 < m₂ x * (H₀ x (spatialGrad u₁ x) - H₀ x (spatialGrad u₂ x) -
        ∑ i : Fin d, DpH₀ x (spatialGrad u₂ x) i *
          (spatialGrad u₁ x i - spatialGrad u₂ x i)) :=
      mul_pos (hm₂_pos x) (hH₀_strict_conv x (spatialGrad u₂ x) (spatialGrad u₁ x) (Ne.symm hne))
    have hBx_pos : 0 < B x := by linarith [hB_eq, hpos1, hpos2]
    exact hBx_pos.ne' (hB_open x hx)
  have hpartial_eq : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      partialDeriv i u₁ x - partialDeriv i u₂ x = 0 := by
    intro i
    refine periodic_eq_zero_of_eq_zero_on_open_cell ((hdu₁_cont i).sub (hdu₂_cont i))
      (fun k y => congrArg₂ (· - ·) (hu₁_per.partialDeriv i k y) (hu₂_per.partialDeriv i k y)) ?_
    intro x hx
    have hg := congrArg (fun p : EuclideanSpace ℝ (Fin d) => p i) (hgrad_open x hx)
    simpa [spatialGrad, sub_eq_zero] using hg
  have hgrad_eq : spatialGrad u₁ = spatialGrad u₂ := by
    ext x i
    simpa [spatialGrad, sub_eq_zero] using hpartial_eq i x
  have hgrad_sub_zero : ∀ x, spatialGrad (fun y => u₁ y - u₂ y) x = 0 := by
    intro x
    ext i
    simp only [spatialGrad, WithLp.ofLp_toLp, PiLp.zero_apply]
    rw [partialDeriv_fun_sub (hu₁_reg.of_le one_le_two) (hu₂_reg.of_le one_le_two) i x]
    exact hpartial_eq i x
  have hconst : ∃ c : ℝ, ∀ x, u₁ x - u₂ x = c :=
    is_const_of_spatialGrad_eq_zero ((hu₁_reg.sub hu₂_reg).of_le one_le_two) hgrad_sub_zero
  exact ⟨hm_eq, hlam_eq, hgrad_eq, hconst⟩

end
end MFG.Uniqueness
