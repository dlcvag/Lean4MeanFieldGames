/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.CylinderGreen
import MFG.Uniqueness.StationaryValue

/-!
# Time-Dependent Classical HJB Comparison and Uniqueness on the Periodic Cylinder

This module establishes the classical comparison and uniqueness principles for first- and
second-order terminal-value Hamilton–Jacobi–Bellman equations on the periodic torus cylinder
(Group 4 of `LASRY-LIONS-PLAN`):

* `MFG.Uniqueness.cylinder_firstOrder_hjb_comparison` and
  `MFG.Uniqueness.cylinder_firstOrder_hjb_unique`: comparison and uniqueness on
  `[0, T] × UnitAddTorus (Fin d)` for `C1PeriodicTest d` solutions of `-∂_t u + H(t, x, Du) = 0`
  (Evans, *PDE*, 2nd ed., §10.2 Lemma, printed p. 586, and §10.3.3 Remark (iii), printed p. 597).
* `MFG.Uniqueness.periodic_secondOrder_hjb_comparison` and
  `MFG.Uniqueness.periodic_secondOrder_hjb_unique`: comparison and uniqueness for spatially
  periodic `C²` solutions of `-∂_t u - ν Δu + H(t, x, Du) = V(t, x)` with `ν ≥ 0` on
  `[0, T] × ℝ^d` (Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems*,
  2016, Proposition 3.1, printed p. 19).

Note on Proposition 3.1 (printed p. 19): the book assumes the differential inequalities on
`𝕋^d × [0, T)` and perturbs by `δ / t` in its proof (which requires `t > 0`). Because the
hypothesis holds on `[0, T)` (including `t = 0`), perturbing by the smooth linear barrier
`δ (T - t)` avoids division by zero at `t = 0` while using the one-sided slope test on `[t₀, T]`
whenever the maximum occurs at `t₀ ∈ [0, T)`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Sobolev.CylinderGreen

namespace MFG.Uniqueness

noncomputable section

/-! ### Private one-sided time slope and second-order spatial maximum helpers -/

private theorem hasDerivAt_nonpos_of_isMax_Icc {f : ℝ → ℝ} {t₀ T f' : ℝ}
    (h : HasDerivAt f f' t₀) (ht₀ : t₀ < T) (hmax : ∀ s ∈ Icc t₀ T, f s ≤ f t₀) :
    f' ≤ 0 := by
  refine le_of_tendsto h.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht₀)] with r hr
  have hmem : t₀ + r ∈ Icc t₀ T := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hle : f (t₀ + r) - f t₀ ≤ 0 := sub_nonpos.mpr (hmax (t₀ + r) hmem)
  simpa [smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.1.le) hle

private theorem isLocalMax_spatialLaplacian_nonpos {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hw_reg : ContDiff ℝ 2 w) (hglobal : ∀ x, w x ≤ w x₀) :
    spatialLaplacian w x₀ ≤ 0 := by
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
  by_contra hpos
  replace hpos : 0 < deriv (deriv φ) 0 := lt_of_not_ge hpos
  have hmin : IsLocalMin φ 0 :=
    isLocalMin_of_deriv_deriv_pos hpos hφ_max.deriv_eq_zero hφ_cont.continuousAt
  have heq : φ =ᶠ[𝓝 (0 : ℝ)] fun _ => φ 0 := by
    filter_upwards [hφ_max, hmin] with s hs1 hs2
    exact le_antisymm hs1 hs2
  have hdd0 : deriv (deriv φ) 0 = 0 := by
    simpa [deriv_const'] using heq.deriv.deriv_eq
  exact hpos.ne' hdd0

/-! ### Group 4 public theorems -/

/-- **Classical comparison principle for first-order terminal-value HJB equations on the periodic
cylinder** (Evans, *Partial Differential Equations*, 2nd ed., §10.2 Lemma, printed p. 586, and
§10.3.3 Remark (iii), printed p. 597; first-order case of Gomes–Pimentel–Voskanyan 2016,
Proposition 3.1, printed p. 19): if `u₁, u₂ : C1PeriodicTest d` satisfy
`-∂_t u₁ + H(t, x, Du₁) ≤ -∂_t u₂ + H(t, x, Du₂)` on `[0, T] × 𝕋^d` and `u₁(T, ·) ≤ u₂(T, ·)`,
then `u₁ ≤ u₂` on `[0, T] × 𝕋^d`. -/
theorem cylinder_firstOrder_hjb_comparison {d : ℕ} {T : ℝ} (hT : 0 < T)
    (H : ℝ × UnitAddTorus (Fin d) → (Fin d → ℝ) → ℝ)
    (u₁ u₂ : C1PeriodicTest d)
    (hsub : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      -u₁.timeDeriv (t, x) + H (t, x) (fun i => u₁.spaceDeriv i (t, x)) ≤
        -u₂.timeDeriv (t, x) + H (t, x) (fun i => u₂.spaceDeriv i (t, x)))
    (hT_le : ∀ x : UnitAddTorus (Fin d), u₁.toCylinder (T, x) ≤ u₂.toCylinder (T, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      u₁.toCylinder (t, x) ≤ u₂.toCylinder (t, x) := by
  suffices hlift : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : EuclideanSpace ℝ (Fin d),
      u₁ (t, y) ≤ u₂ (t, y) by
    intro t ht x
    exact hlift t ht (torusSection d x)
  intro t₁ ht₁ y₁
  by_contra hlt
  replace hlt : u₂ (t₁, y₁) < u₁ (t₁, y₁) := lt_of_not_ge hlt
  let ε : ℝ := u₁ (t₁, y₁) - u₂ (t₁, y₁)
  have hε : 0 < ε := sub_pos.mpr hlt
  let δ : ℝ := ε / (2 * (T + 1))
  have hT1 : 0 < 2 * (T + 1) := by linarith
  have hδ : 0 < δ := div_pos hε hT1
  let w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p => u₁ p - u₂ p - δ * (T - p.1)
  have hw_cont : Continuous w :=
    (u₁.contDiff.continuous.sub u₂.contDiff.continuous).sub
      (continuous_const.mul (continuous_const.sub continuous_fst))
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    (WithLp.toLp 2) '' Set.pi Set.univ (fun _ : Fin d => Icc (0 : ℝ) 1)
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))
  have hQ_compact : IsCompact (Icc (0 : ℝ) T ×ˢ K) := isCompact_Icc.prod hK_compact
  have hQ_ne : (Icc (0 : ℝ) T ×ˢ K).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, hT.le⟩, 0, fun _ _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨⟨t₀, y₀⟩, ⟨ht₀, _⟩, hmax_Q⟩ :=
    hQ_compact.exists_isMaxOn hQ_ne hw_cont.continuousOn
  have hmax_all : ∀ s ∈ Icc (0 : ℝ) T, ∀ y : EuclideanSpace ℝ (Fin d),
      w (s, y) ≤ w (t₀, y₀) := by
    intro s hs y
    let k : Fin d → ℤ := fun i => -⌊y i⌋
    let z : EuclideanSpace ℝ (Fin d) := y + WithLp.toLp 2 (fun i => (k i : ℝ))
    have hz_K : z ∈ K := by
      refine ⟨WithLp.ofLp z, fun i _ => ?_, rfl⟩
      change y i + ((-⌊y i⌋ : ℤ) : ℝ) ∈ Icc (0 : ℝ) 1
      push_cast
      exact ⟨by linarith [Int.floor_le (y i)], by linarith [Int.lt_floor_add_one (y i)]⟩
    have hw_per : w (s, z) = w (s, y) :=
      congrArg₂ (· - ·) (congrArg₂ (· - ·) (u₁.periodic s k y) (u₂.periodic s k y)) rfl
    rw [← hw_per]
    exact hmax_Q ⟨hs, hz_K⟩
  have hw_pos : 0 < w (t₀, y₀) := by
    have hδ_bound : δ * (T - t₁) < ε := by
      have hsub_le : T - t₁ ≤ T := by linarith [ht₁.1]
      have hmul_le : δ * (T - t₁) ≤ δ * T := mul_le_mul_of_nonneg_left hsub_le hδ.le
      have hlt_half : δ * T < ε := by
        dsimp only [δ]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hT1]
        nlinarith
      exact hmul_le.trans_lt hlt_half
    have hw_star : 0 < w (t₁, y₁) := by
      dsimp only [w, ε]
      linarith
    exact hw_star.trans_le (hmax_all t₁ ht₁ y₁)
  have ht₀_lt : t₀ < T := by
    refine lt_of_le_of_ne ht₀.2 ?_
    intro hT_eq
    subst hT_eq
    have hwT : w (t₀, y₀) ≤ 0 := by
      have hliftT := hT_le (torusQuotient d y₀)
      rw [u₁.toCylinder_lift, u₂.toCylinder_lift] at hliftT
      dsimp only [w]
      linarith
    exact hw_pos.not_ge hwT
  let x₀ : UnitAddTorus (Fin d) := torusQuotient d y₀
  have hspace_eq : (fun i : Fin d => u₁.spaceDeriv i (t₀, x₀)) =
      fun i : Fin d => u₂.spaceDeriv i (t₀, x₀) := by
    ext i
    rw [spaceDeriv_c1_lift, spaceDeriv_c1_lift]
    have hloc_y : IsLocalMax (fun y => u₁ (t₀, y) - u₂ (t₀, y)) y₀ := by
      refine Eventually.of_forall fun y => ?_
      have hy := hmax_all t₀ ht₀ y
      dsimp only [w] at hy
      linarith
    have hu₁_slice : ContDiff ℝ 1 (fun y => u₁ (t₀, y)) :=
      u₁.contDiff.comp (contDiff_const.prodMk contDiff_id)
    have hu₂_slice : ContDiff ℝ 1 (fun y => u₂ (t₀, y)) :=
      u₂.contDiff.comp (contDiff_const.prodMk contDiff_id)
    have hd0 : partialDeriv i (fun y => u₁ (t₀, y) - u₂ (t₀, y)) y₀ = 0 := by
      simp [partialDeriv, hloc_y.fderiv_eq_zero]
    rw [partialDeriv_fun_sub hu₁_slice hu₂_slice i y₀] at hd0
    exact sub_eq_zero.mp hd0
  have htime_deriv : HasDerivAt (fun s => w (s, y₀))
      (u₁.timeDeriv (t₀, x₀) - u₂.timeDeriv (t₀, x₀) + δ) t₀ := by
    have hline : HasDerivAt (fun s : ℝ => (s, y₀)) (1, 0) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ y₀)
    have hd₁ : HasDerivAt (fun s => u₁ (s, y₀)) (u₁.timeDeriv (t₀, x₀)) t₀ := by
      rw [C1PeriodicTest.timeDeriv_lift]
      exact (u₁.contDiff.differentiable one_ne_zero (t₀, y₀)).hasFDerivAt.comp_hasDerivAt t₀ hline
    have hd₂ : HasDerivAt (fun s => u₂ (s, y₀)) (u₂.timeDeriv (t₀, x₀)) t₀ := by
      rw [C1PeriodicTest.timeDeriv_lift]
      exact (u₂.contDiff.differentiable one_ne_zero (t₀, y₀)).hasFDerivAt.comp_hasDerivAt t₀ hline
    have hd_bar : HasDerivAt (fun s : ℝ => δ * (T - s)) (-δ) t₀ := by
      simpa using ((hasDerivAt_const t₀ T).fun_sub (hasDerivAt_id t₀)).const_mul δ
    simpa [w, sub_neg_eq_add] using (hd₁.fun_sub hd₂).fun_sub hd_bar
  have htime_le : u₁.timeDeriv (t₀, x₀) - u₂.timeDeriv (t₀, x₀) + δ ≤ 0 :=
    hasDerivAt_nonpos_of_isMax_Icc htime_deriv ht₀_lt
      (fun s hs => hmax_all s ⟨ht₀.1.trans hs.1, hs.2⟩ y₀)
  have hsub₀ := hsub t₀ ht₀ x₀
  rw [hspace_eq] at hsub₀
  linarith

/-- **Uniqueness of classical solutions to first-order terminal-value HJB equations on the periodic
cylinder** (Evans, *Partial Differential Equations*, 2nd ed., §10.2, printed p. 586):
any two `C1PeriodicTest d` solutions of `-∂_t u + H(t, x, Du) = 0` on `[0, T] × 𝕋^d` with matching
terminal values at `t = T` coincide throughout `[0, T] × 𝕋^d`. -/
theorem cylinder_firstOrder_hjb_unique {d : ℕ} {T : ℝ} (hT : 0 < T)
    (H : ℝ × UnitAddTorus (Fin d) → (Fin d → ℝ) → ℝ)
    (u₁ u₂ : C1PeriodicTest d)
    (heq₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      -u₁.timeDeriv (t, x) + H (t, x) (fun i => u₁.spaceDeriv i (t, x)) = 0)
    (heq₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      -u₂.timeDeriv (t, x) + H (t, x) (fun i => u₂.spaceDeriv i (t, x)) = 0)
    (hT_eq : ∀ x : UnitAddTorus (Fin d), u₁.toCylinder (T, x) = u₂.toCylinder (T, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      u₁.toCylinder (t, x) = u₂.toCylinder (t, x) := by
  have h₁₂ := cylinder_firstOrder_hjb_comparison hT H u₁ u₂
    (fun t ht x => by rw [heq₁ t ht x, heq₂ t ht x])
    (fun x => (hT_eq x).le)
  have h₂₁ := cylinder_firstOrder_hjb_comparison hT H u₂ u₁
    (fun t ht x => by rw [heq₂ t ht x, heq₁ t ht x])
    (fun x => (hT_eq x).symm.le)
  exact fun t ht x => le_antisymm (h₁₂ t ht x) (h₂₁ t ht x)

/-- **Comparison principle for classical second-order terminal-value HJB equations on the periodic
cylinder** (Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems*, 2016,
Proposition 3.1, printed p. 19; generalized to time-dependent `H(t, x, p)` and `ν ≥ 0`):
if `u₁, u₂` are `C²` on `ℝ × ℝ^d`, spatially `ℤ^d`-periodic on `[0, T]`, satisfy
`-∂_t u₁ - ν Δu₁ + H(t, x, Du₁) ≤ -∂_t u₂ - ν Δu₂ + H(t, x, Du₂)` on `[0, T) × ℝ^d`, and satisfy
`u₁(T, ·) ≤ u₂(T, ·)`, then `u₁ ≤ u₂` on `[0, T] × ℝ^d`. -/
theorem periodic_secondOrder_hjb_comparison {d : ℕ} {T ν : ℝ} (hT : 0 < T) (hν : 0 ≤ ν)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu₁_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (u₁ t))
    (hu₂_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (u₂ t))
    (hu₁_reg : ContDiff ℝ 2 (Function.uncurry u₁))
    (hu₂_reg : ContDiff ℝ 2 (Function.uncurry u₂))
    (hsub : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => u₁ s x) t - ν * spatialLaplacian (u₁ t) x +
          H t x (spatialGrad (u₁ t) x) ≤
        -deriv (fun s => u₂ s x) t - ν * spatialLaplacian (u₂ t) x +
          H t x (spatialGrad (u₂ t) x))
    (hT_le : ∀ x : EuclideanSpace ℝ (Fin d), u₁ T x ≤ u₂ T x) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), u₁ t x ≤ u₂ t x := by
  intro t₁ ht₁ y₁
  by_contra hlt
  replace hlt : u₂ t₁ y₁ < u₁ t₁ y₁ := lt_of_not_ge hlt
  let ε : ℝ := u₁ t₁ y₁ - u₂ t₁ y₁
  have hε : 0 < ε := sub_pos.mpr hlt
  let δ : ℝ := ε / (2 * (T + 1))
  have hT1 : 0 < 2 * (T + 1) := by linarith
  have hδ : 0 < δ := div_pos hε hT1
  let w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p => u₁ p.1 p.2 - u₂ p.1 p.2 - δ * (T - p.1)
  have hw_cont : Continuous w :=
    (hu₁_reg.continuous.sub hu₂_reg.continuous).sub
      (continuous_const.mul (continuous_const.sub continuous_fst))
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    (WithLp.toLp 2) '' Set.pi Set.univ (fun _ : Fin d => Icc (0 : ℝ) 1)
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))
  have hQ_compact : IsCompact (Icc (0 : ℝ) T ×ˢ K) := isCompact_Icc.prod hK_compact
  have hQ_ne : (Icc (0 : ℝ) T ×ˢ K).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, hT.le⟩, 0, fun _ _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨⟨t₀, y₀⟩, ⟨ht₀, _⟩, hmax_Q⟩ :=
    hQ_compact.exists_isMaxOn hQ_ne hw_cont.continuousOn
  have hmax_all : ∀ s ∈ Icc (0 : ℝ) T, ∀ y : EuclideanSpace ℝ (Fin d),
      w (s, y) ≤ w (t₀, y₀) := by
    intro s hs y
    let k : Fin d → ℤ := fun i => -⌊y i⌋
    let z : EuclideanSpace ℝ (Fin d) := y + WithLp.toLp 2 (fun i => (k i : ℝ))
    have hz_K : z ∈ K := by
      refine ⟨WithLp.ofLp z, fun i _ => ?_, rfl⟩
      change y i + ((-⌊y i⌋ : ℤ) : ℝ) ∈ Icc (0 : ℝ) 1
      push_cast
      exact ⟨by linarith [Int.floor_le (y i)], by linarith [Int.lt_floor_add_one (y i)]⟩
    have hw_per : w (s, z) = w (s, y) := by
      dsimp only [w]
      rw [hu₁_per s hs k y, hu₂_per s hs k y]
    rw [← hw_per]
    exact hmax_Q ⟨hs, hz_K⟩
  have hw_pos : 0 < w (t₀, y₀) := by
    have hδ_bound : δ * (T - t₁) < ε := by
      have hsub_le : T - t₁ ≤ T := by linarith [ht₁.1]
      have hmul_le : δ * (T - t₁) ≤ δ * T := mul_le_mul_of_nonneg_left hsub_le hδ.le
      have hlt_half : δ * T < ε := by
        dsimp only [δ]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hT1]
        nlinarith
      exact hmul_le.trans_lt hlt_half
    have hw_star : 0 < w (t₁, y₁) := by
      dsimp only [w, ε]
      linarith
    exact hw_star.trans_le (hmax_all t₁ ht₁ y₁)
  have ht₀_lt : t₀ < T := by
    refine lt_of_le_of_ne ht₀.2 ?_
    intro hT_eq
    subst hT_eq
    have hwT : w (t₀, y₀) ≤ 0 := by
      have h := hT_le y₀
      dsimp only [w]
      linarith
    exact hw_pos.not_ge hwT
  have ht₀_Ico : t₀ ∈ Ico (0 : ℝ) T := ⟨ht₀.1, ht₀_lt⟩
  have hu₁_slice : ContDiff ℝ 2 (u₁ t₀) :=
    hu₁_reg.comp (contDiff_const.prodMk contDiff_id)
  have hu₂_slice : ContDiff ℝ 2 (u₂ t₀) :=
    hu₂_reg.comp (contDiff_const.prodMk contDiff_id)
  have hmax_space : ∀ y : EuclideanSpace ℝ (Fin d),
      u₁ t₀ y - u₂ t₀ y ≤ u₁ t₀ y₀ - u₂ t₀ y₀ := by
    intro y
    have hy := hmax_all t₀ ht₀ y
    dsimp only [w] at hy
    linarith
  have hloc_y : IsLocalMax (fun y => u₁ t₀ y - u₂ t₀ y) y₀ :=
    Eventually.of_forall hmax_space
  have hgrad_eq : spatialGrad (u₁ t₀) y₀ = spatialGrad (u₂ t₀) y₀ := by
    ext i
    have hd0 : partialDeriv i (fun y => u₁ t₀ y - u₂ t₀ y) y₀ = 0 := by
      simp [partialDeriv, hloc_y.fderiv_eq_zero]
    rw [partialDeriv_fun_sub (hu₁_slice.of_le one_le_two)
      (hu₂_slice.of_le one_le_two) i y₀] at hd0
    simpa [spatialGrad] using sub_eq_zero.mp hd0
  have hlap_le : spatialLaplacian (u₁ t₀) y₀ - spatialLaplacian (u₂ t₀) y₀ ≤ 0 := by
    have hlap := isLocalMax_spatialLaplacian_nonpos (hu₁_slice.sub hu₂_slice) hmax_space
    rwa [spatialLaplacian_fun_sub hu₁_slice hu₂_slice y₀] at hlap
  have hdiff_nonneg : 0 ≤ -ν * (spatialLaplacian (u₁ t₀) y₀ - spatialLaplacian (u₂ t₀) y₀) := by
    nlinarith
  have htime_deriv : HasDerivAt (fun s => w (s, y₀))
      (deriv (fun s => u₁ s y₀) t₀ - deriv (fun s => u₂ s y₀) t₀ + δ) t₀ := by
    have hd₁ : HasDerivAt (fun s => u₁ s y₀) (deriv (fun s => u₁ s y₀) t₀) t₀ :=
      (((hu₁_reg.of_le one_le_two).comp
        (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero t₀).hasDerivAt
    have hd₂ : HasDerivAt (fun s => u₂ s y₀) (deriv (fun s => u₂ s y₀) t₀) t₀ :=
      (((hu₂_reg.of_le one_le_two).comp
        (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero t₀).hasDerivAt
    have hd_bar : HasDerivAt (fun s : ℝ => δ * (T - s)) (-δ) t₀ := by
      simpa using ((hasDerivAt_const t₀ T).fun_sub (hasDerivAt_id t₀)).const_mul δ
    simpa [w, sub_neg_eq_add] using (hd₁.fun_sub hd₂).fun_sub hd_bar
  have htime_le : deriv (fun s => u₁ s y₀) t₀ - deriv (fun s => u₂ s y₀) t₀ + δ ≤ 0 :=
    hasDerivAt_nonpos_of_isMax_Icc htime_deriv ht₀_lt
      (fun s hs => hmax_all s ⟨ht₀.1.trans hs.1, hs.2⟩ y₀)
  have hsub₀ := hsub t₀ ht₀_Ico y₀
  rw [hgrad_eq] at hsub₀
  linarith

/-- **Uniqueness of classical solutions to second-order terminal-value HJB equations on the periodic
cylinder** (corollary of Gomes, Pimentel, and Voskanyan 2016, Proposition 3.1, printed p. 19):
for `ν ≥ 0`, any two spatially periodic `C²` solutions of `-∂_t u - ν Δu + H(t, x, Du) = V(t, x)`
on `[0, T) × ℝ^d` with matching terminal data at `t = T` coincide throughout `[0, T] × ℝ^d`. -/
theorem periodic_secondOrder_hjb_unique {d : ℕ} {T ν : ℝ} (hT : 0 < T) (hν : 0 ≤ ν)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (V u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu₁_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (u₁ t))
    (hu₂_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (u₂ t))
    (hu₁_reg : ContDiff ℝ 2 (Function.uncurry u₁))
    (hu₂_reg : ContDiff ℝ 2 (Function.uncurry u₂))
    (heq₁ : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => u₁ s x) t - ν * spatialLaplacian (u₁ t) x +
        H t x (spatialGrad (u₁ t) x) = V t x)
    (heq₂ : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => u₂ s x) t - ν * spatialLaplacian (u₂ t) x +
        H t x (spatialGrad (u₂ t) x) = V t x)
    (hT_eq : ∀ x : EuclideanSpace ℝ (Fin d), u₁ T x = u₂ T x) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), u₁ t x = u₂ t x := by
  have h₁₂ := periodic_secondOrder_hjb_comparison hT hν H u₁ u₂ hu₁_per hu₂_per hu₁_reg hu₂_reg
    (fun t ht x => by rw [heq₁ t ht x, heq₂ t ht x])
    (fun x => (hT_eq x).le)
  have h₂₁ := periodic_secondOrder_hjb_comparison hT hν H u₂ u₁ hu₂_per hu₁_per hu₂_reg hu₁_reg
    (fun t ht x => by rw [heq₂ t ht x, heq₁ t ht x])
    (fun x => (hT_eq x).symm.le)
  exact fun t ht x => le_antisymm (h₁₂ t ht x) (h₂₁ t ht x)

end
end MFG.Uniqueness
