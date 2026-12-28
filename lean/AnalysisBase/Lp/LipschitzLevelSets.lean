/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Differentiability of locally Lipschitz maps on level sets

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 3.3(i) (p. 107).

* `AnalysisBase.Lp.ae_hasFDerivAt_zero_of_locallyLipschitz`: if `f : ℝ^n → ℝ^m` is locally
  Lipschitz continuous and `Z := {x ∈ ℝ^n | f x = 0}`, then `HasFDerivAt f 0 x` holds for
  `ℒⁿ`-a.e. `x ∈ Z` (and `AnalysisBase.Lp.ae_hasFDerivAt_zero_of_eq_zero` gives the equivalent
  unrestricted form `∀ᵐ x ∂volume, f x = 0 → HasFDerivAt f 0 x`).

Stated with `HasFDerivAt f 0 x` rather than `fderiv ℝ f x = 0` alone so that differentiability at
`x` is part of the conclusion (`fderiv` defaults to `0` where a map is not differentiable). On
`ℝ^n` (a proper metric space), Mathlib's `LocallyLipschitz f` is equivalent to the book's
Definition 3.1(iii) (Lipschitz on every compact subset `K ⊆ ℝ^n`): compact subsets are covered by
finitely many Lipschitz balls and have bounded image, while closed unit balls around points are
compact neighborhoods.
-/

set_option autoImplicit false

namespace AnalysisBase.Lp

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Pointwise

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem ae_differentiableAt_of_locallyLipschitz {n m : ℕ} {f : E n → E m}
    (hf : LocallyLipschitz f) :
    ∀ᵐ x ∂(volume : Measure (E n)), DifferentiableAt ℝ f x := by
  classical
  choose C t ht hlip using hf
  let U : E n → Set (E n) := fun x => interior (t x)
  have hU_open : ∀ x : E n, IsOpen (U x) := fun _ => isOpen_interior
  have hU_nhds : ∀ x : E n, U x ∈ 𝓝 x := fun x => interior_mem_nhds.mpr (ht x)
  have hU_ae : ∀ x : E n, ∀ᵐ z ∂(volume : Measure (E n)), z ∈ U x → DifferentiableAt ℝ f z := by
    intro x
    have hlipU : LipschitzOnWith (C x) f (U x) := (hlip x).mono interior_subset
    have hae := hlipU.ae_differentiableWithinAt (μ := volume) (hU_open x).measurableSet
    rw [ae_restrict_iff' (hU_open x).measurableSet] at hae
    filter_upwards [hae] with z hz hzU
    exact (hz hzU).differentiableAt ((hU_open x).mem_nhds hzU)
  have hball : ∀ k : ℕ, ∀ᵐ z ∂(volume : Measure (E n)),
      z ∈ closedBall (0 : E n) k → DifferentiableAt ℝ f z := by
    intro k
    rcases (isCompact_closedBall (0 : E n) k).elim_nhds_subcover U (fun x _ => hU_nhds x) with
      ⟨s, _, hs_cov⟩
    have hs_ae : ∀ᵐ z ∂(volume : Measure (E n)),
        ∀ x ∈ s, z ∈ U x → DifferentiableAt ℝ f z :=
      (ae_ball_iff s.countable_toSet).mpr fun x _ => hU_ae x
    filter_upwards [hs_ae] with z hz hzk
    rcases mem_iUnion₂.mp (hs_cov hzk) with ⟨x, hxs, hzx⟩
    exact hz x hxs hzx
  rw [← ae_all_iff] at hball
  filter_upwards [hball] with z hz
  refine hz ⌈‖z‖⌉₊ ?_
  rw [mem_closedBall, dist_zero_right]
  exact Nat.le_ceil ‖z‖

private theorem hasFDerivAt_zero_of_density_one {n m : ℕ} {f : E n → E m} {x : E n}
    {L : E n →L[ℝ] E m} (hx : f x = 0) (hf' : HasFDerivAt f L x)
    (hdens : Tendsto (fun r : ℝ =>
      volume ({y : E n | f y = 0} ∩ closedBall x r) / volume (closedBall x r))
      (𝓝[>] 0) (𝓝 1)) :
    L = 0 := by
  by_contra hL
  have hex : ∃ u : E n, L u ≠ 0 := by
    by_contra! h
    exact hL (ContinuousLinearMap.ext h)
  rcases hex with ⟨u, hu⟩
  set a : ℝ := ‖L u‖
  have ha : 0 < a := norm_pos_iff.mpr hu
  set δ : ℝ := a / (2 * (‖L‖ + 1))
  have hδ : 0 < δ := by
    have hLnn : 0 ≤ ‖L‖ := norm_nonneg L
    positivity
  set R : ℝ := ‖u‖ + δ
  have hR : 0 < R := by
    have hunn : 0 ≤ ‖u‖ := norm_nonneg u
    positivity
  set ε : ℝ := a / (4 * R)
  have hε : 0 < ε := by positivity
  have hlo : ∀ᶠ y in 𝓝 x, ‖f y - f x - L (y - x)‖ ≤ ε * ‖y - x‖ :=
    Asymptotics.isLittleO_iff.mp hf'.isLittleO hε
  rcases Metric.mem_nhds_iff.mp hlo with ⟨ρ, hρ, hball_lo⟩
  have hne_inter : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ({y : E n | f y = 0} ∩ ({x} + r • ball u δ)).Nonempty :=
    Measure.eventually_nonempty_inter_smul_of_density_one (μ := volume)
      {y : E n | f y = 0} x hdens (ball u δ) measurableSet_ball
      (measure_ball_pos volume u hδ).ne'
  have hsmall : Ioo (0 : ℝ) (ρ / R) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio (ρ / R), isOpen_Iio, mem_Iio.mpr (by positivity),
      fun r ⟨hr1, hr0⟩ => ⟨hr0, hr1⟩⟩
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  rcases (hne_inter.and hsmall).exists with ⟨r, ⟨y, hyZ, hy_smul⟩, hr0, hrρ⟩
  rcases Set.mem_add.mp hy_smul with ⟨x', hx', w, hw, rfl⟩
  rw [Set.mem_singleton_iff] at hx'
  subst x'
  rcases Set.mem_smul_set.mp hw with ⟨v, hv, rfl⟩
  have hvu : ‖v - u‖ < δ := by simpa [mem_ball, dist_eq_norm] using hv
  have hv_norm : ‖v‖ < R := by
    calc ‖v‖ = ‖u + (v - u)‖ := by congr 1; abel
      _ ≤ ‖u‖ + ‖v - u‖ := norm_add_le _ _
      _ < ‖u‖ + δ := by linarith
  have hLv : a / 2 ≤ ‖L v‖ := by
    have hdiff : ‖L u - L v‖ ≤ a / 2 := by
      calc ‖L u - L v‖ = ‖L (v - u)‖ := by rw [← map_sub, ← norm_neg, ← map_neg, neg_sub]
        _ ≤ ‖L‖ * ‖v - u‖ := L.le_opNorm (v - u)
        _ ≤ ‖L‖ * δ := mul_le_mul_of_nonneg_left hvu.le (norm_nonneg L)
        _ ≤ (‖L‖ + 1) * δ := by linarith [hδ]
        _ = a / 2 := by
            have hpos : ‖L‖ + 1 ≠ 0 := by linarith [norm_nonneg L]
            dsimp [δ]
            field_simp
    have htri : a ≤ ‖L v‖ + ‖L u - L v‖ := by
      dsimp [a]
      calc ‖L u‖ = ‖L v + (L u - L v)‖ := by congr 1; abel
        _ ≤ ‖L v‖ + ‖L u - L v‖ := norm_add_le _ _
    linarith
  have hdist : dist (x + r • v) x < ρ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    calc r * ‖v‖ < r * R := mul_lt_mul_of_pos_left hv_norm hr0
      _ < ρ := (lt_div_iff₀ hR).mp hrρ
  have hbound : ‖f (x + r • v) - f x - L (x + r • v - x)‖ ≤ ε * ‖x + r • v - x‖ :=
    hball_lo hdist
  have hy0 : f (x + r • v) = 0 := hyZ
  rw [hy0, hx, sub_zero, zero_sub, add_sub_cancel_left, map_smul, norm_neg,
    norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr0] at hbound
  have hlow : r * (a / 2) ≤ r * ‖L v‖ := mul_le_mul_of_nonneg_left hLv hr0.le
  have hhigh : ε * (r * ‖v‖) ≤ r * (a / 4) := by
    calc ε * (r * ‖v‖) ≤ ε * (r * R) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_norm.le hr0.le) hε.le
      _ = r * (a / 4) := by
          dsimp [ε]
          field_simp
  have hcontra : r * (a / 2) ≤ r * (a / 4) := hlow.trans (hbound.trans hhigh)
  have hra : 0 < r * a := mul_pos hr0 ha
  linarith

/-- **Differentiability of locally Lipschitz maps on level sets** (Evans–Gariepy, Theorem 3.3(i),
p. 107): if `f : ℝ^n → ℝ^m` is locally Lipschitz continuous and `Z := {x ∈ ℝ^n | f x = 0}`, then
`Df(x) = 0` (in the non-vacuous Fréchet sense `HasFDerivAt f 0 x`) for `ℒⁿ`-a.e. `x ∈ Z`. -/
theorem ae_hasFDerivAt_zero_of_locallyLipschitz {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : LocallyLipschitz f) :
    ∀ᵐ x ∂volume.restrict {x | f x = 0},
      HasFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) x := by
  have hZ : MeasurableSet {x : E n | f x = 0} :=
    (isClosed_eq hf.continuous continuous_const).measurableSet
  have hdiff : ∀ᵐ x ∂volume.restrict {x : E n | f x = 0}, DifferentiableAt ℝ f x :=
    ae_restrict_of_ae (ae_differentiableAt_of_locallyLipschitz hf)
  have hdens := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure (E n))
    {x : E n | f x = 0}
  filter_upwards [ae_restrict_mem hZ, hdiff, hdens] with x hx hd hx_dens
  have hzero : fderiv ℝ f x = 0 :=
    hasFDerivAt_zero_of_density_one hx hd.hasFDerivAt hx_dens
  simpa [hzero] using hd.hasFDerivAt

/-- Unrestricted almost-everywhere form of `ae_hasFDerivAt_zero_of_locallyLipschitz`. -/
theorem ae_hasFDerivAt_zero_of_eq_zero {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : LocallyLipschitz f) :
    ∀ᵐ x ∂volume, f x = 0 →
      HasFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) x := by
  have hZ : MeasurableSet {x : E n | f x = 0} :=
    (isClosed_eq hf.continuous continuous_const).measurableSet
  exact (ae_restrict_iff' hZ).mp (ae_hasFDerivAt_zero_of_locallyLipschitz hf)

end AnalysisBase.Lp
