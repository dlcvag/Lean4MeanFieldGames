/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.OptimalRateLegendre
import PDEBase.HamiltonJacobi.ViscosityBasics
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.Lagrangian
import PDEBase.Spec.HamiltonJacobi.HomogenizationRate

/-!
# The action inequality for Lipschitz subsolutions of the oscillating Cauchy problem

For a Tonelli Hamiltonian `H` and `ε > 0`, let `w` be a bounded Lipschitz (on strips) viscosity
subsolution of `w_t + H(x/ε, Dw) = 0` in `t > 0`. Then along every `C¹` curve `γ` on `[t₀, t₁]`,
`0 ≤ t₀ ≤ t₁`,
`w(t₁, γ t₁) - w(t₀, γ t₀) ≤ ∫ L(γ(s)/ε, γ'(s)) ds`,
where `L = lagrangianOfHamiltonian H` is the Legendre transform of `H` in `p`.

This is the time-dependent version of Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
Lemma 6.14 with Remark 6.15 (`chapter-convextorus.tex`, lines 741–790), needed in the proof of
Corollary 6.21 (the upper bound on the rate, along the curve `ε ξ(·/ε)`).

## Proof

We avoid mollification. By Rademacher's theorem, `w` is differentiable at almost every point of
`(0, ∞) × ℝⁿ`, and at such a point the subsolution inequality holds classically
(`viscositySubsolution_pde_le_zero_of_differentiableAt`). The graph of `γ` has measure zero, so
we translate it: by Fubini, for almost every translation `(τ, ζ)` with `τ > 0`, almost every point
of the translated curve `s ↦ (s + τ, γ s + ζ)` is a point of differentiability. Along such a
translated curve `s ↦ w(s + τ, γ s + ζ)` is Lipschitz, so the fundamental theorem of calculus and
the Fenchel inequality give the action inequality for the translated curve. The translations
tend to `0` along a sequence, and `w` and `L` are continuous.

## Main results

* `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_scale`: the Lagrangian of `H(x/ε, ·)`.
* `PDEBase.HamiltonJacobi.action_inequality_cauchy`: the time-dependent action inequality.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace Interval NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

open PDEBase.Control

private abbrev EE (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **Scaling of the Lagrangian**: the Legendre transform of `H(x/ε, ·)` at `x` is the Legendre
transform of `H` at `x/ε`. -/
theorem lagrangianOfHamiltonian_scale {n : ℕ} (H : EE n → EE n → ℝ) (ε : ℝ) (x : EE n) :
    lagrangianOfHamiltonian (fun y q => H (ε⁻¹ • y) q) x =
      lagrangianOfHamiltonian H (ε⁻¹ • x) := rfl

/-- A function that is bounded and Lipschitz on strips is Lipschitz on each closed strip. -/
private lemma strip_lipschitz {n : ℕ} {w : ℝ × EE n → ℝ} (hw : IsBoundedLipschitzOnStrips w)
    (T : ℝ) : ∃ K : ℝ≥0, LipschitzOnWith K w (Icc (0 : ℝ) T ×ˢ (univ : Set (EE n))) := by
  obtain ⟨M, L, h⟩ := hw T
  refine ⟨Real.toNNReal L, LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_⟩
  rw [Real.dist_eq]
  calc |w z - w z'| ≤ L * dist z z' := (h z hz).2 z' hz'
    _ ≤ (Real.toNNReal L : ℝ) * dist z z' :=
      mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) dist_nonneg

/-- `w` is continuous at each point with positive time. -/
private lemma continuousOn_pos {n : ℕ} {w : ℝ × EE n → ℝ} (hw : IsBoundedLipschitzOnStrips w) :
    ContinuousOn w (Ioi (0 : ℝ) ×ˢ (univ : Set (EE n))) := by
  intro z hz
  obtain ⟨K, hK⟩ := strip_lipschitz hw (z.1 + 1)
  have hz' : 0 < z.1 := hz.1
  have hnhds : Ioo (0 : ℝ) (z.1 + 1) ×ˢ (univ : Set (EE n)) ∈ 𝓝 z :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hz', by linarith⟩, trivial⟩
  have hsub : Ioo (0 : ℝ) (z.1 + 1) ×ˢ (univ : Set (EE n)) ⊆
      Icc (0 : ℝ) (z.1 + 1) ×ˢ (univ : Set (EE n)) :=
    prod_mono Ioo_subset_Icc_self subset_rfl
  exact (hK.continuousOn.continuousAt (mem_of_superset hnhds hsub)).continuousWithinAt

private instance haarProd (n : ℕ) : (volume : Measure (ℝ × EE n)).IsAddHaarMeasure :=
  inferInstanceAs (Measure.prod volume volume).IsAddHaarMeasure

/-- **Rademacher on strips**: a function that is bounded and Lipschitz on strips is differentiable
at almost every point of positive time. -/
private lemma ae_differentiableAt_pos {n : ℕ} {w : ℝ × EE n → ℝ}
    (hw : IsBoundedLipschitzOnStrips w) :
    ∀ᵐ z : ℝ × EE n ∂(volume : Measure (ℝ × EE n)), 0 < z.1 → DifferentiableAt ℝ w z := by
  have h : ∀ T : ℕ, ∀ᵐ z ∂(volume : Measure (ℝ × EE n)),
      z ∈ Ioo (0 : ℝ) T ×ˢ (univ : Set (EE n)) → DifferentiableAt ℝ w z := by
    intro T
    obtain ⟨K, hK⟩ := strip_lipschitz hw (T : ℝ)
    filter_upwards [hK.ae_differentiableWithinAt_of_mem (μ := volume)] with z hz hzs
    have hzs' : z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EE n)) :=
      ⟨⟨hzs.1.1.le, hzs.1.2.le⟩, trivial⟩
    have hnhds : Ioo (0 : ℝ) T ×ˢ (univ : Set (EE n)) ∈ 𝓝 z :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds hzs
    exact (hz hzs').differentiableAt
      (mem_of_superset hnhds (prod_mono Ioo_subset_Icc_self subset_rfl))
  filter_upwards [ae_all_iff.2 h] with z hz hz0
  obtain ⟨T, hT⟩ := exists_nat_gt z.1
  exact hz T ⟨⟨hz0, hT⟩, trivial⟩

private lemma deriv_time_apply {n : ℕ} {w : ℝ × EE n → ℝ} {t : ℝ} {x : EE n}
    (hw : DifferentiableAt ℝ w (t, x)) :
    deriv (fun s => w (s, x)) t = fderiv ℝ w (t, x) (1, 0) := by
  have hemb : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hw.hasFDerivAt.comp_hasDerivAt t hemb).deriv

private lemma fderiv_space_comp {n : ℕ} {w : ℝ × EE n → ℝ} {t : ℝ} {x : EE n}
    (hw : DifferentiableAt ℝ w (t, x)) :
    fderiv ℝ (fun y => w (t, y)) x =
      (fderiv ℝ w (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (EE n)) := by
  have hemb : HasFDerivAt (fun y : EE n => (t, y)) (ContinuousLinearMap.inr ℝ ℝ (EE n)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact (hw.hasFDerivAt.comp x hemb).fderiv

/-- At a point of differentiability of positive time, the subsolution inequality gives
`dw(1, v) ≤ L(x/ε, v)` for every velocity `v`. -/
private lemma fderiv_le_lagrangian {n : ℕ} {H : EE n → EE n → ℝ}
    (hFen : ∀ x q v : EE n, ⟪q, v⟫ ≤ lagrangianOfHamiltonian H x v + H x q)
    {ε : ℝ} {w : ℝ × EE n → ℝ}
    (hsub : IsViscositySubsolution (Ioi (0 : ℝ))
      (fun _ x ℓ => H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (EE n)).symm ℓ)) w)
    (hcont : ContinuousOn w (Ioi (0 : ℝ) ×ˢ (univ : Set (EE n))))
    {t : ℝ} (ht : 0 < t) {x : EE n} (hd : DifferentiableAt ℝ w (t, x)) (v : EE n) :
    fderiv ℝ w (t, x) (1, v) ≤ lagrangianOfHamiltonian H (ε⁻¹ • x) v := by
  have h := viscositySubsolution_pde_le_zero_of_differentiableAt isOpen_Ioi hcont hsub
    (mem_Ioi.2 ht) hd
  rw [deriv_time_apply hd, fderiv_space_comp hd] at h
  have hF := hFen (ε⁻¹ • x)
    ((InnerProductSpace.toDual ℝ (EE n)).symm
      ((fderiv ℝ w (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (EE n)))) v
  rw [InnerProductSpace.toDual_symm_apply] at hF
  have hsplit : fderiv ℝ w (t, x) (1, v) = fderiv ℝ w (t, x) (1, 0) +
      ((fderiv ℝ w (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (EE n))) v := by
    have : ((1 : ℝ), v) = ((1 : ℝ), (0 : EE n)) + (0, v) := by simp
    rw [this, map_add]
    simp
  simp only at h
  linarith

/-- **The action inequality for the oscillating Cauchy problem** (time-dependent version of
Tran, Lemma 6.14 with Remark 6.15, `chapter-convextorus.tex`, lines 741–790).

Let `H` be a periodic coercive Tonelli Hamiltonian, `ε > 0`, and let `w` be a viscosity subsolution
of `w_t + H(x/ε, Dw) = 0` in `t > 0` that is bounded and Lipschitz on strips. Then for every `C¹`
curve `γ` on `[t₀, t₁]`, `0 ≤ t₀ ≤ t₁`,
`w(t₁, γ t₁) - w(t₀, γ t₀) ≤ ∫_{t₀}^{t₁} L(γ(s)/ε, γ'(s)) ds`,
with `L = lagrangianOfHamiltonian H`. The case `t₀ = 0` is included. -/
theorem action_inequality_cauchy {n : ℕ} {θ : ℝ} {H : EE n → EE n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    {ε : ℝ} (_hε : 0 < ε) {w : ℝ × EE n → ℝ}
    (hsub : IsViscositySubsolution (Set.Ioi (0 : ℝ))
      (fun _ x ℓ => H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (EE n)).symm ℓ)) w)
    (hw : IsBoundedLipschitzOnStrips w) {γ : ℝ → EE n} {t₀ t₁ : ℝ}
    (h0 : 0 ≤ t₀) (h01 : t₀ ≤ t₁) (hγ : ContDiffOn ℝ 1 γ (Set.Icc t₀ t₁)) :
    w (t₁, γ t₁) - w (t₀, γ t₀) ≤
      ∫ s in t₀..t₁, lagrangianOfHamiltonian H (ε⁻¹ • γ s)
        (derivWithin γ (Set.Icc t₀ t₁) s) := by
  classical
  have hP := hT.isPeriodicTonelli hH
  have hFen := inner_le_lagrangianOfHamiltonian_add (IsTonelliHamiltonian.bdd_ball hH)
    (IsTonelliHamiltonian.convexOn hH hT) (IsTonelliHamiltonian.superlinear hH hT)
  have hLcont : Continuous (Function.uncurry (lagrangianOfHamiltonian H)) := by
    rw [lagrangianOfHamiltonian_eq_hamOfTonelli hP]
    exact (isPeriodicTonelli_hamOfTonelli hP).contDiff.continuous
  have hwc := continuousOn_pos hw
  rcases eq_or_lt_of_le h01 with rfl | hlt
  · simp
  obtain ⟨Kγ, hKγ⟩ := hγ.exists_lipschitzOnWith one_ne_zero (convex_Icc t₀ t₁) isCompact_Icc
  -- clamped versions of the curve and its velocity
  let c : ℝ → ℝ := fun s => max t₀ (min s t₁)
  have hc_cont : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hc_mem : ∀ s, c s ∈ Icc t₀ t₁ := fun s =>
    ⟨le_max_left _ _, max_le h01 (min_le_right _ _)⟩
  have hc_id : ∀ s ∈ Icc t₀ t₁, c s = s := fun s hs => by
    simp only [c]
    rw [min_eq_left hs.2, max_eq_right hs.1]
  let g : ℝ → EE n := fun s => γ (c s)
  let g' : ℝ → EE n := fun s => derivWithin γ (Icc t₀ t₁) (c s)
  have hg_cont : Continuous g := hγ.continuousOn.comp_continuous hc_cont hc_mem
  have hg'_cont : Continuous g' :=
    (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl).comp_continuous hc_cont hc_mem
  let ℓ : EE n → ℝ → ℝ := fun ζ s => lagrangianOfHamiltonian H (ε⁻¹ • (g s + ζ)) (g' s)
  have hℓ_cont : Continuous (Function.uncurry ℓ) := by
    have h1 : Continuous fun p : EE n × ℝ => ε⁻¹ • (g p.2 + p.1) :=
      ((hg_cont.comp continuous_snd).add continuous_fst).const_smul ε⁻¹
    have hfun : Function.uncurry ℓ = Function.uncurry (lagrangianOfHamiltonian H) ∘
        (fun p : EE n × ℝ => (ε⁻¹ • (g p.2 + p.1), g' p.2)) := by
      funext p; rfl
    rw [hfun]
    exact hLcont.comp (h1.prodMk (hg'_cont.comp continuous_snd))
  -- the bad set of Rademacher, enlarged to a measurable null set
  have hae := ae_differentiableAt_pos hw
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  have hQ : MeasurableSet {q : ℝ × (ℝ × EE n) | (q.1 + q.2.1, g q.1 + q.2.2) ∈ N} := by
    have hmeas : Measurable fun q : ℝ × (ℝ × EE n) => (q.1 + q.2.1, g q.1 + q.2.2) :=
      (measurable_fst.add (measurable_fst.comp measurable_snd)).prodMk
        ((hg_cont.measurable.comp measurable_fst).add (measurable_snd.comp measurable_snd))
    exact hNm.preimage hmeas
  have hfub : ∀ᵐ ξ : ℝ × EE n ∂(volume : Measure (ℝ × EE n)),
      ∀ᵐ s ∂(volume.restrict (Icc t₀ t₁)), (s + ξ.1, g s + ξ.2) ∉ N := by
    refine (Measure.ae_ae_comm (μ := volume.restrict (Icc t₀ t₁)) (ν := volume)
      (p := fun s (ξ : ℝ × EE n) => (s + ξ.1, g s + ξ.2) ∉ N) hQ.compl).1
          (Eventually.of_forall fun s => ?_)
    have hpre : (volume : Measure (ℝ × EE n))
        ((fun h : ℝ × EE n => ((s, g s) : ℝ × EE n) + h) ⁻¹' N) = 0 := by
      rw [measure_preimage_add]; exact hN0
    rw [ae_iff]
    have e : {a : ℝ × EE n | ¬ (s + a.1, g s + a.2) ∉ N} =
        (fun h : ℝ × EE n => ((s, g s) : ℝ × EE n) + h) ⁻¹' N := by
      ext a; rw [mem_ofPred_eq, not_not]; rfl
    rw [e]; exact hpre
  -- a good sequence of translations
  have hsel : ∀ k : ℕ, ∃ τ : ℝ, ∃ ζ : EE n, 0 < τ ∧ τ < 1 / ((k : ℝ) + 1) ∧
      ‖ζ‖ < 1 / ((k : ℝ) + 1) ∧
      ∀ᵐ s ∂(volume.restrict (Icc t₀ t₁)), (s + τ, g s + ζ) ∉ N := by
    intro k
    have hη : 0 < 1 / ((k : ℝ) + 1) := by positivity
    set η : ℝ := 1 / ((k : ℝ) + 1)
    have hUm : MeasurableSet (Ioo (0 : ℝ) η ×ˢ Metric.ball (0 : EE n) η) :=
      measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
    have hU0 : (volume : Measure (ℝ × EE n)) (Ioo (0 : ℝ) η ×ˢ Metric.ball (0 : EE n) η) ≠ 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      refine mul_ne_zero ?_ (Metric.measure_ball_pos volume (0 : EE n) hη).ne'
      simpa using hη
    have : NeBot (ae ((volume : Measure (ℝ × EE n)).restrict
        (Ioo (0 : ℝ) η ×ˢ Metric.ball (0 : EE n) η))) :=
      ae_neBot.2 (fun h => hU0 (Measure.restrict_eq_zero.1 h))
    obtain ⟨ξ, hξU, hξ⟩ := ((ae_restrict_mem hUm).and (ae_restrict_of_ae hfub)).exists
    exact ⟨ξ.1, ξ.2, hξU.1.1, hξU.1.2, by simpa using hξU.2, hξ⟩
  choose τ ζ hτ0 hτη hζη hbad using hsel
  -- the inequality along a translated curve
  have hineq : ∀ k : ℕ, w (t₁ + τ k, γ t₁ + ζ k) - w (t₀ + τ k, γ t₀ + ζ k) ≤
      ∫ s in t₀..t₁, ℓ (ζ k) s := by
    intro k
    obtain ⟨K, hK⟩ := strip_lipschitz hw (t₁ + τ k)
    let F : ℝ → ℝ := fun s => w (s + τ k, γ s + ζ k)
    have hm : LipschitzOnWith (max 1 Kγ) (fun s => (s + τ k, γ s + ζ k)) (Icc t₀ t₁) := by
      refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
      rw [Prod.dist_eq]
      refine max_le ?_ ?_
      · rw [dist_add_right]
        exact (le_mul_of_one_le_left dist_nonneg (by simp))
      · rw [dist_add_right]
        exact (hKγ.dist_le_mul s hs s' hs').trans
          (mul_le_mul_of_nonneg_right (by simp) dist_nonneg)
    have hmaps : MapsTo (fun s => (s + τ k, γ s + ζ k)) (Icc t₀ t₁)
        (Icc (0 : ℝ) (t₁ + τ k) ×ˢ (univ : Set (EE n))) := fun s hs =>
      ⟨⟨by linarith [hs.1, hτ0 k], by linarith [hs.2]⟩, trivial⟩
    have hF_lip : LipschitzOnWith (K * max 1 Kγ) F (uIcc t₀ t₁) := by
      rw [uIcc_of_le h01]
      exact hK.comp hm hmaps
    have hF_ac := hF_lip.absolutelyContinuousOnInterval
    have hFTC : ∫ s in t₀..t₁, deriv F s = F t₁ - F t₀ := hF_ac.integral_deriv_eq_sub
    have hae_Ioo : ∀ᵐ s ∂(volume.restrict (Ioo t₀ t₁)), deriv F s ≤ ℓ (ζ k) s := by
      have hb := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (hbad k)
      filter_upwards [hb, ae_restrict_mem measurableSet_Ioo] with s hs hsm
      have hsI : s ∈ Icc t₀ t₁ := Ioo_subset_Icc_self hsm
      have hγd : DifferentiableAt ℝ γ s :=
        (hγ.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hsm.1 hsm.2)
      have hgs : g s = γ s := by simp only [g, hc_id s hsI]
      rw [hgs] at hs
      have hdiff : DifferentiableAt ℝ w (s + τ k, γ s + ζ k) := by
        by_contra hnd
        exact hs (hNsub (fun h => hnd (h (by linarith [hsm.1, hτ0 k]))))
      have hemb : HasDerivAt (fun s => (s + τ k, γ s + ζ k)) (1, deriv γ s) s :=
        ((hasDerivAt_id s).add_const (τ k)).prodMk (hγd.hasDerivAt.add_const (ζ k))
      have hder : deriv F s = fderiv ℝ w (s + τ k, γ s + ζ k) (1, deriv γ s) :=
        (hdiff.hasFDerivAt.comp_hasDerivAt s hemb).deriv
      have hdw : derivWithin γ (Icc t₀ t₁) s = deriv γ s :=
        derivWithin_of_mem_nhds (Icc_mem_nhds hsm.1 hsm.2)
      have hg's : g' s = deriv γ s := by simp only [g', hc_id s hsI, hdw]
      have key := fderiv_le_lagrangian hFen hsub hwc (t := s + τ k)
        (by linarith [hsm.1, hτ0 k]) hdiff (deriv γ s)
      rw [hder]
      simp only [ℓ, hgs, hg's]
      exact key
    have hae_Icc : ∀ᵐ s ∂(volume.restrict (Icc t₀ t₁)), deriv F s ≤ ℓ (ζ k) s := by
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae_Ioo
    have hint : IntervalIntegrable (ℓ (ζ k)) volume t₀ t₁ :=
      (hℓ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable t₀ t₁
    have hmono := intervalIntegral.integral_mono_ae_restrict h01
      hF_ac.intervalIntegrable_deriv hint hae_Icc
    rw [hFTC] at hmono
    exact hmono
  -- pass to the limit
  have hη_tend : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hζ_tend : Tendsto ζ atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => (hζη k).le) hη_tend
  have hτ_tend : Tendsto τ atTop (𝓝 0) :=
    squeeze_zero (fun k => (hτ0 k).le) (fun k => (hτη k).le) hη_tend
  have hτ1 : ∀ k, τ k < 1 := fun k => (hτη k).trans_le (by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith)
  have hlim : ∀ t : ℝ, 0 ≤ t → ∀ x : EE n,
      Tendsto (fun k => w (t + τ k, x + ζ k)) atTop (𝓝 (w (t, x))) := by
    intro t ht x
    obtain ⟨K, hK⟩ := strip_lipschitz hw (t + 1)
    have hcw : ContinuousWithinAt w (Icc (0 : ℝ) (t + 1) ×ˢ (univ : Set (EE n))) (t, x) :=
      hK.continuousOn _ ⟨⟨ht, by linarith⟩, trivial⟩
    have hp : Tendsto (fun k => ((t + τ k, x + ζ k) : ℝ × EE n)) atTop (𝓝 (t, x)) := by
      have := (tendsto_const_nhds (x := t)).add hτ_tend
      have h2 := (tendsto_const_nhds (x := x)).add hζ_tend
      simpa using this.prodMk_nhds h2
    exact hcw.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hp, Eventually.of_forall fun k =>
      ⟨⟨by linarith [hτ0 k], by linarith [hτ1 k]⟩, trivial⟩⟩)
  have hΦ : Tendsto (fun k => ∫ s in t₀..t₁, ℓ (ζ k) s) atTop
      (𝓝 (∫ s in t₀..t₁, ℓ 0 s)) :=
    ((continuous_parametric_intervalIntegral_of_continuous' hℓ_cont t₀ t₁).tendsto 0).comp
      hζ_tend
  have hfin := le_of_tendsto_of_tendsto ((hlim t₁ (h0.trans h01) (γ t₁)).sub
    (hlim t₀ h0 (γ t₀))) hΦ (Eventually.of_forall hineq)
  refine hfin.trans (le_of_eq (intervalIntegral.integral_congr fun s hs => ?_))
  rw [uIcc_of_le h01] at hs
  simp only [ℓ, g, g', hc_id s hs, add_zero]

end PDEBase.HamiltonJacobi

end
