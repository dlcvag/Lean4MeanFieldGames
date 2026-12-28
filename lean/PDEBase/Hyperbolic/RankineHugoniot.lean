/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Hyperbolic.ConservationLaw

/-!
# Integral solutions of scalar conservation laws and the Rankine–Hugoniot condition

For the one-dimensional scalar conservation law
`u_t + F(u)_x = 0` on `ℝ × (0, ∞)` with initial condition `u = g` on `ℝ × {0}`,
this module defines integral solutions against `C¹` test functions with compact support in
`ℝ × [0, ∞)` (L. C. Evans, *Partial Differential Equations*, 2nd ed., §3.4.1, Definition and
equations (2) and (4), printed p. 136; also §3.4.3, equation (37)(i), printed p. 149) and proves
that a function taking constant values `u_l` and `u_r` on the two sides of a line `x = x₀ + σ t`
of constant speed `σ` (with corresponding piecewise-constant initial data across `x₀`) is an
integral solution if and only if the Rankine–Hugoniot jump condition
`F(u_l) - F(u_r) = σ (u_l - u_r)` holds (§3.4.1, equations (10)–(12), printed pp. 138–140).

## Main declarations

* `PDEBase.Hyperbolic.IsIntegralSolution`: integral solution of `u_t + F(u)_x = 0`, `u(·, 0) = g`,
  requiring `u ∈ L^∞(ℝ × (0, ∞))` together with explicit integrability of both the space-time and
  initial-time pairings against every `C¹` test function with compact support in `ℝ × [0, ∞)`.
* `PDEBase.Hyperbolic.isIntegralSolution_piecewiseConst_iff`: characterization of piecewise-constant
  integral solutions across `x = x₀ + σ t` by `F(u_l) - F(u_r) = σ (u_l - u_r)`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace PDEBase.Hyperbolic

/-! ### Private measure-zero, test-function, and bump helpers -/

private theorem uniqueDiffOn_upperHalf : UniqueDiffOn ℝ {p : ℝ × ℝ | 0 ≤ p.2} := by
  have heq : {p : ℝ × ℝ | 0 ≤ p.2} = univ ×ˢ Ici (0 : ℝ) := by
    ext ⟨x, t⟩
    simp
  rw [heq]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

private theorem upperHalf_mem_nhds {x t : ℝ} (ht : 0 < t) :
    {p : ℝ × ℝ | 0 ≤ p.2} ∈ 𝓝 (x, t) :=
  Filter.mem_of_superset ((isOpen_lt continuous_const continuous_snd).mem_nhds ht)
    fun q (hq : 0 < q.2) => show 0 ≤ q.2 from hq.le

private theorem hasFDerivAt_test_of_pos {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v {p : ℝ × ℝ | 0 ≤ p.2}) {x t : ℝ} (ht : 0 < t) :
    HasFDerivAt v (fderivWithin ℝ v {p : ℝ × ℝ | 0 ≤ p.2} (x, t)) (x, t) := by
  have hmem := upperHalf_mem_nhds (x := x) ht
  have hd : DifferentiableAt ℝ v (x, t) :=
    (hv.contDiffAt hmem).differentiableAt one_ne_zero
  rw [fderivWithin_of_mem_nhds hmem]
  exact hd.hasFDerivAt

private theorem hasDerivAt_test_t_of_pos {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v {p : ℝ × ℝ | 0 ≤ p.2}) {x t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => v (x, s))
      (fderivWithin ℝ v {p : ℝ × ℝ | 0 ≤ p.2} (x, t) (0, 1)) t := by
  have hpath : HasDerivAt (fun s : ℝ => (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact (hasFDerivAt_test_of_pos hv ht).comp_hasDerivAt t hpath

private theorem hasDerivAt_test_x_of_pos {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v {p : ℝ × ℝ | 0 ≤ p.2}) {x t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y => v (y, t))
      (fderivWithin ℝ v {p : ℝ × ℝ | 0 ≤ p.2} (x, t) (1, 0)) x := by
  have hpath : HasDerivAt (fun y : ℝ => (y, t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact (hasFDerivAt_test_of_pos hv ht).comp_hasDerivAt x hpath

private theorem test_support_bounds {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v {p : ℝ × ℝ | 0 ≤ p.2})
    (hsupp : IsCompact (closure {p : ℝ × ℝ | 0 ≤ p.2 ∧ v p ≠ 0})) :
    ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧
      (∀ x t : ℝ, 0 ≤ t → (R ≤ |x| ∨ R ≤ t) → v (x, t) = 0) ∧
      (∀ x t : ℝ, 0 < t → (R ≤ |x| ∨ R ≤ t) →
        deriv (fun s => v (x, s)) t = 0 ∧ deriv (fun y => v (y, t)) x = 0) ∧
      (∀ x t : ℝ, 0 < t →
        |deriv (fun s => v (x, s)) t| ≤ M ∧ |deriv (fun y => v (y, t)) x| ≤ M) := by
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ × ℝ)) |>.mp
    hsupp.isBounded
  set R : ℝ := max R₀ 1 + 1
  have hR_pos : 0 < R := by positivity
  have hnot_cl : ∀ x t : ℝ, R ≤ |x| ∨ R ≤ t →
      (x, t) ∉ closure {p : ℝ × ℝ | 0 ≤ p.2 ∧ v p ≠ 0} := by
    intro x t hxt hmem
    have hball : dist (x, t) (0 : ℝ × ℝ) ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hmem)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hball
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at hball
    have hR₀_lt : R₀ < R := by
      have : R₀ ≤ max R₀ 1 := le_max_left _ _
      linarith
    rcases hxt with hx | ht
    · have : |x| ≤ R₀ := (le_max_left _ _).trans hball
      linarith
    · have : |t| ≤ R₀ := (le_max_right _ _).trans hball
      have ht_le : t ≤ |t| := le_abs_self t
      linarith
  have hv_zero : ∀ x t : ℝ, 0 ≤ t → (R ≤ |x| ∨ R ≤ t) → v (x, t) = 0 := by
    intro x t ht hxt
    by_contra hne
    exact hnot_cl x t hxt (subset_closure ⟨ht, hne⟩)
  have hderiv_zero : ∀ x t : ℝ, 0 < t → (R ≤ |x| ∨ R ≤ t) →
      deriv (fun s => v (x, s)) t = 0 ∧ deriv (fun y => v (y, t)) x = 0 := by
    intro x t ht hxt
    have hopen : IsOpen ((closure {p : ℝ × ℝ | 0 ≤ p.2 ∧ v p ≠ 0})ᶜ ∩ {p : ℝ × ℝ | 0 < p.2}) :=
      isClosed_closure.isOpen_compl.inter (isOpen_lt continuous_const continuous_snd)
    have hmem : (x, t) ∈ (closure {p : ℝ × ℝ | 0 ≤ p.2 ∧ v p ≠ 0})ᶜ ∩ {p : ℝ × ℝ | 0 < p.2} :=
      ⟨hnot_cl x t hxt, ht⟩
    have hev : v =ᶠ[𝓝 (x, t)] 0 := by
      filter_upwards [hopen.mem_nhds hmem] with q hq
      by_contra hne
      exact hq.1 (subset_closure ⟨hq.2.le, hne⟩)
    have hf0 : HasFDerivAt v (0 : ℝ × ℝ →L[ℝ] ℝ) (x, t) :=
      (hasFDerivAt_const (0 : ℝ) (x, t)).congr_of_eventuallyEq hev
    have hdt : HasDerivAt (fun s => v (x, s)) ((0 : ℝ × ℝ →L[ℝ] ℝ) (0, 1)) t :=
      hf0.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    have hdx : HasDerivAt (fun y => v (y, t)) ((0 : ℝ × ℝ →L[ℝ] ℝ) (1, 0)) x :=
      hf0.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
    simpa using ⟨hdt.deriv, hdx.deriv⟩
  let vt_ext : ℝ × ℝ → ℝ := fun p => fderivWithin ℝ v {q : ℝ × ℝ | 0 ≤ q.2} p (0, 1)
  let vx_ext : ℝ × ℝ → ℝ := fun p => fderivWithin ℝ v {q : ℝ × ℝ | 0 ≤ q.2} p (1, 0)
  have hvt_cont : ContinuousOn vt_ext {p : ℝ × ℝ | 0 ≤ p.2} :=
    (hv.continuousOn_fderivWithin uniqueDiffOn_upperHalf le_rfl).clm_apply continuousOn_const
  have hvx_cont : ContinuousOn vx_ext {p : ℝ × ℝ | 0 ≤ p.2} :=
    (hv.continuousOn_fderivWithin uniqueDiffOn_upperHalf le_rfl).clm_apply continuousOn_const
  let K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 R
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ {p : ℝ × ℝ | 0 ≤ p.2} := fun _ hp => hp.2.1
  obtain ⟨M₁, hM₁⟩ := hK_cpt.exists_bound_of_continuousOn (hvt_cont.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := hK_cpt.exists_bound_of_continuousOn (hvx_cont.mono hK_sub)
  set M : ℝ := max 0 (max M₁ M₂)
  refine ⟨R, M, hR_pos, le_max_left _ _, hv_zero, hderiv_zero, fun x t ht => ?_⟩
  by_cases hxt : R ≤ |x| ∨ R ≤ t
  · obtain ⟨h0t, h0x⟩ := hderiv_zero x t ht hxt
    rw [h0t, h0x, abs_zero]
    exact ⟨le_max_left _ _, le_max_left _ _⟩
  · push Not at hxt
    have hxIcc : x ∈ Icc (-R) R := abs_le.mp hxt.1.le
    have htIcc : t ∈ Icc 0 R := ⟨ht.le, hxt.2.le⟩
    have hpK : (x, t) ∈ K := ⟨hxIcc, htIcc⟩
    have hdt_eq : deriv (fun s => v (x, s)) t = vt_ext (x, t) :=
      (hasDerivAt_test_t_of_pos hv ht).deriv
    have hdx_eq : deriv (fun y => v (y, t)) x = vx_ext (x, t) :=
      (hasDerivAt_test_x_of_pos hv ht).deriv
    rw [hdt_eq, hdx_eq]
    have h1 : |vt_ext (x, t)| ≤ M₁ := by simpa [Real.norm_eq_abs] using hM₁ (x, t) hpK
    have h2 : |vx_ext (x, t)| ≤ M₂ := by simpa [Real.norm_eq_abs] using hM₂ (x, t) hpK
    exact ⟨h1.trans ((le_max_left M₁ M₂).trans (le_max_right _ _)),
      h2.trans ((le_max_right M₁ M₂).trans (le_max_right _ _))⟩

private theorem volume_line_eq_zero (x₀ σ : ℝ) :
    volume {p : ℝ × ℝ | p.1 = x₀ + σ * p.2} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = x₀ + σ * p.2} :=
    isClosed_eq continuous_fst (continuous_const.add (continuous_const.mul continuous_snd))
      |>.measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
  have hslice : ∀ t : ℝ, volume ((fun x => (x, t)) ⁻¹' {p : ℝ × ℝ | p.1 = x₀ + σ * p.2}) = 0 := by
    intro t
    have : (fun x => (x, t)) ⁻¹' {p : ℝ × ℝ | p.1 = x₀ + σ * p.2} = {x₀ + σ * t} := by
      ext x
      simp
    rw [this, Real.volume_singleton]
  simp_rw [hslice]
  simp

private theorem ae_eq_piecewiseConstWave {u : ℝ → ℝ → ℝ} {u_l u_r x₀ σ : ℝ}
    (hu_l : ∀ x t : ℝ, 0 < t → x < x₀ + σ * t → u x t = u_l)
    (hu_r : ∀ x t : ℝ, 0 < t → x₀ + σ * t < x → u x t = u_r) :
    (fun p : ℝ × ℝ => u p.1 p.2) =ᵐ[volume.restrict {p : ℝ × ℝ | 0 < p.2}]
      fun p : ℝ × ℝ => if p.1 < x₀ + σ * p.2 then u_l else u_r := by
  have hm : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
    (isOpen_lt continuous_const continuous_snd).measurableSet
  rw [Filter.EventuallyEq, ae_restrict_iff' hm]
  have hzero : ({p : ℝ × ℝ | p.1 = x₀ + σ * p.2})ᶜ ∈ ae (volume : Measure (ℝ × ℝ)) :=
    compl_mem_ae_iff.mpr (volume_line_eq_zero x₀ σ)
  filter_upwards [hzero] with ⟨x, t⟩ hne ht
  rcases lt_trichotomy x (x₀ + σ * t) with hlt | heq | hgt
  · simp [hlt, hu_l x t ht hlt]
  · exact (hne heq).elim
  · simp [not_lt.mpr hgt.le, hu_r x t ht hgt]

private theorem ae_eq_piecewiseConstInit {g : ℝ → ℝ} {u_l u_r x₀ : ℝ}
    (hg_l : ∀ x : ℝ, x < x₀ → g x = u_l)
    (hg_r : ∀ x : ℝ, x₀ < x → g x = u_r) :
    g =ᵐ[volume] fun x : ℝ => if x < x₀ then u_l else u_r := by
  have hzero : ({x₀} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) :=
    compl_mem_ae_iff.mpr Real.volume_singleton
  filter_upwards [hzero] with x hx
  rcases lt_trichotomy x x₀ with hlt | heq | hgt
  · simp [hlt, hg_l x hlt]
  · exact (hx heq).elim
  · simp [not_lt.mpr hgt.le, hg_r x hgt]

private theorem measurable_piecewiseConstWave (u_l u_r x₀ σ : ℝ) :
    Measurable fun p : ℝ × ℝ => if p.1 < x₀ + σ * p.2 then u_l else u_r :=
  Measurable.ite
    ((isOpen_lt continuous_fst
      (continuous_const.add (continuous_const.mul continuous_snd))).measurableSet)
    measurable_const measurable_const

private theorem memLp_top_piecewiseConstWave (u_l u_r x₀ σ : ℝ) :
    MemLp (fun p : ℝ × ℝ => if p.1 < x₀ + σ * p.2 then u_l else u_r) ⊤
      (volume.restrict {p : ℝ × ℝ | 0 < p.2}) := by
  refine memLp_top_of_bound
    (measurable_piecewiseConstWave u_l u_r x₀ σ).aestronglyMeasurable
    (max |u_l| |u_r|) (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem integrableOn_test_derivs {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v {p : ℝ × ℝ | 0 ≤ p.2})
    (hsupp : IsCompact (closure {p : ℝ × ℝ | 0 ≤ p.2 ∧ v p ≠ 0})) :
    IntegrableOn (fun p : ℝ × ℝ => deriv (fun s => v (p.1, s)) p.2)
        {p : ℝ × ℝ | 0 < p.2} ∧
      IntegrableOn (fun p : ℝ × ℝ => deriv (fun y => v (y, p.2)) p.1)
        {p : ℝ × ℝ | 0 < p.2} := by
  obtain ⟨R, M, _, _, _, hzero, hbound⟩ := test_support_bounds hv hsupp
  let box : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Ioc 0 R
  have hbox_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Ioc
  have hbox_sub : box ⊆ {p : ℝ × ℝ | 0 < p.2} := fun _ hp => hp.2.1
  have hbox_fin : volume box < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top isCompact_Icc.measure_lt_top measure_Ioc_lt_top
  have hopen_sub : {p : ℝ × ℝ | 0 < p.2} ⊆ {p : ℝ × ℝ | 0 ≤ p.2} :=
    fun q (hq : 0 < q.2) => show 0 ≤ q.2 from hq.le
  have hvt_cont : ContinuousOn (fun p : ℝ × ℝ => deriv (fun s => v (p.1, s)) p.2)
      {p : ℝ × ℝ | 0 < p.2} := by
    have hc := (hv.continuousOn_fderivWithin uniqueDiffOn_upperHalf le_rfl).clm_apply
      (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
    refine (hc.mono hopen_sub).congr fun ⟨x, t⟩ ht => ?_
    exact (hasDerivAt_test_t_of_pos hv ht).deriv
  have hvx_cont : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => v (y, p.2)) p.1)
      {p : ℝ × ℝ | 0 < p.2} := by
    have hc := (hv.continuousOn_fderivWithin uniqueDiffOn_upperHalf le_rfl).clm_apply
      (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
    refine (hc.mono hopen_sub).congr fun ⟨x, t⟩ ht => ?_
    exact (hasDerivAt_test_x_of_pos hv ht).deriv
  have hint_of_cont : ∀ f : ℝ × ℝ → ℝ,
      ContinuousOn f {p : ℝ × ℝ | 0 < p.2} →
      (∀ x t : ℝ, 0 < t → (R ≤ |x| ∨ R ≤ t) → f (x, t) = 0) →
      (∀ x t : ℝ, 0 < t → |f (x, t)| ≤ M) →
      IntegrableOn f {p : ℝ × ℝ | 0 < p.2} := by
    intro f hf_cont hf_zero hf_bd
    have hbox_int : IntegrableOn f box := by
      refine ⟨(hf_cont.mono hbox_sub).aestronglyMeasurable hbox_meas,
        .restrict_of_bounded (C := M) hbox_fin ?_⟩
      rw [ae_restrict_iff' hbox_meas]
      exact Filter.Eventually.of_forall fun ⟨x, t⟩ hp => by
        rw [Real.norm_eq_abs]
        exact hf_bd x t hp.2.1
    rw [← integrable_indicator_iff (isOpen_lt continuous_const continuous_snd).measurableSet]
    have hind_eq : ({p : ℝ × ℝ | 0 < p.2}).indicator f = box.indicator f := by
      ext ⟨x, t⟩
      by_cases ht : 0 < t
      · rw [indicator_of_mem (s := {p : ℝ × ℝ | 0 < p.2}) ht]
        by_cases hbox_p : (x, t) ∈ box
        · rw [indicator_of_mem hbox_p]
        · rw [indicator_of_notMem hbox_p]
          apply hf_zero x t ht
          by_contra hnot
          push Not at hnot
          exact hbox_p ⟨abs_le.mp hnot.1.le, ht, hnot.2.le⟩
      · rw [indicator_of_notMem (s := {p : ℝ × ℝ | 0 < p.2}) ht,
          indicator_of_notMem (s := box) (fun hp => ht hp.2.1)]
    rw [hind_eq, integrable_indicator_iff hbox_meas]
    exact hbox_int
  exact ⟨hint_of_cont _ hvt_cont (fun x t ht h => (hzero x t ht h).1)
      (fun x t ht => (hbound x t ht).1),
    hint_of_cont _ hvx_cont (fun x t ht h => (hzero x t ht h).2)
      (fun x t ht => (hbound x t ht).2)⟩

private theorem integrable_init_piecewiseConst (u_l u_r x₀ : ℝ) {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v {p : ℝ × ℝ | 0 ≤ p.2})
    (hsupp : IsCompact (closure {p : ℝ × ℝ | 0 ≤ p.2 ∧ v p ≠ 0})) :
    Integrable fun x : ℝ => (if x < x₀ then u_l else u_r) * v (x, 0) := by
  obtain ⟨R, _, _, _, hv_zero, _, _⟩ := test_support_bounds hv hsupp
  have hv0_cont : Continuous fun x : ℝ => v (x, 0) :=
    hv.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ => (le_rfl : (0 : ℝ) ≤ 0)
  have hv0_cs : HasCompactSupport fun x : ℝ => v (x, 0) := by
    refine HasCompactSupport.intro (K := Icc (-R) R) isCompact_Icc fun x hx => ?_
    apply hv_zero x 0 le_rfl (Or.inl ?_)
    by_contra hlt
    push Not at hlt
    exact hx (abs_le.mp hlt.le)
  have hv0_int : Integrable fun x : ℝ => v (x, 0) :=
    hv0_cont.integrable_of_hasCompactSupport hv0_cs
  exact hv0_int.bdd_mul (c := max |u_l| |u_r|)
    (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _)

/-! ### Master integral identity for piecewise-constant waves -/

private theorem piecewiseConst_pairing_eq (F : ℝ → ℝ) (u_l u_r x₀ σ : ℝ) {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v {p : ℝ × ℝ | 0 ≤ p.2})
    (hsupp : IsCompact (closure {p : ℝ × ℝ | 0 ≤ p.2 ∧ v p ≠ 0})) :
    IntegrableOn
      (fun p : ℝ × ℝ =>
        (if p.1 < x₀ + σ * p.2 then u_l else u_r) * deriv (fun s => v (p.1, s)) p.2 +
          F (if p.1 < x₀ + σ * p.2 then u_l else u_r) * deriv (fun y => v (y, p.2)) p.1)
      {p : ℝ × ℝ | 0 < p.2} ∧
    Integrable (fun x : ℝ => (if x < x₀ then u_l else u_r) * v (x, 0)) ∧
    IntegrableOn (fun t : ℝ => v (x₀ + σ * t, t)) (Ioi 0) ∧
    (∫ p in {p : ℝ × ℝ | 0 < p.2},
        ((if p.1 < x₀ + σ * p.2 then u_l else u_r) * deriv (fun s => v (p.1, s)) p.2 +
          F (if p.1 < x₀ + σ * p.2 then u_l else u_r) * deriv (fun y => v (y, p.2)) p.1)) +
      (∫ x : ℝ, (if x < x₀ then u_l else u_r) * v (x, 0)) =
      ((F u_l - F u_r) - σ * (u_l - u_r)) * ∫ t in Ioi (0 : ℝ), v (x₀ + σ * t, t) := by
  obtain ⟨hvt_int, hvx_int⟩ := integrableOn_test_derivs hv hsupp
  obtain ⟨R, M, hR_pos, _, hv_zero, hderiv_zero, hderiv_bd⟩ := test_support_bounds hv hsupp
  let u₀ : ℝ × ℝ → ℝ := fun p => if p.1 < x₀ + σ * p.2 then u_l else u_r
  let g₀ : ℝ → ℝ := fun x => if x < x₀ then u_l else u_r
  have hu₀_meas : AEStronglyMeasurable u₀ (volume.restrict {p : ℝ × ℝ | 0 < p.2}) :=
    (measurable_piecewiseConstWave u_l u_r x₀ σ).aestronglyMeasurable
  have hFu₀_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => F (u₀ p))
      (volume.restrict {p : ℝ × ℝ | 0 < p.2}) := by
    have heq : (fun p : ℝ × ℝ => F (u₀ p)) =
        fun p : ℝ × ℝ => if p.1 < x₀ + σ * p.2 then F u_l else F u_r := by
      ext p; dsimp [u₀]; split_ifs <;> rfl
    rw [heq]
    exact (measurable_piecewiseConstWave (F u_l) (F u_r) x₀ σ).aestronglyMeasurable
  have hint1 : IntegrableOn (fun p : ℝ × ℝ => u₀ p * deriv (fun s => v (p.1, s)) p.2)
      {p : ℝ × ℝ | 0 < p.2} :=
    hvt_int.bdd_mul (c := max |u_l| |u_r|) hu₀_meas (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; dsimp [u₀]; split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _)
  have hint2 : IntegrableOn (fun p : ℝ × ℝ => F (u₀ p) * deriv (fun y => v (y, p.2)) p.1)
      {p : ℝ × ℝ | 0 < p.2} :=
    hvx_int.bdd_mul (c := max |F u_l| |F u_r|) hFu₀_meas (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; dsimp [u₀]; split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _)
  have hint_st : IntegrableOn
      (fun p : ℝ × ℝ => u₀ p * deriv (fun s => v (p.1, s)) p.2 +
        F (u₀ p) * deriv (fun y => v (y, p.2)) p.1)
      {p : ℝ × ℝ | 0 < p.2} := hint1.add hint2
  have hint_init : Integrable fun x : ℝ => g₀ x * v (x, 0) :=
    integrable_init_piecewiseConst u_l u_r x₀ hv hsupp
  have hline_cont : ContinuousOn (fun t : ℝ => v (x₀ + σ * t, t)) (Ici 0) :=
    hv.continuousOn.comp ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
      continuous_id).continuousOn fun _ ht => ht
  have hline_int : IntegrableOn (fun t : ℝ => v (x₀ + σ * t, t)) (Ioi 0) := by
    have hsub_int : IntegrableOn (fun t : ℝ => v (x₀ + σ * t, t)) (Ioc 0 R) :=
      (hline_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have hind : (Ioi (0 : ℝ)).indicator (fun t => v (x₀ + σ * t, t)) =
        (Ioc 0 R).indicator (fun t => v (x₀ + σ * t, t)) := by
      ext t
      by_cases ht : 0 < t
      · rw [indicator_of_mem (s := Ioi (0 : ℝ)) ht]
        by_cases htR : t ≤ R
        · rw [indicator_of_mem (s := Ioc 0 R) ⟨ht, htR⟩]
        · push Not at htR
          rw [indicator_of_notMem (s := Ioc 0 R) (fun h => htR.not_ge h.2),
            hv_zero _ t ht.le (Or.inr htR.le)]
      · rw [indicator_of_notMem (s := Ioi (0 : ℝ)) ht,
          indicator_of_notMem (s := Ioc 0 R) (fun h => ht h.1)]
    rw [hind, integrable_indicator_iff measurableSet_Ioc]
    exact hsub_int
  refine ⟨hint_st, hint_init, hline_int, ?_⟩
  let H : ℝ × ℝ → ℝ := fun p =>
    u₀ p * deriv (fun s => v (p.1, s)) p.2 + F (u₀ p) * deriv (fun y => v (y, p.2)) p.1
  have hdom_eq : {p : ℝ × ℝ | 0 < p.2} = univ ×ˢ Ioi (0 : ℝ) := by
    ext ⟨x, t⟩; simp
  have hprod_int : Integrable H ((volume.restrict univ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← hdom_eq]
    exact hint_st
  have hfub_H : (∫ p in {p : ℝ × ℝ | 0 < p.2}, H p) =
      ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, H (x, t) := by
    rw [hdom_eq, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm H hprod_int]
    simp
  let vt_ext : ℝ × ℝ → ℝ := fun p => fderivWithin ℝ v {q : ℝ × ℝ | 0 ≤ q.2} p (0, 1)
  let vx_ext : ℝ × ℝ → ℝ := fun p => fderivWithin ℝ v {q : ℝ × ℝ | 0 ≤ q.2} p (1, 0)
  let w : ℝ → ℝ → ℝ := fun y t => v (y + σ * t, t)
  let wt : ℝ → ℝ → ℝ := fun y t =>
    σ * deriv (fun z => v (z, t)) (y + σ * t) + deriv (fun s => v (y + σ * t, s)) t
  let wy : ℝ → ℝ → ℝ := fun y t => deriv (fun z => v (z, t)) (y + σ * t)
  let A : ℝ × ℝ → ℝ := fun p => g₀ p.1 * wt p.1 p.2
  let B : ℝ × ℝ → ℝ := fun p => (F (g₀ p.1) - σ * g₀ p.1) * wy p.1 p.2
  have hH_shear : ∀ y t : ℝ, 0 < t → H (y + σ * t, t) = A (y, t) + B (y, t) := by
    intro y t _
    have hlt_iff : y + σ * t < x₀ + σ * t ↔ y < x₀ := add_lt_add_iff_right (σ * t)
    have hu_eq : u₀ (y + σ * t, t) = g₀ y := by
      dsimp [u₀, g₀]
      by_cases hy : y < x₀
      · simp [hlt_iff.mpr hy, hy]
      · simp [mt hlt_iff.mp hy, hy]
    dsimp [H, A, B, wt, wy]
    rw [hu_eq]
    ring
  set B_y : ℝ := R + |σ| * R + |x₀| + 1
  have hw_deriv_t : ∀ y t : ℝ, 0 < t → HasDerivAt (fun s => w y s) (wt y t) t := by
    intro y t ht
    have hf := hasFDerivAt_test_of_pos hv (x := y + σ * t) ht
    have hpath : HasDerivAt (fun s : ℝ => (y + σ * s, s)) (σ, 1) t := by
      have h1 : HasDerivAt (fun s : ℝ => y + σ * s) (σ * 1) t :=
        ((hasDerivAt_id t).const_mul σ).const_add y
      rw [mul_one] at h1
      exact h1.prodMk (hasDerivAt_id t)
    have hcomp : HasDerivAt (fun s => w y s)
        ((fderivWithin ℝ v {p : ℝ × ℝ | 0 ≤ p.2} (y + σ * t, t)) (σ, 1)) t :=
      hf.comp_hasDerivAt_of_eq t hpath rfl
    have hlin : (fderivWithin ℝ v {p : ℝ × ℝ | 0 ≤ p.2} (y + σ * t, t)) (σ, 1) = wt y t := by
      have hsplit : ((σ : ℝ), (1 : ℝ)) = σ • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hsplit, map_add, map_smul, smul_eq_mul,
        ← (hasDerivAt_test_x_of_pos hv (x := y + σ * t) ht).deriv,
        ← (hasDerivAt_test_t_of_pos hv (x := y + σ * t) ht).deriv]
    rwa [hlin] at hcomp
  have hw_deriv_y : ∀ y t : ℝ, 0 < t → HasDerivAt (fun z => w z t) (wy y t) y := by
    intro y t ht
    have h := (hasDerivAt_test_x_of_pos hv (x := y + σ * t) ht).comp_add_const y (σ * t)
    rw [← (hasDerivAt_test_x_of_pos hv (x := y + σ * t) ht).deriv] at h
    exact h
  have hwt_zero_out : ∀ y t : ℝ, 0 < t → (B_y ≤ |y| ∨ R ≤ t) →
      wt y t = 0 ∧ wy y t = 0 := by
    intro y t ht hyt
    have hout : R ≤ |y + σ * t| ∨ R ≤ t := by
      rcases hyt with hy | htR
      · by_cases htR : R ≤ t
        · exact Or.inr htR
        · push Not at htR
          left
          have htri : |y| - |σ * t| ≤ |y + σ * t| := by
            have := abs_sub_abs_le_abs_sub y (-(σ * t))
            simpa [sub_neg_eq_add] using this
          have hσt : |σ * t| ≤ |σ| * R := by
            rw [abs_mul, abs_of_pos ht]
            exact mul_le_mul_of_nonneg_left htR.le (abs_nonneg σ)
          have hBy_def : B_y = R + |σ| * R + |x₀| + 1 := rfl
          linarith [abs_nonneg x₀]
      · exact Or.inr htR
    obtain ⟨h0t, h0x⟩ := hderiv_zero (y + σ * t) t ht hout
    dsimp [wt, wy]
    rw [h0t, h0x]
    exact ⟨by ring, rfl⟩
  have hA_int : Integrable A ((volume.restrict univ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    let boxA : Set (ℝ × ℝ) := Icc (-B_y) B_y ×ˢ Ioc 0 R
    have hboxA_meas : MeasurableSet boxA := measurableSet_Icc.prod measurableSet_Ioc
    have hboxA_fin : volume boxA < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top isCompact_Icc.measure_lt_top measure_Ioc_lt_top
    have hwt_cont : ContinuousOn (fun p : ℝ × ℝ => wt p.1 p.2) (univ ×ˢ Ioi (0 : ℝ)) := by
      have hc_t := (hv.continuousOn_fderivWithin uniqueDiffOn_upperHalf le_rfl).clm_apply
        (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
      have hc_x := (hv.continuousOn_fderivWithin uniqueDiffOn_upperHalf le_rfl).clm_apply
        (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
      let sh : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + σ * p.2, p.2)
      have hsh_cont : Continuous sh :=
        (continuous_fst.add (continuous_const.mul continuous_snd)).prodMk continuous_snd
      have hsh_maps : MapsTo sh (univ ×ˢ Ioi (0 : ℝ)) {q : ℝ × ℝ | 0 ≤ q.2} :=
        fun p (hp : p ∈ univ ×ˢ Ioi (0 : ℝ)) => show 0 ≤ (sh p).2 from hp.2.le
      have hc : ContinuousOn (fun p : ℝ × ℝ => σ * vx_ext (sh p) + vt_ext (sh p))
          (univ ×ˢ Ioi (0 : ℝ)) :=
        (continuousOn_const.mul (hc_x.comp hsh_cont.continuousOn hsh_maps)).add
          (hc_t.comp hsh_cont.continuousOn hsh_maps)
      refine hc.congr fun ⟨y, t⟩ hp => ?_
      have ht : 0 < t := hp.2
      dsimp [wt, vx_ext, vt_ext, sh]
      rw [(hasDerivAt_test_x_of_pos hv (x := y + σ * t) ht).deriv,
        (hasDerivAt_test_t_of_pos hv (x := y + σ * t) ht).deriv]
    have hg₀_meas : Measurable fun p : ℝ × ℝ => g₀ p.1 :=
      (Measurable.ite measurableSet_Iio measurable_const measurable_const).comp measurable_fst
    have hbox_sub_open : boxA ⊆ univ ×ˢ Ioi (0 : ℝ) :=
      fun p (hp : p ∈ boxA) => ⟨trivial, hp.2.1⟩
    have hA_meas : AEStronglyMeasurable A (volume.restrict boxA) :=
      hg₀_meas.aestronglyMeasurable.mul
        ((hwt_cont.mono hbox_sub_open).aestronglyMeasurable hboxA_meas)
    have hA_box : IntegrableOn A boxA := by
      refine ⟨hA_meas, .restrict_of_bounded (C := max |u_l| |u_r| * (|σ| * M + M)) hboxA_fin ?_⟩
      rw [ae_restrict_iff' hboxA_meas]
      exact Filter.Eventually.of_forall fun ⟨y, t⟩ hp => by
        rw [Real.norm_eq_abs, abs_mul]
        have hg_bd : |g₀ y| ≤ max |u_l| |u_r| := by
          dsimp [g₀]; split_ifs
          · exact le_max_left _ _
          · exact le_max_right _ _
        obtain ⟨hbt, hbx⟩ := hderiv_bd (y + σ * t) t hp.2.1
        have hwt_bd : |wt y t| ≤ |σ| * M + M := by
          dsimp [wt]
          calc |σ * deriv (fun z => v (z, t)) (y + σ * t) +
                deriv (fun s => v (y + σ * t, s)) t|
              ≤ |σ * deriv (fun z => v (z, t)) (y + σ * t)| +
                |deriv (fun s => v (y + σ * t, s)) t| := abs_add_le _ _
            _ = |σ| * |deriv (fun z => v (z, t)) (y + σ * t)| +
                |deriv (fun s => v (y + σ * t, s)) t| := by rw [abs_mul]
            _ ≤ |σ| * M + M := add_le_add (mul_le_mul_of_nonneg_left hbx (abs_nonneg σ)) hbt
        exact mul_le_mul hg_bd hwt_bd (abs_nonneg _) (by positivity)
    change IntegrableOn A (univ ×ˢ Ioi (0 : ℝ))
    rw [← integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Ioi)]
    have hind : (univ ×ˢ Ioi (0 : ℝ)).indicator A = boxA.indicator A := by
      ext ⟨y, t⟩
      by_cases ht : 0 < t
      · have hmem_u : (y, t) ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := ⟨trivial, ht⟩
        rw [indicator_of_mem hmem_u]
        by_cases hb : (y, t) ∈ boxA
        · rw [indicator_of_mem hb]
        · rw [indicator_of_notMem hb]
          have hout : B_y ≤ |y| ∨ R ≤ t := by
            by_contra hnot; push Not at hnot
            exact hb ⟨abs_le.mp hnot.1.le, ht, hnot.2.le⟩
          simp [A, (hwt_zero_out y t ht hout).1]
      · have hnot_u : (y, t) ∉ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := fun h => ht h.2
        have hnot_b : (y, t) ∉ boxA := fun h => ht h.2.1
        rw [indicator_of_notMem hnot_u, indicator_of_notMem hnot_b]
    rw [hind, integrable_indicator_iff hboxA_meas]
    exact hA_box
  have hslice_eq : ∀ t : ℝ, 0 < t →
      (∫ x : ℝ, H (x, t)) =
        (∫ y : ℝ, A (y, t)) + ((F u_l - F u_r) - σ * (u_l - u_r)) * v (x₀ + σ * t, t) := by
    intro t ht
    rw [← integral_add_right_eq_self (fun x => H (x, t)) (σ * t)]
    have hH_t : (fun y : ℝ => H (y + σ * t, t)) = fun y : ℝ => A (y, t) + B (y, t) :=
      funext fun y => hH_shear y t ht
    rw [hH_t]
    set K_t : ℝ := max B_y (R + |σ| * t + |x₀| + 1)
    have hK_t_x₀_l : -K_t < x₀ := by
      have : |x₀| + 1 ≤ K_t := by
        have h2 : R + |σ| * t + |x₀| + 1 ≤ K_t := le_max_right _ _
        have : 0 ≤ R + |σ| * t := by positivity
        linarith
      linarith [neg_abs_le x₀]
    have hK_t_x₀_r : x₀ < K_t := by
      have : |x₀| + 1 ≤ K_t := by
        have h2 : R + |σ| * t + |x₀| + 1 ≤ K_t := le_max_right _ _
        have : 0 ≤ R + |σ| * t := by positivity
        linarith
      linarith [le_abs_self x₀]
    have hv_vanish_Kt : ∀ y : ℝ, K_t ≤ |y| →
        v (y + σ * t, t) = 0 ∧ wt y t = 0 ∧ wy y t = 0 := by
      intro y hy
      have hout : R ≤ |y + σ * t| := by
        have htri : |y| - |σ * t| ≤ |y + σ * t| := by
          have := abs_sub_abs_le_abs_sub y (-(σ * t))
          simpa [sub_neg_eq_add] using this
        have hKt_ge : R + |σ| * t + |x₀| + 1 ≤ K_t := le_max_right _ _
        rw [abs_mul, abs_of_pos ht] at htri
        linarith [abs_nonneg x₀]
      obtain ⟨h0t, h0x⟩ := hderiv_zero (y + σ * t) t ht (Or.inl hout)
      exact ⟨hv_zero _ t ht.le (Or.inl hout), by dsimp [wt]; rw [h0t, h0x]; ring, h0x⟩
    have hpath_y : Continuous fun y : ℝ => (y + σ * t, t) :=
      (continuous_id.add continuous_const).prodMk continuous_const
    have hwy_cont : Continuous fun y : ℝ => wy y t := by
      have hc_x := (hv.continuousOn_fderivWithin uniqueDiffOn_upperHalf le_rfl).clm_apply
        (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
      have hc := hc_x.comp_continuous hpath_y fun _ => show 0 ≤ t from ht.le
      refine hc.congr fun y => ?_
      exact (hasDerivAt_test_x_of_pos hv (x := y + σ * t) ht).deriv.symm
    have hwt_cont_t : Continuous fun y : ℝ => wt y t := by
      have hc_t := (hv.continuousOn_fderivWithin uniqueDiffOn_upperHalf le_rfl).clm_apply
        (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
      have hc := hc_t.comp_continuous hpath_y fun _ => show 0 ≤ t from ht.le
      have h1 : Continuous fun y : ℝ => deriv (fun s => v (y + σ * t, s)) t :=
        hc.congr fun y => (hasDerivAt_test_t_of_pos hv (x := y + σ * t) ht).deriv.symm
      exact (continuous_const.mul hwy_cont).add h1
    have hwy_cs : HasCompactSupport fun y : ℝ => wy y t :=
      HasCompactSupport.intro (K := Icc (-K_t) K_t) isCompact_Icc fun y hy => by
        apply (hv_vanish_Kt y ?_).2.2
        by_contra hlt; push Not at hlt; exact hy (abs_le.mp hlt.le)
    have hwt_cs : HasCompactSupport fun y : ℝ => wt y t :=
      HasCompactSupport.intro (K := Icc (-K_t) K_t) isCompact_Icc fun y hy => by
        apply (hv_vanish_Kt y ?_).2.1
        by_contra hlt; push Not at hlt; exact hy (abs_le.mp hlt.le)
    have hAt_int : Integrable fun y : ℝ => A (y, t) :=
      (hwt_cont_t.integrable_of_hasCompactSupport hwt_cs).bdd_mul (c := max |u_l| |u_r|)
        (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]; dsimp [g₀]; split_ifs
          · exact le_max_left _ _
          · exact le_max_right _ _)
    have hBt_int : Integrable fun y : ℝ => B (y, t) := by
      have hm : Measurable fun y : ℝ => F (g₀ y) - σ * g₀ y := by
        have : (fun y : ℝ => F (g₀ y) - σ * g₀ y) =
            fun y : ℝ => if y < x₀ then F u_l - σ * u_l else F u_r - σ * u_r := by
          ext y; dsimp [g₀]; split_ifs <;> rfl
        rw [this]
        exact Measurable.ite measurableSet_Iio measurable_const measurable_const
      exact (hwy_cont.integrable_of_hasCompactSupport hwy_cs).bdd_mul
        (c := max |F u_l - σ * u_l| |F u_r - σ * u_r|) hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]; dsimp [g₀]; split_ifs
          · exact le_max_left _ _
          · exact le_max_right _ _)
    rw [integral_add hAt_int hBt_int]
    congr 1
    have hB_supp : ∀ y ∉ Ioc (-K_t) K_t, B (y, t) = 0 := by
      intro y hy
      have habs : K_t ≤ |y| := by
        by_contra hlt
        push Not at hlt
        rcases abs_lt.mp hlt with ⟨h1, h2⟩
        exact hy ⟨h1, h2.le⟩
      simp [B, (hv_vanish_Kt y habs).2.2]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hB_supp,
      ← intervalIntegral.integral_of_le (hK_t_x₀_l.trans hK_t_x₀_r).le,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hBt_int.intervalIntegrable (a := -K_t) (b := x₀))
        (hBt_int.intervalIntegrable (a := x₀) (b := K_t))]
    have hleft_eq : (∫ y in (-K_t)..x₀, B (y, t)) =
        (F u_l - σ * u_l) * ∫ y in (-K_t)..x₀, wy y t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      have hx₀_zero : ({x₀} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) :=
        compl_mem_ae_iff.mpr Real.volume_singleton
      filter_upwards [hx₀_zero] with y hy_ne hy_mem
      rw [uIoc_of_le hK_t_x₀_l.le] at hy_mem
      have hy_lt : y < x₀ := lt_of_le_of_ne hy_mem.2 hy_ne
      simp [B, g₀, hy_lt]
    have hright_eq : (∫ y in x₀..K_t, B (y, t)) =
        (F u_r - σ * u_r) * ∫ y in x₀..K_t, wy y t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with y hy_mem
      rw [uIoc_of_le hK_t_x₀_r.le] at hy_mem
      have hy_not_lt : ¬ y < x₀ := not_lt.mpr hy_mem.1.le
      simp [B, g₀, hy_not_lt]
    have hftc_l : (∫ y in (-K_t)..x₀, wy y t) = v (x₀ + σ * t, t) := by
      have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y => w y t) (f' := fun y => wy y t)
        (fun y _ => hw_deriv_y y t ht) (hwy_cont.intervalIntegrable (-K_t) x₀)
      have hv_neg : w (-K_t) t = 0 :=
        (hv_vanish_Kt (-K_t) (by rw [abs_neg, abs_of_pos (by linarith)])).1
      rw [hI, hv_neg, sub_zero]
    have hftc_r : (∫ y in x₀..K_t, wy y t) = -v (x₀ + σ * t, t) := by
      have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y => w y t) (f' := fun y => wy y t)
        (fun y _ => hw_deriv_y y t ht) (hwy_cont.intervalIntegrable x₀ K_t)
      have hv_pos : w K_t t = 0 :=
        (hv_vanish_Kt K_t (by rw [abs_of_pos (by linarith)])).1
      rw [hI, hv_pos, zero_sub]
    rw [hleft_eq, hright_eq, hftc_l, hftc_r]
    ring
  have hH_ae : (fun t : ℝ => ∫ x : ℝ, H (x, t)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ => (∫ y : ℝ, A (y, t)) +
        ((F u_l - F u_r) - σ * (u_l - u_r)) * v (x₀ + σ * t, t) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun t ht => hslice_eq t ht
  have hA_slice_int : IntegrableOn (fun t : ℝ => ∫ y : ℝ, A (y, t)) (Ioi 0) := by
    have := hA_int.integral_prod_right
    simpa [IntegrableOn] using this
  rw [hfub_H, integral_congr_ae hH_ae,
    integral_add hA_slice_int (hline_int.const_mul _), integral_const_mul]
  have hfub_A : (∫ t in Ioi (0 : ℝ), ∫ y : ℝ, A (y, t)) =
      ∫ y : ℝ, ∫ t in Ioi (0 : ℝ), A (y, t) := by
    have h1 := integral_prod_symm A hA_int
    have h2 := integral_prod A hA_int
    simp only [Measure.restrict_univ] at h1 h2
    exact h1.symm.trans h2
  have hinner_t : ∀ y : ℝ, (∫ t in Ioi (0 : ℝ), A (y, t)) = -g₀ y * v (y, 0) := by
    intro y
    dsimp [A]
    rw [integral_const_mul]
    have hsupp_t : ∀ t ∈ Ioi (0 : ℝ), t ∉ Ioc (0 : ℝ) (R + 1) → wt y t = 0 := by
      intro t ht hnot
      have htR : R < t := by
        by_contra hle; push Not at hle; exact hnot ⟨ht, by linarith⟩
      exact (hwt_zero_out y t ht (Or.inr htR.le)).1
    have hind_eq : (Ioi (0 : ℝ)).indicator (fun t => wt y t) =
        (Ioc 0 (R + 1)).indicator (fun t => wt y t) := by
      ext t
      by_cases ht : 0 < t
      · rw [indicator_of_mem ht]
        by_cases hm : t ∈ Ioc 0 (R + 1)
        · rw [indicator_of_mem hm]
        · rw [indicator_of_notMem hm, hsupp_t t ht hm]
      · rw [indicator_of_notMem ht, indicator_of_notMem (fun (h : t ∈ Ioc 0 (R + 1)) => ht h.1)]
    have hset_eq : (∫ t in Ioi (0 : ℝ), wt y t) = ∫ t in (0 : ℝ)..(R + 1), wt y t := by
      rw [← integral_indicator measurableSet_Ioi, hind_eq, integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (by positivity)]
    rw [hset_eq]
    let wt_ext : ℝ → ℝ := fun s => σ * vx_ext (y + σ * s, s) + vt_ext (y + σ * s, s)
    have hwt_ext_cont : ContinuousOn wt_ext (Icc 0 (R + 1)) := by
      have hc_t := (hv.continuousOn_fderivWithin uniqueDiffOn_upperHalf le_rfl).clm_apply
        (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
      have hc_x := (hv.continuousOn_fderivWithin uniqueDiffOn_upperHalf le_rfl).clm_apply
        (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
      have hpath_cont : Continuous fun s : ℝ => (y + σ * s, s) :=
        (continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_id
      have hmaps : MapsTo (fun s : ℝ => (y + σ * s, s)) (Icc 0 (R + 1))
          {q : ℝ × ℝ | 0 ≤ q.2} := fun _ hs => hs.1
      exact (continuousOn_const.mul (hc_x.comp hpath_cont.continuousOn hmaps)).add
        (hc_t.comp hpath_cont.continuousOn hmaps)
    have hwt_ae : (∫ t in (0 : ℝ)..(R + 1), wt y t) =
        ∫ t in (0 : ℝ)..(R + 1), wt_ext t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [uIoc_of_le (by positivity)] at hs
      dsimp [wt, wt_ext, vx_ext, vt_ext]
      rw [(hasDerivAt_test_x_of_pos hv (x := y + σ * s) hs.1).deriv,
        (hasDerivAt_test_t_of_pos hv (x := y + σ * s) hs.1).deriv]
    have hw_cont : ContinuousOn (fun s => w y s) (Icc 0 (R + 1)) :=
      hv.continuousOn.comp
        ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
          continuous_id).continuousOn fun _ hs => hs.1
    have hhd : ∀ s ∈ Ioo (0 : ℝ) (R + 1), HasDerivAt (fun τ => w y τ) (wt_ext s) s := by
      intro s hs
      have h := hw_deriv_t y s hs.1
      have heq : wt y s = wt_ext s := by
        dsimp [wt, wt_ext, vx_ext, vt_ext]
        rw [(hasDerivAt_test_x_of_pos hv (x := y + σ * s) hs.1).deriv,
          (hasDerivAt_test_t_of_pos hv (x := y + σ * s) hs.1).deriv]
      rwa [heq] at h
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hw_cont
      hhd (hwt_ext_cont.intervalIntegrable_of_Icc (by positivity))
    have hw_top : w y (R + 1) = 0 :=
      hv_zero (y + σ * (R + 1)) (R + 1) (by positivity) (Or.inr (by linarith))
    have hw_bot : w y 0 = v (y, 0) := by simp [w]
    rw [hwt_ae, hftc, hw_top, hw_bot]
    ring
  rw [hfub_A]
  have hint_neg : (∫ y : ℝ, ∫ t in Ioi (0 : ℝ), A (y, t)) = -(∫ y : ℝ, g₀ y * v (y, 0)) := by
    simp_rw [hinner_t, neg_mul]
    exact integral_neg _
  rw [hint_neg]
  ring

/-! ### Explicit `C¹` compactly supported bump for the converse direction -/

private def quadBumpAux (u : ℝ) : ℝ := (max 0 u) ^ 2

private theorem hasDerivAt_quadBumpAux (u : ℝ) :
    HasDerivAt quadBumpAux (2 * max 0 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : quadBumpAux =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hu] with z (hz : z < 0)
      simp [quadBumpAux, max_eq_left hz.le]
    have h0 : 2 * max 0 u = 0 := by simp [max_eq_left hu.le]
    rw [h0]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    simp only [zero_add, quadBumpAux, max_self, zero_pow two_ne_zero, sub_zero, smul_zero,
      Real.norm_eq_abs]
    by_cases hpos : 0 ≤ h
    · have hh' : h < ε := by rwa [abs_of_nonneg hpos] at hh
      rw [max_eq_right hpos, abs_of_nonneg (sq_nonneg h), abs_of_nonneg hpos, sq]
      exact mul_le_mul_of_nonneg_right hh'.le hpos
    · push Not at hpos
      rw [max_eq_left hpos.le, zero_pow two_ne_zero, abs_zero]
      exact mul_nonneg hε.le (abs_nonneg h)
  · have hev : quadBumpAux =ᶠ[𝓝 u] fun z => z ^ 2 := by
      filter_upwards [Ioi_mem_nhds hu] with z (hz : 0 < z)
      simp [quadBumpAux, max_eq_right hz.le]
    have hd : HasDerivAt (fun z : ℝ => z ^ 2) (2 * max 0 u) u := by
      simpa [max_eq_right hu.le] using hasDerivAt_pow 2 u
    exact hd.congr_of_eventuallyEq hev

private theorem contDiff_quadBump : ContDiff ℝ 1 (fun s : ℝ => quadBumpAux (1 - s ^ 2)) := by
  have haux : ContDiff ℝ 1 quadBumpAux := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun u => (hasDerivAt_quadBumpAux u).differentiableAt, ?_⟩
    have hdeq : deriv quadBumpAux = fun u => 2 * max 0 u :=
      funext fun u => (hasDerivAt_quadBumpAux u).deriv
    rw [hdeq]
    exact continuous_const.mul (continuous_const.max continuous_id)
  exact haux.comp (contDiff_const.sub (contDiff_id.pow 2))

private theorem exists_shockLine_test (x₀ σ : ℝ) :
    ∃ v : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 1 v {p : ℝ × ℝ | 0 ≤ p.2} ∧
      IsCompact (closure {p : ℝ × ℝ | 0 ≤ p.2 ∧ v p ≠ 0}) ∧
      0 < ∫ t in Ioi (0 : ℝ), v (x₀ + σ * t, t) := by
  let η : ℝ → ℝ := fun s => quadBumpAux (1 - s ^ 2)
  have hη_cd : ContDiff ℝ 1 η := contDiff_quadBump
  have hη_nonneg : ∀ s : ℝ, 0 ≤ η s := fun s => sq_nonneg _
  have hη_zero : ∀ s : ℝ, 1 ≤ |s| → η s = 0 := by
    intro s hs
    have hsq : 1 ≤ s ^ 2 := by nlinarith [sq_abs s]
    have hle : 1 - s ^ 2 ≤ 0 := by linarith
    simp [η, quadBumpAux, max_eq_left hle]
  have hη_at_zero : η 0 = 1 := by simp [η, quadBumpAux]
  let v : ℝ × ℝ → ℝ := fun p => η (p.1 - x₀ - σ * p.2) * η (p.2 - 2)
  have hv_cd : ContDiff ℝ 1 v :=
    (hη_cd.comp ((contDiff_fst.sub contDiff_const).sub
      (contDiff_const.mul contDiff_snd))).mul (hη_cd.comp (contDiff_snd.sub contDiff_const))
  set B : ℝ := |x₀| + 3 * |σ| + 1
  let K : Set (ℝ × ℝ) := Icc (-B) B ×ˢ Icc 1 3
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_cl : IsClosed K := isClosed_Icc.prod isClosed_Icc
  have hsub : {p : ℝ × ℝ | 0 ≤ p.2 ∧ v p ≠ 0} ⊆ K := by
    rintro ⟨x, t⟩ ⟨_, hne⟩
    have ht_lt : |t - 2| < 1 := by
      by_contra hge; push Not at hge
      exact hne (by simp [v, hη_zero (t - 2) hge])
    have hx_lt : |x - x₀ - σ * t| < 1 := by
      by_contra hge; push Not at hge
      exact hne (by simp [v, hη_zero (x - x₀ - σ * t) hge])
    rcases abs_lt.mp ht_lt with ⟨ht1, ht2⟩
    have ht1' : 1 ≤ t := by linarith
    have ht2' : t ≤ 3 := by linarith
    have ht_nn : 0 ≤ t := by linarith
    have hxIcc : x ∈ Icc (-B) B := by
      rcases abs_lt.mp hx_lt with ⟨hx1, hx2⟩
      have hσt : |σ * t| ≤ 3 * |σ| := by
        rw [abs_mul, abs_of_nonneg ht_nn]
        nlinarith [abs_nonneg σ]
      have habs : |x| ≤ B := by
        have heq_x : x = (x - x₀ - σ * t) + x₀ + σ * t := by ring
        have htri1 := abs_add_le ((x - x₀ - σ * t) + x₀) (σ * t)
        have htri2 := abs_add_le (x - x₀ - σ * t) x₀
        rw [← heq_x] at htri1
        have hB_def : B = |x₀| + 3 * |σ| + 1 := rfl
        have hdx : |x - x₀ - σ * t| ≤ 1 := hx_lt.le
        linarith
      exact abs_le.mp habs
    exact ⟨hxIcc, ht1', ht2'⟩
  have hsupp : IsCompact (closure {p : ℝ × ℝ | 0 ≤ p.2 ∧ v p ≠ 0}) :=
    hK_cpt.of_isClosed_subset isClosed_closure (closure_minimal hsub hK_cl)
  refine ⟨v, hv_cd.contDiffOn, hsupp, ?_⟩
  have hline : ∀ t : ℝ, v (x₀ + σ * t, t) = η (t - 2) := by
    intro t
    simp [v, hη_at_zero]
  simp_rw [hline]
  have hη_int : IntegrableOn (fun t : ℝ => η (t - 2)) (Ioi 0) := by
    have hc : Continuous fun t : ℝ => η (t - 2) :=
      hη_cd.continuous.comp (continuous_id.sub continuous_const)
    have hcs : HasCompactSupport fun t : ℝ => η (t - 2) := by
      refine HasCompactSupport.intro (K := Icc 1 3) isCompact_Icc fun t ht => ?_
      apply hη_zero (t - 2)
      by_contra hlt; push Not at hlt
      rcases abs_lt.mp hlt with ⟨h1, h2⟩
      exact ht ⟨by linarith, by linarith⟩
    exact (hc.integrable_of_hasCompactSupport hcs).integrableOn
  have hsub_Icc : Icc (3 / 2 : ℝ) (5 / 2) ⊆ Ioi 0 := by
    rintro t ⟨ht1, _⟩
    change (0 : ℝ) < t
    linarith
  have hge_Icc : ∀ t ∈ Icc (3 / 2 : ℝ) (5 / 2), (9 / 16 : ℝ) ≤ η (t - 2) := by
    rintro t ⟨ht1, ht2⟩
    have hsq : (t - 2) ^ 2 ≤ 1 / 4 := by nlinarith
    have hge : 3 / 4 ≤ 1 - (t - 2) ^ 2 := by linarith
    have hmax : max 0 (1 - (t - 2) ^ 2) = 1 - (t - 2) ^ 2 := max_eq_right (by linarith)
    dsimp [η, quadBumpAux]
    rw [hmax]
    nlinarith
  have hpos_sub : (0 : ℝ) < ∫ t in Icc (3 / 2 : ℝ) (5 / 2), η (t - 2) := by
    have h1 : (∫ _ in Icc (3 / 2 : ℝ) (5 / 2), (9 / 16 : ℝ)) ≤
        ∫ t in Icc (3 / 2 : ℝ) (5 / 2), η (t - 2) := by
      refine setIntegral_mono_on (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
        (hη_int.mono_set hsub_Icc) measurableSet_Icc hge_Icc
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul] at h1
    linarith
  exact hpos_sub.trans_le (setIntegral_mono_set hη_int
    (Filter.Eventually.of_forall fun t => hη_nonneg (t - 2))
    (Filter.Eventually.of_forall hsub_Icc))

/-! ### Public Rankine–Hugoniot characterization -/

/-- **Rankine–Hugoniot characterization of piecewise-constant integral solutions**
(Evans, *Partial Differential Equations*, 2nd ed., §3.4.1, equations (10)–(12), printed
pp. 138–140).

Suppose `g : ℝ → ℝ` equals `u_l` for `x < x₀` and `u_r` for `x > x₀`, and `u : ℝ → ℝ → ℝ` equals
`u_l` for `x < x₀ + σ t` and `u_r` for `x > x₀ + σ t` whenever `t > 0`. Then `u` is an integral
solution of `u_t + F(u)_x = 0`, `u(·, 0) = g` (`IsIntegralSolution F g u`) if and only if the
Rankine–Hugoniot jump condition `F u_l - F u_r = σ * (u_l - u_r)` holds.

Because the shock line `x = x₀ + σ t` in `ℝ × (0, ∞)` and the point `{x₀}` in `ℝ` have Lebesgue
measure zero, the equivalence holds regardless of the values assigned to `u` along the line or to
`g` at `x₀`. -/
theorem isIntegralSolution_piecewiseConst_iff {F g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {u_l u_r x₀ σ : ℝ}
    (hg_l : ∀ x : ℝ, x < x₀ → g x = u_l)
    (hg_r : ∀ x : ℝ, x₀ < x → g x = u_r)
    (hu_l : ∀ x t : ℝ, 0 < t → x < x₀ + σ * t → u x t = u_l)
    (hu_r : ∀ x t : ℝ, 0 < t → x₀ + σ * t < x → u x t = u_r) :
    IsIntegralSolution F g u ↔ F u_l - F u_r = σ * (u_l - u_r) := by
  have hu_ae := ae_eq_piecewiseConstWave hu_l hu_r
  have hg_ae := ae_eq_piecewiseConstInit hg_l hg_r
  have hu_mem : MemLp (fun p : ℝ × ℝ => u p.1 p.2) ⊤ (volume.restrict {p : ℝ × ℝ | 0 < p.2}) :=
    (memLp_congr_ae hu_ae.symm).mp (memLp_top_piecewiseConstWave u_l u_r x₀ σ)
  constructor
  · intro ⟨_, hsol⟩
    obtain ⟨v, hv_cd, hv_supp, hv_pos⟩ := exists_shockLine_test x₀ σ
    obtain ⟨_, _, _, hpair⟩ := piecewiseConst_pairing_eq F u_l u_r x₀ σ hv_cd hv_supp
    obtain ⟨_, _, hzero⟩ := hsol v hv_cd hv_supp
    have hst_congr :
        (∫ p in {p : ℝ × ℝ | 0 < p.2},
          (u p.1 p.2 * deriv (fun s => v (p.1, s)) p.2 +
            F (u p.1 p.2) * deriv (fun y => v (y, p.2)) p.1)) =
        ∫ p in {p : ℝ × ℝ | 0 < p.2},
          ((if p.1 < x₀ + σ * p.2 then u_l else u_r) * deriv (fun s => v (p.1, s)) p.2 +
            F (if p.1 < x₀ + σ * p.2 then u_l else u_r) * deriv (fun y => v (y, p.2)) p.1) := by
      refine integral_congr_ae (hu_ae.mono fun p hp => ?_)
      dsimp only at hp ⊢
      rw [hp]
    have hinit_congr :
        (∫ x : ℝ, g x * v (x, 0)) =
        ∫ x : ℝ, (if x < x₀ then u_l else u_r) * v (x, 0) := by
      refine integral_congr_ae (hg_ae.mono fun x hx => ?_)
      dsimp only at hx ⊢
      rw [hx]
    rw [← hst_congr, ← hinit_congr, hzero] at hpair
    have hmul_zero :
        ((F u_l - F u_r) - σ * (u_l - u_r)) * ∫ t in Ioi (0 : ℝ), v (x₀ + σ * t, t) = 0 :=
      hpair.symm
    rcases mul_eq_zero.mp hmul_zero with hdiff | hint0
    · exact sub_eq_zero.mp hdiff
    · linarith
  · intro hrh
    refine ⟨hu_mem, fun v hv_cd hv_supp => ?_⟩
    obtain ⟨hint_st₀, hint_init₀, _, hpair⟩ :=
      piecewiseConst_pairing_eq F u_l u_r x₀ σ hv_cd hv_supp
    let μ_pos := volume.restrict {p : ℝ × ℝ | 0 < p.2}
    have hst_ae :
        (fun p : ℝ × ℝ =>
          (if p.1 < x₀ + σ * p.2 then u_l else u_r) * deriv (fun s => v (p.1, s)) p.2 +
            F (if p.1 < x₀ + σ * p.2 then u_l else u_r) * deriv (fun y => v (y, p.2)) p.1)
          =ᵐ[μ_pos]
        fun p : ℝ × ℝ =>
          u p.1 p.2 * deriv (fun s => v (p.1, s)) p.2 +
            F (u p.1 p.2) * deriv (fun y => v (y, p.2)) p.1 := by
      refine hu_ae.symm.mono fun p hp => ?_
      dsimp only at hp ⊢
      rw [hp]
    have hinit_ae :
        (fun x : ℝ => (if x < x₀ then u_l else u_r) * v (x, 0)) =ᵐ[volume]
        fun x : ℝ => g x * v (x, 0) := by
      refine hg_ae.symm.mono fun x hx => ?_
      dsimp only at hx ⊢
      rw [hx]
    refine ⟨hint_st₀.congr hst_ae, hint_init₀.congr hinit_ae, ?_⟩
    rw [← integral_congr_ae hst_ae, ← integral_congr_ae hinit_ae, hpair, hrh, sub_self, zero_mul]

end PDEBase.Hyperbolic
