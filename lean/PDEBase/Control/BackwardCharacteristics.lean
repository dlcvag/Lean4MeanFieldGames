/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.LaxOleinikSemigroup
import PDEBase.Control.MinimizerRegularity
import PDEBase.Control.WeakKAM

/-! # Lax–Oleinik Minimizers and Backward Characteristics

This file formalizes two variational consequences of `IsPeriodicTonelli L θ`:

1. **`exists_laxOleinikSemigroup_minimizer`** (Tran, *Hamilton–Jacobi Equations: Theory and
   Applications*, `chapter-weakkam.tex`, lines 171–174): for Lipschitz `ℤⁿ`-periodic initial data
   `u₀`, `t > 0`, and `x ∈ ℝⁿ`, the infimum defining `laxOleinikSemigroup L t u₀ x` over
   `CauchyAdmissible L x t` (`L¹` velocities with integrable Lagrangian along `path x t ω`, per
   finding `TRAN-DEF-2-22-AC`) is attained by an optimal velocity `ω` whose path is `C¹` (in fact
   `C²`) on `[0, t]` with `ω = (path x t ω)'` a.e. on `(0, t]`.
2. **`exists_backward_characteristic`** (Theorem 6.11, `chapter-convextorus.tex`, lines 645–697,
   label `thm: backward characteristics E-p`): for `p ∈ ℝⁿ`, continuous `ℤⁿ`-periodic `v` solving
   `hamOfTonelli L y (p + Dv) = c` (so `c = effectiveHamiltonian _ p` by `isCellConstant_unique`),
   and `x ∈ ℝⁿ`, there exists `ξ ∈ C¹((-∞, 0]; ℝⁿ)` with `ξ 0 = x` calibrating `v + ⟨p, ·⟩` along
   `ξ` backwards forever.

To bridge the book's regularity claim at integer times (`chapter-convextorus.tex`, line 687: "It
is clear that `ξ` is `C¹`"), we prove that concatenating two consecutive unit-time minimizers gives
an `IsActionMinimizer` on `[0, 2]`, so `minimizer_regularity` makes `ξ` `C²` across every integer
junction `-k`. In the book's integral identity (`chapter-convextorus.tex`, line 690),
`L(ξ(r), ξ'(r))` on `[s, 1]` means `L(η(r), η'(r))` on `[s, 1]` (equivalently `ξ` on
`[-k + s, -k + 1]`).

## Main declarations

* `PDEBase.Control.exists_laxOleinikSemigroup_minimizer`: attainment and `C¹` regularity for
  `laxOleinikSemigroup L t u₀ x` in the `CauchyAdmissible` class.
* `PDEBase.Control.exists_backward_characteristic`: Theorem 6.11 (existence of global backward
  calibrating `C¹` characteristics). -/

open MeasureTheory Set Filter Topology Metric intervalIntegral

open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.Control

private lemma path_eq_forward_of_end {n : ℕ}
    {x₀ x : EuclideanSpace ℝ (Fin n)} {t r : ℝ}
    {ω : ℝ → EuclideanSpace ℝ (Fin n)}
    (ht : 0 ≤ t) (hω : IntervalIntegrable ω volume 0 t)
    (hend : path x₀ 0 ω t = x) (hr : r ∈ Set.Icc 0 t) :
    path x t ω r = path x₀ 0 ω r := by
  have hr0 : IntervalIntegrable ω volume 0 r :=
    hω.mono_set (by
      rw [Set.uIcc_of_le hr.1, Set.uIcc_of_le ht]
      exact Set.Icc_subset_Icc le_rfl hr.2)
  have hrt : IntervalIntegrable ω volume r t :=
    hω.mono_set (by
      rw [Set.uIcc_of_le hr.2, Set.uIcc_of_le ht]
      exact Set.Icc_subset_Icc hr.1 le_rfl)
  have hadd : (∫ σ in (0 : ℝ)..r, ω σ) + ∫ σ in r..t, ω σ = ∫ σ in (0 : ℝ)..t, ω σ :=
    intervalIntegral.integral_add_adjacent_intervals hr0 hrt
  have htr : ∫ σ in t..r, ω σ = -(∫ σ in r..t, ω σ) := intervalIntegral.integral_symm r t
  unfold path at hend ⊢
  rw [← hend, ← hadd, htr]
  abel

private lemma cauchyAdmissible_of_admissible {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {t : ℝ} (ht : 0 ≤ t)
    {x₀ x : EuclideanSpace ℝ (Fin n)} {ω : ℝ → EuclideanSpace ℝ (Fin n)}
    (hω : Admissible 2 t 0 ω) (hend : path x₀ 0 ω t = x) :
    CauchyAdmissible L x t ω := by
  have hω_int : IntervalIntegrable ω volume 0 t :=
    admissible_intervalIntegrable (by norm_num) ht hω
  refine ⟨hω_int, ?_⟩
  have hcont : ContinuousOn (path x₀ 0 ω) (Set.Icc 0 t) :=
    continuousOn_path_Icc (by norm_num) ht hω x₀
  have hL_int : IntervalIntegrable (fun r => L (path x₀ 0 ω r) (ω r)) volume 0 t :=
    intervalIntegrable_lag hL ht hω hcont
  refine hL_int.congr fun r hr => ?_
  rw [Set.uIoc_of_le ht] at hr
  rw [path_eq_forward_of_end ht hω_int hend ⟨hr.1.le, hr.2⟩]

private lemma admissible_of_cauchyAdmissible {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t)
    {ω : ℝ → EuclideanSpace ℝ (Fin n)} (hω : CauchyAdmissible L x t ω) :
    Admissible 2 t 0 ω := by
  unfold Admissible
  have htwo : ENNReal.ofReal 2 = (2 : ENNReal) := by norm_num
  rw [htwo]
  have hω_ioc : IntegrableOn ω (Set.Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 hω.1
  rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hω_ioc.aestronglyMeasurable]
  obtain ⟨K, _, hK⟩ := hL.quadratic_bounds
  have hθ := hL.theta_pos
  have hL_ioc : IntegrableOn (fun r => L (path x t ω r) (ω r)) (Set.Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 hω.2
  have hdom : IntegrableOn (fun r => (4 / θ) * (L (path x t ω r) (ω r) + K))
      (Set.Ioc 0 t) volume :=
    (hL_ioc.add (integrableOn_const (by simp))).const_mul (4 / θ)
  refine Integrable.mono' hdom (hω_ioc.aestronglyMeasurable.norm.pow 2) ?_
  refine Filter.Eventually.of_forall fun r => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hquad := (hK (path x t ω r) (ω r)).1
  have hcancel : (4 / θ) * (θ / 4 * ‖ω r‖ ^ 2) = ‖ω r‖ ^ 2 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : θ / 4 * ‖ω r‖ ^ 2 ≤
    L (path x t ω r) (ω r) + K) (by positivity : 0 ≤ 4 / θ)]

private lemma cauchyAction_eq_lagAction_add {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t)
    {ω : ℝ → EuclideanSpace ℝ (Fin n)} (hω : IntervalIntegrable ω volume 0 t)
    (hend : path x₀ 0 ω t = x) :
    cauchyAction L u₀ x t ω = lagAction L t x₀ ω + u₀ x₀ := by
  unfold cauchyAction lagAction
  have h0 : path x t ω 0 = x₀ := by
    rw [path_eq_forward_of_end ht hω hend ⟨le_rfl, ht⟩]
    simp [path]
  have hint : (∫ r in (0 : ℝ)..t, L (path x t ω r) (ω r)) =
      ∫ r in (0 : ℝ)..t, L (path x₀ 0 ω r) (ω r) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le ht] at hr
    rw [path_eq_forward_of_end ht hω hend hr]
  rw [h0, hint]

/-- **Existence and `C¹` regularity of a Lax–Oleinik minimizer** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter-weakkam.tex`, lines 171–174): under
`IsPeriodicTonelli L θ`, for Lipschitz `ℤⁿ`-periodic `u₀`, `t > 0`, and `x ∈ ℝⁿ`, the infimum
defining `laxOleinikSemigroup L t u₀ x` over `CauchyAdmissible L x t` (the `L¹` / AC class of
finding `TRAN-DEF-2-22-AC`) is attained by a velocity `ω` whose path `path x t ω` is `C¹` on
`[0, t]` with `ω = derivWithin (path x t ω) (Set.Icc 0 t)` a.e. on `(0, t]`. -/
theorem exists_laxOleinikSemigroup_minimizer {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {K₀ : NNReal}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_lip : LipschitzWith K₀ u₀) (hu₀_per : AnalysisBase.Domains.IsPeriodic u₀)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
      CauchyAdmissible L x t ω ∧
      laxOleinikSemigroup L t u₀ x = cauchyAction L u₀ x t ω ∧
      ContDiffOn ℝ 1 (path x t ω) (Set.Icc 0 t) ∧
      ∀ᵐ r ∂MeasureTheory.volume.restrict (Set.Ioc 0 t),
        ω r = derivWithin (path x t ω) (Set.Icc 0 t) r := by
  obtain ⟨x₀, ω, _, hω, hend, hopt, hγ_c2, hω_ae, _⟩ :=
    exists_minimizer_initialCost_regularity hL ht x hu₀_lip hu₀_per
  have hcadm := cauchyAdmissible_of_admissible hL ht.le hω hend
  obtain ⟨Klb, _, hKlb⟩ := hL.lower_bound
  obtain ⟨M₀, hM₀⟩ := exists_bound_of_periodic hu₀_lip.continuous hu₀_per
  have hu₀_lb : ∀ z, -M₀ ≤ u₀ z := fun z => by
    have hz := hM₀ z
    rw [Real.norm_eq_abs] at hz
    linarith [(abs_le.mp hz).1]
  have hle : laxOleinikSemigroup L t u₀ x ≤ cauchyAction L u₀ x t ω :=
    cauchyValue_le_action hKlb hu₀_lb ht.le hcadm
  have hge : cauchyAction L u₀ x t ω ≤ laxOleinikSemigroup L t u₀ x := by
    change cauchyAction L u₀ x t ω ≤ cauchyValue L u₀ x t
    have hne : {r : ℝ | ∃ ω' : ℝ → EuclideanSpace ℝ (Fin n),
        CauchyAdmissible L x t ω' ∧ r = cauchyAction L u₀ x t ω'}.Nonempty :=
      ⟨_, 0, cauchyAdmissible_zero L x t, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨ω', hω', rfl⟩
    let x₀' := path x t ω' 0
    have hend' : path x₀' 0 ω' t = x := by
      dsimp only [x₀', path]
      rw [intervalIntegral.integral_symm 0 t]
      abel
    have hω'_adm := admissible_of_cauchyAdmissible hL ht.le hω'
    have hmin := hopt x₀' ω' hω'_adm hend'
    rw [cauchyAction_eq_lagAction_add ht.le hcadm.1 hend,
      cauchyAction_eq_lagAction_add ht.le hω'.1 hend']
    exact hmin
  have hcd1 : ContDiffOn ℝ 1 (path x t ω) (Set.Icc 0 t) := by
    refine (hγ_c2.of_le (by norm_num)).congr fun r hr => ?_
    exact path_eq_forward_of_end ht.le hcadm.1 hend hr
  have hae : ∀ᵐ r ∂volume.restrict (Set.Ioc 0 t),
      ω r = derivWithin (path x t ω) (Set.Icc 0 t) r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hω_ae] with r hr hωr
    rw [hωr]
    exact (derivWithin_congr
      (fun s hs => path_eq_forward_of_end ht.le hcadm.1 hend hs)
      (path_eq_forward_of_end ht.le hcadm.1 hend ⟨hr.1.le, hr.2⟩)).symm
  exact ⟨ω, hcadm, le_antisymm hle hge, hcd1, hae⟩

/-! ### Backward characteristics (Theorem 6.11) -/

private lemma isPeriodicTonelli_sub_inner {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (p : EuclideanSpace ℝ (Fin n)) :
    IsPeriodicTonelli (fun y w => L y w - inner ℝ p w) θ := by
  let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p
  have hfd_sub : ∀ y u : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fun w => L y w - inner ℝ p w) u = fderiv ℝ (L y) u - ℓ := by
    intro y u
    have hdiffL : DifferentiableAt ℝ (L y) u := (hL.contDiff_right y).differentiable (by norm_num) u
    have heq : (fun w => L y w - inner ℝ p w) = fun w => L y w - ℓ w := rfl
    rw [heq]
    exact (hdiffL.hasFDerivAt.sub ℓ.hasFDerivAt).fderiv
  have hhess : ∀ y v : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fderiv ℝ (fun w => L y w - inner ℝ p w)) v = fderiv ℝ (fderiv ℝ (L y)) v := by
    intro y v
    have hfn : fderiv ℝ (fun w => L y w - inner ℝ p w) = fun u => fderiv ℝ (L y) u - ℓ :=
      funext (hfd_sub y)
    rw [hfn, fderiv_sub_const]
  refine ⟨hL.theta_pos, fun v k y => ?_, ?_, fun y v w => ?_, fun y v w => ?_⟩
  · change (fun z => L z v) (y + WithLp.toLp 2 fun i => (k i : ℝ)) - inner ℝ p v =
      L y v - inner ℝ p v
    rw [hL.periodic v k y]
  · let ℓ₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      ℓ.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    have hun : Function.uncurry (fun y w => L y w - inner ℝ p w) =
        fun q => Function.uncurry L q - ℓ₂ q := rfl
    rw [hun]
    exact hL.contDiff.sub (ℓ₂.contDiff.of_le le_top)
  · rw [hhess y v]
    exact hL.hess_lower y v w
  · rw [hhess y v]
    exact hL.hess_upper y v w

private lemma hamOfTonelli_sub_inner {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (p y q : EuclideanSpace ℝ (Fin n)) :
    hamOfTonelli (fun z w => L z w - inner ℝ p w) y q = hamOfTonelli L y (p + q) := by
  have hLp := isPeriodicTonelli_sub_inner hL p
  rw [hamOfTonelli_eq_iSup hLp y q, hamOfTonelli_eq_iSup hL y (p + q)]
  refine iSup_congr fun v => ?_
  rw [inner_add_left]
  ring

private lemma admissible_concat_two {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {x₁ x₀ : EuclideanSpace ℝ (Fin n)} {ω₁ ω₀ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hω₁ : CauchyAdmissible L x₁ 1 ω₁) (hω₀ : CauchyAdmissible L x₀ 1 ω₀) :
    Admissible 2 2 0 (fun r => if r ≤ 1 then ω₁ r else ω₀ (r - 1)) := by
  let ω₂ : ℝ → EuclideanSpace ℝ (Fin n) := fun r => if r ≤ 1 then ω₁ r else ω₀ (r - 1)
  have hadm₁ := admissible_of_cauchyAdmissible hL zero_le_one hω₁
  have hadm₀ := admissible_of_cauchyAdmissible hL zero_le_one hω₀
  have h₁_int : IntegrableOn ω₁ (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hω₁.1
  have h₀_shift : IntervalIntegrable (fun r => ω₀ (r - 1)) volume 1 2 := by
    have h := hω₀.1.comp_sub_right 1
    simpa only [zero_add, one_add_one_eq_two] using h
  have h₀_int : IntegrableOn (fun r => ω₀ (r - 1)) (Set.Ioc 1 2) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le one_le_two).1 h₀_shift
  have hae_meas : AEStronglyMeasurable ω₂ (volume.restrict (Set.Ioc 0 2)) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one one_le_two, aestronglyMeasurable_union_iff]
    refine ⟨?_, ?_⟩
    · refine h₁_int.aestronglyMeasurable.congr ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_
      simp [ω₂, hr.2]
    · refine h₀_int.aestronglyMeasurable.congr ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_
      simp [ω₂, not_le.mpr hr.1]
  have hsq₁ : IntegrableOn (fun r => ‖ω₁ r‖ ^ 2) (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegrable_sq zero_le_one hadm₁)
  have hsq₀_shift : IntervalIntegrable (fun r => ‖ω₀ (r - 1)‖ ^ 2) volume 1 2 := by
    have h := (intervalIntegrable_sq zero_le_one hadm₀).comp_sub_right 1
    simpa only [zero_add, one_add_one_eq_two] using h
  have hsq₀ : IntegrableOn (fun r => ‖ω₀ (r - 1)‖ ^ 2) (Set.Ioc 1 2) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le one_le_two).1 hsq₀_shift
  have hsq₂ : Integrable (fun r => ‖ω₂ r‖ ^ 2) (volume.restrict (Set.Ioc 0 2)) := by
    change IntegrableOn (fun r => ‖ω₂ r‖ ^ 2) (Set.Ioc 0 2) volume
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one one_le_two, integrableOn_union]
    refine ⟨?_, ?_⟩
    · refine hsq₁.congr_fun (fun r hr => ?_) measurableSet_Ioc
      simp [ω₂, hr.2]
    · refine hsq₀.congr_fun (fun r hr => ?_) measurableSet_Ioc
      simp [ω₂, not_le.mpr hr.1]
  unfold Admissible
  rw [show ENNReal.ofReal 2 = (2 : ENNReal) by norm_num,
    MeasureTheory.memLp_two_iff_integrable_sq_norm hae_meas]
  exact hsq₂

private lemma piece_action_eq {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (Klb : ℝ) (hKlb : ∀ z u, -Klb ≤ L z u) (Mv : ℝ) (hMv : ∀ z, -Mv ≤ v z)
    (hWK : ∀ t ≥ 0, ∀ z : EuclideanSpace ℝ (Fin n), laxOleinikSemigroup L t v z + c * t = v z)
    {z : EuclideanSpace ℝ (Fin n)} {ω : ℝ → EuclideanSpace ℝ (Fin n)}
    (hω_adm : CauchyAdmissible L z 1 ω)
    (hω_min : laxOleinikSemigroup L 1 v z = cauchyAction L v z 1 ω)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    v (path z 1 ω s) - c * s =
      (∫ r in (0 : ℝ)..s, L (path z 1 ω r) (ω r)) + v (path z 1 ω 0) := by
  obtain ⟨hω_0s, hsplit⟩ := cauchyAction_split hs.1 hs.2 hω_adm
  have hle_s : laxOleinikSemigroup L s v (path z 1 ω s) ≤
      cauchyAction L v (path z 1 ω s) s ω :=
    cauchyValue_le_action hKlb hMv hs.1 hω_0s
  have hge_s : cauchyAction L v (path z 1 ω s) s ω ≤
      laxOleinikSemigroup L s v (path z 1 ω s) := by
    have hdpp := cauchyValue_dpp hKlb hMv z hs.1 hs.2
    let S_rhs : Set ℝ := {r : ℝ | ∃ ω' : ℝ → EuclideanSpace ℝ (Fin n),
      CauchyAdmissible L z 1 ω' ∧
      r = (∫ τ in s..1, L (path z 1 ω' τ) (ω' τ)) + cauchyValue L v (path z 1 ω' s) s}
    have hbdd : BddBelow S_rhs := by
      refine ⟨-Klb * 1 + -Mv, ?_⟩
      rintro _ ⟨ω', hω', rfl⟩
      have hL_s1 : IntervalIntegrable (fun τ => L (path z 1 ω' τ) (ω' τ)) volume s 1 :=
        hω'.2.mono_set (by
          rw [Set.uIcc_of_le hs.2, Set.uIcc_of_le zero_le_one]
          exact Set.Icc_subset_Icc hs.1 le_rfl)
      have h1 : -Klb * (1 - s) ≤ ∫ τ in s..1, L (path z 1 ω' τ) (ω' τ) := by
        have h := intervalIntegral.integral_mono_on hs.2 intervalIntegrable_const hL_s1
          fun τ _ => hKlb (path z 1 ω' τ) (ω' τ)
        simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
      have hne_s : {r : ℝ | ∃ ω₁ : ℝ → EuclideanSpace ℝ (Fin n),
          CauchyAdmissible L (path z 1 ω' s) s ω₁ ∧
          r = cauchyAction L v (path z 1 ω' s) s ω₁}.Nonempty :=
        ⟨_, 0, cauchyAdmissible_zero L (path z 1 ω' s) s, rfl⟩
      have h2 : -Klb * s + -Mv ≤ cauchyValue L v (path z 1 ω' s) s := by
        refine le_csInf hne_s ?_
        rintro _ ⟨ω₁, hω₁, rfl⟩
        unfold cauchyAction
        have h1' : -Klb * s ≤
            ∫ τ in (0 : ℝ)..s, L (path (path z 1 ω' s) s ω₁ τ) (ω₁ τ) := by
          have h := intervalIntegral.integral_mono_on hs.1 intervalIntegrable_const hω₁.2
            fun τ _ => hKlb (path (path z 1 ω' s) s ω₁ τ) (ω₁ τ)
          simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
        linarith [hMv (path (path z 1 ω' s) s ω₁ 0)]
      linarith
    have hc : cauchyValue L v z 1 ≤
        (∫ τ in s..1, L (path z 1 ω τ) (ω τ)) + cauchyValue L v (path z 1 ω s) s := by
      rw [hdpp]
      exact csInf_le hbdd ⟨ω, hω_adm, rfl⟩
    change cauchyValue L v z 1 ≤
      (∫ τ in s..1, L (path z 1 ω τ) (ω τ)) + laxOleinikSemigroup L s v (path z 1 ω s) at hc
    change cauchyValue L v z 1 = cauchyAction L v z 1 ω at hω_min
    linarith
  have heq : laxOleinikSemigroup L s v (path z 1 ω s) = cauchyAction L v (path z 1 ω s) s ω :=
    le_antisymm hle_s hge_s
  rw [show laxOleinikSemigroup L s v (path z 1 ω s) = v (path z 1 ω s) - c * s by
    linarith [hWK s hs.1 (path z 1 ω s)]] at heq
  unfold cauchyAction at heq
  have hpath0 : path (path z 1 ω s) s ω 0 = path z 1 ω 0 := by
    have hω_0s' : IntervalIntegrable ω volume 0 s :=
      hω_adm.1.mono_set (by
        rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc le_rfl hs.2)
    have hω_s1 : IntervalIntegrable ω volume s 1 :=
      hω_adm.1.mono_set (by
        rw [Set.uIcc_of_le hs.2, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc hs.1 le_rfl)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hω_0s' hω_s1
    unfold path
    rw [add_assoc, intervalIntegral.integral_symm s 1, intervalIntegral.integral_symm 0 s,
      intervalIntegral.integral_symm 0 1, ← hadd]
    abel
  have hint_eq : (∫ r in (0 : ℝ)..s, L (path (path z 1 ω s) s ω r) (ω r)) =
      ∫ r in (0 : ℝ)..s, L (path z 1 ω r) (ω r) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hs.1] at hr
    have hω_0r : IntervalIntegrable ω volume 0 r :=
      hω_adm.1.mono_set (by
        rw [Set.uIcc_of_le hr.1, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc le_rfl (hr.2.trans hs.2))
    have hω_rs : IntervalIntegrable ω volume r s :=
      hω_adm.1.mono_set (by
        rw [Set.uIcc_of_le hr.2, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc hr.1 hs.2)
    have hω_s1 : IntervalIntegrable ω volume s 1 :=
      hω_adm.1.mono_set (by
        rw [Set.uIcc_of_le hs.2, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc hs.1 le_rfl)
    have hr1 := intervalIntegral.integral_add_adjacent_intervals hω_rs hω_s1
    have hpeq : path (path z 1 ω s) s ω r = path z 1 ω r := by
      unfold path
      rw [add_assoc, intervalIntegral.integral_symm r s, intervalIntegral.integral_symm s 1,
        intervalIntegral.integral_symm r 1, ← hr1]
      abel
    rw [hpeq]
  rw [hpath0, hint_eq] at heq
  exact heq

private lemma exists_backward_characteristic_zero {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v)
    (hv : PDEBase.HamiltonJacobi.IsCellSolution (hamOfTonelli L) 0 c v)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), ξ 0 = x ∧ ContDiffOn ℝ 1 ξ (Set.Iic 0) ∧
      ∀ t₂ t₁ : ℝ, t₂ < t₁ → t₁ ≤ 0 →
        v (ξ t₁) - v (ξ t₂) = ∫ t in t₂..t₁, (L (ξ t) (derivWithin ξ (Set.Iic 0) t) + c) := by
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  obtain ⟨Kv, hv_lip⟩ := hH.exists_lipschitz_of_subsolution 0 c hv_cont hv.1
  have hWK := laxOleinikSemigroup_of_isCellSolution hL hv_cont hv_per hv
  obtain ⟨Klb, _, hKlb⟩ := hL.lower_bound
  obtain ⟨Mv, hMv⟩ := exists_bound_of_periodic hv_cont hv_per
  have hMv_lb : ∀ z, -Mv ≤ v z := fun z => by
    have hz := hMv z
    rw [Real.norm_eq_abs] at hz
    linarith [(abs_le.mp hz).1]
  choose ω_of hω_of using fun z : EuclideanSpace ℝ (Fin n) =>
    exists_laxOleinikSemigroup_minimizer hL hv_lip hv_per zero_lt_one z
  let pt : ℕ → EuclideanSpace ℝ (Fin n) := Nat.rec x fun _ y => path y 1 (ω_of y) 0
  let piece : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun k s => path (pt k) 1 (ω_of (pt k)) s
  have hpiece1 : ∀ k, piece k 1 = pt k := fun k => by simp [piece, path]
  have hpiece0 : ∀ k, piece k 0 = pt (k + 1) := fun k => rfl
  let ξ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t => piece (Nat.floor (-t)) (t + (Nat.floor (-t) : ℝ) + 1)
  have hξ_piece : ∀ (k : ℕ) {t : ℝ}, t ∈ Set.Icc (-(k + 1 : ℝ)) (-(k : ℝ)) →
      ξ t = piece k (t + (k : ℝ) + 1) := by
    intro k t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · have hfl : Nat.floor (-(-(k + 1 : ℝ))) = k + 1 := by
        rw [neg_neg, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
      dsimp only [ξ]
      rw [hfl]
      have harg1 : -(k + 1 : ℝ) + ((k + 1 : ℕ) : ℝ) + 1 = 1 := by push_cast; ring
      have harg0 : -(k + 1 : ℝ) + (k : ℝ) + 1 = 0 := by ring
      rw [harg1, harg0]
      simp only [hpiece1, hpiece0]
    · have hfl : Nat.floor (-t) = k :=
        (Nat.floor_eq_iff (by linarith [ht.2])).mpr ⟨by linarith [ht.2], by linarith⟩
      dsimp only [ξ]
      rw [hfl]
  have hξ_zero : ξ 0 = x := by
    have hmem : (0 : ℝ) ∈ Set.Icc (-((0 : ℕ) + 1 : ℝ)) (-((0 : ℕ) : ℝ)) := by norm_num
    have h0 := hξ_piece 0 hmem
    rw [h0]
    simp only [Nat.cast_zero, zero_add]
    exact hpiece1 0
  have hξ_c1_two : ∀ k : ℕ, ContDiffOn ℝ 1 ξ (Set.Icc (-(k + 2 : ℝ)) (-(k : ℝ))) := by
    intro k
    let ω₁ := ω_of (pt (k + 1))
    let ω₀ := ω_of (pt k)
    let x₀ := pt (k + 2)
    let ω₂ : ℝ → EuclideanSpace ℝ (Fin n) := fun r => if r ≤ 1 then ω₁ r else ω₀ (r - 1)
    have hω₁ := hω_of (pt (k + 1))
    have hω₀ := hω_of (pt k)
    have hω₂_adm := admissible_concat_two hL hω₁.1 hω₀.1
    have hω₁_end : path x₀ 0 ω₁ 1 = pt (k + 1) := by
      dsimp only [x₀, path]
      change (pt (k + 1) + ∫ σ in (1 : ℝ)..0, ω₁ σ) + ∫ σ in (0 : ℝ)..1, ω₁ σ = pt (k + 1)
      rw [intervalIntegral.integral_symm 0 1]
      abel
    have hω₀_end : path (pt (k + 1)) 0 ω₀ 1 = pt k := by
      dsimp only [path]
      change (pt k + ∫ σ in (1 : ℝ)..0, ω₀ σ) + ∫ σ in (0 : ℝ)..1, ω₀ σ = pt k
      rw [intervalIntegral.integral_symm 0 1]
      abel
    have hω₂_path : ∀ r ∈ Set.Icc (0 : ℝ) 2, path x₀ 0 ω₂ r = ξ (r - (k + 2 : ℝ)) := by
      intro r hr
      rcases le_or_gt r 1 with hr1 | hr1
      · have hint : (∫ σ in (0 : ℝ)..r, ω₂ σ) = ∫ σ in (0 : ℝ)..r, ω₁ σ := by
          refine intervalIntegral.integral_congr fun σ hσ => ?_
          rw [Set.uIcc_of_le hr.1] at hσ
          simp [ω₂, hσ.2.trans hr1]
        have hp : path x₀ 0 ω₂ r = piece (k + 1) r := by
          change x₀ + ∫ σ in (0 : ℝ)..r, ω₂ σ = path (pt (k + 1)) 1 ω₁ r
          rw [hint]
          exact (path_eq_forward_of_end zero_le_one hω₁.1.1 hω₁_end ⟨hr.1, hr1⟩).symm
        have hmem : r - (k + 2 : ℝ) ∈
            Set.Icc (-((k + 1 : ℕ) + 1 : ℝ)) (-((k + 1 : ℕ) : ℝ)) := by
          push_cast
          exact ⟨by linarith [hr.1], by linarith⟩
        rw [hp, hξ_piece (k + 1) hmem]
        have harg : r - (k + 2 : ℝ) + ((k + 1 : ℕ) : ℝ) + 1 = r := by push_cast; ring
        rw [harg]
      · have hω₂_int := admissible_intervalIntegrable (by norm_num) (by norm_num) hω₂_adm
        have h01 : IntervalIntegrable ω₂ volume 0 1 :=
          hω₂_int.mono_set (by
            rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num)]
            exact Set.Icc_subset_Icc le_rfl (by norm_num))
        have h1r : IntervalIntegrable ω₂ volume 1 r :=
          hω₂_int.mono_set (by
            rw [Set.uIcc_of_le hr1.le, Set.uIcc_of_le (by norm_num)]
            exact Set.Icc_subset_Icc zero_le_one hr.2)
        have h01_eq : (∫ σ in (0 : ℝ)..1, ω₂ σ) = ∫ σ in (0 : ℝ)..1, ω₁ σ := by
          refine intervalIntegral.integral_congr fun σ hσ => ?_
          rw [Set.uIcc_of_le zero_le_one] at hσ
          simp [ω₂, hσ.2]
        have h1r_eq : (∫ σ in (1 : ℝ)..r, ω₂ σ) = ∫ u in (0 : ℝ)..(r - 1), ω₀ u := by
          have hae : ∀ᵐ σ ∂volume, σ ∈ Set.uIoc 1 r → ω₂ σ = ω₀ (σ - 1) := by
            filter_upwards with σ hσ
            rw [Set.uIoc_of_le hr1.le] at hσ
            simp [ω₂, not_le.mpr hσ.1]
          rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_comp_sub_right]
          simp
        have hp : path x₀ 0 ω₂ r = piece k (r - 1) := by
          unfold path
          rw [← intervalIntegral.integral_add_adjacent_intervals h01 h1r, h01_eq, h1r_eq,
            ← add_assoc, show x₀ + ∫ σ in (0 : ℝ)..1, ω₁ σ = pt (k + 1) from hω₁_end]
          exact (path_eq_forward_of_end zero_le_one hω₀.1.1 hω₀_end
            ⟨by linarith, by linarith [hr.2]⟩).symm
        have hmem : r - (k + 2 : ℝ) ∈ Set.Icc (-(k + 1 : ℝ)) (-(k : ℝ)) :=
          ⟨by linarith, by linarith [hr.2]⟩
        rw [hp, hξ_piece k hmem]
        congr 1
        ring
    have hω₂_end : path x₀ 0 ω₂ 2 = pt k := by
      have h := hω₂_path 2 ⟨by norm_num, le_rfl⟩
      have hmem : 2 - (k + 2 : ℝ) ∈ Set.Icc (-(k + 1 : ℝ)) (-(k : ℝ)) :=
        ⟨by linarith, by linarith⟩
      rw [h, hξ_piece k hmem, show 2 - (k + 2 : ℝ) + (k : ℝ) + 1 = 1 by ring, hpiece1]
    have hact₁ : (∫ r in (0 : ℝ)..1, L (piece (k + 1) r) (ω₁ r)) =
        v (pt (k + 1)) - v (pt (k + 2)) - c := by
      have hm := hω₁.2.1
      rw [show laxOleinikSemigroup L 1 v (pt (k + 1)) = v (pt (k + 1)) - c from by
        linarith [hWK 1 zero_le_one (pt (k + 1))]] at hm
      unfold cauchyAction at hm
      have hp0 : path (pt (k + 1)) 1 ω₁ 0 = pt (k + 2) := rfl
      rw [hp0] at hm
      linarith
    have hact₀ : (∫ r in (0 : ℝ)..1, L (piece k r) (ω₀ r)) =
        v (pt k) - v (pt (k + 1)) - c := by
      have hm := hω₀.2.1
      rw [show laxOleinikSemigroup L 1 v (pt k) = v (pt k) - c from by
        linarith [hWK 1 zero_le_one (pt k)]] at hm
      unfold cauchyAction at hm
      have hp0 : path (pt k) 1 ω₀ 0 = pt (k + 1) := rfl
      rw [hp0] at hm
      linarith
    have hω₂_act : lagAction L 2 x₀ ω₂ = v (pt k) - v x₀ - 2 * c := by
      unfold lagAction
      have hL2 := intervalIntegrable_lag hL (by norm_num) hω₂_adm
        (continuousOn_path_Icc (by norm_num) (by norm_num) hω₂_adm x₀)
      have h01 := hL2.mono_set (by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc le_rfl (by norm_num))
      have h12 := hL2.mono_set (by
        rw [Set.uIcc_of_le one_le_two, Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc zero_le_one le_rfl)
      rw [← intervalIntegral.integral_add_adjacent_intervals h01 h12]
      have hI₁ : (∫ r in (0 : ℝ)..1, L (path x₀ 0 ω₂ r) (ω₂ r)) =
          ∫ r in (0 : ℝ)..1, L (piece (k + 1) r) (ω₁ r) := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [Set.uIcc_of_le zero_le_one] at hr
        have hp := hω₂_path r ⟨hr.1, hr.2.trans one_le_two⟩
        have hmem : r - (k + 2 : ℝ) ∈
            Set.Icc (-((k + 1 : ℕ) + 1 : ℝ)) (-((k + 1 : ℕ) : ℝ)) := by
          push_cast; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
        rw [hp, hξ_piece (k + 1) hmem]
        have harg : r - (k + 2 : ℝ) + ((k + 1 : ℕ) : ℝ) + 1 = r := by push_cast; ring
        rw [harg]
        simp [ω₂, hr.2]
      have hI₀ : (∫ r in (1 : ℝ)..2, L (path x₀ 0 ω₂ r) (ω₂ r)) =
          ∫ u in (0 : ℝ)..1, L (piece k u) (ω₀ u) := by
        have hae : ∀ᵐ r ∂volume, r ∈ Set.uIoc 1 2 →
            L (path x₀ 0 ω₂ r) (ω₂ r) = L (piece k (r - 1)) (ω₀ (r - 1)) := by
          filter_upwards with r hr
          rw [Set.uIoc_of_le one_le_two] at hr
          have hp := hω₂_path r ⟨zero_le_one.trans hr.1.le, hr.2⟩
          have hmem : r - (k + 2 : ℝ) ∈ Set.Icc (-(k + 1 : ℝ)) (-(k : ℝ)) :=
            ⟨by linarith [hr.1], by linarith [hr.2]⟩
          rw [hp, hξ_piece k hmem]
          have harg : r - (k + 2 : ℝ) + (k : ℝ) + 1 = r - 1 := by ring
          rw [harg]
          simp [ω₂, not_le.mpr hr.1]
        rw [intervalIntegral.integral_congr_ae hae,
          intervalIntegral.integral_comp_sub_right (fun u => L (piece k u) (ω₀ u)) 1]
        rw [show (2 : ℝ) - 1 = 1 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num]
      rw [hI₁, hI₀, hact₁, hact₀]
      ring
    have hmin₂ : IsActionMinimizer L 2 x₀ ω₂ := by
      refine ⟨by norm_num, hω₂_adm,
        intervalIntegrable_lag hL (by norm_num) hω₂_adm
          (continuousOn_path_Icc (by norm_num) (by norm_num) hω₂_adm x₀),
        fun ω' hω' _ hend' => ?_⟩
      obtain ⟨m, hm⟩ := hend'
      have hve : v (path x₀ 0 ω' 2) = v (pt k) := by
        rw [hm, hω₂_end]
        exact hv_per m (pt k)
      have hcadm' := cauchyAdmissible_of_admissible (x₀ := x₀) hL (by norm_num) hω' rfl
      have hle' := cauchyValue_le_action hKlb hMv_lb (by norm_num) hcadm'
      have hWK2 : laxOleinikSemigroup L 2 v (path x₀ 0 ω' 2) = v (pt k) - 2 * c := by
        linarith [hWK 2 (by norm_num) (path x₀ 0 ω' 2)]
      change laxOleinikSemigroup L 2 v (path x₀ 0 ω' 2) ≤
        cauchyAction L v (path x₀ 0 ω' 2) 2 ω' at hle'
      rw [hWK2, cauchyAction_eq_lagAction_add (x₀ := x₀) (by norm_num) hcadm'.1 rfl] at hle'
      linarith [hω₂_act]
    obtain ⟨_, hγ₂_c2, _⟩ := minimizer_regularity hL (by norm_num : (0 : ℝ) < 2) hmin₂
    have hγ₂_c1 : ContDiffOn ℝ 1 (path x₀ 0 ω₂) (Set.Icc 0 2) := hγ₂_c2.of_le (by norm_num)
    have hcomp : ContDiffOn ℝ 1 (fun t => path x₀ 0 ω₂ (t + (k + 2 : ℝ)))
        (Set.Icc (-(k + 2 : ℝ)) (-(k : ℝ))) :=
      hγ₂_c1.comp (contDiffOn_id.add contDiffOn_const) fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine hcomp.congr fun t ht => ?_
    have hp := hω₂_path (t + (k + 2 : ℝ)) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa [add_sub_cancel_right] using hp.symm
  have hξ_c1 : ContDiffOn ℝ 1 ξ (Set.Iic 0) := by
    intro t ht
    rcases eq_or_lt_of_le (Set.mem_Iic.mp ht) with rfl | ht0
    · refine (hξ_c1_two 0 0 ⟨by norm_num, by norm_num⟩).mono_of_mem_nhdsWithin ?_
      rw [mem_nhdsWithin]
      exact ⟨Set.Ioo (-2) 1, isOpen_Ioo, ⟨by norm_num, zero_lt_one⟩, fun s hs =>
        ⟨by simp only [Nat.cast_zero, zero_add]; exact hs.1.1.le,
         by simp only [Nat.cast_zero, neg_zero]; exact Set.mem_Iic.mp hs.2⟩⟩
    · let k := Nat.ceil (-t) - 1
      have hceil_pos : 1 ≤ Nat.ceil (-t) := Nat.one_le_ceil_iff.mpr (by linarith)
      have hk_lo : (k : ℝ) < -t := by
        have h : (k : ℝ) = (Nat.ceil (-t) : ℝ) - 1 := by
          dsimp only [k]; rw [Nat.cast_sub hceil_pos]; simp
        rw [h]
        by_contra hcon
        push Not at hcon
        have : Nat.ceil (-t) ≤ Nat.ceil (-t) - 1 := Nat.ceil_le.mpr (by linarith)
        omega
      have hk_hi : -t ≤ (k + 1 : ℝ) := by
        have h : (k : ℝ) + 1 = (Nat.ceil (-t) : ℝ) := by
          dsimp only [k]; rw [Nat.cast_sub hceil_pos]; simp
        rw [h]
        exact Nat.le_ceil (-t)
      refine (hξ_c1_two k t ⟨by linarith, by linarith⟩).mono_of_mem_nhdsWithin ?_
      rw [mem_nhdsWithin]
      exact ⟨Set.Ioo (-(k + 2 : ℝ)) (-(k : ℝ)), isOpen_Ioo,
        ⟨by linarith, by linarith⟩, fun s hs => ⟨hs.1.1.le, hs.1.2.le⟩⟩
  have hcont_int : ContinuousOn (fun t => L (ξ t) (derivWithin ξ (Set.Iic 0) t) + c)
      (Set.Iic 0) :=
    (hL.continuous_L.comp_continuousOn (hξ_c1.continuousOn.prodMk
      (hξ_c1.continuousOn_derivWithin (uniqueDiffOn_Iic 0) le_rfl))).add continuousOn_const
  have hpiece_int : ∀ (k : ℕ) {a b : ℝ},
      -(k + 1 : ℝ) ≤ a → a ≤ b → b ≤ -(k : ℝ) →
      v (ξ b) - v (ξ a) = ∫ t in a..b, (L (ξ t) (derivWithin ξ (Set.Iic 0) t) + c) := by
    intro k a b ha hab hb
    let s₂ := a + (k : ℝ) + 1
    let s₁ := b + (k : ℝ) + 1
    have hs₂ : s₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hωk := hω_of (pt k)
    have h1 := piece_action_eq Klb hKlb Mv hMv_lb hWK hωk.1 hωk.2.1 hs₁
    have h2 := piece_action_eq Klb hKlb Mv hMv_lb hWK hωk.1 hωk.2.1 hs₂
    have hL01 := hωk.1.2
    have hL0s₂ : IntervalIntegrable (fun r => L (piece k r) (ω_of (pt k) r)) volume 0 s₂ :=
      hL01.mono_set (by
        rw [Set.uIcc_of_le hs₂.1, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc le_rfl hs₂.2)
    have hLs₂s₁ : IntervalIntegrable (fun r => L (piece k r) (ω_of (pt k) r)) volume s₂ s₁ :=
      hL01.mono_set (by
        rw [Set.uIcc_of_le (by linarith : s₂ ≤ s₁), Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc hs₂.1 hs₁.2)
    have hadj := intervalIntegral.integral_add_adjacent_intervals hL0s₂ hLs₂s₁
    have hsub : v (ξ b) - v (ξ a) =
        (∫ r in s₂..s₁, L (piece k r) (ω_of (pt k) r)) + c * (s₁ - s₂) := by
      have hxb := hξ_piece k ⟨by linarith, hb⟩
      have hxa := hξ_piece k ⟨ha, by linarith⟩
      rw [hxb, hxa]
      change v (piece k s₁) - v (piece k s₂) = _
      linarith
    have hae_sub : ∀ᵐ r ∂volume, r ∈ Set.uIoc s₂ s₁ →
        L (piece k r) (ω_of (pt k) r) =
          L (piece k r) (derivWithin (piece k) (Set.Icc 0 1) r) := by
      have hae01 : ∀ᵐ r ∂volume, r ∈ Set.Ioc 0 1 →
          ω_of (pt k) r = derivWithin (piece k) (Set.Icc 0 1) r :=
        (ae_restrict_iff' measurableSet_Ioc).mp hωk.2.2.2
      filter_upwards [hae01] with r hr hrs
      rw [Set.uIoc_of_le (by linarith : s₂ ≤ s₁)] at hrs
      rw [hr ⟨hs₂.1.trans_lt hrs.1, hrs.2.trans hs₁.2⟩]
    have hcont_pk : ContinuousOn (fun r => L (piece k r) (derivWithin (piece k) (Set.Icc 0 1) r))
        (Set.Icc 0 1) :=
      hL.continuous_L.comp_continuousOn (hωk.2.2.1.continuousOn.prodMk
        (hωk.2.2.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl))
    have hint_pk : IntervalIntegrable
        (fun r => L (piece k r) (derivWithin (piece k) (Set.Icc 0 1) r)) volume s₂ s₁ :=
      (hcont_pk.mono (Set.Icc_subset_Icc hs₂.1 hs₁.2)).intervalIntegrable_of_Icc
        (by linarith : s₂ ≤ s₁)
    rw [intervalIntegral.integral_congr_ae hae_sub] at hsub
    have hc_int : c * (s₁ - s₂) = ∫ _ in s₂..s₁, c := by
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [hc_int, ← intervalIntegral.integral_add hint_pk intervalIntegrable_const] at hsub
    have hshift : (∫ r in s₂..s₁,
        (L (piece k r) (derivWithin (piece k) (Set.Icc 0 1) r) + c)) =
        ∫ t in a..b, (L (piece k (t + ((k : ℝ) + 1)))
          (derivWithin (piece k) (Set.Icc 0 1) (t + ((k : ℝ) + 1))) + c) := by
      have heq := intervalIntegral.integral_comp_add_right
        (fun r => L (piece k r) (derivWithin (piece k) (Set.Icc 0 1) r) + c)
        ((k : ℝ) + 1) (a := a) (b := b)
      have hs2 : a + ((k : ℝ) + 1) = s₂ := by dsimp [s₂]; ring
      have hs1 : b + ((k : ℝ) + 1) = s₁ := by dsimp [s₁]; ring
      rw [hs2, hs1] at heq
      exact heq.symm
    rw [hshift] at hsub
    rw [hsub]
    refine intervalIntegral.integral_congr_ae ?_
    have hne_k : ∀ᵐ t ∂volume, t ≠ -(k : ℝ) :=
      compl_mem_ae_iff.mpr (measure_singleton (-(k : ℝ)))
    filter_upwards [hne_k] with t htne hmem
    rw [Set.uIoc_of_le hab] at hmem
    have htoo : t ∈ Set.Ioo (-(k + 1 : ℝ)) (-(k : ℝ)) :=
      ⟨ha.trans_lt hmem.1, lt_of_le_of_ne (hmem.2.trans hb) htne⟩
    have ht_eq : ξ t = piece k (t + ((k : ℝ) + 1)) := by
      simpa [add_assoc] using hξ_piece k ⟨htoo.1.le, htoo.2.le⟩
    have hIoo_nhds : Set.Ioo (-(k + 1 : ℝ)) (-(k : ℝ)) ∈ 𝓝 t := isOpen_Ioo.mem_nhds htoo
    have hmem01 : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 (t + ((k : ℝ) + 1)) :=
      isOpen_Ioo.mem_nhds ⟨by linarith [htoo.1], by linarith [htoo.2]⟩
    have hmem01_icc : Set.Icc (0 : ℝ) 1 ∈ 𝓝 (t + ((k : ℝ) + 1)) :=
      mem_of_superset hmem01 Set.Ioo_subset_Icc_self
    have hdiff_pk : DifferentiableAt ℝ (piece k) (t + ((k : ℝ) + 1)) :=
      ((hωk.2.2.1 (t + ((k : ℝ) + 1))
        ⟨by linarith [htoo.1], by linarith [htoo.2]⟩).differentiableWithinAt
        (by norm_num)).differentiableAt hmem01_icc
    have hd_pk : HasDerivAt (piece k)
        (derivWithin (piece k) (Set.Icc 0 1) (t + ((k : ℝ) + 1))) (t + ((k : ℝ) + 1)) :=
      hdiff_pk.hasDerivAt.congr_deriv (derivWithin_of_mem_nhds hmem01_icc).symm
    have hd_shift : HasDerivAt (fun u => piece k (u + ((k : ℝ) + 1)))
        (derivWithin (piece k) (Set.Icc 0 1) (t + ((k : ℝ) + 1))) t :=
      hd_pk.comp_add_const t ((k : ℝ) + 1)
    have hd_xi : HasDerivAt ξ (derivWithin (piece k) (Set.Icc 0 1) (t + ((k : ℝ) + 1))) t :=
      hd_shift.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hIoo_nhds fun s hs => by
        simpa [add_assoc] using hξ_piece k ⟨hs.1.le, hs.2.le⟩)
    have hdv_eq : derivWithin ξ (Set.Iic 0) t =
        derivWithin (piece k) (Set.Icc 0 1) (t + ((k : ℝ) + 1)) :=
      hd_xi.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic 0 t
        (htoo.2.le.trans (neg_nonpos.mpr (Nat.cast_nonneg k))))
    rw [ht_eq, hdv_eq]
  have h_ind : ∀ (m : ℕ) {a b : ℝ}, -(m : ℝ) ≤ a → a ≤ b → b ≤ 0 →
      v (ξ b) - v (ξ a) = ∫ t in a..b, (L (ξ t) (derivWithin ξ (Set.Iic 0) t) + c) := by
    intro m
    induction m with
    | zero =>
      intro a b ha hab hb
      simp only [Nat.cast_zero, neg_zero] at ha
      have heq : a = b := le_antisymm hab (hb.trans ha)
      subst heq
      simp
    | succ m ih =>
      intro a b ha hab hb
      rcases le_or_gt (-(m : ℝ)) a with hma | hma
      · exact ih hma hab hb
      · rcases le_or_gt b (-(m : ℝ)) with hbm | hbm
        · have ha' : -(m + 1 : ℝ) ≤ a := by push_cast at ha ⊢; exact ha
          exact hpiece_int m ha' hab hbm
        · have ha' : -(m + 1 : ℝ) ≤ a := by push_cast at ha ⊢; exact ha
          have hleft := hpiece_int m ha' hma.le le_rfl
          have hright := ih le_rfl hbm.le hb
          have hint1 : IntervalIntegrable
              (fun t => L (ξ t) (derivWithin ξ (Set.Iic 0) t) + c) volume a (-(m : ℝ)) :=
            (hcont_int.mono fun t (ht : t ∈ Set.Icc a (-(m : ℝ))) =>
              ht.2.trans (by simp)).intervalIntegrable_of_Icc hma.le
          have hint2 : IntervalIntegrable
              (fun t => L (ξ t) (derivWithin ξ (Set.Iic 0) t) + c) volume (-(m : ℝ)) b :=
            (hcont_int.mono fun t (ht : t ∈ Set.Icc (-(m : ℝ)) b) =>
              ht.2.trans hb).intervalIntegrable_of_Icc hbm.le
          rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
          linarith
  refine ⟨ξ, hξ_zero, hξ_c1, fun t₂ t₁ ht₂₁ ht₁0 => ?_⟩
  exact h_ind (Nat.ceil (-t₂)) (by linarith [Nat.le_ceil (-t₂)]) ht₂₁.le ht₁0

/-- **Theorem 6.11 (Backward characteristics)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-convextorus.tex`, lines 645–697, label `thm: backward characteristics E-p`):
under `IsPeriodicTonelli L θ`, for every `p ∈ ℝⁿ`, continuous `ℤⁿ`-periodic cell solution `v` of
`hamOfTonelli L y (p + Dv) = c` (where `c = effectiveHamiltonian _ p` by `isCellConstant_unique`),
and `x ∈ ℝⁿ`, there exists a `C¹` curve `ξ : (-∞, 0] → ℝⁿ` with `ξ 0 = x` satisfying
`⟨p, ξ(t₁)⟩ + v(ξ(t₁)) - ⟨p, ξ(t₂)⟩ - v(ξ(t₂)) = ∫ t in t₂..t₁, (L(ξ(t), ξ'(t)) + c)` for all
`t₂ < t₁ ≤ 0`. -/
theorem exists_backward_characteristic {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (p : EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v)
    (hv : PDEBase.HamiltonJacobi.IsCellSolution (hamOfTonelli L) p c v)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), ξ 0 = x ∧ ContDiffOn ℝ 1 ξ (Set.Iic 0) ∧
      ∀ t₂ t₁ : ℝ, t₂ < t₁ → t₁ ≤ 0 →
        inner ℝ p (ξ t₁) + v (ξ t₁) - inner ℝ p (ξ t₂) - v (ξ t₂) =
          ∫ t in t₂..t₁, (L (ξ t) (derivWithin ξ (Set.Iic 0) t) + c) := by
  let Lp : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y w => L y w - inner ℝ p w
  have hLp := isPeriodicTonelli_sub_inner hL p
  have hvLp : PDEBase.HamiltonJacobi.IsCellSolution (hamOfTonelli Lp) 0 c v := by
    have hfn : (fun y (_ : ℝ) q => hamOfTonelli Lp y (0 + q) - c) =
        fun y (_ : ℝ) q => hamOfTonelli L y (p + q) - c := by
      funext y _ q
      rw [zero_add, hamOfTonelli_sub_inner hL p y q]
    change PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ
      (fun y _ q => hamOfTonelli Lp y (0 + q) - c) v
    rw [hfn]
    exact hv
  obtain ⟨ξ, hξ0, hξ_c1, hξ_id⟩ :=
    exists_backward_characteristic_zero hLp hv_cont hv_per hvLp x
  refine ⟨ξ, hξ0, hξ_c1, fun t₂ t₁ ht₂₁ ht₁0 => ?_⟩
  have hcont_ip : ContinuousOn (fun t => inner ℝ p (derivWithin ξ (Set.Iic 0) t))
      (Set.Icc t₂ t₁) :=
    (continuous_const.inner continuous_id).comp_continuousOn
      ((hξ_c1.continuousOn_derivWithin (uniqueDiffOn_Iic 0) le_rfl).mono
        fun t (ht : t ∈ Set.Icc t₂ t₁) => ht.2.trans ht₁0)
  have hint_ip : IntervalIntegrable (fun t => inner ℝ p (derivWithin ξ (Set.Iic 0) t))
      volume t₂ t₁ := hcont_ip.intervalIntegrable_of_Icc ht₂₁.le
  have hcont_L : ContinuousOn (fun t => L (ξ t) (derivWithin ξ (Set.Iic 0) t) -
      inner ℝ p (derivWithin ξ (Set.Iic 0) t) + c) (Set.Icc t₂ t₁) := by
    have hsub := hL.continuous_L.comp_continuousOn (hξ_c1.continuousOn.prodMk
      (hξ_c1.continuousOn_derivWithin (uniqueDiffOn_Iic 0) le_rfl))
    have hsub' := hsub.mono fun t (ht : t ∈ Set.Icc t₂ t₁) => ht.2.trans ht₁0
    exact (hsub'.sub hcont_ip).add continuousOn_const
  have hint_L : IntervalIntegrable (fun t => Lp (ξ t) (derivWithin ξ (Set.Iic 0) t) + c)
      volume t₂ t₁ := hcont_L.intervalIntegrable_of_Icc ht₂₁.le
  have h_ftc : (∫ t in t₂..t₁, inner ℝ p (derivWithin ξ (Set.Iic 0) t)) =
      inner ℝ p (ξ t₁) - inner ℝ p (ξ t₂) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => inner ℝ p (ξ t))
      ht₂₁.le ?_ ?_ hint_ip
    · exact (continuous_const.inner continuous_id).comp_continuousOn
        (hξ_c1.continuousOn.mono fun t (ht : t ∈ Set.Icc t₂ t₁) => ht.2.trans ht₁0)
    · intro t ht
      have hmem : Set.Iic (0 : ℝ) ∈ 𝓝 t :=
        mem_of_superset (isOpen_Iio.mem_nhds (ht.2.trans_le ht₁0)) Iio_subset_Iic_self
      have hdiff : DifferentiableAt ℝ ξ t :=
        ((hξ_c1 t (ht.2.le.trans ht₁0)).differentiableWithinAt (by norm_num)).differentiableAt hmem
      have hd_eq : deriv ξ t = derivWithin ξ (Set.Iic 0) t :=
        (derivWithin_of_mem_nhds hmem).symm
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p).hasFDerivAt.comp_hasDerivAt
        t (hdiff.hasDerivAt.congr_deriv hd_eq)
  have hzero := hξ_id t₂ t₁ ht₂₁ ht₁0
  have hsum : (∫ t in t₂..t₁, (Lp (ξ t) (derivWithin ξ (Set.Iic 0) t) + c)) +
      (∫ t in t₂..t₁, inner ℝ p (derivWithin ξ (Set.Iic 0) t)) =
      ∫ t in t₂..t₁, (L (ξ t) (derivWithin ξ (Set.Iic 0) t) + c) := by
    rw [← intervalIntegral.integral_add hint_L hint_ip]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [Lp]
    ring
  linarith

end PDEBase.Control

end
