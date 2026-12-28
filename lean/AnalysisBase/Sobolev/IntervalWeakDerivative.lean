/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Weak Derivatives, Continuous Representatives, and `W^{1,∞}` on a Bounded Interval

This module formalizes the foundational one-dimensional weak derivative lemmas, the continuous
representative and fundamental theorem of calculus for `W^{1,p}(a, b)` (`1 ≤ p ≤ ∞`), and the
characterization of `W^{1,∞}(a, b)` by almost-everywhere Lipschitz bounds on a bounded open
interval `(a, b)` (`a < b`), following Haim Brezis, *Functional Analysis, Sobolev Spaces and
Partial Differential Equations* (2011), Section 8.2:

* `AnalysisBase.Sobolev.interval_weak_derivative_zero_constant` (Lemma 8.1, p. 204):
  if `f ∈ L^1_loc(a, b)` satisfies `∫_a^b f φ' = 0` for all `φ ∈ C_c^1(a, b)`, then `f` is almost
  everywhere constant on `(a, b)`.
* `AnalysisBase.Sobolev.interval_primitive_weak_derivative` (Lemma 8.2, p. 205):
  for `g ∈ L^1_loc(a, b)` and `y₀ ∈ (a, b)`, the primitive `v(x) = ∫_{y₀}^x g(t) dt` is well-defined
  and continuous on `(a, b)`, belongs to `L^1_loc(a, b)`, and satisfies
  `∫_a^b v φ' = -∫_a^b g φ` for all `φ ∈ C_c^1(a, b)`.
* `AnalysisBase.Sobolev.interval_sobolev_continuous_representative` (Theorem 8.2, p. 204):
  for `1 ≤ p ≤ ∞` and `(u, g) ∈ W^{1,p}(a, b)`, `u` admits a continuous representative `u_tilde` on
  `[a, b]` satisfying `u_tilde x - u_tilde y = ∫_y^x g(t) dt` for all `x, y ∈ [a, b]`, and any
  continuous representative on `[a, b]` agreeing almost everywhere with `u` on `(a, b)` satisfies
  this identity.
* `AnalysisBase.Sobolev.interval_w1_infty_iff_lipschitz` (Proposition 8.4, p. 207):
  for `u ∈ L^∞(a, b)`, `u ∈ W^{1,∞}(a, b)` if and only if there exists `C ≥ 0` such that
  `‖u x - u y‖ ≤ C * |x - y|` for almost every `x, y ∈ (a, b)`.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal

noncomputable section

namespace AnalysisBase.Sobolev

/-! ### Interval integral and compact-support helpers on `(a, b)` -/

private lemma intervalIntegral_eq_setIntegral_Ioo {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in a..b, f x) = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma integrable_mul_of_locallyIntegrableOn_Ioo {a b : ℝ} (hab : a ≤ b) {f ψ : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ioo a b) volume) (hψ : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ Ioo a b) :
    Integrable (fun x => f x * ψ x) volume ∧
      Integrable (fun x => f x * ψ x) (volume.restrict (Ioo a b)) ∧
      IntervalIntegrable (fun x => f x * ψ x) volume a b := by
  let K := tsupport ψ
  have hK_compact : IsCompact K := hψ_supp
  have hfK : IntegrableOn f K volume := (hf.mono_set hψ_sub).integrableOn_isCompact hK_compact
  have hfψK : IntegrableOn (fun x => f x * ψ x) K volume :=
    hfK.mul_continuousOn hψ.continuousOn hK_compact
  have hsupp : Function.support (fun x => f x * ψ x) ⊆ K :=
    (Function.support_mul_subset_right f ψ).trans (subset_tsupport ψ)
  have hint_univ : Integrable (fun x => f x * ψ x) volume :=
    (integrableOn_iff_integrable_of_support_subset hsupp).mp hfψK
  have hint_Ioo : Integrable (fun x => f x * ψ x) (volume.restrict (Ioo a b)) :=
    hint_univ.integrableOn
  exact ⟨hint_univ, hint_Ioo, (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hint_Ioo⟩

private lemma intervalIntegral_eq_integral_of_tsupport_subset_Ioo {a b : ℝ} (hab : a ≤ b)
    {f ψ : ℝ → ℝ} (hψ_sub : tsupport ψ ⊆ Ioo a b) :
    (∫ x in a..b, f x * ψ x) = ∫ x, f x * ψ x := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    have hx_not : x ∉ tsupport ψ := fun hts => hx (Ioo_subset_Ioc_self (hψ_sub hts))
    simp [image_eq_zero_of_notMem_tsupport hx_not]

private def bumpIntervalMid (a b : ℝ) (hab : a < b) : ContDiffBump ((a + b) / 2) where
  rIn := (b - a) / 8
  rOut := (b - a) / 4
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

private lemma tsupport_normBumpIntervalMid_subset {a b : ℝ} (hab : a < b) :
    tsupport ((bumpIntervalMid a b hab).normed volume) ⊆ Ioo a b := by
  have hsub : Function.support ((bumpIntervalMid a b hab).normed volume) ⊆
      Metric.closedBall ((a + b) / 2) ((b - a) / 4) := by
    rw [(bumpIntervalMid a b hab).support_normed_eq]; exact Metric.ball_subset_closedBall
  have htsupp := closure_minimal hsub Metric.isClosed_closedBall
  rw [Real.closedBall_eq_Icc] at htsupp
  intro x hx; have hx' := htsupp hx
  simp only [mem_Icc, mem_Ioo] at hx' ⊢; constructor <;> linarith

private lemma integral_normBumpIntervalMid {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, (bumpIntervalMid a b hab).normed volume x = 1 := by
  rw [intervalIntegral.integral_of_le hab.le]
  have h1 : ∫ x in Ioc a b, (bumpIntervalMid a b hab).normed volume x =
      ∫ x, (bumpIntervalMid a b hab).normed volume x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport fun hts =>
        hx (Ioo_subset_Ioc_self (tsupport_normBumpIntervalMid_subset hab hts))
  rw [h1]; exact (bumpIntervalMid a b hab).integral_normed

/-- A smooth test function `η` with compact support in `(a, b)` and zero integral over `(a, b)`
is the derivative of the `C¹` test function `H x = ∫_a^x η`, which also has compact support in
`(a, b)`. -/
lemma exists_test_primitive_Ioo {a b : ℝ} (hab : a < b) {η : ℝ → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ioo a b) (hη_int : ∫ x in a..b, η x = 0) :
    ∃ H : ℝ → ℝ, ContDiff ℝ 1 H ∧ HasCompactSupport H ∧
      tsupport H ⊆ Ioo a b ∧ deriv H = η ∧ (∀ x, H x = ∫ s in a..x, η s) := by
  let K := tsupport η; have hK_compact : IsCompact K := hη_supp
  let H : ℝ → ℝ := fun x => ∫ s in a..x, η s
  have hη_cont : Continuous η := hη.continuous
  have hderiv : ∀ x, HasDerivAt H (η x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hη_cont.intervalIntegrable _ _)
      (hη_cont.stronglyMeasurableAtFilter _ _) hη_cont.continuousAt
  have hderiv_eq : deriv H = η := funext fun x => (hderiv x).deriv
  have hH_c1 : ContDiff ℝ 1 H :=
    contDiff_one_iff_deriv.mpr ⟨fun x => (hderiv x).differentiableAt, hderiv_eq ▸ hη_cont⟩
  have hη_zero : ∀ x, x ∉ K → η x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  obtain ⟨ε, hε_pos, hεab, hε_sub⟩ :
      ∃ ε > 0, a + ε ≤ b - ε ∧ K ⊆ Icc (a + ε) (b - ε) := by
    rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
    · exact ⟨(b - a) / 4, by linarith, by linarith, hK_empty.symm ▸ empty_subset _⟩
    · obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
        hK_compact.exists_isMinOn hK_ne continuous_id.continuousOn
      obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
        hK_compact.exists_isMaxOn hK_ne continuous_id.continuousOn
      have h1 : a < x_min := (hη_sub hx_min_mem).1; have h2 : x_max < b := (hη_sub hx_max_mem).2
      have hmin_le_max : x_min ≤ x_max := hx_min hx_max_mem
      let ε := min ((x_min - a) / 2) ((b - x_max) / 2)
      have hε1 : ε ≤ (x_min - a) / 2 := min_le_left _ _
      have hε2 : ε ≤ (b - x_max) / 2 := min_le_right _ _
      refine ⟨ε, by positivity, by linarith, fun x hx => ?_⟩
      have hxmin : x_min ≤ x := hx_min hx; have hxmax : x ≤ x_max := hx_max hx
      exact ⟨by linarith, by linarith⟩
  have hH_left : ∀ x < a + ε, H x = 0 := fun x hx => by
    refine (intervalIntegral.integral_congr fun s hs => hη_zero s fun hsK => ?_).trans
      intervalIntegral.integral_zero
    have hs_b := hε_sub hsK; rcases le_total a x with hax | hxa
    · rw [uIcc_of_le hax] at hs; linarith [hs.2, hs_b.1]
    · rw [uIcc_of_ge hxa] at hs; linarith [hs.2, hs_b.1, hε_pos]
  have hH_right : ∀ x > b - ε, H x = 0 := fun x hx => by
    dsimp [H]; rw [← intervalIntegral.integral_add_adjacent_intervals
      (hη_cont.intervalIntegrable a b) (hη_cont.intervalIntegrable b x), hη_int, zero_add]
    refine (intervalIntegral.integral_congr fun s hs => hη_zero s fun hsK => ?_).trans
      intervalIntegral.integral_zero
    have hs_b := hε_sub hsK; rcases le_total b x with hbx | hxb
    · rw [uIcc_of_le hbx] at hs; linarith [hs.1, hs_b.2, hε_pos]
    · rw [uIcc_of_ge hxb] at hs; linarith [hs.1, hs_b.2]
  have hsupp_sub : Function.support H ⊆ Icc (a + ε) (b - ε) := fun x hx =>
    ⟨by by_contra h; exact hx (hH_left x (lt_of_not_ge h)),
     by by_contra h; exact hx (hH_right x (lt_of_not_ge h))⟩
  have hIcc_sub : Icc (a + ε) (b - ε) ⊆ Ioo a b := fun x hx =>
    ⟨by linarith [hx.1, hε_pos], by linarith [hx.2, hε_pos]⟩
  exact ⟨H, hH_c1, HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_sub,
    (closure_minimal hsupp_sub isClosed_Icc).trans hIcc_sub, hderiv_eq, fun _ => rfl⟩

/-! ### Lemma 8.1: Vanishing weak derivative implies almost everywhere constant -/

/-- **Lemma 8.1 (Brezis, p. 204)**: if `f ∈ L^1_loc(a, b)` (`a < b`) satisfies
`∫_a^b f(x) φ'(x) dx = 0` for every `φ ∈ C_c^1(a, b)`, then there exists a constant `c : ℝ` such
that `f = c` almost everywhere on `(a, b)`. -/
theorem interval_weak_derivative_zero_constant {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Set.Ioo a b) volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b → ∫ x in a..b, f x * deriv φ x = 0) :
    ∃ c : ℝ, f =ᵐ[volume.restrict (Set.Ioo a b)] fun _ => c := by
  let B := bumpIntervalMid a b hab
  let ρ := B.normed volume
  let c : ℝ := ∫ x in a..b, f x * ρ x
  have h_orth : ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → ∫ x, η x • (f x - c) ∂volume = 0 := by
    intro η hη hη_supp hη_sub
    let α : ℝ := ∫ x in a..b, η x
    let η₀ : ℝ → ℝ := fun x => η x - α * ρ x
    have hη₀_smooth : ContDiff ℝ (⊤ : ℕ∞) η₀ :=
      hη.sub (contDiff_const.mul B.contDiff_normed)
    have hη₀_supp : HasCompactSupport η₀ := hη_supp.sub B.hasCompactSupport_normed.mul_left
    have hη₀_sub : tsupport η₀ ⊆ Ioo a b :=
      (tsupport_sub η (fun x => α * ρ x)).trans (union_subset hη_sub
        ((tsupport_smul_subset_right (fun _ => α) ρ).trans
          (tsupport_normBumpIntervalMid_subset hab)))
    have hη₀_int : ∫ x in a..b, η₀ x = 0 := by
      dsimp [η₀, α, ρ, B]
      rw [intervalIntegral.integral_sub (hη.continuous.intervalIntegrable a b)
        ((B.continuous_normed.const_mul α).intervalIntegrable a b),
        intervalIntegral.integral_const_mul, integral_normBumpIntervalMid hab, mul_one, sub_self]
    obtain ⟨H, hH_c1, hH_supp, hH_sub, hH_deriv, -⟩ :=
      exists_test_primitive_Ioo hab hη₀_smooth hη₀_supp hη₀_sub hη₀_int
    have h0 := hweak H hH_c1 hH_supp hH_sub
    rw [hH_deriv] at h0
    have hfη := (integrable_mul_of_locallyIntegrableOn_Ioo hab.le hf
      hη.continuous hη_supp hη_sub).2.2
    have hfρ := (integrable_mul_of_locallyIntegrableOn_Ioo hab.le hf B.continuous_normed
      B.hasCompactSupport_normed (tsupport_normBumpIntervalMid_subset hab)).2.2
    have h_split : (∫ x in a..b, f x * η₀ x) = (∫ x in a..b, f x * η x) - α * c := by
      have heq : (fun x => f x * η₀ x) = fun x => f x * η x - α * (f x * ρ x) := by
        ext x; dsimp [η₀]; ring
      rw [heq, intervalIntegral.integral_sub hfη (hfρ.const_mul α),
        intervalIntegral.integral_const_mul]
    have h_supp_eq : (∫ x, η x • (f x - c) ∂volume) =
        ∫ x in Ioc a b, η x • (f x - c) ∂volume :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hx_not : x ∉ tsupport η := fun hts => hx (Ioo_subset_Ioc_self (hη_sub hts))
        simp [image_eq_zero_of_notMem_tsupport hx_not]).symm
    have h_fc : (∫ x, η x • (f x - c) ∂volume) = (∫ x in a..b, f x * η x) - α * c := by
      rw [h_supp_eq, ← intervalIntegral.integral_of_le hab.le]
      have heq : (fun x => η x • (f x - c)) = fun x => f x * η x - c * η x := by
        ext x; simp [smul_eq_mul]; ring
      rw [heq, intervalIntegral.integral_sub hfη
        ((hη.continuous.const_mul c).intervalIntegrable a b), intervalIntegral.integral_const_mul]
      dsimp [α]; ring
    linarith
  have hfc_loc : LocallyIntegrableOn (fun x => f x - c) (Ioo a b) volume :=
    hf.sub (locallyIntegrableOn_const c)
  have hae := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioo hfc_loc h_orth
  refine ⟨c, ?_⟩
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
  exact sub_eq_zero.mp (hx hx_mem)

/-! ### Lemma 8.2: Weak derivative of the primitive of a locally integrable function -/

private lemma intervalIntegrable_of_locallyIntegrableOn_Ioo {a b x y : ℝ} {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Ioo a b) volume) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    IntervalIntegrable g volume x y := by
  rw [intervalIntegrable_iff]
  exact ((hg.mono_set (ordConnected_Ioo.uIcc_subset hx hy)).integrableOn_isCompact
    isCompact_uIcc).mono_set uIoc_subset_uIcc

private lemma exists_subinterval_containing_compact_Ioo {a b : ℝ} {K : Set ℝ}
    (hK_compact : IsCompact K) (hK_ne : K.Nonempty) (hK_sub : K ⊆ Ioo a b) :
    ∃ a' b' : ℝ, a < a' ∧ a' < b' ∧ b' < b ∧ K ⊆ Ioo a' b' := by
  obtain ⟨x_min, hx_min_mem, hx_min⟩ := hK_compact.exists_isMinOn hK_ne continuous_id.continuousOn
  obtain ⟨x_max, hx_max_mem, hx_max⟩ := hK_compact.exists_isMaxOn hK_ne continuous_id.continuousOn
  have h1 : a < x_min := (hK_sub hx_min_mem).1
  have h2 : x_max < b := (hK_sub hx_max_mem).2
  have hmin_le_max : x_min ≤ x_max := hx_min hx_max_mem
  refine ⟨(a + x_min) / 2, (x_max + b) / 2, by linarith, by linarith, by linarith, fun x hx => ?_⟩
  have hxmin : x_min ≤ x := hx_min hx
  have hxmax : x ≤ x_max := hx_max hx
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 8.2 (Brezis, p. 205)**: for `g ∈ L^1_loc(a, b)` (`a < b`) and `y₀ ∈ (a, b)`, the
primitive `v(x) = ∫_{y₀}^x g(t) dt` is interval-integrable from `y₀` to every `x ∈ (a, b)`,
continuous on `(a, b)`, locally integrable on `(a, b)`, and satisfies the weak derivative identity
`∫_a^b v(x) φ'(x) dx = -∫_a^b g(x) φ(x) dx` for all `φ ∈ C_c^1(a, b)`. -/
theorem interval_primitive_weak_derivative {a b y₀ : ℝ} (hab : a < b)
    (hy₀ : y₀ ∈ Set.Ioo a b) {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ioo a b) volume) :
    (∀ x ∈ Set.Ioo a b, IntervalIntegrable g volume y₀ x) ∧
    ContinuousOn (fun x => ∫ t in y₀..x, g t) (Set.Ioo a b) ∧
    LocallyIntegrableOn (fun x => ∫ t in y₀..x, g t) (Set.Ioo a b) volume ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, (∫ t in y₀..x, g t) * deriv φ x = -∫ x in a..b, g x * φ x := by
  let v : ℝ → ℝ := fun x => ∫ t in y₀..x, g t
  have h_iv : ∀ x ∈ Ioo a b, IntervalIntegrable g volume y₀ x := fun x hx =>
    intervalIntegrable_of_locallyIntegrableOn_Ioo hg hy₀ hx
  have hv_cont : ContinuousOn v (Ioo a b) := by
    intro x₀ hx₀
    obtain ⟨a', b', ha', hab', hb', hsub⟩ :=
      exists_subinterval_containing_compact_Ioo
        (isCompact_singleton.union isCompact_singleton)
        ⟨y₀, Or.inl rfl⟩
        (union_subset (singleton_subset_iff.mpr hy₀) (singleton_subset_iff.mpr hx₀))
    have hy₀_mem : y₀ ∈ Ioo a' b' := hsub (Or.inl rfl)
    have hx₀_mem : x₀ ∈ Ioo a' b' := hsub (Or.inr rfl)
    have hg_ab' : IntervalIntegrable g volume a' b' :=
      intervalIntegrable_of_locallyIntegrableOn_Ioo hg
        ⟨ha', hab'.trans hb'⟩ ⟨ha'.trans hab', hb'⟩
    have hy₀_uIcc : y₀ ∈ uIcc a' b' := by
      rw [uIcc_of_le hab'.le]; exact Ioo_subset_Icc_self hy₀_mem
    have hv_ac : AbsolutelyContinuousOnInterval v a' b' :=
      hg_ab'.absolutelyContinuousOnInterval_intervalIntegral (c := y₀) hy₀_uIcc
    have hv_cont_sub : ContinuousOn v (Icc a' b') := by
      simpa [uIcc_of_le hab'.le] using hv_ac.continuousOn
    have hv_at : ContinuousAt v x₀ :=
      hv_cont_sub.continuousAt (Icc_mem_nhds hx₀_mem.1 hx₀_mem.2)
    exact hv_at.continuousWithinAt
  have hv_loc : LocallyIntegrableOn v (Ioo a b) volume :=
    hv_cont.locallyIntegrableOn measurableSet_Ioo
  refine ⟨h_iv, hv_cont, hv_loc, ?_⟩
  intro φ hφ hφ_supp hφ_sub
  let K := tsupport φ ∪ {y₀}
  have hK_compact : IsCompact K := hφ_supp.union isCompact_singleton
  have hK_ne : K.Nonempty := ⟨y₀, Or.inr rfl⟩
  have hK_sub : K ⊆ Ioo a b := union_subset hφ_sub (singleton_subset_iff.mpr hy₀)
  obtain ⟨a', b', ha', hab', hb', hsub⟩ :=
    exists_subinterval_containing_compact_Ioo hK_compact hK_ne hK_sub
  have hφ_sub' : tsupport φ ⊆ Ioo a' b' := subset_union_left.trans hsub
  have hy₀_mem' : y₀ ∈ Ioo a' b' := hsub (Or.inr rfl)
  have hg_ab' : IntervalIntegrable g volume a' b' :=
    intervalIntegrable_of_locallyIntegrableOn_Ioo hg
      ⟨ha', hab'.trans hb'⟩ ⟨ha'.trans hab', hb'⟩
  have hy₀_uIcc : y₀ ∈ uIcc a' b' := by
    rw [uIcc_of_le hab'.le]; exact Ioo_subset_Icc_self hy₀_mem'
  have hv_ac : AbsolutelyContinuousOnInterval v a' b' :=
    hg_ab'.absolutelyContinuousOnInterval_intervalIntegral (c := y₀) hy₀_uIcc
  have hv_deriv_ae : ∀ᵐ x ∂volume.restrict (Ioo a' b'), deriv v x = g x := by
    filter_upwards [ae_restrict_of_ae hg_ab'.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    have hx_uIcc : x ∈ uIcc a' b' := by
      rw [uIcc_of_le hab'.le]; exact Ioo_subset_Icc_self hx_mem
    exact (hx hx_uIcc y₀ hy₀_uIcc).deriv
  have hibp := hv_ac.integral_mul_deriv_eq_deriv_mul hφ.contDiffOn.absolutelyContinuousOnInterval
  have hφa' : φ a' = 0 := image_eq_zero_of_notMem_tsupport fun hts => (hφ_sub' hts).1.ne rfl
  have hφb' : φ b' = 0 := image_eq_zero_of_notMem_tsupport fun hts => (hφ_sub' hts).2.ne' rfl
  have hrhs : (∫ x in a'..b', deriv v x * φ x) = ∫ x in a'..b', g x * φ x := by
    rw [intervalIntegral_eq_setIntegral_Ioo hab'.le, intervalIntegral_eq_setIntegral_Ioo hab'.le]
    refine integral_congr_ae ?_
    filter_upwards [hv_deriv_ae] with x hx
    rw [hx]
  have hdφ_sub : tsupport (deriv φ) ⊆ Ioo a b :=
    tsupport_deriv_subset.trans hφ_sub
  have hdφ_sub' : tsupport (deriv φ) ⊆ Ioo a' b' :=
    tsupport_deriv_subset.trans hφ_sub'
  have h_lhs_eq : (∫ x in a..b, v x * deriv φ x) = ∫ x in a'..b', v x * deriv φ x := by
    rw [intervalIntegral_eq_integral_of_tsupport_subset_Ioo hab.le hdφ_sub,
      intervalIntegral_eq_integral_of_tsupport_subset_Ioo hab'.le hdφ_sub']
  have h_rhs_eq : (∫ x in a..b, g x * φ x) = ∫ x in a'..b', g x * φ x := by
    rw [intervalIntegral_eq_integral_of_tsupport_subset_Ioo hab.le hφ_sub,
      intervalIntegral_eq_integral_of_tsupport_subset_Ioo hab'.le hφ_sub']
  rw [h_lhs_eq, h_rhs_eq, hibp, hrhs, hφa', hφb']
  ring

/-! ### Theorem 8.2: Continuous representative and FTC for `W^{1,p}(a, b)` -/

private lemma integrable_mul_continuousOn_Ioo {a b : ℝ} (hab : a ≤ b) {w φ : ℝ → ℝ}
    (hw : Integrable w (volume.restrict (Ioo a b))) (hφ : ContinuousOn φ (Icc a b)) :
    Integrable (fun x => w x * φ x) (volume.restrict (Ioo a b)) ∧
      IntervalIntegrable (fun x => w x * φ x) volume a b := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict (Ioo a b)) :=
    (hφ.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have h_int : Integrable (fun x => w x * φ x) (volume.restrict (Ioo a b)) := by
    refine Integrable.mono' (hw.norm.mul_const C) (hw.1.mul hφ_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC x (Ioo_subset_Icc_self hx)) (norm_nonneg _)
  exact ⟨h_int, (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr h_int⟩

/-- Two functions continuous on `[a, b]` that agree almost everywhere on `(a, b)` agree on
`[a, b]`. -/
lemma eqOn_Icc_of_continuousOn_of_ae_eq_Ioo {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfg : f =ᵐ[volume.restrict (Ioo a b)] g) : EqOn f g (Icc a b) :=
  (volume.eqOn_Ioo_of_ae_eq hfg (hf.mono Ioo_subset_Icc_self)
    (hg.mono Ioo_subset_Icc_self)).of_subset_closure hf hg Ioo_subset_Icc_self
    (closure_Ioo hab.ne).symm.subset

/-- **Absolutely continuous representative (Brezis, Theorem 8.2)**: if `u, g` are integrable on
`(a, b)` and `g` is the weak derivative of `u` against `C_c^1(a, b)` test functions, then `u` agrees
almost everywhere on `(a, b)` with a function `U` that is absolutely continuous on `[a, b]`, has
derivative `g x` at almost every `x ∈ [a, b]`, and satisfies `U x - U y = ∫_y^x g`. -/
lemma exists_ac_rep_of_weakDeriv_Ioo {a b : ℝ} (hab : a < b) {u g : ℝ → ℝ}
    (hu : Integrable u (volume.restrict (Ioo a b)))
    (hg : Integrable g (volume.restrict (Ioo a b)))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x) :
    ∃ U : ℝ → ℝ,
      AbsolutelyContinuousOnInterval U a b ∧
      ContinuousOn U (Icc a b) ∧
      u =ᵐ[volume.restrict (Ioo a b)] U ∧
      (∀ᵐ x ∂volume, x ∈ uIcc a b → HasDerivAt U (g x) x) ∧
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, U x - U y = ∫ s in y..x, g s) := by
  have : Fact (volume (Ioo a b) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  let P : ℝ → ℝ := fun x => ∫ s in a..x, g s
  have hg_iv : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hg
  have hP_ac : AbsolutelyContinuousOnInterval P a b :=
    hg_iv.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hP_cont : ContinuousOn P (Icc a b) := by
    simpa [uIcc_of_le hab.le] using hP_ac.continuousOn
  have hP_int : Integrable P (volume.restrict (Ioo a b)) :=
    (integrable_mul_continuousOn_Ioo hab.le (integrable_const (1 : ℝ)) hP_cont).1.congr
      (Eventually.of_forall fun x => one_mul (P x))
  have hP_deriv_ae : ∀ᵐ x ∂volume.restrict (Ioo a b), deriv P x = g x := by
    filter_upwards [ae_restrict_of_ae hg_iv.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    have hx_uIcc : x ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hx_mem
    exact (hx hx_uIcc a left_mem_uIcc).deriv
  have hP_ibp : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
      ∫ x in a..b, P x * deriv φ x = P b * φ b - P a * φ a - ∫ x in a..b, g x * φ x := by
    intro φ hφ
    have hibp := hP_ac.integral_mul_deriv_eq_deriv_mul hφ.contDiffOn.absolutelyContinuousOnInterval
    have hrhs : (∫ x in a..b, deriv P x * φ x) = ∫ x in a..b, g x * φ x := by
      rw [intervalIntegral_eq_setIntegral_Ioo hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le]
      refine integral_congr_ae ?_; filter_upwards [hP_deriv_ae] with x hx; rw [hx]
    rw [hrhs] at hibp; exact hibp
  let w : ℝ → ℝ := fun x => u x - P x
  have hw_int : IntegrableOn w (Ioo a b) volume := hu.sub hP_int
  have hw_zero : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b → ∫ x in a..b, w x * deriv φ x = 0 := by
    intro φ hφ hφ_supp hφ_sub
    have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport fun hts => (hφ_sub hts).1.ne rfl
    have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport fun hts => (hφ_sub hts).2.ne' rfl
    have hu_dφ := (integrable_mul_continuousOn_Ioo hab.le hu
      (hφ.continuous_deriv le_rfl).continuousOn).2
    have hP_dφ := (integrable_mul_continuousOn_Ioo hab.le hP_int
      (hφ.continuous_deriv le_rfl).continuousOn).2
    have heq : (fun x => w x * deriv φ x) = fun x => u x * deriv φ x - P x * deriv φ x := by
      ext x; dsimp [w]; ring
    rw [heq, intervalIntegral.integral_sub hu_dφ hP_dφ, hweak φ hφ hφ_supp hφ_sub,
      hP_ibp φ hφ, hφa, hφb]; ring
  obtain ⟨c, hwc⟩ :=
    interval_weak_derivative_zero_constant hab hw_int.locallyIntegrableOn hw_zero
  let U : ℝ → ℝ := fun x => c + P x
  have hU_ac : AbsolutelyContinuousOnInterval U a b :=
    (contDiffOn_const (c := c)).absolutelyContinuousOnInterval.add hP_ac
  have hU_cont : ContinuousOn U (Icc a b) := by
    simpa [uIcc_of_le hab.le] using hU_ac.continuousOn
  have hu_ae : u =ᵐ[volume.restrict (Ioo a b)] U := by
    filter_upwards [hwc] with x hx; dsimp [w, U] at hx ⊢; linarith
  have hU_deriv : ∀ᵐ x ∂volume, x ∈ uIcc a b → HasDerivAt U (g x) x := by
    filter_upwards [hg_iv.ae_hasDerivAt_integral] with x hx hx_mem
    exact (hx hx_mem a left_mem_uIcc).const_add c
  have hU_sub : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, U x - U y = ∫ s in y..x, g s := by
    intro x hx y hy
    have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
    have h_ay : IntervalIntegrable g volume a y :=
      hg_iv.mono_set (by rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc ha_mem hy)
    have h_yx : IntervalIntegrable g volume y x :=
      hg_iv.mono_set (by rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc hy hx)
    have h_add := intervalIntegral.integral_add_adjacent_intervals h_ay h_yx
    dsimp [U, P]; linarith
  exact ⟨U, hU_ac, hU_cont, hu_ae, hU_deriv, hU_sub⟩

/-- **Theorem 8.2 (Brezis, p. 204)**: for a bounded open interval `(a, b)` (`a < b`), `1 ≤ p ≤ ∞`,
and `u ∈ W^{1,p}(a, b)` with weak derivative `g ∈ L^p(a, b)`, there exists a function `u_tilde`
continuous on `[a, b]` such that `u = u_tilde` almost everywhere on `(a, b)` and
`u_tilde x - u_tilde y = ∫_y^x g(t) dt` for all `x, y ∈ [a, b]`. Moreover, any continuous function
on `[a, b]` agreeing almost everywhere with `u` on `(a, b)` satisfies this fundamental theorem of
calculus formula on `[a, b]`. -/
theorem interval_sobolev_continuous_representative {a b : ℝ} (hab : a < b) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {u g : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict (Set.Ioo a b)))
    (hg : MemLp g p (volume.restrict (Set.Ioo a b)))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x) :
    (∃ u_tilde : ℝ → ℝ,
      ContinuousOn u_tilde (Set.Icc a b) ∧
      u =ᵐ[volume.restrict (Set.Ioo a b)] u_tilde ∧
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        u_tilde x - u_tilde y = ∫ t in y..x, g t) ∧
    ∀ u_tilde : ℝ → ℝ,
      ContinuousOn u_tilde (Set.Icc a b) →
      u =ᵐ[volume.restrict (Set.Ioo a b)] u_tilde →
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        u_tilde x - u_tilde y = ∫ t in y..x, g t := by
  have : Fact (volume (Ioo a b) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨U, -, hU_cont, hU_ae, -, hU_ftc⟩ :=
    exists_ac_rep_of_weakDeriv_Ioo hab (hu.integrable hp) (hg.integrable hp) hweak
  refine ⟨⟨U, hU_cont, hU_ae, hU_ftc⟩, fun u_tilde hu_tilde hu_ae x hx y hy => ?_⟩
  have heq : EqOn u_tilde U (Icc a b) :=
    eqOn_Icc_of_continuousOn_of_ae_eq_Ioo hab hu_tilde hU_cont (hu_ae.symm.trans hU_ae)
  rw [heq hx, heq hy, hU_ftc x hx y hy]

/-! ### Proposition 8.4: `W^{1,∞}(a, b)` characterization by a.e. Lipschitz bounds -/

private lemma exists_lipschitz_extension_of_ae_lipschitz_Ioo {a b C : ℝ} {u : ℝ → ℝ}
    (hC : 0 ≤ C)
    (hu_lip : ∀ᵐ x ∂volume.restrict (Ioo a b),
      ∀ᵐ y ∂volume.restrict (Ioo a b), ‖u x - u y‖ ≤ C * |x - y|) :
    ∃ U : ℝ → ℝ, LipschitzWith (Real.toNNReal C) U ∧
      u =ᵐ[volume.restrict (Ioo a b)] U := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let S : Set ℝ := {x ∈ Ioo a b | ∀ᵐ y ∂μ, ‖u x - u y‖ ≤ C * |x - y|}
  have hS_ae : ∀ᵐ x ∂μ, x ∈ S := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hu_lip] with x hx_mem hx_lip
    exact ⟨hx_mem, hx_lip⟩
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense S
  have hD_ae : ∀ᵐ y ∂μ, ∀ d ∈ D₀, ‖u d.1 - u y‖ ≤ C * |d.1 - y| :=
    (ae_ball_iff hD₀_count).mpr fun d _ => d.2.2
  let T : Set ℝ := {y ∈ S | ∀ d ∈ D₀, ‖u d.1 - u y‖ ≤ C * |d.1 - y|}
  have hT_ae : ∀ᵐ y ∂μ, y ∈ T := by
    filter_upwards [hS_ae, hD_ae] with y hyS hyD
    exact ⟨hyS, hyD⟩
  have hT_lip : LipschitzOnWith (Real.toNNReal C) u T := by
    refine LipschitzOnWith.of_dist_le' fun x hx y hy => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ : ℝ := ε / (2 * (C + 1))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨d, hdD₀, hdx⟩ :=
      Metric.mem_closure_iff.mp (hD₀_dense ⟨x, hx.1⟩) δ hδ_pos
    have hdx_sub : dist (⟨x, hx.1⟩ : S) d = dist x d.1 := rfl
    rw [hdx_sub] at hdx
    have h1 : dist (u d.1) (u x) ≤ C * dist d.1 x := by
      simpa [Real.dist_eq] using hx.2 d hdD₀
    have h2 : dist (u d.1) (u y) ≤ C * dist d.1 y := by
      simpa [Real.dist_eq] using hy.2 d hdD₀
    have hdx_le : dist d.1 x ≤ δ := by rw [dist_comm]; exact hdx.le
    have hdy_le : dist d.1 y ≤ δ + dist x y := by
      linarith [dist_triangle d.1 x y, hdx_le]
    have h2Cδ : 2 * C * δ ≤ ε := by
      dsimp [δ]
      have hC_le : 2 * C ≤ 2 * (C + 1) := by linarith
      calc 2 * C * (ε / (2 * (C + 1)))
          = ε * (2 * C / (2 * (C + 1))) := by ring
        _ ≤ ε * 1 := by
          gcongr
          exact div_le_one_of_le₀ hC_le (by positivity)
        _ = ε := mul_one ε
    calc dist (u x) (u y)
        ≤ dist (u x) (u d.1) + dist (u d.1) (u y) := dist_triangle _ _ _
      _ = dist (u d.1) (u x) + dist (u d.1) (u y) := by rw [dist_comm (u x) (u d.1)]
      _ ≤ C * dist d.1 x + C * dist d.1 y := add_le_add h1 h2
      _ ≤ C * δ + C * (δ + dist x y) := by gcongr
      _ = C * dist x y + 2 * C * δ := by ring
      _ ≤ C * dist x y + ε := by linarith
  obtain ⟨U, hU_lip, hU_eq⟩ := hT_lip.extend_real
  refine ⟨U, hU_lip, ?_⟩
  filter_upwards [hT_ae] with x hx
  exact hU_eq hx

/-- **Proposition 8.4 (Brezis, p. 207)**: for a bounded open interval `(a, b)` (`a < b`) and
`u ∈ L^∞(a, b)`, `u` belongs to `W^{1,∞}(a, b)` if and only if there exists `C ≥ 0` such that
`‖u x - u y‖ ≤ C * |x - y|` for almost every `x, y ∈ (a, b)`. -/
theorem interval_w1_infty_iff_lipschitz {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu : MemLp u ⊤ (volume.restrict (Set.Ioo a b))) :
    (∃ g : ℝ → ℝ,
      MemLp g ⊤ (volume.restrict (Set.Ioo a b)) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo a b →
        ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x) ↔
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ x ∂volume.restrict (Set.Ioo a b),
        ∀ᵐ y ∂volume.restrict (Set.Ioo a b),
          ‖u x - u y‖ ≤ C * |x - y| := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  constructor
  · rintro ⟨g, hg, hweak⟩
    obtain ⟨u_tilde, hu_tilde_cont, hu_ae, hu_ftc⟩ :=
      (interval_sobolev_continuous_representative hab le_top hu hg hweak).1
    let C : ℝ := lpNorm g ⊤ μ
    have hC_nonneg : 0 ≤ C := lpNorm_nonneg
    have hg_bound_ae : ∀ᵐ t ∂μ, ‖g t‖ ≤ C := ae_le_lpNorm_exponent_top hg
    have hg_bound_vol : ∀ᵐ t ∂volume, t ∈ Ioo a b → ‖g t‖ ≤ C :=
      (ae_restrict_iff' measurableSet_Ioo).mp hg_bound_ae
    refine ⟨C, hC_nonneg, ?_⟩
    filter_upwards [hu_ae, ae_restrict_mem measurableSet_Ioo] with x hx_eq hx_mem
    filter_upwards [hu_ae, ae_restrict_mem measurableSet_Ioo] with y hy_eq hy_mem
    have hx_Icc : x ∈ Icc a b := Ioo_subset_Icc_self hx_mem
    have hy_Icc : y ∈ Icc a b := Ioo_subset_Icc_self hy_mem
    have h_uIoc : ∀ᵐ t ∂volume, t ∈ uIoc y x → ‖g t‖ ≤ C := by
      filter_upwards [hg_bound_vol] with t ht ht_mem
      exact ht (ordConnected_Ioo.uIcc_subset hy_mem hx_mem (uIoc_subset_uIcc ht_mem))
    rw [hx_eq, hy_eq, hu_ftc x hx_Icc y hy_Icc]
    exact intervalIntegral.norm_integral_le_of_norm_le_const_ae h_uIoc
  · rintro ⟨C, hC, hu_lip⟩
    obtain ⟨U, hU_lip, hu_ae⟩ := exists_lipschitz_extension_of_ae_lipschitz_Ioo hC hu_lip
    let g : ℝ → ℝ := fun x => lineDeriv ℝ U x 1
    have hg_lp : MemLp g ⊤ μ := hU_lip.memLp_lineDeriv (1 : ℝ)
    refine ⟨g, hg_lp, ?_⟩
    intro φ hφ hφ_supp hφ_sub
    obtain ⟨D, hφ_lip⟩ := hφ.lipschitzWith_of_hasCompactSupport hφ_supp one_ne_zero
    have hibp := hU_lip.integral_lineDeriv_mul_eq hφ_lip hφ_supp (1 : ℝ) (μ := volume)
    have hdφ_sub : tsupport (deriv φ) ⊆ Ioo a b := tsupport_deriv_subset.trans hφ_sub
    have h_rhs : (∫ x, lineDeriv ℝ φ x (-1 : ℝ) * U x) = -∫ x in a..b, U x * deriv φ x := by
      have h_line : ∀ x, lineDeriv ℝ φ x (-1 : ℝ) * U x = -(U x * deriv φ x) := fun x => by
        have hd : DifferentiableAt ℝ φ x := hφ.differentiable one_ne_zero x
        rw [hd.lineDeriv_eq_fderiv, map_neg]
        change -(deriv φ x) * U x = -(U x * deriv φ x)
        ring
      simp_rw [h_line, integral_neg]
      rw [intervalIntegral_eq_integral_of_tsupport_subset_Ioo hab.le hdφ_sub]
    have h_lhs : (∫ x, g x * φ x) = ∫ x in a..b, g x * φ x :=
      (intervalIntegral_eq_integral_of_tsupport_subset_Ioo hab.le hφ_sub).symm
    have h_uU : (∫ x in a..b, u x * deriv φ x) = ∫ x in a..b, U x * deriv φ x := by
      rw [intervalIntegral_eq_setIntegral_Ioo hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le]
      refine integral_congr_ae ?_
      filter_upwards [hu_ae] with x hx
      rw [hx]
    linarith

end AnalysisBase.Sobolev
