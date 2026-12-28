/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Hyperbolic.RankineHugoniot
import PDEBase.Spec.Hyperbolic.ConservationLaw

/-!
# Riemann's problem for one-dimensional uniformly convex scalar conservation laws

Following L. C. Evans, *Partial Differential Equations*, 2nd ed., §3.4.2–3.4.4 (printed
pp. 144–155), this module constructs the shock wave (`u_l > u_r`) and rarefaction wave
(`u_l < u_r`) solving Riemann's problem for `u_t + F(u)_x = 0` on `ℝ × (0, ∞)` with piecewise-
constant initial data `g(x) = u_l` (`x < 0`), `g(x) = u_r` (`x > 0`), for `C²` uniformly convex
flux `F` (`∀ z, θ ≤ deriv (deriv F) z` with `0 < θ`), and proves Theorem 4 (§3.4.4, printed
pp. 153–155) without its uniqueness clause (uniqueness in Evans rests on §3.4.3 Theorem 3, which
is not yet in the library):

* `PDEBase.Hyperbolic.SatisfiesEntropyCondition`: Evans's one-sided jump entropy condition
  `u(x + z, t) - u(x, t) ≤ (C / t) * z` for `t > 0, z > 0` (§3.4.3, Definition, equation (36),
  printed p. 148).
* `PDEBase.Hyperbolic.riemannInit`, `PDEBase.Hyperbolic.riemannShock`,
  `PDEBase.Hyperbolic.fluxDerivInv`, `PDEBase.Hyperbolic.riemannRarefaction`: initial data (53)
  and explicit shock (54)–(55) and rarefaction (28), (56) formulas.
* `PDEBase.Hyperbolic.fluxDerivInv_spec`: bijectivity of `deriv F` and `C¹`, strict monotonicity,
  and `(1 / θ)`-Lipschitz properties of `fluxDerivInv F = (F')⁻¹` (§3.4.2, equation (28), p. 144).
* `PDEBase.Hyperbolic.riemann_problem_shock`: Theorem 4 (i) (existence and entropy properties,
  including Lax's shock inequalities `F'(u_r) < σ < F'(u_l)`, printed pp. 153–154).
* `PDEBase.Hyperbolic.riemann_problem_rarefaction`: Theorem 4 (ii) (existence, continuity on
  `ℝ × (0, ∞)`, explicit `(1 / θ) / t * z` Oleinik bound, and entropy condition, printed
  pp. 154–155).
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace PDEBase.Hyperbolic

/-! ### Private calculus helpers for uniformly convex fluxes -/

private theorem deriv_F_strong_mono {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {θ : ℝ} (hF'' : ∀ z : ℝ, θ ≤ deriv (deriv F) z) {a b : ℝ} (hab : a ≤ b) :
    θ * (b - a) ≤ deriv F b - deriv F a := by
  have hdF_cd : ContDiff ℝ 1 (deriv F) := hF.iterate_deriv' 1 1
  let φ : ℝ → ℝ := fun z => deriv F z - θ * z
  have hφ_deriv : ∀ z : ℝ, HasDerivAt φ (deriv (deriv F) z - θ) z := by
    intro z
    have h1 : HasDerivAt (deriv F) (deriv (deriv F) z) z :=
      (hdF_cd.differentiable one_ne_zero z).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => θ * s) θ z := by
      simpa using (hasDerivAt_id z).const_mul θ
    exact h1.sub h2
  have hφ_mono : Monotone φ := by
    refine monotone_of_deriv_nonneg (fun z => (hφ_deriv z).differentiableAt) fun z => ?_
    rw [(hφ_deriv z).deriv]
    linarith [hF'' z]
  have hle := hφ_mono hab
  dsimp [φ] at hle
  linarith

private theorem strictMono_deriv_F {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {θ : ℝ} (hθ : 0 < θ) (hF'' : ∀ z : ℝ, θ ≤ deriv (deriv F) z) :
    StrictMono (deriv F) := by
  intro a b hab
  have h := deriv_F_strong_mono hF hF'' hab.le
  have hpos : 0 < θ * (b - a) := mul_pos hθ (sub_pos.mpr hab)
  linarith

private theorem surjective_deriv_F {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {θ : ℝ} (hθ : 0 < θ) (hF'' : ∀ z : ℝ, θ ≤ deriv (deriv F) z) :
    Function.Surjective (deriv F) := by
  intro y
  have hdF_cont : Continuous (deriv F) := (hF.iterate_deriv' 1 1).continuous
  set a : ℝ := min 0 ((y - deriv F 0) / θ - 1)
  set b : ℝ := max 0 ((y - deriv F 0) / θ + 1)
  have ha0 : a ≤ 0 := min_le_left _ _
  have hb0 : 0 ≤ b := le_max_left _ _
  have hab : a ≤ b := ha0.trans hb0
  have ha_le : deriv F a ≤ y := by
    have h1 := deriv_F_strong_mono hF hF'' ha0
    have h2 : a ≤ (y - deriv F 0) / θ - 1 := min_le_right _ _
    have h3 : θ * a ≤ θ * ((y - deriv F 0) / θ - 1) := mul_le_mul_of_nonneg_left h2 hθ.le
    have h4 : θ * ((y - deriv F 0) / θ - 1) = y - deriv F 0 - θ := by
      field_simp [hθ.ne']
    linarith
  have hy_le : y ≤ deriv F b := by
    have h1 := deriv_F_strong_mono hF hF'' hb0
    have h2 : (y - deriv F 0) / θ + 1 ≤ b := le_max_right _ _
    have h3 : θ * ((y - deriv F 0) / θ + 1) ≤ θ * b := mul_le_mul_of_nonneg_left h2 hθ.le
    have h4 : θ * ((y - deriv F 0) / θ + 1) = y - deriv F 0 + θ := by
      field_simp [hθ.ne']
    linarith
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc hab hdF_cont.continuousOn ⟨ha_le, hy_le⟩
  exact ⟨z, hz⟩

private theorem hasDerivAt_fluxDerivInv {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {θ : ℝ} (hθ : 0 < θ) (hF'' : ∀ z : ℝ, θ ≤ deriv (deriv F) z)
    (hright : Function.RightInverse (fluxDerivInv F) (deriv F))
    (hG_cont : Continuous (fluxDerivInv F)) (y : ℝ) :
    HasDerivAt (fluxDerivInv F) (deriv (deriv F) (fluxDerivInv F y))⁻¹ y := by
  have hdF_cd : ContDiff ℝ 1 (deriv F) := hF.iterate_deriv' 1 1
  have hdF : HasDerivAt (deriv F) (deriv (deriv F) (fluxDerivInv F y)) (fluxDerivInv F y) :=
    (hdF_cd.differentiable one_ne_zero (fluxDerivInv F y)).hasDerivAt
  have hne : deriv (deriv F) (fluxDerivInv F y) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le hθ (hF'' (fluxDerivInv F y)))
  exact hdF.of_local_left_inverse hG_cont.continuousAt hne (Filter.Eventually.of_forall hright)

/-- **Characterization of the inverse flux derivative `G = (F')⁻¹`**
(Evans, *Partial Differential Equations*, 2nd ed., §3.4.2, equation (28), printed p. 144, and
§3.4.4, printed p. 153).

If `F : ℝ → ℝ` is `C²` and uniformly convex with `deriv (deriv F) z ≥ θ > 0` for all `z`, then
`fluxDerivInv F` is a global two-sided inverse to `deriv F`, is strictly increasing, belongs to
`C¹(ℝ)`, and satisfies the global `(1 / θ)`-Lipschitz bound
`fluxDerivInv F y₂ - fluxDerivInv F y₁ ≤ (y₂ - y₁) / θ` for all `y₁ ≤ y₂`. -/
theorem fluxDerivInv_spec {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {θ : ℝ} (hθ : 0 < θ) (hF'' : ∀ z : ℝ, θ ≤ deriv (deriv F) z) :
    Function.LeftInverse (fluxDerivInv F) (deriv F) ∧
      Function.RightInverse (fluxDerivInv F) (deriv F) ∧
      StrictMono (fluxDerivInv F) ∧
      ContDiff ℝ 1 (fluxDerivInv F) ∧
      ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → fluxDerivInv F y₂ - fluxDerivInv F y₁ ≤ (y₂ - y₁) / θ := by
  have hsm := strictMono_deriv_F hF hθ hF''
  have hsurj := surjective_deriv_F hF hθ hF''
  have hleft : Function.LeftInverse (fluxDerivInv F) (deriv F) :=
    Function.leftInverse_invFun hsm.injective
  have hright : Function.RightInverse (fluxDerivInv F) (deriv F) :=
    Function.rightInverse_invFun hsurj
  have hG_sm : StrictMono (fluxDerivInv F) := by
    intro y₁ y₂ hy
    by_contra hnot
    push Not at hnot
    have hle := hsm.monotone hnot
    rw [hright y₂, hright y₁] at hle
    linarith
  have hG_lip : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ →
      fluxDerivInv F y₂ - fluxDerivInv F y₁ ≤ (y₂ - y₁) / θ := by
    intro y₁ y₂ hy
    have hle_G : fluxDerivInv F y₁ ≤ fluxDerivInv F y₂ := hG_sm.monotone hy
    have hstrong := deriv_F_strong_mono hF hF'' hle_G
    rw [hright y₂, hright y₁] at hstrong
    rwa [le_div_iff₀ hθ, mul_comm]
  have hG_cont : Continuous (fluxDerivInv F) := by
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨ε * θ, mul_pos hε hθ, fun z hz => ?_⟩
    rw [Real.dist_eq] at hz ⊢
    have habs : |fluxDerivInv F z - fluxDerivInv F y| ≤ |z - y| / θ := by
      rcases le_total y z with hyz | hzy
      · have hnn : 0 ≤ fluxDerivInv F z - fluxDerivInv F y := sub_nonneg.mpr (hG_sm.monotone hyz)
        rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hyz)]
        exact hG_lip y z hyz
      · have hnp : fluxDerivInv F z - fluxDerivInv F y ≤ 0 := sub_nonpos.mpr (hG_sm.monotone hzy)
        rw [abs_of_nonpos hnp, neg_sub, abs_of_nonpos (sub_nonpos.mpr hzy), neg_sub]
        exact hG_lip z y hzy
    calc |fluxDerivInv F z - fluxDerivInv F y|
        ≤ |z - y| / θ := habs
      _ < (ε * θ) / θ := div_lt_div_of_pos_right hz hθ
      _ = ε := mul_div_cancel_right₀ ε hθ.ne'
  have hG_cd : ContDiff ℝ 1 (fluxDerivInv F) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y => (hasDerivAt_fluxDerivInv hF hθ hF'' hright hG_cont y).differentiableAt, ?_⟩
    have hdeq : deriv (fluxDerivInv F) =
        fun y => (deriv (deriv F) (fluxDerivInv F y))⁻¹ :=
      funext fun y => (hasDerivAt_fluxDerivInv hF hθ hF'' hright hG_cont y).deriv
    rw [hdeq]
    have hdF_cd : ContDiff ℝ 1 (deriv F) := hF.iterate_deriv' 1 1
    have hddF_cont : Continuous (deriv (deriv F)) := hdF_cd.continuous_deriv le_rfl
    exact (hddF_cont.comp hG_cont).inv₀ fun y =>
      ne_of_gt (lt_of_lt_of_le hθ (hF'' (fluxDerivInv F y)))
  exact ⟨hleft, hright, hG_sm, hG_cd, hG_lip⟩

/-! ### Private test-function and rarefaction-profile helpers -/

private theorem uniqueDiffOn_upperHalf' : UniqueDiffOn ℝ {p : ℝ × ℝ | 0 ≤ p.2} := by
  have heq : {p : ℝ × ℝ | 0 ≤ p.2} = univ ×ˢ Ici (0 : ℝ) := by
    ext ⟨x, t⟩; simp
  rw [heq]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

private theorem upperHalf_mem_nhds' {x t : ℝ} (ht : 0 < t) :
    {p : ℝ × ℝ | 0 ≤ p.2} ∈ 𝓝 (x, t) :=
  Filter.mem_of_superset ((isOpen_lt continuous_const continuous_snd).mem_nhds ht)
    fun q (hq : 0 < q.2) => show 0 ≤ q.2 from hq.le

private theorem hasFDerivAt_test_pos {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v {p : ℝ × ℝ | 0 ≤ p.2}) {x t : ℝ} (ht : 0 < t) :
    HasFDerivAt v (fderivWithin ℝ v {p : ℝ × ℝ | 0 ≤ p.2} (x, t)) (x, t) := by
  have hmem := upperHalf_mem_nhds' (x := x) ht
  have hd : DifferentiableAt ℝ v (x, t) :=
    (hv.contDiffAt hmem).differentiableAt one_ne_zero
  rw [fderivWithin_of_mem_nhds hmem]
  exact hd.hasFDerivAt

private theorem hasDerivAt_test_t_pos {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v {p : ℝ × ℝ | 0 ≤ p.2}) {x t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => v (x, s))
      (fderivWithin ℝ v {p : ℝ × ℝ | 0 ≤ p.2} (x, t) (0, 1)) t :=
  (hasFDerivAt_test_pos hv ht).comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))

private theorem hasDerivAt_test_x_pos {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v {p : ℝ × ℝ | 0 ≤ p.2}) {x t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y => v (y, t))
      (fderivWithin ℝ v {p : ℝ × ℝ | 0 ≤ p.2} (x, t) (1, 0)) x :=
  (hasFDerivAt_test_pos hv ht).comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))

private theorem test_bounds_and_integrable_derivs {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v {p : ℝ × ℝ | 0 ≤ p.2})
    (hsupp : IsCompact (closure {p : ℝ × ℝ | 0 ≤ p.2 ∧ v p ≠ 0})) :
    ∃ R M_v : ℝ, 0 < R ∧ 0 ≤ M_v ∧
      (∀ x t : ℝ, 0 ≤ t → (R ≤ |x| ∨ R ≤ t) → v (x, t) = 0) ∧
      (∀ x t : ℝ, 0 < t → (R ≤ |x| ∨ R ≤ t) →
        deriv (fun s => v (x, s)) t = 0 ∧ deriv (fun y => v (y, t)) x = 0) ∧
      (∀ x t : ℝ, 0 ≤ t → |v (x, t)| ≤ M_v) ∧
      IntegrableOn (fun p : ℝ × ℝ => deriv (fun s => v (p.1, s)) p.2) {p : ℝ × ℝ | 0 < p.2} ∧
      IntegrableOn (fun p : ℝ × ℝ => deriv (fun y => v (y, p.2)) p.1) {p : ℝ × ℝ | 0 < p.2} := by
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
    · linarith [(le_max_left _ _).trans hball]
    · linarith [(le_max_right _ _).trans hball, le_abs_self t]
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
  let K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 R
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ {p : ℝ × ℝ | 0 ≤ p.2} := fun _ hp => hp.2.1
  obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn (hv.continuousOn.mono hK_sub)
  set M_v : ℝ := max 0 M₀
  have hv_bd : ∀ x t : ℝ, 0 ≤ t → |v (x, t)| ≤ M_v := by
    intro x t ht
    by_cases hxt : R ≤ |x| ∨ R ≤ t
    · rw [hv_zero x t ht hxt, abs_zero]
      exact le_max_left _ _
    · push Not at hxt
      have h1 : |v (x, t)| ≤ M₀ := by
        simpa [Real.norm_eq_abs] using hM₀ (x, t) ⟨abs_le.mp hxt.1.le, ht, hxt.2.le⟩
      exact h1.trans (le_max_right _ _)
  have hsol_t : IsIntegralSolution (fun _ => 0) (fun _ => 1) (fun _ _ => 1) :=
    (isIntegralSolution_piecewiseConst_iff (u_l := 1) (u_r := 1) (x₀ := 0) (σ := 0)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).mpr (by ring)
  have hsol_x : IsIntegralSolution (fun _ => 1) (fun _ => 0) (fun _ _ => 0) :=
    (isIntegralSolution_piecewiseConst_iff (u_l := 0) (u_r := 0) (x₀ := 0) (σ := 0)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).mpr (by ring)
  have hvt_int : IntegrableOn (fun p : ℝ × ℝ => deriv (fun s => v (p.1, s)) p.2)
      {p : ℝ × ℝ | 0 < p.2} := by
    simpa using (hsol_t.2 v hv hsupp).1
  have hvx_int : IntegrableOn (fun p : ℝ × ℝ => deriv (fun y => v (y, p.2)) p.1)
      {p : ℝ × ℝ | 0 < p.2} := by
    simpa using (hsol_x.2 v hv hsupp).1
  exact ⟨R, M_v, hR_pos, le_max_left _ _, hv_zero, hderiv_zero, hv_bd, hvt_int, hvx_int⟩

private def rarefactionProfile (F : ℝ → ℝ) (u_l u_r ξ : ℝ) : ℝ :=
  if ξ < deriv F u_l then u_l
  else if ξ < deriv F u_r then fluxDerivInv F ξ
  else u_r

private theorem rarefactionProfile_eq_clamp {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {θ : ℝ} (hθ : 0 < θ) (hF'' : ∀ z : ℝ, θ ≤ deriv (deriv F) z)
    {u_l u_r : ℝ} (hu : u_l < u_r) (ξ : ℝ) :
    rarefactionProfile F u_l u_r ξ =
      fluxDerivInv F (min (deriv F u_r) (max (deriv F u_l) ξ)) := by
  obtain ⟨hleft, _, _, _, _⟩ := fluxDerivInv_spec hF hθ hF''
  have halr : deriv F u_l < deriv F u_r := strictMono_deriv_F hF hθ hF'' hu
  dsimp [rarefactionProfile]
  by_cases h1 : ξ < deriv F u_l
  · simp [h1, max_eq_left h1.le, min_eq_right halr.le, hleft u_l]
  · have h1' : deriv F u_l ≤ ξ := not_lt.mp h1
    by_cases h2 : ξ < deriv F u_r
    · simp [h1, h2, max_eq_right h1', min_eq_right h2.le]
    · simp [h1, h2, max_eq_right h1', min_eq_left (not_lt.mp h2), hleft u_r]

private theorem rarefactionProfile_props {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {θ : ℝ} (hθ : 0 < θ) (hF'' : ∀ z : ℝ, θ ≤ deriv (deriv F) z)
    {u_l u_r : ℝ} (hu : u_l < u_r) :
    Continuous (rarefactionProfile F u_l u_r) ∧
      (∀ ξ : ℝ, u_l ≤ rarefactionProfile F u_l u_r ξ ∧
        rarefactionProfile F u_l u_r ξ ≤ u_r) ∧
      (∀ ξ₁ ξ₂ : ℝ, ξ₁ ≤ ξ₂ →
        rarefactionProfile F u_l u_r ξ₂ - rarefactionProfile F u_l u_r ξ₁ ≤ (ξ₂ - ξ₁) / θ) ∧
      (∀ ξ : ℝ, HasDerivAt
        (fun s => F (rarefactionProfile F u_l u_r s) - s * rarefactionProfile F u_l u_r s)
        (-rarefactionProfile F u_l u_r ξ) ξ) := by
  obtain ⟨hleft, hright, hG_sm, hG_cd, hG_lip⟩ := fluxDerivInv_spec hF hθ hF''
  have halr : deriv F u_l < deriv F u_r := strictMono_deriv_F hF hθ hF'' hu
  let ũ : ℝ → ℝ := rarefactionProfile F u_l u_r
  have hclamp_eq : ũ = fun ξ => fluxDerivInv F (min (deriv F u_r) (max (deriv F u_l) ξ)) :=
    funext fun ξ => rarefactionProfile_eq_clamp hF hθ hF'' hu ξ
  have hũ_cont : Continuous ũ := by
    rw [hclamp_eq]
    exact hG_cd.continuous.comp (continuous_const.min (continuous_const.max continuous_id))
  have hũ_bounds : ∀ ξ : ℝ, u_l ≤ ũ ξ ∧ ũ ξ ≤ u_r := by
    intro ξ
    rw [hclamp_eq]
    have hlow : deriv F u_l ≤ min (deriv F u_r) (max (deriv F u_l) ξ) :=
      le_min halr.le (le_max_left _ _)
    have hhigh : min (deriv F u_r) (max (deriv F u_l) ξ) ≤ deriv F u_r :=
      min_le_left _ _
    have h1 := hG_sm.monotone hlow
    have h2 := hG_sm.monotone hhigh
    rw [hleft u_l] at h1
    rw [hleft u_r] at h2
    exact ⟨h1, h2⟩
  have hũ_lip : ∀ ξ₁ ξ₂ : ℝ, ξ₁ ≤ ξ₂ → ũ ξ₂ - ũ ξ₁ ≤ (ξ₂ - ξ₁) / θ := by
    intro ξ₁ ξ₂ h12
    let c : ℝ → ℝ := fun s => min (deriv F u_r) (max (deriv F u_l) s)
    have hc_mono : c ξ₁ ≤ c ξ₂ := min_le_min_left _ (max_le_max_left _ h12)
    have hc_diff : c ξ₂ - c ξ₁ ≤ ξ₂ - ξ₁ := by
      dsimp [c]
      have hmax : max (deriv F u_l) ξ₂ - max (deriv F u_l) ξ₁ ≤ ξ₂ - ξ₁ := by
        rcases le_total (deriv F u_l) ξ₁ with h_l1 | h_1l
        · rw [max_eq_right h_l1, max_eq_right (h_l1.trans h12)]
        · rcases le_total (deriv F u_l) ξ₂ with h_l2 | h_2l
          · rw [max_eq_left h_1l, max_eq_right h_l2]; linarith
          · rw [max_eq_left h_1l, max_eq_left h_2l]; linarith
      rcases le_total (deriv F u_r) (max (deriv F u_l) ξ₁) with h_r1 | h_1r
      · have h_r2 : deriv F u_r ≤ max (deriv F u_l) ξ₂ :=
          h_r1.trans (max_le_max_left _ h12)
        rw [min_eq_left h_r1, min_eq_left h_r2]; linarith
      · rw [min_eq_right h_1r]
        have hmin_le : min (deriv F u_r) (max (deriv F u_l) ξ₂) ≤ max (deriv F u_l) ξ₂ :=
          min_le_right _ _
        linarith
    have hstep1 : ũ ξ₂ - ũ ξ₁ ≤ (c ξ₂ - c ξ₁) / θ := by
      rw [hclamp_eq]
      exact hG_lip (c ξ₁) (c ξ₂) hc_mono
    exact hstep1.trans (div_le_div_of_nonneg_right hc_diff hθ.le)
  -- Prove `ψ'(ξ) = -ũ(ξ)` everywhere by matching `ψ` with its antiderivative `Ψ`.
  let a_l : ℝ := deriv F u_l
  let a_r : ℝ := deriv F u_r
  let ψ : ℝ → ℝ := fun s => F (ũ s) - s * ũ s
  let Ψ : ℝ → ℝ := fun ξ => (F u_l - a_l * u_l) - ∫ s in a_l..ξ, ũ s
  have hΨ_deriv : ∀ ξ : ℝ, HasDerivAt Ψ (-ũ ξ) ξ := by
    intro ξ
    have hint_d : HasDerivAt (fun ξ => ∫ s in a_l..ξ, ũ s) (ũ ξ) ξ :=
      (hũ_cont.integral_hasStrictDerivAt a_l ξ).hasDerivAt
    exact ((hasDerivAt_const ξ (F u_l - a_l * u_l)).sub hint_d).congr_deriv (zero_sub _)
  let D : ℝ → ℝ := fun ξ => ψ ξ - Ψ ξ
  have hD_cont : Continuous D :=
    ((hF.continuous.comp hũ_cont).sub (continuous_id.mul hũ_cont)).sub
      (continuous_const.sub (intervalIntegral.continuous_primitive
        (fun a b => hũ_cont.intervalIntegrable a b) a_l))
  have hũ_al : ũ a_l = u_l := by
    rw [hclamp_eq]
    simp [a_l, min_eq_right halr.le, hleft u_l]
  have hD_al : D a_l = 0 := by
    simp [D, ψ, Ψ, hũ_al]
  have hF_diff : ∀ z : ℝ, HasDerivAt F (deriv F z) z :=
    fun z => (hF.differentiable two_ne_zero z).hasDerivAt
  have hG_diff : ∀ z : ℝ, HasDerivAt (fluxDerivInv F) (deriv (fluxDerivInv F) z) z :=
    fun z => (hG_cd.differentiable one_ne_zero z).hasDerivAt
  have hψ_deriv_lt : ∀ ξ < a_l, HasDerivAt ψ (-ũ ξ) ξ := by
    intro ξ hξ
    have hev : ψ =ᶠ[𝓝 ξ] fun s => F u_l - s * u_l := by
      filter_upwards [Iio_mem_nhds hξ] with s (hs : s < a_l)
      simp [ψ, ũ, rarefactionProfile, a_l, hs]
    have hũ_eq : ũ ξ = u_l := by simp [ũ, rarefactionProfile, a_l, hξ]
    have hd : HasDerivAt (fun s : ℝ => F u_l - s * u_l) (-u_l) ξ :=
      ((hasDerivAt_const ξ (F u_l)).sub ((hasDerivAt_id ξ).mul_const u_l)).congr_deriv (by ring)
    exact hũ_eq ▸ hd.congr_of_eventuallyEq hev
  have hψ_deriv_mid : ∀ ξ ∈ Ioo a_l a_r, HasDerivAt ψ (-ũ ξ) ξ := by
    intro ξ hξ
    have hev : ψ =ᶠ[𝓝 ξ] fun s => F (fluxDerivInv F s) - s * fluxDerivInv F s := by
      filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with s hs
      simp [ψ, ũ, rarefactionProfile, a_l, a_r, not_lt.mpr hs.1.le, hs.2]
    have hũ_eq : ũ ξ = fluxDerivInv F ξ := by
      simp [ũ, rarefactionProfile, a_l, a_r, not_lt.mpr hξ.1.le, hξ.2]
    have hd1 := (hF_diff (fluxDerivInv F ξ)).comp ξ (hG_diff ξ)
    have hd2 := (hasDerivAt_id ξ).mul (hG_diff ξ)
    have hd : HasDerivAt (fun s => F (fluxDerivInv F s) - s * fluxDerivInv F s)
        (-fluxDerivInv F ξ) ξ :=
      (hd1.sub hd2).congr_deriv (by rw [hright ξ]; simp only [id_eq]; ring)
    exact hũ_eq ▸ hd.congr_of_eventuallyEq hev
  have hψ_deriv_gt : ∀ ξ : ℝ, a_r < ξ → HasDerivAt ψ (-ũ ξ) ξ := by
    intro ξ hξ
    have hev : ψ =ᶠ[𝓝 ξ] fun s => F u_r - s * u_r := by
      filter_upwards [Ioi_mem_nhds hξ] with s (hs : a_r < s)
      simp [ψ, ũ, rarefactionProfile, a_r, not_lt.mpr (halr.trans hs).le, not_lt.mpr hs.le]
    have hũ_eq : ũ ξ = u_r := by
      simp [ũ, rarefactionProfile, a_r, not_lt.mpr (halr.trans hξ).le, not_lt.mpr hξ.le]
    have hd : HasDerivAt (fun s : ℝ => F u_r - s * u_r) (-u_r) ξ :=
      ((hasDerivAt_const ξ (F u_r)).sub ((hasDerivAt_id ξ).mul_const u_r)).congr_deriv (by ring)
    exact hũ_eq ▸ hd.congr_of_eventuallyEq hev
  have hD_zero_left : ∀ ξ ≤ a_l, D ξ = 0 := by
    intro ξ hξ
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ hD_cont.continuousOn
      (fun s hs => ((hψ_deriv_lt s hs.2).sub (hΨ_deriv s)).congr_deriv (sub_self _))
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hI
    linarith [hD_al]
  have hD_zero_mid : ∀ ξ ∈ Icc a_l a_r, D ξ = 0 := by
    intro ξ hξ
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ.1 hD_cont.continuousOn
      (fun s hs =>
        ((hψ_deriv_mid s ⟨hs.1, hs.2.trans_le hξ.2⟩).sub (hΨ_deriv s)).congr_deriv (sub_self _))
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hI
    linarith [hD_al]
  have hD_ar : D a_r = 0 := hD_zero_mid a_r ⟨halr.le, le_rfl⟩
  have hD_zero_right : ∀ ξ : ℝ, a_r ≤ ξ → D ξ = 0 := by
    intro ξ hξ
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ hD_cont.continuousOn
      (fun s hs => ((hψ_deriv_gt s hs.1).sub (hΨ_deriv s)).congr_deriv (sub_self _))
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hI
    linarith [hD_ar]
  have hψ_eq_Ψ : ψ = Ψ := by
    funext ξ
    have hD0 : D ξ = 0 := by
      rcases le_or_gt ξ a_l with h1 | h1
      · exact hD_zero_left ξ h1
      · rcases le_or_gt ξ a_r with h2 | h2
        · exact hD_zero_mid ξ ⟨h1.le, h2⟩
        · exact hD_zero_right ξ h2.le
    exact sub_eq_zero.mp hD0
  refine ⟨hũ_cont, hũ_bounds, hũ_lip, fun ξ => ?_⟩
  change HasDerivAt ψ (-ũ ξ) ξ
  rw [hψ_eq_Ψ]
  exact hΨ_deriv ξ

/-! ### Public theorems: Solution of Riemann's problem (Evans §3.4.4, Theorem 4) -/

/-- **Solution of Riemann's problem, shock wave case (`u_l > u_r`)**
(Evans, *Partial Differential Equations*, 2nd ed., §3.4.4, Theorem 4 (i), printed pp. 153–154,
without its uniqueness clause).

Suppose `F : ℝ → ℝ` is `C²` and uniformly convex (`∀ z, θ ≤ deriv (deriv F) z` with `0 < θ`) and
`u_r < u_l`. Then the shock wave `riemannShock F u_l u_r` with speed
`σ = (F u_l - F u_r) / (u_l - u_r)` is an integral solution of `u_t + F(u)_x = 0` with initial
datum `riemannInit u_l u_r`, satisfies the one-sided jump entropy condition
`SatisfiesEntropyCondition (riemannShock F u_l u_r)` (in fact `u(x + z, t) - u(x, t) ≤ 0` for all
`t > 0, z > 0`), and satisfies Lax's shock entropy inequalities `F'(u_r) < σ < F'(u_l)` (§3.4.1,
equation (17), printed p. 142, verified in Step 1 of the proof on printed p. 154).

Uniqueness in Evans's Theorem 4 (i) invokes §3.4.3 Theorem 3, which is not yet in the library,
and is therefore omitted here. -/
theorem riemann_problem_shock {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {θ : ℝ} (hθ : 0 < θ) (hF'' : ∀ z : ℝ, θ ≤ deriv (deriv F) z)
    {u_l u_r : ℝ} (hu : u_r < u_l) :
    IsIntegralSolution F (riemannInit u_l u_r) (riemannShock F u_l u_r) ∧
      SatisfiesEntropyCondition (riemannShock F u_l u_r) ∧
      (deriv F u_r < (F u_l - F u_r) / (u_l - u_r) ∧
        (F u_l - F u_r) / (u_l - u_r) < deriv F u_l) := by
  set σ : ℝ := (F u_l - F u_r) / (u_l - u_r)
  have hsol : IsIntegralSolution F (riemannInit u_l u_r) (riemannShock F u_l u_r) := by
    refine (isIntegralSolution_piecewiseConst_iff (u_l := u_l) (u_r := u_r) (x₀ := 0) (σ := σ)
      (fun x hx => by simp [riemannInit, hx])
      (fun x hx => by simp [riemannInit, not_lt.mpr hx.le])
      (fun x t ht hxt => ?_)
      (fun x t ht hxt => ?_)).mpr ?_
    · rw [zero_add] at hxt
      have hdiv : x / t < σ := (div_lt_iff₀ ht).mpr hxt
      simp [riemannShock, σ, hdiv]
    · rw [zero_add] at hxt
      have hnot : ¬ x / t < σ := not_lt.mpr ((le_div_iff₀ ht).mpr hxt.le)
      simp [riemannShock, σ, hnot]
    · exact (div_mul_cancel₀ (F u_l - F u_r) (sub_ne_zero.mpr hu.ne')).symm
  have hent : SatisfiesEntropyCondition (riemannShock F u_l u_r) := by
    refine ⟨0, le_rfl, fun x t z ht hz => ?_⟩
    rw [zero_div, zero_mul]
    have hlt_xt : x / t < (x + z) / t := div_lt_div_of_pos_right (by linarith) ht
    dsimp [riemannShock]
    split_ifs with h1 h2 h2
    · linarith
    · exact (h2 (hlt_xt.trans h1)).elim
    · linarith
    · linarith
  have hlax : deriv F u_r < σ ∧ σ < deriv F u_l := by
    have hF_diff : ∀ z : ℝ, HasDerivAt F (deriv F z) z :=
      fun z => (hF.differentiable two_ne_zero z).hasDerivAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope F (deriv F) hu
      hF.continuous.continuousOn (fun z _ => hF_diff z)
    have hsm := strictMono_deriv_F hF hθ hF''
    have hc_σ : deriv F c = σ := hc_eq
    exact ⟨hc_σ ▸ hsm hc_mem.1, hc_σ ▸ hsm hc_mem.2⟩
  exact ⟨hsol, hent, hlax⟩

/-- **Solution of Riemann's problem, rarefaction wave case (`u_l < u_r`)**
(Evans, *Partial Differential Equations*, 2nd ed., §3.4.4, Theorem 4 (ii), printed pp. 154–155,
without its uniqueness clause).

Suppose `F : ℝ → ℝ` is `C²` and uniformly convex (`∀ z, θ ≤ deriv (deriv F) z` with `0 < θ`) and
`u_l < u_r`. Then the rarefaction wave `riemannRarefaction F u_l u_r` is an integral solution of
`u_t + F(u)_x = 0` with initial datum `riemannInit u_l u_r`, satisfies the entropy condition
`SatisfiesEntropyCondition (riemannRarefaction F u_l u_r)`, is continuous on `ℝ × (0, ∞)`, and
satisfies the explicit Oleinik one-sided Lipschitz estimate
`riemannRarefaction F u_l u_r (x + z) t - riemannRarefaction F u_l u_r x t ≤ (1 / θ) / t * z`
for all `x ∈ ℝ`, `t > 0`, and `z > 0`.

Uniqueness in Evans's Theorem 4 (ii) invokes §3.4.3 Theorem 3, which is not yet in the library,
and is therefore omitted here. -/
theorem riemann_problem_rarefaction {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {θ : ℝ} (hθ : 0 < θ) (hF'' : ∀ z : ℝ, θ ≤ deriv (deriv F) z)
    {u_l u_r : ℝ} (hu : u_l < u_r) :
    IsIntegralSolution F (riemannInit u_l u_r) (riemannRarefaction F u_l u_r) ∧
      SatisfiesEntropyCondition (riemannRarefaction F u_l u_r) ∧
      ContinuousOn (fun p : ℝ × ℝ => riemannRarefaction F u_l u_r p.1 p.2)
        {p : ℝ × ℝ | 0 < p.2} ∧
      (∀ x t z : ℝ, 0 < t → 0 < z →
        riemannRarefaction F u_l u_r (x + z) t - riemannRarefaction F u_l u_r x t ≤
          (1 / θ) / t * z) := by
  obtain ⟨hũ_cont, hũ_bounds, hũ_lip, hψ_deriv⟩ := rarefactionProfile_props hF hθ hF'' hu
  let ũ : ℝ → ℝ := rarefactionProfile F u_l u_r
  let u : ℝ → ℝ → ℝ := riemannRarefaction F u_l u_r
  have hu_eq_ũ : ∀ x t : ℝ, u x t = ũ (x / t) := fun _ _ => rfl
  have hu_cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) {p : ℝ × ℝ | 0 < p.2} := by
    have hdiv_cont : ContinuousOn (fun p : ℝ × ℝ => p.1 / p.2) {p : ℝ × ℝ | 0 < p.2} :=
      continuousOn_fst.div continuousOn_snd fun _ (hp : 0 < _) => hp.ne'
    exact hũ_cont.continuousOn.comp hdiv_cont (mapsTo_univ _ _)
  have holeinik : ∀ x t z : ℝ, 0 < t → 0 < z → u (x + z) t - u x t ≤ (1 / θ) / t * z := by
    intro x t z ht hz
    rw [hu_eq_ũ, hu_eq_ũ]
    have hle : x / t ≤ (x + z) / t := div_le_div_of_nonneg_right (by linarith) ht.le
    have hlip := hũ_lip (x / t) ((x + z) / t) hle
    have hdiff : ((x + z) / t - x / t) / θ = (1 / θ) / t * z := by
      field_simp [ht.ne', hθ.ne']
      ring
    rwa [hdiff] at hlip
  have hent : SatisfiesEntropyCondition u :=
    ⟨1 / θ, by positivity, holeinik⟩
  -- Prove `IsIntegralSolution F (riemannInit u_l u_r) u`.
  set M_u : ℝ := max |u_l| |u_r|
  have hũ_abs : ∀ ξ : ℝ, |ũ ξ| ≤ M_u := by
    intro ξ
    obtain ⟨hl, hr⟩ := hũ_bounds ξ
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le u_l, le_max_left |u_l| |u_r|],
      by linarith [le_abs_self u_r, le_max_right |u_l| |u_r|]⟩
  obtain ⟨M_F₀, hM_F₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF.continuous.continuousOn (s := Icc u_l u_r))
  set M_F : ℝ := max 0 M_F₀
  have hFũ_abs : ∀ ξ : ℝ, |F (ũ ξ)| ≤ M_F := by
    intro ξ
    have hmem : ũ ξ ∈ Icc u_l u_r := hũ_bounds ξ
    have h1 : |F (ũ ξ)| ≤ M_F₀ := by simpa [Real.norm_eq_abs] using hM_F₀ (ũ ξ) hmem
    exact h1.trans (le_max_right _ _)
  have hopen_meas : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
    (isOpen_lt continuous_const continuous_snd).measurableSet
  have hu_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => u p.1 p.2)
      (volume.restrict {p : ℝ × ℝ | 0 < p.2}) :=
    hu_cont.aestronglyMeasurable hopen_meas
  have hFu_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => F (u p.1 p.2))
      (volume.restrict {p : ℝ × ℝ | 0 < p.2}) :=
    (hF.continuous.comp_continuousOn hu_cont).aestronglyMeasurable hopen_meas
  have hu_memLp : MemLp (fun p : ℝ × ℝ => u p.1 p.2) ⊤
      (volume.restrict {p : ℝ × ℝ | 0 < p.2}) := by
    refine memLp_top_of_bound hu_meas M_u (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, hu_eq_ũ]
    exact hũ_abs _
  refine ⟨⟨hu_memLp, fun v hv hsupp => ?_⟩, hent, hu_cont, holeinik⟩
  obtain ⟨R, M_v, hR_pos, hMv_nn, hv_zero, hderiv_zero, hv_bd, hvt_int, hvx_int⟩ :=
    test_bounds_and_integrable_derivs hv hsupp
  have hint1 : IntegrableOn (fun p : ℝ × ℝ => u p.1 p.2 * deriv (fun s => v (p.1, s)) p.2)
      {p : ℝ × ℝ | 0 < p.2} :=
    hvt_int.bdd_mul (c := M_u) hu_meas (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, hu_eq_ũ]; exact hũ_abs _)
  have hint2 : IntegrableOn (fun p : ℝ × ℝ => F (u p.1 p.2) * deriv (fun y => v (y, p.2)) p.1)
      {p : ℝ × ℝ | 0 < p.2} :=
    hvx_int.bdd_mul (c := M_F) hFu_meas (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, hu_eq_ũ]; exact hFũ_abs _)
  have hint_st : IntegrableOn
      (fun p : ℝ × ℝ => u p.1 p.2 * deriv (fun s => v (p.1, s)) p.2 +
        F (u p.1 p.2) * deriv (fun y => v (y, p.2)) p.1)
      {p : ℝ × ℝ | 0 < p.2} := hint1.add hint2
  have hv0_cont : Continuous fun x : ℝ => v (x, 0) :=
    hv.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ => (le_rfl : (0 : ℝ) ≤ 0)
  have hv0_cs : HasCompactSupport fun x : ℝ => v (x, 0) := by
    refine HasCompactSupport.intro (K := Icc (-R) R) isCompact_Icc fun x hx => ?_
    apply hv_zero x 0 le_rfl (Or.inl ?_)
    by_contra hlt; push Not at hlt; exact hx (abs_le.mp hlt.le)
  have hint_init : Integrable fun x : ℝ => riemannInit u_l u_r x * v (x, 0) :=
    (hv0_cont.integrable_of_hasCompactSupport hv0_cs).bdd_mul (c := M_u)
      (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; dsimp [riemannInit]; split_ifs
        · exact le_max_left _ _
        · exact le_max_right _ _)
  refine ⟨hint_st, hint_init, ?_⟩
  -- Set up Fubini slice `S(t) = ∫ x, H(x, t)` and truncation times `ε n → 0⁺` up to `T = R + 1`.
  let H : ℝ × ℝ → ℝ := fun p =>
    u p.1 p.2 * deriv (fun s => v (p.1, s)) p.2 + F (u p.1 p.2) * deriv (fun y => v (y, p.2)) p.1
  have hdom_eq : {p : ℝ × ℝ | 0 < p.2} = univ ×ˢ Ioi (0 : ℝ) := by ext ⟨x, t⟩; simp
  have hprod_int : Integrable H ((volume.restrict univ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← hdom_eq]
    exact hint_st
  let S : ℝ → ℝ := fun t => ∫ x : ℝ, H (x, t)
  have hfub_H : (∫ p in {p : ℝ × ℝ | 0 < p.2}, H p) = ∫ t in Ioi (0 : ℝ), S t := by
    rw [hdom_eq, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm H hprod_int]
    simp [S]
  have hS_int : IntegrableOn S (Ioi 0) := by
    simpa [IntegrableOn, S] using hprod_int.integral_prod_right
  set T : ℝ := R + 1
  have hT_pos : 0 < T := by positivity
  have hS_zero_gt_R : ∀ t : ℝ, R ≤ t → S t = 0 := by
    intro t htR
    have ht_pos : 0 < t := lt_of_lt_of_le hR_pos htR
    have hH0 : ∀ x : ℝ, H (x, t) = 0 := by
      intro x
      obtain ⟨h0t, h0x⟩ := hderiv_zero x t ht_pos (Or.inr htR)
      simp [H, h0t, h0x]
    simp [S, hH0]
  let ε : ℕ → ℝ := fun n => min (R / 2) (1 / ((n : ℝ) + 1))
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by
    dsimp [ε]; exact lt_min (half_pos hR_pos) (by positivity)
  have hε_lt_T : ∀ n : ℕ, ε n < T := fun n =>
    (min_le_left _ _).trans_lt (by linarith)
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hmin : Tendsto (fun n : ℕ => min (R / 2) (1 / ((n : ℝ) + 1))) atTop
        (𝓝 (min (R / 2) 0)) := tendsto_const_nhds.min h1
    rwa [min_eq_right (half_pos hR_pos).le] at hmin
  -- Limit 1: `∫ t in (ε n)..T, S t → ∫ t in Ioi 0, S t` by dominated convergence.
  have htend_lhs : Tendsto (fun n : ℕ => ∫ t in (ε n)..T, S t) atTop
      (𝓝 (∫ p in {p : ℝ × ℝ | 0 < p.2}, H p)) := by
    rw [hfub_H]
    have heq_fn : (fun n : ℕ => ∫ t in (ε n)..T, S t) =
        fun n : ℕ => ∫ t in Ioi (0 : ℝ), (Ioc (ε n) T).indicator S t := by
      funext n
      rw [intervalIntegral.integral_of_le (hε_lt_T n).le]
      have hsub_n : Ioc (ε n) T ⊆ Ioi (0 : ℝ) :=
        fun t ht => (hε_pos n).trans ht.1
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hsub_n]
    rw [heq_fn]
    refine tendsto_integral_of_dominated_convergence (fun t => ‖S t‖)
      (fun n => hS_int.aestronglyMeasurable.indicator measurableSet_Ioc)
      hS_int.norm
      (fun n => Filter.Eventually.of_forall fun t => norm_indicator_le_norm_self S t) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun t (ht : 0 < t) => ?_
    by_cases htT : t ≤ T
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hε_tendsto.eventually (Iio_mem_nhds ht)] with n (hn : ε n < t)
      exact (indicator_of_mem (s := Ioc (ε n) T) ⟨hn, htT⟩ S).symm
    · push Not at htT
      have hSt0 : S t = 0 := hS_zero_gt_R t (by linarith)
      rw [hSt0]
      refine tendsto_const_nhds.congr fun n => ?_
      exact (indicator_of_notMem (s := Ioc (ε n) T) (fun h => htT.not_ge h.2) S).symm
  -- Exact evaluation on `[(ε n), T]` via self-similar coordinates `x = t * ξ`.
  let ψ : ℝ → ℝ := fun ξ => F (ũ ξ) - ξ * ũ ξ
  have htrunc_eq : ∀ n : ℕ,
      (∫ t in (ε n)..T, S t) = -(∫ x : ℝ, ũ (x / ε n) * v (x, ε n)) := by
    intro n
    set e : ℝ := ε n
    have he_pos : 0 < e := hε_pos n
    have he_lt_T : e < T := hε_lt_T n
    set B : ℝ := R / e + 1
    have hB_pos : 0 < B := by positivity
    have hout_tB : ∀ t ξ : ℝ, e ≤ t → B ≤ |ξ| → R < |t * ξ| := by
      intro t ξ het hBξ
      have ht_pos : 0 < t := he_pos.trans_le het
      rw [abs_mul, abs_of_pos ht_pos]
      have h1 : e * B ≤ t * |ξ| := mul_le_mul het hBξ hB_pos.le ht_pos.le
      have h2 : e * B = R + e := by dsimp [B]; field_simp [he_pos.ne']
      linarith
    let vt_ext : ℝ × ℝ → ℝ := fun p => fderivWithin ℝ v {q : ℝ × ℝ | 0 ≤ q.2} p (0, 1)
    let vx_ext : ℝ × ℝ → ℝ := fun p => fderivWithin ℝ v {q : ℝ × ℝ | 0 ≤ q.2} p (1, 0)
    have hvt_ext_cont : ContinuousOn vt_ext {p : ℝ × ℝ | 0 ≤ p.2} :=
      (hv.continuousOn_fderivWithin uniqueDiffOn_upperHalf' le_rfl).clm_apply continuousOn_const
    have hvx_ext_cont : ContinuousOn vx_ext {p : ℝ × ℝ | 0 ≤ p.2} :=
      (hv.continuousOn_fderivWithin uniqueDiffOn_upperHalf' le_rfl).clm_apply continuousOn_const
    let Qt : ℝ → ℝ → ℝ := fun ξ t =>
      v (t * ξ, t) + t * (ξ * vx_ext (t * ξ, t) + vt_ext (t * ξ, t))
    let Qξ : ℝ → ℝ → ℝ := fun ξ t =>
      -ũ ξ * v (t * ξ, t) + ψ ξ * (t * vx_ext (t * ξ, t))
    have hQt_deriv : ∀ ξ t : ℝ, 0 < t →
        HasDerivAt (fun s => s * v (s * ξ, s)) (Qt ξ t) t := by
      intro ξ t ht
      have hpath : HasDerivAt (fun s : ℝ => (s * ξ, s)) (ξ, 1) t := by
        have h1 : HasDerivAt (fun s : ℝ => s * ξ) (1 * ξ) t := (hasDerivAt_id t).mul_const ξ
        rw [one_mul] at h1
        exact h1.prodMk (hasDerivAt_id t)
      have hv_d : HasDerivAt (fun s => v (s * ξ, s))
          ((fderivWithin ℝ v {p : ℝ × ℝ | 0 ≤ p.2} (t * ξ, t)) (ξ, 1)) t :=
        (hasFDerivAt_test_pos hv (x := t * ξ) ht).comp_hasDerivAt_of_eq t hpath rfl
      have hlin : (fderivWithin ℝ v {p : ℝ × ℝ | 0 ≤ p.2} (t * ξ, t)) (ξ, 1) =
          ξ * vx_ext (t * ξ, t) + vt_ext (t * ξ, t) := by
        have hsplit : ((ξ : ℝ), (1 : ℝ)) = ξ • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [hsplit, map_add, map_smul, smul_eq_mul]
      rw [hlin] at hv_d
      exact ((hasDerivAt_id t).mul hv_d).congr_deriv (by simp only [Qt, id_eq, one_mul])
    have hQξ_deriv : ∀ ξ t : ℝ, 0 < t →
        HasDerivAt (fun ζ => ψ ζ * v (t * ζ, t)) (Qξ ξ t) ξ := by
      intro ξ t ht
      have hpath : HasDerivAt (fun ζ : ℝ => (t * ζ, t)) (t, 0) ξ := by
        have h1 : HasDerivAt (fun ζ : ℝ => t * ζ) (t * 1) ξ := (hasDerivAt_id ξ).const_mul t
        rw [mul_one] at h1
        exact h1.prodMk (hasDerivAt_const ξ t)
      have hv_d : HasDerivAt (fun ζ => v (t * ζ, t))
          ((fderivWithin ℝ v {p : ℝ × ℝ | 0 ≤ p.2} (t * ξ, t)) (t, 0)) ξ :=
        (hasFDerivAt_test_pos hv (x := t * ξ) ht).comp_hasDerivAt_of_eq ξ hpath rfl
      have hlin : (fderivWithin ℝ v {p : ℝ × ℝ | 0 ≤ p.2} (t * ξ, t)) (t, 0) =
          t * vx_ext (t * ξ, t) := by
        have hsplit : ((t : ℝ), (0 : ℝ)) = t • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
        rw [hsplit, map_smul, smul_eq_mul]
      rw [hlin] at hv_d
      exact (hψ_deriv ξ).mul hv_d
    have hS_t_eq : ∀ t ∈ Icc e T, S t = ∫ ξ in (-B)..B, ũ ξ * Qt ξ t := by
      intro t ht
      have ht_pos : 0 < t := he_pos.trans_le ht.1
      have hH_supp : ∀ x ∉ Ioc (-(t * B)) (t * B), H (x, t) = 0 := by
        intro x hx
        have habs : t * B ≤ |x| := by
          by_contra hlt; push Not at hlt
          rcases abs_lt.mp hlt with ⟨h1, h2⟩
          exact hx ⟨h1, h2.le⟩
        have hR_lt : R < |x| := by
          have := hout_tB t B ht.1 (by rw [abs_of_pos hB_pos])
          rw [abs_of_pos (mul_pos ht_pos hB_pos)] at this
          linarith
        obtain ⟨h0t, h0x⟩ := hderiv_zero x t ht_pos (Or.inl hR_lt.le)
        simp [H, h0t, h0x]
      have hS_int_x : S t = ∫ x in (t * (-B))..(t * B), H (x, t) := by
        dsimp [S]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hH_supp,
          mul_neg, intervalIntegral.integral_of_le (by nlinarith [ht_pos, hB_pos])]
      rw [hS_int_x, ← intervalIntegral.mul_integral_comp_mul_left,
        ← intervalIntegral.integral_const_mul]
      have hpt : ∀ ξ : ℝ, t * H (t * ξ, t) = ũ ξ * Qt ξ t + Qξ ξ t := by
        intro ξ
        have hdiv : t * ξ / t = ξ := mul_div_cancel_left₀ ξ ht_pos.ne'
        have hdt_eq : deriv (fun s => v (t * ξ, s)) t = vt_ext (t * ξ, t) :=
          (hasDerivAt_test_t_pos hv (x := t * ξ) ht_pos).deriv
        have hdx_eq : deriv (fun y => v (y, t)) (t * ξ) = vx_ext (t * ξ, t) :=
          (hasDerivAt_test_x_pos hv (x := t * ξ) ht_pos).deriv
        dsimp [H, Qt, Qξ, ψ]
        rw [hu_eq_ũ, hdiv, hdt_eq, hdx_eq]
        ring
      simp_rw [hpt]
      have hpath_ξ : Continuous fun ξ : ℝ => (t * ξ, t) :=
        (continuous_const.mul continuous_id).prodMk continuous_const
      have hmaps_ξ : ∀ ξ : ℝ, (t * ξ, t) ∈ {q : ℝ × ℝ | 0 ≤ q.2} :=
        fun _ => show 0 ≤ t from ht_pos.le
      have hv_ξ_cont : Continuous fun ξ : ℝ => v (t * ξ, t) :=
        hv.continuousOn.comp_continuous hpath_ξ hmaps_ξ
      have hvt_ξ_cont : Continuous fun ξ : ℝ => vt_ext (t * ξ, t) :=
        hvt_ext_cont.comp_continuous hpath_ξ hmaps_ξ
      have hvx_ξ_cont : Continuous fun ξ : ℝ => vx_ext (t * ξ, t) :=
        hvx_ext_cont.comp_continuous hpath_ξ hmaps_ξ
      have hQt_ξ_cont : Continuous fun ξ : ℝ => ũ ξ * Qt ξ t :=
        hũ_cont.mul (hv_ξ_cont.add
          (continuous_const.mul ((continuous_id.mul hvx_ξ_cont).add hvt_ξ_cont)))
      have hψ_cont : Continuous ψ :=
        (hF.continuous.comp hũ_cont).sub (continuous_id.mul hũ_cont)
      have hQξ_ξ_cont : Continuous fun ξ : ℝ => Qξ ξ t :=
        (hũ_cont.neg.mul hv_ξ_cont).add (hψ_cont.mul (continuous_const.mul hvx_ξ_cont))
      rw [intervalIntegral.integral_add (hQt_ξ_cont.intervalIntegrable (-B) B)
        (hQξ_ξ_cont.intervalIntegrable (-B) B)]
      have hQξ_int0 : (∫ ξ in (-B)..B, Qξ ξ t) = 0 := by
        have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun ζ => ψ ζ * v (t * ζ, t)) (f' := fun ζ => Qξ ζ t)
          (fun ζ _ => hQξ_deriv ζ t ht_pos) (hQξ_ξ_cont.intervalIntegrable (-B) B)
        have hvB : v (t * B, t) = 0 :=
          hv_zero (t * B) t ht_pos.le (Or.inl (hout_tB t B ht.1 (by rw [abs_of_pos hB_pos])).le)
        have hvnegB : v (t * (-B), t) = 0 :=
          hv_zero (t * (-B)) t ht_pos.le
            (Or.inl (hout_tB t (-B) ht.1 (by rw [abs_neg, abs_of_pos hB_pos])).le)
        rw [hI, hvB, hvnegB, mul_zero, mul_zero, sub_self]
      rw [hQξ_int0, add_zero]
    -- Swap `∫ t in e..T` and `∫ ξ in (-B)..B` on `Ioc (-B) B ×ˢ Ioc e T`.
    have hS_congr : (∫ t in e..T, S t) =
        ∫ t in Ioc e T, ∫ ξ in Ioc (-B) B, ũ ξ * Qt ξ t := by
      rw [intervalIntegral.integral_of_le he_lt_T.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [hS_t_eq t ⟨ht.1.le, ht.2⟩,
        intervalIntegral.integral_of_le (by linarith [hB_pos])]
    let Φ : ℝ × ℝ → ℝ := fun q => ũ q.1 * Qt q.1 q.2
    have hΦ_cont : ContinuousOn Φ (Icc (-B) B ×ˢ Icc e T) := by
      let mulMap : ℝ × ℝ → ℝ × ℝ := fun q => (q.2 * q.1, q.2)
      have hmul_cont : Continuous mulMap :=
        (continuous_snd.mul continuous_fst).prodMk continuous_snd
      have hmaps : MapsTo mulMap (Icc (-B) B ×ˢ Icc e T) {p : ℝ × ℝ | 0 ≤ p.2} :=
        fun q hq => show 0 ≤ q.2 from (he_pos.trans_le hq.2.1).le
      have hv_c := hv.continuousOn.comp hmul_cont.continuousOn hmaps
      have hvt_c := hvt_ext_cont.comp hmul_cont.continuousOn hmaps
      have hvx_c := hvx_ext_cont.comp hmul_cont.continuousOn hmaps
      exact (hũ_cont.comp continuous_fst).continuousOn.mul
        (hv_c.add (continuousOn_snd.mul ((continuousOn_fst.mul hvx_c).add hvt_c)))
    have hΦ_int : Integrable Φ
        ((volume.restrict (Ioc (-B) B)).prod (volume.restrict (Ioc e T))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hΦ_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hswap : (∫ t in Ioc e T, ∫ ξ in Ioc (-B) B, Φ (ξ, t)) =
        ∫ ξ in Ioc (-B) B, ∫ t in Ioc e T, Φ (ξ, t) :=
      (integral_prod_symm Φ hΦ_int).symm.trans (integral_prod Φ hΦ_int)
    have hinner_t : ∀ ξ ∈ Icc (-B) B,
        (∫ t in Ioc e T, Φ (ξ, t)) = -e * (ũ ξ * v (e * ξ, e)) := by
      intro ξ _
      dsimp [Φ]
      rw [integral_const_mul, ← intervalIntegral.integral_of_le he_lt_T.le]
      have hpath_t : Continuous fun s : ℝ => (s * ξ, s) :=
        (continuous_id.mul continuous_const).prodMk continuous_id
      have hmaps_t : MapsTo (fun s : ℝ => (s * ξ, s)) (Icc e T) {p : ℝ × ℝ | 0 ≤ p.2} :=
        fun s (hs : s ∈ Icc e T) => show 0 ≤ s from (he_pos.trans_le hs.1).le
      have hQt_t_cont : ContinuousOn (fun s => Qt ξ s) (Icc e T) :=
        (hv.continuousOn.comp hpath_t.continuousOn hmaps_t).add
          (continuousOn_id.mul
            ((continuousOn_const.mul (hvx_ext_cont.comp hpath_t.continuousOn hmaps_t)).add
              (hvt_ext_cont.comp hpath_t.continuousOn hmaps_t)))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he_lt_T.le
        (continuousOn_id.mul (hv.continuousOn.comp hpath_t.continuousOn hmaps_t))
        (fun s hs => hQt_deriv ξ s (he_pos.trans hs.1))
        (hQt_t_cont.intervalIntegrable_of_Icc he_lt_T.le)
      have hvT : v (T * ξ, T) = 0 := hv_zero (T * ξ) T hT_pos.le (Or.inr (by linarith))
      rw [hftc]
      simp only [Pi.mul_apply, Function.comp_apply, id_eq, hvT, mul_zero, zero_sub]
      ring
    have hξ_step : (∫ ξ in Ioc (-B) B, ∫ t in Ioc e T, Φ (ξ, t)) =
        -(e * ∫ ξ in (-B)..B, ũ (e * ξ / e) * v (e * ξ, e)) := by
      have hcongr : (∫ ξ in Ioc (-B) B, ∫ t in Ioc e T, Φ (ξ, t)) =
          ∫ ξ in Ioc (-B) B, (-e * (ũ (e * ξ / e) * v (e * ξ, e))) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun ξ hξ => ?_
        rw [hinner_t ξ ⟨hξ.1.le, hξ.2⟩, mul_div_cancel_left₀ ξ he_pos.ne']
      rw [hcongr, integral_const_mul, ← intervalIntegral.integral_of_le (by linarith [hB_pos]),
        neg_mul]
    rw [hS_congr]
    change (∫ t in Ioc e T, ∫ ξ in Ioc (-B) B, Φ (ξ, t)) = _
    rw [hswap, hξ_step,
      intervalIntegral.mul_integral_comp_mul_left (f := fun x => ũ (x / e) * v (x, e)),
      mul_neg, intervalIntegral.integral_of_le (by nlinarith [he_pos, hB_pos])]
    congr 1
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have habs : e * B ≤ |x| := by
      by_contra hlt; push Not at hlt
      rcases abs_lt.mp hlt with ⟨h1, h2⟩
      exact hx ⟨h1, h2.le⟩
    have heB : e * B = R + e := by dsimp [B]; field_simp [he_pos.ne']
    have hR_le : R ≤ |x| := by linarith
    simp [hv_zero x e he_pos.le (Or.inl hR_le)]
  -- Limit 2: `-(∫ x, ũ (x / ε n) * v (x, ε n)) → -(∫ x, riemannInit u_l u_r x * v (x, 0))`.
  have htend_rhs : Tendsto (fun n : ℕ => -(∫ x : ℝ, ũ (x / ε n) * v (x, ε n))) atTop
      (𝓝 (-(∫ x : ℝ, riemannInit u_l u_r x * v (x, 0)))) := by
    refine Filter.Tendsto.neg ?_
    let bound : ℝ → ℝ := (Icc (-R) R).indicator (fun _ => M_u * M_v)
    have hbound_int : Integrable bound volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    refine tendsto_integral_of_dominated_convergence bound
      (fun n => ?_) hbound_int (fun n => Filter.Eventually.of_forall fun x => ?_) ?_
    · have hve_cont : Continuous fun x : ℝ => v (x, ε n) :=
        hv.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
          fun _ => show 0 ≤ ε n from (hε_pos n).le
      exact ((hũ_cont.comp (continuous_id.div_const (ε n))).mul hve_cont).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      dsimp [bound]
      by_cases hx : x ∈ Icc (-R) R
      · rw [indicator_of_mem hx]
        exact mul_le_mul (hũ_abs _) (hv_bd x (ε n) (hε_pos n).le) (abs_nonneg _)
          (le_max_left |u_l| |u_r| |> le_trans (abs_nonneg u_l))
      · rw [indicator_of_notMem hx]
        have hR_le : R ≤ |x| := by
          by_contra hlt; push Not at hlt; exact hx (abs_le.mp hlt.le)
        rw [hv_zero x (ε n) (hε_pos n).le (Or.inl hR_le), abs_zero, mul_zero]
    · have h0_compl : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) :=
        compl_mem_ae_iff.mpr Real.volume_singleton
      filter_upwards [h0_compl] with x hx_ne
      have hv_lim : Tendsto (fun n : ℕ => v (x, ε n)) atTop (𝓝 (v (x, 0))) := by
        have hpath_lim : Tendsto (fun n : ℕ => (x, ε n)) atTop
            (𝓝[{p : ℝ × ℝ | 0 ≤ p.2}] (x, 0)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_const_nhds.prodMk_nhds hε_tendsto)
            (Filter.Eventually.of_forall fun n => show 0 ≤ ε n from (hε_pos n).le)
        exact (hv.continuousOn (x, 0) (show (0 : ℝ) ≤ 0 from le_rfl)).tendsto.comp hpath_lim
      have hũ_lim : Tendsto (fun n : ℕ => ũ (x / ε n)) atTop (𝓝 (riemannInit u_l u_r x)) := by
        rcases lt_trichotomy x 0 with hx_lt | rfl | hx_gt
        · simp only [riemannInit, hx_lt, ↓reduceIte]
          set K_l : ℝ := |deriv F u_l| + 1
          have hK_l_pos : 0 < K_l := by positivity
          have hδ_pos : 0 < (-x) / K_l := div_pos (neg_pos.mpr hx_lt) hK_l_pos
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hε_tendsto.eventually (Iio_mem_nhds hδ_pos)] with n (hn : ε n < _)
          have he_pos : 0 < ε n := hε_pos n
          have hmul : ε n * K_l < -x := (lt_div_iff₀ hK_l_pos).mp hn
          have hdiv_lt : x / ε n < deriv F u_l := by
            rw [div_lt_iff₀ he_pos]
            have hle_al : -K_l ≤ deriv F u_l := by
              dsimp [K_l]; linarith [neg_abs_le (deriv F u_l)]
            nlinarith [mul_le_mul_of_nonneg_left hle_al he_pos.le]
          simp [ũ, rarefactionProfile, hdiv_lt]
        · exact (hx_ne rfl).elim
        · simp only [riemannInit, not_lt.mpr hx_gt.le, ↓reduceIte]
          set K_r : ℝ := |deriv F u_r| + 1
          have hK_r_pos : 0 < K_r := by positivity
          have hδ_pos : 0 < x / K_r := div_pos hx_gt hK_r_pos
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hε_tendsto.eventually (Iio_mem_nhds hδ_pos)] with n (hn : ε n < _)
          have he_pos : 0 < ε n := hε_pos n
          have hmul : ε n * K_r < x := (lt_div_iff₀ hK_r_pos).mp hn
          have hdiv_gt : deriv F u_r < x / ε n := by
            rw [lt_div_iff₀ he_pos]
            have hle_ar : deriv F u_r ≤ K_r := by
              dsimp [K_r]; linarith [le_abs_self (deriv F u_r)]
            nlinarith [mul_le_mul_of_nonneg_left hle_ar he_pos.le]
          have halr : deriv F u_l < deriv F u_r := strictMono_deriv_F hF hθ hF'' hu
          simp [ũ, rarefactionProfile, not_lt.mpr (halr.trans hdiv_gt).le, not_lt.mpr hdiv_gt.le]
      exact hũ_lim.mul hv_lim
  have heq_seq : (fun n : ℕ => ∫ t in (ε n)..T, S t) =
      fun n : ℕ => -(∫ x : ℝ, ũ (x / ε n) * v (x, ε n)) := funext htrunc_eq
  rw [heq_seq] at htend_lhs
  have hlim_eq := tendsto_nhds_unique htend_lhs htend_rhs
  linarith

end PDEBase.Hyperbolic
