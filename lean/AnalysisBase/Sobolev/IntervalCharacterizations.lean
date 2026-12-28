/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.DualitySigmaFinite
import AnalysisBase.Lp.Young
import AnalysisBase.Sobolev.LineTranslationTop
import AnalysisBase.Sobolev.LineMollification

/-!
# Characterizations of `W^{1,p}` on a Bounded Interval and on the Real Line

This module formalizes the duality characterization of `W^{1,p}(a, b)` for `1 < p ≤ ∞`, the
convolution commutator for weak derivatives on `ℝ` for `1 ≤ p ≤ ∞`, and the translation
difference-quotient characterization of `W^{1,p}(ℝ)` for `1 < p ≤ ∞`, following Haim Brezis,
*Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Section 8.2:

* `AnalysisBase.Sobolev.interval_sobolev_duality_characterization` (Proposition 8.3, p. 206):
  for `a < b`, `1 < p ≤ ∞` with conjugate exponent `q`, and `u ∈ L^p(a, b)`, `u` belongs to
  `W^{1,p}(a, b)` if and only if there exists `C ≥ 0` such that
  `|∫_a^b u φ'| ≤ C ‖φ‖_{L^q(a,b)}` for all `φ ∈ C_c^1(a, b)`, with `C = ‖u'‖_{L^p(a,b)}` working.
* `AnalysisBase.Sobolev.line_convolution_weak_derivative` (Lemma 8.4, p. 211):
  for `1 ≤ p ≤ ∞`, `ρ ∈ L^1(ℝ)`, and `(v, g) ∈ W^{1,p}(ℝ)`, the convolutions `ρ ⋆ v` and `ρ ⋆ g`
  exist almost everywhere, belong to `L^p(ℝ)`, and `ρ ⋆ v` has weak derivative `ρ ⋆ g`.
* `AnalysisBase.Sobolev.line_sobolev_translation_characterization` (Propositions 8.4–8.5):
  for `1 < p ≤ ∞` and `u ∈ L^p(ℝ)`, `u` belongs to `W^{1,p}(ℝ)` if and only if there exists
  `C ≥ 0` such that `‖u(· + h) - u‖_{L^p(ℝ)} ≤ C |h|` for all `h ∈ ℝ`, with `C = ‖u'‖_{L^p(ℝ)}`
  working. The endpoint is a project formulation of Proposition 8.4, pp. 207–208, with a
  weak-* compactness proof; Proposition 8.5, p. 208, covers finite `p`.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal Convolution Pointwise

noncomputable section

namespace AnalysisBase.Sobolev

/-! ### Duality and Hahn–Banach helpers on `volume.restrict s` -/

private lemma intervalIntegral_eq_setIntegral_Ioo {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in a..b, f x) = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma exists_extension_of_linear_bound
    {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : V →ₗ[ℝ] E) (L : V →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ v : V, ‖L v‖ ≤ C * ‖J v‖) :
    ∃ F : E →L[ℝ] ℝ, ‖F‖ ≤ C ∧ ∀ v : V, F (J v) = L v := by
  let S : Submodule ℝ E := LinearMap.range J
  have h_wd : ∀ (v₁ v₂ : V), J v₁ = J v₂ → L v₁ = L v₂ := by
    intro v₁ v₂ hJ
    have h0 : J (v₁ - v₂) = 0 := by rw [map_sub, sub_eq_zero, hJ]
    have hb := hbound (v₁ - v₂)
    rw [h0, norm_zero, mul_zero, norm_le_zero_iff, map_sub, sub_eq_zero] at hb
    exact hb
  let f₀ : S → ℝ := fun y => L y.property.choose
  have hf₀_apply : ∀ (v : V) (y : S), (y : E) = J v → f₀ y = L v := by
    intro v y hy
    exact h_wd y.property.choose v (y.property.choose_spec.trans hy)
  let l₀ : S →ₗ[ℝ] ℝ :=
    { toFun := f₀
      map_add' := fun y₁ y₂ => by
        rcases y₁.property with ⟨v₁, hv₁⟩
        rcases y₂.property with ⟨v₂, hv₂⟩
        have h12 : ((y₁ + y₂ : S) : E) = J (v₁ + v₂) := by
          change (y₁ : E) + (y₂ : E) = J (v₁ + v₂)
          rw [← hv₁, ← hv₂, map_add]
        rw [hf₀_apply (v₁ + v₂) (y₁ + y₂) h12, hf₀_apply v₁ y₁ hv₁.symm,
          hf₀_apply v₂ y₂ hv₂.symm, map_add]
      map_smul' := fun c y => by
        rcases y.property with ⟨v, hv⟩
        have hcy : ((c • y : S) : E) = J (c • v) := by
          change c • (y : E) = J (c • v)
          rw [← hv, map_smul]
        simp only [RingHom.id_apply]
        rw [hf₀_apply (c • v) (c • y) hcy, hf₀_apply v y hv.symm, map_smul, smul_eq_mul] }
  let F₀ : S →L[ℝ] ℝ := l₀.mkContinuous C fun y => by
    rcases y.property with ⟨v, hv⟩
    change ‖f₀ y‖ ≤ C * ‖(y : E)‖
    rw [hf₀_apply v y hv.symm, ← hv]
    exact hbound v
  have hF₀_norm : ‖F₀‖ ≤ C := LinearMap.mkContinuous_norm_le l₀ hC _
  obtain ⟨F, hF_ext, hF_norm⟩ := exists_extension_norm_eq S F₀
  refine ⟨F, hF_norm.le.trans hF₀_norm, fun v => ?_⟩
  let y : S := ⟨J v, ⟨v, rfl⟩⟩
  calc F (J v) = F y := rfl
    _ = F₀ y := hF_ext y
    _ = f₀ y := rfl
    _ = L v := hf₀_apply v y rfl

private def testSubmodule (s : Set ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {φ : ℝ → ℝ | ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ s}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := by
    rintro φ₁ φ₂ ⟨h1, hs1, hsub1⟩ ⟨h2, hs2, hsub2⟩
    exact ⟨h1.add h2, hs1.add hs2, (tsupport_add φ₁ φ₂).trans (union_subset hsub1 hsub2)⟩
  smul_mem' := by
    rintro c φ ⟨h1, hs1, hsub1⟩
    exact ⟨contDiff_const.smul h1, hs1.smul_left,
      (tsupport_smul_subset_right (fun _ : ℝ => c) φ).trans hsub1⟩

private lemma integrable_mul_of_memLp_continuous_hasCompactSupport
    {s : Set ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {u φ : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict s)) (hφ : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Integrable (fun x => u x * φ x) (volume.restrict s) := by
  let q : ℝ≥0∞ := ENNReal.conjExponent p
  have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp
  have hφ_lp : MemLp φ q (volume.restrict s) :=
    (hφ.memLp_of_hasCompactSupport hφ_supp).restrict s
  exact hu.integrable_mul hφ_lp

private lemma abs_integral_mul_le_of_memLp
    {s : Set ℝ} {p q : ℝ≥0∞} [p.HolderConjugate q] {g φ : ℝ → ℝ}
    (hg : MemLp g p (volume.restrict s)) (hφ : MemLp φ q (volume.restrict s)) :
    |∫ x, g x * φ x ∂volume.restrict s| ≤
      (eLpNorm g p (volume.restrict s)).toReal * (eLpNorm φ q (volume.restrict s)).toReal := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let G : Lp ℝ p (volume.restrict s) := hg.toLp g
  let Φ : Lp ℝ q (volume.restrict s) := hφ.toLp φ
  have hpair_eq : (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict s) p q G Φ =
      ∫ x, g x * φ x ∂volume.restrict s := by
    rw [(ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral]
    exact integral_congr_ae (hg.coeFn_toLp.mul hφ.coeFn_toLp)
  have hle := ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict s) p q G).le_opNorm Φ
  have hG : ‖(ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict s) p q G‖ ≤ ‖G‖ :=
    AnalysisBase.Lp.norm_lpPairing_le G
  rw [hpair_eq, Real.norm_eq_abs] at hle
  calc |∫ x, g x * φ x ∂volume.restrict s|
      ≤ ‖(ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict s) p q G‖ * ‖Φ‖ := hle
    _ ≤ ‖G‖ * ‖Φ‖ := mul_le_mul_of_nonneg_right hG (norm_nonneg Φ)
    _ = (eLpNorm g p (volume.restrict s)).toReal * (eLpNorm φ q (volume.restrict s)).toReal := by
        rw [Lp.norm_toLp, Lp.norm_toLp]

private lemma exists_weakDeriv_of_duality_bound
    {s : Set ℝ} {p q : ℝ≥0∞} (hp : 1 < p) [p.HolderConjugate q] {u : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict s)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ s →
      |∫ x, u x * deriv φ x ∂volume.restrict s| ≤
        C * (eLpNorm φ q (volume.restrict s)).toReal) :
    ∃ g : ℝ → ℝ,
      MemLp g p (volume.restrict s) ∧
      eLpNorm g p (volume.restrict s) ≤ ENNReal.ofReal C ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ s →
        ∫ x, u x * deriv φ x ∂volume.restrict s =
          -∫ x, g x * φ x ∂volume.restrict s := by
  let μ : Measure ℝ := volume.restrict s
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have : Fact (1 ≤ q) := ⟨hq1⟩
  have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  have hq_top : q ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne
  have hφ_memLp : ∀ φ : testSubmodule s, MemLp φ.1 q μ :=
    fun φ => (φ.2.1.continuous.memLp_of_hasCompactSupport φ.2.2.1).restrict s
  let J : testSubmodule s →ₗ[ℝ] Lp ℝ q μ :=
    { toFun := fun φ => (hφ_memLp φ).toLp φ.1
      map_add' := fun φ₁ φ₂ => by
        rw [← MemLp.toLp_add (hφ_memLp φ₁) (hφ_memLp φ₂)]
        rfl
      map_smul' := fun c φ => by
        simp only [RingHom.id_apply, ← MemLp.toLp_const_smul c (hφ_memLp φ)]
        rfl }
  let L : testSubmodule s →ₗ[ℝ] ℝ :=
    { toFun := fun φ => -∫ x, u x * deriv φ.1 x ∂μ
      map_add' := fun φ₁ φ₂ => by
        have hd : ∀ x, deriv (φ₁.1 + φ₂.1) x = deriv φ₁.1 x + deriv φ₂.1 x := fun x =>
          deriv_add (φ₁.2.1.differentiable one_ne_zero x) (φ₂.2.1.differentiable one_ne_zero x)
        have hi₁ : Integrable (fun x => u x * deriv φ₁.1 x) μ :=
          integrable_mul_of_memLp_continuous_hasCompactSupport hp1 hu
            (φ₁.2.1.continuous_deriv le_rfl) φ₁.2.2.1.deriv
        have hi₂ : Integrable (fun x => u x * deriv φ₂.1 x) μ :=
          integrable_mul_of_memLp_continuous_hasCompactSupport hp1 hu
            (φ₂.2.1.continuous_deriv le_rfl) φ₂.2.2.1.deriv
        have h_eq : (fun x => u x * deriv (φ₁ + φ₂).1 x) =
            fun x => u x * deriv φ₁.1 x + u x * deriv φ₂.1 x := by
          ext x; change u x * deriv (φ₁.1 + φ₂.1) x = _; rw [hd x]; ring
        rw [h_eq, integral_add hi₁ hi₂]
        ring
      map_smul' := fun c φ => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hd : ∀ x, deriv (c • φ.1) x = c * deriv φ.1 x := fun x =>
          deriv_const_mul c (φ.2.1.differentiable one_ne_zero x)
        have h_eq : (fun x => u x * deriv (c • φ).1 x) =
            fun x => c * (u x * deriv φ.1 x) := by
          ext x; change u x * deriv (c • φ.1) x = _; rw [hd x]; ring
        rw [h_eq, integral_const_mul]
        ring }
  have hL_bound : ∀ φ : testSubmodule s, ‖L φ‖ ≤ C * ‖J φ‖ := by
    intro φ
    change |-∫ x, u x * deriv φ.1 x ∂μ| ≤ C * ‖(hφ_memLp φ).toLp φ.1‖
    rw [abs_neg, Lp.norm_toLp]
    exact hbound φ.1 φ.2.1 φ.2.2.1 φ.2.2.2
  obtain ⟨F, hF_norm, hF_eq⟩ := exists_extension_of_linear_bound J L hC hL_bound
  obtain ⟨G, hG_norm, hG_repr, -⟩ :=
    AnalysisBase.Lp.exists_representer_of_sigmaFinite (p := q) (q := p) hq_top F
  let g : ℝ → ℝ := G
  have hg_lp : MemLp g p μ := Lp.memLp G
  have hg_norm : eLpNorm g p μ ≤ ENNReal.ofReal C := by
    have h1 : ‖G‖ ≤ C := hG_norm.trans_le hF_norm
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top G), ← Lp.norm_def]
    exact ENNReal.ofReal_le_ofReal h1
  refine ⟨g, hg_lp, hg_norm, ?_⟩
  intro φ hφ hφ_supp hφ_sub
  let φ_sub : testSubmodule s := ⟨φ, hφ, hφ_supp, hφ_sub⟩
  have h1 : F (J φ_sub) = -∫ x, u x * deriv φ x ∂μ := hF_eq φ_sub
  have h2 : F (J φ_sub) = ∫ x, g x * φ x ∂μ := by
    rw [hG_repr (J φ_sub)]
    exact integral_congr_ae (ae_eq_rfl.mul (hφ_memLp φ_sub).coeFn_toLp)
  linarith

/-! ### Proposition 8.3: Duality characterization of `W^{1,p}(a, b)` -/

/-- **Proposition 8.3 (Brezis, p. 206)**: for a bounded open interval `(a, b)` (`a < b`),
`1 < p ≤ ∞` with conjugate exponent `q`, and `u ∈ L^p(a, b)`, `u` belongs to `W^{1,p}(a, b)` if and
only if there exists `C ≥ 0` such that `|∫_a^b u φ'| ≤ C ‖φ‖_{L^q(a, b)}` for all
`φ ∈ C_c^1(a, b)`. Moreover, `C = ‖u'‖_{L^p(a, b)}` works for any weak derivative `u' = g`, and
conversely any valid constant `C ≥ 0` bounds the `L^p(a, b)` norm of the weak derivative. -/
theorem interval_sobolev_duality_characterization {a b : ℝ} (hab : a < b)
    {p q : ℝ≥0∞} (hp : 1 < p) [ENNReal.HolderConjugate p q] {u : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict (Set.Ioo a b))) :
    ((∃ g : ℝ → ℝ,
        MemLp g p (volume.restrict (Set.Ioo a b)) ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x) ↔
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          |∫ x in a..b, u x * deriv φ x| ≤
            C * (eLpNorm φ q (volume.restrict (Set.Ioo a b))).toReal) ∧
    (∀ g : ℝ → ℝ,
      MemLp g p (volume.restrict (Set.Ioo a b)) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo a b →
        ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x) →
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo a b →
        |∫ x in a..b, u x * deriv φ x| ≤
          (eLpNorm g p (volume.restrict (Set.Ioo a b))).toReal *
            (eLpNorm φ q (volume.restrict (Set.Ioo a b))).toReal) ∧
    (∀ C : ℝ, 0 ≤ C →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo a b →
        |∫ x in a..b, u x * deriv φ x| ≤
          C * (eLpNorm φ q (volume.restrict (Set.Ioo a b))).toReal) →
      ∃ g : ℝ → ℝ,
        MemLp g p (volume.restrict (Set.Ioo a b)) ∧
        eLpNorm g p (volume.restrict (Set.Ioo a b)) ≤ ENNReal.ofReal C ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x) := by
  have h_fwd : ∀ g : ℝ → ℝ,
      MemLp g p (volume.restrict (Set.Ioo a b)) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo a b →
        ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x) →
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo a b →
        |∫ x in a..b, u x * deriv φ x| ≤
          (eLpNorm g p (volume.restrict (Set.Ioo a b))).toReal *
            (eLpNorm φ q (volume.restrict (Set.Ioo a b))).toReal := by
    intro g hg hweak φ hφ hφ_supp hφ_sub
    rw [hweak φ hφ hφ_supp hφ_sub, abs_neg, intervalIntegral_eq_setIntegral_Ioo hab.le]
    exact abs_integral_mul_le_of_memLp hg
      ((hφ.continuous.memLp_of_hasCompactSupport hφ_supp).restrict (Ioo a b))
  have h_rev : ∀ C : ℝ, 0 ≤ C →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo a b →
        |∫ x in a..b, u x * deriv φ x| ≤
          C * (eLpNorm φ q (volume.restrict (Set.Ioo a b))).toReal) →
      ∃ g : ℝ → ℝ,
        MemLp g p (volume.restrict (Set.Ioo a b)) ∧
        eLpNorm g p (volume.restrict (Set.Ioo a b)) ≤ ENNReal.ofReal C ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x := by
    intro C hC hbound
    obtain ⟨g, hg_lp, hg_norm, hg_weak⟩ :=
      exists_weakDeriv_of_duality_bound (s := Ioo a b) (q := q) hp hu hC
        fun φ hφ hφ_supp hφ_sub => by
          rw [← intervalIntegral_eq_setIntegral_Ioo hab.le]
          exact hbound φ hφ hφ_supp hφ_sub
    refine ⟨g, hg_lp, hg_norm, fun φ hφ hφ_supp hφ_sub => ?_⟩
    rw [intervalIntegral_eq_setIntegral_Ioo hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le]
    exact hg_weak φ hφ hφ_supp hφ_sub
  refine ⟨⟨?_, ?_⟩, h_fwd, h_rev⟩
  · rintro ⟨g, hg_lp, hg_weak⟩
    exact ⟨(eLpNorm g p (volume.restrict (Ioo a b))).toReal, ENNReal.toReal_nonneg,
      h_fwd g hg_lp hg_weak⟩
  · rintro ⟨C, hC, hbound⟩
    obtain ⟨g, hg_lp, -, hg_weak⟩ := h_rev C hC hbound
    exact ⟨g, hg_lp, hg_weak⟩

/-! ### Lemma 8.4: Convolution and weak derivatives on `ℝ` -/

private lemma integrable_mul_of_memLp_line {p : ℝ≥0∞} (hp : 1 ≤ p) {w ψ : ℝ → ℝ}
    (hw : MemLp w p volume) (hψ : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Integrable (fun x => w x * ψ x) volume := by
  simpa using integrable_mul_of_memLp_continuous_hasCompactSupport (s := univ) hp
    (by simpa using hw) hψ hψ_supp

private lemma integral_convolution_mul_eq_swap {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ρ w ψ : ℝ → ℝ} (hρ : MemLp ρ 1 volume) (hw : MemLp w p volume)
    (hψ : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    (∫ x, (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x * ψ x) =
      ∫ y, ρ y * ∫ x, w (x - y) * ψ x := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  obtain ⟨hexists, hH_lp, -⟩ :=
    AnalysisBase.Lp.young_convolution (r := p) le_rfl hp (by simp) hρ.norm hw.norm
  have hF_meas : AEStronglyMeasurable
      (Function.uncurry fun x y : ℝ => (ρ y * w (x - y)) * ψ x) (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun z : ℝ × ℝ => L (ρ z.2) (w (z.1 - z.2)))
        (volume.prod volume) :=
      hρ.aestronglyMeasurable.convolution_integrand L hw.aestronglyMeasurable
    exact h1.mul (hψ.aestronglyMeasurable.comp_fst)
  have hF_int : Integrable
      (Function.uncurry fun x y : ℝ => (ρ y * w (x - y)) * ψ x) (volume.prod volume) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [hexists] with x hx
      have hx' : Integrable (fun y => ρ y * w (x - y)) volume := by
        refine Integrable.mono' hx
          (hρ.aestronglyMeasurable.convolution_integrand_snd L hw.aestronglyMeasurable x) ?_
        filter_upwards with y
        simp [norm_mul]
      exact hx'.mul_const (ψ x)
    · have hHψ_int : Integrable
          (fun x => ((fun y => ‖ρ y‖) ⋆[L, volume] (fun y => ‖w y‖)) x * ‖ψ x‖) volume :=
        integrable_mul_of_memLp_line hp hH_lp hψ.norm hψ_supp.norm
      refine hHψ_int.congr (Eventually.of_forall fun x => ?_)
      dsimp only [Function.uncurry, MeasureTheory.convolution_def, L,
        ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_mul_const]
      congr 1; ext y; simp [norm_mul]
  calc (∫ x, (ρ ⋆[L, volume] w) x * ψ x)
      = ∫ x, ∫ y, (ρ y * w (x - y)) * ψ x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [MeasureTheory.convolution_def, L, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        rw [← integral_mul_const]
    _ = ∫ y, ∫ x, (ρ y * w (x - y)) * ψ x := integral_integral_swap hF_int
    _ = ∫ y, ρ y * ∫ x, w (x - y) * ψ x := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        have h_assoc : (fun x => (ρ y * w (x - y)) * ψ x) = fun x => ρ y * (w (x - y) * ψ x) := by
          ext x; ring
        rw [h_assoc, integral_const_mul]

/-- **Lemma 8.4 (Brezis, p. 211)**: for `1 ≤ p ≤ ∞`, `ρ ∈ L^1(ℝ)`, and `v ∈ W^{1,p}(ℝ)` with weak
derivative `g`, the convolutions `ρ ⋆ v` and `ρ ⋆ g` exist almost everywhere, belong to `L^p(ℝ)`,
and `ρ ⋆ v` has weak derivative `ρ ⋆ g`. -/
theorem line_convolution_weak_derivative {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ρ v g : ℝ → ℝ} (hρ : MemLp ρ 1 volume)
    (hv : MemLp v p volume) (hg : MemLp g p volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, v x * deriv φ x = -∫ x, g x * φ x) :
    (∀ᵐ x, ConvolutionExistsAt ρ v x (ContinuousLinearMap.lsmul ℝ ℝ) volume) ∧
    (∀ᵐ x, ConvolutionExistsAt ρ g x (ContinuousLinearMap.lsmul ℝ ℝ) volume) ∧
    MemLp (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) p volume ∧
    MemLp (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) p volume ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) x * deriv φ x =
        -∫ x, (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x * φ x := by
  obtain ⟨hv_ex, hv_conv_lp, -⟩ :=
    AnalysisBase.Lp.young_convolution (r := p) le_rfl hp (by simp) hρ hv
  obtain ⟨hg_ex, hg_conv_lp, -⟩ :=
    AnalysisBase.Lp.young_convolution (r := p) le_rfl hp (by simp) hρ hg
  refine ⟨hv_ex, hg_ex, hv_conv_lp, hg_conv_lp, ?_⟩
  intro φ hφ hφ_supp
  rw [integral_convolution_mul_eq_swap hp hρ hv (hφ.continuous_deriv le_rfl) hφ_supp.deriv,
    integral_convolution_mul_eq_swap hp hρ hg hφ.continuous hφ_supp, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  let φ_y : ℝ → ℝ := fun x => φ (x + y)
  have hφy_c1 : ContDiff ℝ 1 φ_y := hφ.comp (contDiff_id.add contDiff_const)
  have hφy_supp : HasCompactSupport φ_y := hφ_supp.comp_homeomorph (Homeomorph.addRight y)
  have hφy_deriv : ∀ x, deriv φ_y x = deriv φ (x + y) := fun x => by
    have hd : HasDerivAt φ_y (deriv φ (x + y) * (1 + 0)) x :=
      ((hφ.differentiable one_ne_zero (x + y)).hasDerivAt).comp x
        ((hasDerivAt_id x).add (hasDerivAt_const x y))
    simpa using hd.deriv
  have h_shift_v : (∫ x, v (x - y) * deriv φ x) = ∫ x, v x * deriv φ_y x := by
    have h1 := integral_sub_right_eq_self (μ := volume) (fun x => v x * deriv φ (x + y)) y
    simpa [sub_add_cancel, hφy_deriv] using h1
  have h_shift_g : (∫ x, g (x - y) * φ x) = ∫ x, g x * φ_y x := by
    have h1 := integral_sub_right_eq_self (μ := volume) (fun x => g x * φ (x + y)) y
    simpa [sub_add_cancel, φ_y] using h1
  rw [h_shift_v, h_shift_g, hweak φ_y hφy_c1 hφy_supp, mul_neg]

/-! ### Proposition 8.5: Translation characterization of `W^{1,p}(ℝ)` -/

private abbrev unitIntervalMeasure : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

private instance unitIntervalMeasure_probability :
    IsProbabilityMeasure unitIntervalMeasure := by
  constructor
  simp [unitIntervalMeasure]

private lemma lintegral_rpow_le_of_probability
    {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f unitIntervalMeasure) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ t, f t ∂unitIntervalMeasure) ^ q ≤ ∫⁻ t, f t ^ q ∂unitIntervalMeasure := by
  rcases eq_or_lt_of_le hq with rfl | hq_lt
  · simp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq unitIntervalMeasure
    (Real.HolderConjugate.conjExponent hq_lt) hf (f := f) (g := fun _ => 1) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  have hh := ENNReal.rpow_le_rpow h (zero_lt_one.trans hq_lt).le
  simpa only [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (zero_lt_one.trans hq_lt).ne',
    ENNReal.rpow_one] using hh

private lemma norm_translate_sub_le_of_contDiff {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (x h : ℝ) :
    ‖w (x + h) - w x‖ ≤ |h| * ∫ t, ‖deriv w (x + t * h)‖ ∂unitIntervalMeasure := by
  let γ : ℝ → ℝ := fun t => w (x + t * h)
  have hγ_deriv : ∀ t, HasDerivAt γ (deriv w (x + t * h) * h) t := fun t => by
    have h_in : HasDerivAt (fun s => x + s * h) (0 + 1 * h) t :=
      (hasDerivAt_const t x).add ((hasDerivAt_id t).mul_const h)
    have h_comp : HasDerivAt γ (deriv w (x + t * h) * (0 + 1 * h)) t :=
      HasDerivAt.comp t ((hw.differentiable one_ne_zero (x + t * h)).hasDerivAt) h_in
    simpa only [zero_add, one_mul] using h_comp
  have hγ_cont : Continuous (fun t => deriv w (x + t * h) * h) :=
    ((hw.continuous_deriv le_rfl).comp
      (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ => hγ_deriv t) (hγ_cont.intervalIntegrable 0 1)
  have h_sub : γ 1 - γ 0 = w (x + h) - w x := by simp [γ]
  rw [← h_sub, ← h_ftc, intervalIntegral.integral_of_le zero_le_one]
  have h_int : Integrable (fun t => ‖deriv w (x + t * h)‖) unitIntervalMeasure :=
    (((hw.continuous_deriv le_rfl).comp
      (continuous_const.add (continuous_id.mul continuous_const))).norm.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  calc ‖∫ t in Ioc (0 : ℝ) 1, deriv w (x + t * h) * h‖
      ≤ ∫ t in Ioc (0 : ℝ) 1, ‖deriv w (x + t * h) * h‖ := norm_integral_le_integral_norm _
    _ = ∫ t, ‖deriv w (x + t * h)‖ * |h| ∂unitIntervalMeasure := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only; rw [norm_mul, Real.norm_eq_abs h]
    _ = |h| * ∫ t, ‖deriv w (x + t * h)‖ ∂unitIntervalMeasure := by
        rw [integral_mul_const, mul_comm]

private lemma eLpNorm_translate_sub_le_of_contDiff {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (hw' : MemLp (deriv w) p volume) (h : ℝ) :
    eLpNorm (fun x => w (x + h) - w x) p volume ≤
      eLpNorm (deriv w) p volume * ENNReal.ofReal |h| := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  have hd_meas : Measurable (deriv w) := (hw.continuous_deriv le_rfl).measurable
  let F : ℝ → ℝ → ℝ≥0∞ := fun x t => ‖deriv w (x + t * h)‖ₑ ^ p.toReal
  have hF_meas : Measurable (Function.uncurry F) :=
    (hd_meas.comp (measurable_fst.add (measurable_snd.mul_const h))).enorm.pow_const p.toReal
  have h_ptwise : ∀ x : ℝ,
      ‖w (x + h) - w x‖ₑ ^ p.toReal ≤
        (ENNReal.ofReal |h|) ^ p.toReal * ∫⁻ t, F x t ∂unitIntervalMeasure := by
    intro x
    have hi : Integrable (fun t => deriv w (x + t * h)) unitIntervalMeasure :=
      (((hw.continuous_deriv le_rfl).comp
        (continuous_const.add (continuous_id.mul continuous_const))).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    have h1 := ENNReal.ofReal_le_ofReal (norm_translate_sub_le_of_contDiff hw x h)
    rw [ofReal_norm, ENNReal.ofReal_mul (abs_nonneg h),
      ofReal_integral_norm_eq_lintegral_enorm hi] at h1
    refine (ENNReal.rpow_le_rpow h1 hq0.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    gcongr
    exact lintegral_rpow_le_of_probability
      ((hd_meas.comp (measurable_const.add (measurable_id.mul_const h))).enorm.aemeasurable) hq
  have h_swap : (∫⁻ x, ∫⁻ t, F x t ∂unitIntervalMeasure ∂volume) =
      ∫⁻ x, ‖deriv w x‖ₑ ^ p.toReal ∂volume := by
    rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    have h_shift : ∀ t : ℝ, (∫⁻ x, F x t ∂volume) = ∫⁻ x, ‖deriv w x‖ₑ ^ p.toReal ∂volume :=
      fun t => lintegral_add_right_eq_self (fun x => ‖deriv w x‖ₑ ^ p.toReal) (t * h)
    simp_rw [h_shift]
    simp
  have h_lint : (∫⁻ x, ‖w (x + h) - w x‖ₑ ^ p.toReal ∂volume) ≤
      (eLpNorm (deriv w) p volume * ENNReal.ofReal |h|) ^ p.toReal := by
    have h_dw : (∫⁻ x, ‖deriv w x‖ₑ ^ p.toReal ∂volume) =
        (eLpNorm (deriv w) p volume) ^ p.toReal := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hw'.aestronglyMeasurable,
        ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    calc (∫⁻ x, ‖w (x + h) - w x‖ₑ ^ p.toReal ∂volume)
        ≤ ∫⁻ x, (ENNReal.ofReal |h|) ^ p.toReal * ∫⁻ t, F x t ∂unitIntervalMeasure ∂volume :=
          lintegral_mono h_ptwise
      _ = (ENNReal.ofReal |h|) ^ p.toReal * ∫⁻ x, ‖deriv w x‖ₑ ^ p.toReal ∂volume := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top),
            h_swap]
      _ = (eLpNorm (deriv w) p volume * ENNReal.ofReal |h|) ^ p.toReal := by
          rw [h_dw, mul_comm, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
  have h_root := ENNReal.rpow_le_rpow h_lint (one_div_nonneg.mpr hq0.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at h_root
  have hdiff_meas : AEStronglyMeasurable (fun x => w (x + h) - w x) volume :=
    Continuous.aestronglyMeasurable (by fun_prop)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hdiff_meas]
  exact h_root

private lemma eLpNorm_translate_sub_le_of_weakDeriv {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {u g : ℝ → ℝ} (hu : MemLp u p volume) (hg : MemLp g p volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, u x * deriv φ x = -∫ x, g x * φ x) (h : ℝ) :
    eLpNorm (fun x => u (x + h) - u x) p volume ≤
      ENNReal.ofReal ((eLpNorm g p volume).toReal * |h|) := by
  let u_seq : ℕ → ℝ → ℝ := fun n =>
    ((shrinkingBump1D n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  have hu_n_smooth : ∀ n, ContDiff ℝ 1 (u_seq n) := fun n =>
    (shrinkingBump1D n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (shrinkingBump1D n).contDiff_normed
      (hu.locallyIntegrable hp)
  have hu_n_deriv : ∀ n, deriv (u_seq n) =
      ((shrinkingBump1D n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
    intro n; ext x
    exact deriv_convolution_eq_convolution_weakDeriv (hu.locallyIntegrable hp) hweak
      (shrinkingBump1D n).contDiff_normed (shrinkingBump1D n).hasCompactSupport_normed x
  have hu_n_diff : ∀ n,
      eLpNorm (fun x => u_seq n (x + h) - u_seq n x) p volume ≤
        ENNReal.ofReal ((eLpNorm g p volume).toReal * |h|) := by
    intro n
    obtain ⟨hdu_lp, hdu_norm⟩ :=
      memLp_and_eLpNorm_normedConvolution_le (shrinkingBump1D n) hp hg
    rw [← hu_n_deriv n] at hdu_lp hdu_norm
    refine (eLpNorm_translate_sub_le_of_contDiff hp hp_top (hu_n_smooth n) hdu_lp h).trans ?_
    calc eLpNorm (deriv (u_seq n)) p volume * ENNReal.ofReal |h|
        ≤ eLpNorm g p volume * ENNReal.ofReal |h| := by gcongr
      _ = ENNReal.ofReal ((eLpNorm g p volume).toReal * |h|) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hg.eLpNorm_lt_top.ne]
  let err : ℕ → ℝ≥0∞ := fun n => eLpNorm (fun x => u_seq n x - u x) p volume
  have herr_lim : Tendsto err atTop (𝓝 0) :=
    tendsto_eLpNorm_normedConvolution_sub hp hp_top hu
  have h_bound_n : ∀ n,
      eLpNorm (fun x => u (x + h) - u x) p volume ≤
        (err n + ENNReal.ofReal ((eLpNorm g p volume).toReal * |h|)) + err n := by
    intro n
    have h_decomp : (fun x => u (x + h) - u x) =
        ((fun x => u (x + h) - u_seq n (x + h)) +
          (fun x => u_seq n (x + h) - u_seq n x)) +
        (fun x => u_seq n x - u x) := by ext x; dsimp [Pi.add_apply]; ring
    have h_shift_err :
        eLpNorm (fun x => u (x + h) - u_seq n (x + h)) p volume = err n := by
      have hmp := measurePreserving_add_right volume h
      have h_meas : AEStronglyMeasurable (fun x => u x - u_seq n x) volume :=
        hu.aestronglyMeasurable.sub (hu_n_smooth n).continuous.aestronglyMeasurable
      have h1 : eLpNorm (fun x => u (x + h) - u_seq n (x + h)) p volume =
          eLpNorm (fun x => u x - u_seq n x) p volume :=
        eLpNorm_comp_measurePreserving h_meas hmp
      rw [h1, show (fun x => u x - u_seq n x) = u - u_seq n from rfl, eLpNorm_sub_comm]
      rfl
    calc eLpNorm (fun x => u (x + h) - u x) p volume
        ≤ eLpNorm ((fun x => u (x + h) - u_seq n (x + h)) +
            (fun x => u_seq n (x + h) - u_seq n x)) p volume + err n := by
          rw [h_decomp]; exact eLpNorm_add_le hp
      _ ≤ (eLpNorm (fun x => u (x + h) - u_seq n (x + h)) p volume +
            eLpNorm (fun x => u_seq n (x + h) - u_seq n x) p volume) + err n := by
          gcongr; exact eLpNorm_add_le hp
      _ ≤ (err n + ENNReal.ofReal ((eLpNorm g p volume).toReal * |h|)) + err n := by
          rw [h_shift_err]; gcongr; exact hu_n_diff n
  have h_rhs_lim :
      Tendsto (fun n => (err n + ENNReal.ofReal ((eLpNorm g p volume).toReal * |h|)) + err n)
        atTop (𝓝 (ENNReal.ofReal ((eLpNorm g p volume).toReal * |h|))) := by
    simpa using (herr_lim.add tendsto_const_nhds).add herr_lim
  exact ge_of_tendsto h_rhs_lim (Eventually.of_forall h_bound_n)

private lemma tendsto_integral_mul_diffQuot_of_contDiff {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u φ : ℝ → ℝ} (hu : MemLp u p volume) (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto
      (fun n : ℕ =>
        ∫ x, u x * ((φ (x - ((n : ℝ) + 1)⁻¹) - φ x) / (-((n : ℝ) + 1)⁻¹)))
      atTop (𝓝 (∫ x, u x * deriv φ x)) := by
  let h : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hh_pos : ∀ n, 0 < h n := fun n => inv_pos.mpr (by positivity)
  have hh_le_one : ∀ n, h n ≤ 1 := fun n =>
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hh_lim : Tendsto h atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdφ_cont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  obtain ⟨M₀, hM₀⟩ := hdφ_cont.bounded_above_of_compact_support hφ_supp.deriv
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hdφ_bound : ∀ x, ‖deriv φ x‖ ≤ M := fun x => (hM₀ x).trans (le_max_left _ _)
  let K : Set ℝ := Metric.cthickening 1 (tsupport φ)
  have hK_comp : IsCompact K := hφ_supp.isCompact.cthickening
  have hK_meas : MeasurableSet K := hK_comp.measurableSet
  have h_dq_bound : ∀ n x, ‖(φ (x - h n) - φ x) / (-h n)‖ ≤ M := by
    intro n x
    have h_mvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (C := M)
      (fun t _ => ((hφ.differentiable one_ne_zero t).hasDerivAt).hasDerivWithinAt)
      (fun t _ => hdφ_bound t) (mem_univ x) (mem_univ (x - h n))
    have h_dist : ‖(x - h n) - x‖ = |-h n| := by
      rw [sub_sub_cancel_left, Real.norm_eq_abs]
    rw [h_dist] at h_mvt
    rw [norm_div, Real.norm_eq_abs (-h n)]
    exact (div_le_iff₀ (abs_pos.mpr (neg_ne_zero.mpr (hh_pos n).ne'))).mpr h_mvt
  have h_dq_supp : ∀ n x, x ∉ K → (φ (x - h n) - φ x) / (-h n) = 0 := by
    intro n x hxK
    have hx_not : x ∉ tsupport φ := fun hts =>
      hxK (Metric.self_subset_cthickening (tsupport φ) hts)
    have hxh_not : x - h n ∉ tsupport φ := fun hts =>
      hxK (Metric.mem_cthickening_of_dist_le (x := x) (y := x - h n) (δ := 1)
        (tsupport φ) hts (by
          rw [Real.dist_eq, sub_sub_cancel, abs_of_pos (hh_pos n)]
          exact hh_le_one n))
    rw [image_eq_zero_of_notMem_tsupport hx_not, image_eq_zero_of_notMem_tsupport hxh_not]
    simp
  let bound : ℝ → ℝ := K.indicator (fun x => ‖u x‖ * M)
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff hK_meas]
    exact ((hu.locallyIntegrable hp).integrableOn_isCompact hK_comp).norm.mul_const M
  refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
  · intro n
    refine hu.aestronglyMeasurable.mul ?_
    exact (((hφ.continuous.comp (continuous_id.sub continuous_const)).sub
      hφ.continuous).div_const (-h n)).aestronglyMeasurable
  · intro n
    filter_upwards with x
    dsimp only [bound]
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK, norm_mul]
      exact mul_le_mul_of_nonneg_left (h_dq_bound n x) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hxK, h_dq_supp n x hxK, mul_zero, norm_zero]
  · filter_upwards with x
    refine tendsto_const_nhds.mul ?_
    have h_deriv : HasDerivAt φ (deriv φ x) x := (hφ.differentiable one_ne_zero x).hasDerivAt
    have h_slope := hasDerivAt_iff_tendsto_slope_zero.mp h_deriv
    have h_neg_nhds : Tendsto (fun n => -h n) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hh_lim.neg,
        Eventually.of_forall fun n => neg_ne_zero.mpr (hh_pos n).ne'⟩
    refine (h_slope.comp h_neg_nhds).congr fun n => ?_
    dsimp only [Function.comp_def, smul_eq_mul, h]
    rw [← sub_eq_add_neg]; ring

/-- **Translation characterization (Brezis, Propositions 8.4–8.5)**: for `1 < p ≤ ∞`, `u ∈ L^p(ℝ)`
belongs to `W^{1,p}(ℝ)` if and only if there exists `C ≥ 0` such that
`‖u(· + h) - u‖_{L^p(ℝ)} ≤ C |h|` for all `h ∈ ℝ`. Moreover, `C = ‖u'‖_{L^p(ℝ)}` works for any
weak derivative `u' = g`, and conversely any valid constant `C ≥ 0` bounds the `L^p(ℝ)` norm of
the weak derivative. -/
theorem line_sobolev_translation_characterization {p : ℝ≥0∞} (hp : 1 < p)
    {u : ℝ → ℝ} (hu : MemLp u p volume) :
    ((∃ g : ℝ → ℝ,
        MemLp g p volume ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          ∫ x, u x * deriv φ x = -∫ x, g x * φ x) ↔
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ h : ℝ,
          eLpNorm (fun x => u (x + h) - u x) p volume ≤ ENNReal.ofReal (C * |h|)) ∧
    (∀ g : ℝ → ℝ,
      MemLp g p volume →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, u x * deriv φ x = -∫ x, g x * φ x) →
      ∀ h : ℝ,
        eLpNorm (fun x => u (x + h) - u x) p volume ≤
          ENNReal.ofReal ((eLpNorm g p volume).toReal * |h|)) ∧
    (∀ C : ℝ, 0 ≤ C →
      (∀ h : ℝ,
        eLpNorm (fun x => u (x + h) - u x) p volume ≤ ENNReal.ofReal (C * |h|)) →
      ∃ g : ℝ → ℝ,
        MemLp g p volume ∧
        eLpNorm g p volume ≤ ENNReal.ofReal C ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          ∫ x, u x * deriv φ x = -∫ x, g x * φ x) := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · exact line_sobolev_translation_characterization_top hu
  · have hp1 : 1 ≤ p := hp.le
    have h_fwd : ∀ g : ℝ → ℝ,
        MemLp g p volume →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          ∫ x, u x * deriv φ x = -∫ x, g x * φ x) →
        ∀ h : ℝ,
          eLpNorm (fun x => u (x + h) - u x) p volume ≤
            ENNReal.ofReal ((eLpNorm g p volume).toReal * |h|) :=
      fun g hg hweak h => eLpNorm_translate_sub_le_of_weakDeriv hp1 hp_top hu hg hweak h
    have h_rev : ∀ C : ℝ, 0 ≤ C →
        (∀ h : ℝ,
          eLpNorm (fun x => u (x + h) - u x) p volume ≤ ENNReal.ofReal (C * |h|)) →
        ∃ g : ℝ → ℝ,
          MemLp g p volume ∧
          eLpNorm g p volume ≤ ENNReal.ofReal C ∧
          ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
            ∫ x, u x * deriv φ x = -∫ x, g x * φ x := by
      intro C hC htrans
      let q : ℝ≥0∞ := ENNReal.conjExponent p
      have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp1
      have h_duality : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          |∫ x, u x * deriv φ x| ≤ C * (eLpNorm φ q volume).toReal := by
        intro φ hφ hφ_supp
        have hφ_lp : MemLp φ q volume := hφ.continuous.memLp_of_hasCompactSupport hφ_supp
        let h_seq : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
        have hh_pos : ∀ n, 0 < h_seq n := fun n => inv_pos.mpr (by positivity)
        have h_step : ∀ n : ℕ,
            |∫ x, u x * ((φ (x - h_seq n) - φ x) / (-h_seq n))| ≤
              C * (eLpNorm φ q volume).toReal := by
          intro n
          have hu_shift : MemLp (fun x => u (x + h_seq n)) p volume :=
            hu.comp_measurePreserving (measurePreserving_add_right volume (h_seq n))
          have hu_diff : MemLp (fun x => u (x + h_seq n) - u x) p volume := hu_shift.sub hu
          have h1 : Integrable (fun x => u (x + h_seq n) * φ x) volume :=
            hu_shift.integrable_mul hφ_lp
          have h2 : Integrable (fun x => u x * φ x) volume :=
            hu.integrable_mul hφ_lp
          have h3 : Integrable (fun x => u x * φ (x - h_seq n)) volume :=
            hu.integrable_mul (hφ_lp.comp_measurePreserving
              (measurePreserving_sub_right volume (h_seq n)))
          have h_chg : (∫ x, u (x + h_seq n) * φ x) = ∫ x, u x * φ (x - h_seq n) := by
            have h_add := integral_add_right_eq_self (μ := volume)
              (fun x => u x * φ (x - h_seq n)) (h_seq n)
            simpa [add_sub_cancel_right] using h_add
          have h_id : (∫ x, u x * ((φ (x - h_seq n) - φ x) / (-h_seq n))) =
              (-h_seq n)⁻¹ * ∫ x, (u (x + h_seq n) - u x) * φ x := by
            calc (∫ x, u x * ((φ (x - h_seq n) - φ x) / (-h_seq n)))
                = (-h_seq n)⁻¹ * ∫ x, (u x * φ (x - h_seq n) - u x * φ x) := by
                  rw [← integral_const_mul]
                  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
                  dsimp only; rw [div_eq_inv_mul]; ring
              _ = (-h_seq n)⁻¹ * ((∫ x, u x * φ (x - h_seq n)) - ∫ x, u x * φ x) := by
                  rw [integral_sub h3 h2]
              _ = (-h_seq n)⁻¹ * ((∫ x, u (x + h_seq n) * φ x) - ∫ x, u x * φ x) := by
                  rw [h_chg]
              _ = (-h_seq n)⁻¹ * ∫ x, (u (x + h_seq n) - u x) * φ x := by
                  rw [← integral_sub h1 h2]
                  congr 1; refine integral_congr_ae (Eventually.of_forall fun x => by dsimp; ring)
          have h_holder : |∫ x, (u (x + h_seq n) - u x) * φ x| ≤
              (eLpNorm (fun x => u (x + h_seq n) - u x) p volume).toReal *
                (eLpNorm φ q volume).toReal := by
            simpa using abs_integral_mul_le_of_memLp (s := univ)
              (by simpa using hu_diff) (by simpa using hφ_lp)
          have h_norm_le : (eLpNorm (fun x => u (x + h_seq n) - u x) p volume).toReal ≤
              C * |h_seq n| := by
            have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htrans (h_seq n))
            rwa [ENNReal.toReal_ofReal (mul_nonneg hC (abs_nonneg _))] at hle
          rw [h_id, abs_mul, abs_inv, abs_neg, abs_of_pos (hh_pos n)]
          calc (h_seq n)⁻¹ * |∫ x, (u (x + h_seq n) - u x) * φ x|
              ≤ (h_seq n)⁻¹ * ((C * |h_seq n|) * (eLpNorm φ q volume).toReal) := by
                refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hh_pos n).le)
                exact h_holder.trans (mul_le_mul_of_nonneg_right h_norm_le ENNReal.toReal_nonneg)
            _ = C * (eLpNorm φ q volume).toReal := by
                rw [abs_of_pos (hh_pos n)]
                have hne : h_seq n ≠ 0 := (hh_pos n).ne'
                field_simp [hne]
        have h_lim := (continuous_abs.tendsto _).comp
          (tendsto_integral_mul_diffQuot_of_contDiff hp1 hu hφ hφ_supp)
        exact le_of_tendsto h_lim (Eventually.of_forall h_step)
      obtain ⟨g, hg_lp, hg_norm, hg_weak⟩ :=
        exists_weakDeriv_of_duality_bound (s := univ) (q := q) hp (by simpa using hu) hC
          fun φ hφ hφ_supp _ => by simpa using h_duality φ hφ hφ_supp
      refine ⟨g, by simpa using hg_lp, by simpa using hg_norm, fun φ hφ hφ_supp => ?_⟩
      simpa using hg_weak φ hφ hφ_supp (subset_univ _)
    refine ⟨⟨?_, ?_⟩, h_fwd, h_rev⟩
    · rintro ⟨g, hg_lp, hg_weak⟩
      exact ⟨(eLpNorm g p volume).toReal, ENNReal.toReal_nonneg, h_fwd g hg_lp hg_weak⟩
    · rintro ⟨C, hC, htrans⟩
      obtain ⟨g, hg_lp, -, hg_weak⟩ := h_rev C hC htrans
      exact ⟨g, hg_lp, hg_weak⟩

end AnalysisBase.Sobolev
