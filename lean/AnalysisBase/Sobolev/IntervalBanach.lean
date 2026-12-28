/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.Reflexive
import AnalysisBase.Lp.DualitySigmaFinite
import AnalysisBase.Spec.Sobolev.Interval

/-!
# Interval Sobolev Spaces: Banach, Reflexive, Separable, and Hilbert Structure

This module defines the first-order Sobolev spaces `W^{1,p}(I)` (`1 ≤ p ≤ ∞`) and `H¹(I)` on an
open interval, or any open set, `I ⊆ ℝ` (`I : Opens ℝ`), possibly unbounded, and proves
Proposition 8.1 of Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), Section 8.2, pp. 202–204:

* `AnalysisBase.Sobolev.Interval.W1p`: the closed weak-derivative graph inside
  `WithLp 1 (Lp ℝ p (volume.restrict I) × Lp ℝ p (volume.restrict I))`, carrying the exact Brezis
  sum norm `‖u‖ = ‖value u‖ + ‖weakDeriv u‖` (p. 203).
* `AnalysisBase.Sobolev.Interval.mem_weakDerivGraph_iff` and
  `AnalysisBase.Sobolev.Interval.hasWeakDeriv_Ioo_iff`: equivalence with the non-vacuous `C_c¹(I)`
  weak-derivative relation and with the bounded-interval inline relation used across
  `AnalysisBase.Sobolev.Interval*`.
* `AnalysisBase.Sobolev.Interval.value_injective`: uniqueness of the weak derivative class when
  `I` is open (p. 202, Footnote 2).
* `AnalysisBase.Sobolev.Interval.w1p_complete` (Proposition 8.1, p. 203): `W^{1,p}(I)` is a Banach
  space for `1 ≤ p ≤ ∞`.
* `AnalysisBase.Sobolev.Interval.reflexive` (Proposition 8.1, p. 203): `W^{1,p}(I)` is reflexive
  for `1 < p < ∞`.
* `AnalysisBase.Sobolev.Interval.separableSpace` (Proposition 8.1, p. 203): `W^{1,p}(I)` is
  separable for `1 ≤ p < ∞`.
* `AnalysisBase.Sobolev.Interval.H1`, `AnalysisBase.Sobolev.Interval.h1_complete`, and
  `AnalysisBase.Sobolev.Interval.h1_separableSpace` (Proposition 8.1, p. 203): `H¹(I)` equipped
  with the inner product `∫_I (u v + u' v')` and norm `√(‖u‖_{L²}² + ‖u'‖_{L²}²)` is a separable
  Hilbert space, topologically linearly isomorphic to `W^{1,2}(I)`.
-/

open MeasureTheory Set Filter Topology
open TopologicalSpace (Opens)
open scoped ENNReal

namespace AnalysisBase.Sobolev.Interval

noncomputable section

/-! ### Test functions and non-vacuous weak derivatives on `I ⊆ ℝ` -/

private theorem C1Test.continuous {I : Opens ℝ} (φ : C1Test I) : Continuous φ :=
  φ.contDiff.continuous

private theorem C1Test.continuous_deriv {I : Opens ℝ} (φ : C1Test I) : Continuous (deriv φ) :=
  φ.contDiff.continuous_deriv_one

private theorem C1Test.hasCompactSupport_deriv {I : Opens ℝ} (φ : C1Test I) :
    HasCompactSupport (deriv φ) :=
  φ.hasCompactSupport.deriv

/-- Weak derivative relation on `I ⊆ ℝ` (Brezis, Section 8.2, p. 202): `u` and `g` are locally
integrable on `I` and satisfy `∫_I u φ' = -∫_I g φ` for every `φ ∈ C_c¹(I)`. -/
def HasWeakDeriv (I : Opens ℝ) (u g : ℝ → ℝ) : Prop :=
  LocallyIntegrableOn u I volume ∧
    LocallyIntegrableOn g I volume ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ I →
      ∫ x in I, u x * deriv φ x = -∫ x in I, g x * φ x

private theorem integrable_mul_of_locallyIntegrableOn {I : Opens ℝ} {f ψ : ℝ → ℝ}
    (hf : LocallyIntegrableOn f I volume) (hψ : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ I) :
    Integrable (fun x => f x * ψ x) volume ∧
      Integrable (fun x => f x * ψ x) (volume.restrict (I : Set ℝ)) := by
  let K := tsupport ψ
  have hK : IsCompact K := hψ_supp
  have hfK : IntegrableOn f K volume := (hf.mono_set hψ_sub).integrableOn_isCompact hK
  have hfψK : IntegrableOn (fun x => f x * ψ x) K volume :=
    hfK.mul_continuousOn hψ.continuousOn hK
  have hsupp : Function.support (fun x => f x * ψ x) ⊆ K :=
    (Function.support_mul_subset_right f ψ).trans (subset_tsupport ψ)
  have hint : Integrable (fun x => f x * ψ x) volume :=
    (integrableOn_iff_integrable_of_support_subset hsupp).mp hfψK
  exact ⟨hint, hint.integrableOn⟩

/-- Every test product in `HasWeakDeriv` is genuinely Bochner integrable on `I`
(Brezis, Section 8.2, p. 202). -/
theorem HasWeakDeriv.integrableOn_mul {I : Opens ℝ} {u g : ℝ → ℝ} (h : HasWeakDeriv I u g)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ I) :
    Integrable (fun x => u x * deriv φ x) (volume.restrict (I : Set ℝ)) ∧
      Integrable (fun x => g x * φ x) (volume.restrict (I : Set ℝ)) :=
  ⟨(integrable_mul_of_locallyIntegrableOn h.1 hφ.continuous_deriv_one hφ_supp.deriv
      (tsupport_deriv_subset.trans hφ_sub)).2,
    (integrable_mul_of_locallyIntegrableOn h.2.1 hφ.continuous hφ_supp hφ_sub).2⟩

/-- `HasWeakDeriv` depends only on the Lebesgue almost-everywhere classes on `I`
(Brezis, Section 8.2, Remark 5, p. 204). -/
theorem hasWeakDeriv_congr {I : Opens ℝ} {u₁ u₂ g₁ g₂ : ℝ → ℝ}
    (hu : u₁ =ᵐ[volume.restrict (I : Set ℝ)] u₂) (hg : g₁ =ᵐ[volume.restrict (I : Set ℝ)] g₂) :
    HasWeakDeriv I u₁ g₁ ↔ HasWeakDeriv I u₂ g₂ := by
  have step {u₁ u₂ g₁ g₂ : ℝ → ℝ}
      (hu : u₁ =ᵐ[volume.restrict (I : Set ℝ)] u₂) (hg : g₁ =ᵐ[volume.restrict (I : Set ℝ)] g₂)
      (h : HasWeakDeriv I u₁ g₁) : HasWeakDeriv I u₂ g₂ := by
    refine ⟨h.1.congr hu, h.2.1.congr hg, fun φ hφ hφ_supp hφ_sub => ?_⟩
    have hu_eq : (∫ x in I, u₁ x * deriv φ x) = ∫ x in I, u₂ x * deriv φ x :=
      integral_congr_ae (hu.mul (ae_eq_refl _))
    have hg_eq : (∫ x in I, g₁ x * φ x) = ∫ x in I, g₂ x * φ x :=
      integral_congr_ae (hg.mul (ae_eq_refl _))
    rw [← hu_eq, ← hg_eq]
    exact h.2.2 φ hφ hφ_supp hφ_sub
  exact ⟨step hu hg, step hu.symm hg.symm⟩

/-- On a bounded open interval `(a, b)` (`a ≤ b`), `HasWeakDeriv` for `L^p(a, b)` functions
(`1 ≤ p ≤ ∞`) coincides with the interval-integral weak derivative relation used across
`AnalysisBase.Sobolev.Interval*` (Brezis, Section 8.2, p. 202). -/
theorem hasWeakDeriv_Ioo_iff {a b : ℝ} (hab : a ≤ b) {p : ℝ≥0∞} (hp : 1 ≤ p) {u g : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict (Set.Ioo a b)))
    (hg : MemLp g p (volume.restrict (Set.Ioo a b))) :
    HasWeakDeriv ⟨Set.Ioo a b, isOpen_Ioo⟩ u g ↔
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a b →
        ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x := by
  have hint_eq (f : ℝ → ℝ) : (∫ x in a..b, f x) = ∫ x in Set.Ioo a b, f x := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  constructor
  · intro h φ hφ hφ_supp hφ_sub
    rw [hint_eq, hint_eq]
    exact h.2.2 φ hφ hφ_supp hφ_sub
  · intro h
    refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable hp),
      locallyIntegrableOn_of_locallyIntegrable_restrict (hg.locallyIntegrable hp),
      fun φ hφ hφ_supp hφ_sub => ?_⟩
    simp only [TopologicalSpace.Opens.coe_mk]
    rw [← hint_eq, ← hint_eq]
    exact h φ hφ hφ_supp hφ_sub

/-- On an open set `I ⊆ ℝ`, the weak derivative of `u` is unique almost everywhere on `I`
(Brezis, Section 8.2, p. 202, Footnote 2). -/
theorem HasWeakDeriv.unique {I : Opens ℝ} {u g₁ g₂ : ℝ → ℝ}
    (h₁ : HasWeakDeriv I u g₁) (h₂ : HasWeakDeriv I u g₂) :
    g₁ =ᵐ[volume.restrict (I : Set ℝ)] g₂ := by
  have hdiff_loc : LocallyIntegrableOn (fun x => g₁ x - g₂ x) I volume := h₁.2.1.sub h₂.2.1
  have horth : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ I →
      ∫ x, φ x • (g₁ x - g₂ x) ∂volume = 0 := by
    intro φ hφ hφ_supp hφ_sub
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_cast)
    have heq : (∫ x in I, g₁ x * φ x) = ∫ x in I, g₂ x * φ x := by
      have e₁ := h₁.2.2 φ hφ1 hφ_supp hφ_sub
      have e₂ := h₂.2.2 φ hφ1 hφ_supp hφ_sub
      linarith
    have hint₁ := (integrable_mul_of_locallyIntegrableOn h₁.2.1 hφ.continuous hφ_supp hφ_sub).2
    have hint₂ := (integrable_mul_of_locallyIntegrableOn h₂.2.1 hφ.continuous hφ_supp hφ_sub).2
    have hcompl : (∫ x, φ x • (g₁ x - g₂ x) ∂volume) =
        ∫ x in I, φ x • (g₁ x - g₂ x) ∂volume := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have hx_not : x ∉ tsupport φ := fun hts => hx (hφ_sub hts)
      simp [image_eq_zero_of_notMem_tsupport hx_not]
    have hrew : (fun x => φ x • (g₁ x - g₂ x)) = fun x => g₁ x * φ x - g₂ x * φ x := by
      ext x
      simp only [smul_eq_mul]
      ring
    rw [hcompl, hrew, integral_sub hint₁ hint₂, heq, sub_self]
  have hae := I.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc horth
  refine (ae_restrict_iff' I.isOpen.measurableSet).mpr ?_
  filter_upwards [hae] with x hx hxI
  exact sub_eq_zero.mp (hx hxI)

/-! ### Closed-graph construction of `W^{1,p}(I)` -/

private theorem testPairing_apply {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    (u : Lp ℝ p (volume.restrict (I : Set ℝ))) :
    testPairing hψ_cont hψ_supp u = ∫ x in I, u x * ψ x := by
  have : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  unfold testPairing
  rw [ContinuousLinearMap.flip_apply, (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral]
  exact integral_congr_ae ((ae_eq_refl u).mul (MemLp.coeFn_toLp _))

private def weakTest {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : C1Test I) :
    Ambient I p →L[ℝ] ℝ :=
  (testPairing φ.continuous_deriv φ.hasCompactSupport_deriv).comp
      (WithLp.fstL 1 ℝ (Lp ℝ p (volume.restrict (I : Set ℝ)))
          (Lp ℝ p (volume.restrict (I : Set ℝ)))) +
    (testPairing φ.continuous φ.hasCompactSupport).comp
      (WithLp.sndL 1 ℝ (Lp ℝ p (volume.restrict (I : Set ℝ)))
          (Lp ℝ p (volume.restrict (I : Set ℝ))))

/-- The norm on `W^{1,p}(I)` is the exact Brezis sum norm `‖value u‖ + ‖weakDeriv u‖`
(Brezis, Section 8.2, p. 203). -/
theorem norm_eq {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p I p) :
    ‖u‖ = ‖value u‖ + ‖weakDeriv u‖ :=
  WithLp.prod_norm_eq_of_L1 u.val

/-- Membership in `weakDerivGraph I p` is equivalent to `HasWeakDeriv I` on representatives
(Brezis, Section 8.2, p. 202). -/
theorem mem_weakDerivGraph_iff {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Ambient I p) :
    u ∈ weakDerivGraph I p ↔ HasWeakDeriv I u.fst u.snd := by
  simp only [weakDerivGraph, Submodule.mem_iInf, LinearMap.mem_ker]
  change (∀ φ : C1Test I,
    testPairing φ.continuous_deriv φ.hasCompactSupport_deriv u.fst +
      testPairing φ.continuous φ.hasCompactSupport u.snd = 0) ↔ _
  simp only [testPairing_apply]
  constructor
  · intro h
    refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp u.fst).locallyIntegrable (Fact.out : 1 ≤ p)),
      locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp u.snd).locallyIntegrable (Fact.out : 1 ≤ p)),
      fun φ hφ hφ_supp hφ_sub => ?_⟩
    exact eq_neg_of_add_eq_zero_left (h ⟨φ, hφ, hφ_supp, hφ_sub⟩)
  · intro h φ
    exact eq_neg_iff_add_eq_zero.mp (h.2.2 φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset)

/-- Every element of `W^{1,p}(I)` satisfies the weak-derivative relation `HasWeakDeriv I`
(Brezis, Section 8.2, p. 202). -/
theorem hasWeakDeriv {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p I p) :
    HasWeakDeriv I (value u) (weakDeriv u) :=
  (mem_weakDerivGraph_iff u.val).mp u.property

/-- Construct an element of `W^{1,p}(I)` from functions `u, g : ℝ → ℝ` in `L^p(I)` satisfying
`HasWeakDeriv I u g` (Brezis, Section 8.2, p. 202). -/
def ofWeakDeriv {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u g : ℝ → ℝ)
    (hu : MemLp u p (volume.restrict (I : Set ℝ))) (hg : MemLp g p (volume.restrict (I : Set ℝ)))
    (h : HasWeakDeriv I u g) : W1p I p :=
  ⟨WithLp.toLp 1 (hu.toLp u, hg.toLp g),
    (mem_weakDerivGraph_iff _).mpr
      ((hasWeakDeriv_congr (MemLp.coeFn_toLp hu) (MemLp.coeFn_toLp hg)).mpr h)⟩

/-- `ofWeakDeriv` records the `L^p(I)` class of `u` as `value` (Brezis, Section 8.2, p. 202). -/
@[simp] theorem value_ofWeakDeriv {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u g : ℝ → ℝ)
    (hu : MemLp u p (volume.restrict (I : Set ℝ))) (hg : MemLp g p (volume.restrict (I : Set ℝ)))
    (h : HasWeakDeriv I u g) :
    value (ofWeakDeriv u g hu hg h) = hu.toLp u :=
  rfl

/-- `ofWeakDeriv` records the `L^p(I)` class of `g` as `weakDeriv`
(Brezis, Section 8.2, p. 202). -/
@[simp] theorem weakDeriv_ofWeakDeriv {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u g : ℝ → ℝ)
    (hu : MemLp u p (volume.restrict (I : Set ℝ))) (hg : MemLp g p (volume.restrict (I : Set ℝ)))
    (h : HasWeakDeriv I u g) :
    weakDeriv (ofWeakDeriv u g hu hg h) = hg.toLp g :=
  rfl

/-- On an open set `I ⊆ ℝ`, the `L^p(I)` function class uniquely determines the `W^{1,p}(I)`
element (Brezis, Section 8.2, p. 202, Footnote 2). -/
theorem value_injective {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Function.Injective (value : W1p I p → Lp ℝ p (volume.restrict (I : Set ℝ))) := by
  intro u v huv
  apply Subtype.ext
  rw [WithLp.ext_iff]
  apply Prod.ext huv
  apply Lp.ext
  have hu' : HasWeakDeriv I (value v) (weakDeriv u) := huv ▸ hasWeakDeriv u
  exact hu'.unique (hasWeakDeriv v)

/-! ### Proposition 8.1: Banach, reflexive, and separable properties of `W^{1,p}(I)` -/

/-- The weak-derivative graph `weakDerivGraph I p` is closed in `L^p(I) ×₁ L^p(I)` for
`1 ≤ p ≤ ∞` (Brezis, Proposition 8.1, pp. 203–204). -/
theorem weakDerivGraph_isClosed (I : Opens ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (weakDerivGraph I p : Set (Ambient I p)) := by
  change IsClosed (↑(⨅ φ : C1Test I, (weakTest (I := I) (p := p) φ).ker) : Set (Ambient I p))
  simp only [Submodule.coe_iInf]
  exact isClosed_iInter fun φ => (weakTest φ).isClosed_ker

/-- **Proposition 8.1 (Brezis, p. 203)**: `W^{1,p}(I)` is a Banach space for `1 ≤ p ≤ ∞`. -/
instance w1p_complete (I : Opens ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : CompleteSpace (W1p I p) :=
  (weakDerivGraph_isClosed I p).completeSpace_coe

private theorem reflexive_of_continuousLinearEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F)
    (hF : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro Φ
  let precompE : StrongDual ℝ F →L[ℝ] StrongDual ℝ E := e.toContinuousLinearMap.precomp ℝ
  obtain ⟨y, hy⟩ := hF (Φ.comp precompE)
  refine ⟨e.symm y, ?_⟩
  apply ContinuousLinearMap.ext
  intro f
  change f (e.symm y) = Φ f
  let g : StrongDual ℝ F := f.comp e.symm.toContinuousLinearMap
  have hge : precompE g = f := by
    ext x
    simp [precompE, g]
  have hy_apply := congr_arg (fun Ψ : StrongDual ℝ (StrongDual ℝ F) => Ψ g) hy
  simpa [NormedSpace.inclusionInDoubleDual, g, hge] using hy_apply

/-- **Proposition 8.1 (Brezis, p. 203)**: `W^{1,p}(I)` is reflexive for `1 < p < ∞`. -/
theorem reflexive {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p I p)) := by
  have hLp : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ p (volume.restrict (I : Set ℝ)))) :=
    AnalysisBase.Lp.reflexive_lp_of_sigmaFinite hp hp_top
  have hProd : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ
        (Lp ℝ p (volume.restrict (I : Set ℝ)) × Lp ℝ p (volume.restrict (I : Set ℝ)))) :=
    AnalysisBase.FunctionalAnalysis.reflexive_prod hLp hLp
  have hAmb : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Ambient I p)) :=
    reflexive_of_continuousLinearEquiv
      (WithLp.prodContinuousLinearEquiv 1 ℝ
        (Lp ℝ p (volume.restrict (I : Set ℝ))) (Lp ℝ p (volume.restrict (I : Set ℝ))))
      hProd
  exact AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed hAmb (weakDerivGraph I p)
    (weakDerivGraph_isClosed I p)

private theorem restrictMeasure_isSeparable (I : Opens ℝ) :
    IsSeparable (volume.restrict (I : Set ℝ)) :=
  isSeparable_of_sigmaFinite (volume.restrict (I : Set ℝ))

/-- **Proposition 8.1 (Brezis, p. 203)**: `W^{1,p}(I)` is separable for `1 ≤ p < ∞`. -/
theorem separableSpace {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (W1p I p) := by
  have : IsSeparable (volume.restrict (I : Set ℝ)) := restrictMeasure_isSeparable I
  have : Fact (p ≠ ⊤) := ⟨hp_top⟩
  have : SecondCountableTopology (Lp ℝ p (volume.restrict (I : Set ℝ))) :=
    Lp.SecondCountableTopology
  infer_instance

/-! ### Proposition 8.1 (`p = 2`): `H¹(I)` as a separable Hilbert space -/

/-- `H1.equivW1p` preserves the `L²(I)` function class (Brezis, Section 8.2, p. 202). -/
@[simp] theorem H1.value_equivW1p {I : Opens ℝ} (u : H1 I) :
    Interval.value (H1.equivW1p I u) = H1.value u :=
  rfl

/-- `H1.equivW1p` preserves the `L²(I)` weak derivative class (Brezis, Section 8.2, p. 202). -/
@[simp] theorem H1.weakDeriv_equivW1p {I : Opens ℝ} (u : H1 I) :
    Interval.weakDeriv (H1.equivW1p I u) = H1.weakDeriv u :=
  rfl

/-- The norm on `H¹(I)` is `√(‖H1.value u‖² + ‖H1.weakDeriv u‖²)`
(Brezis, Section 8.2, p. 203). -/
theorem H1.norm_eq {I : Opens ℝ} (u : H1 I) :
    ‖u‖ = √(‖H1.value u‖ ^ 2 + ‖H1.weakDeriv u‖ ^ 2) :=
  WithLp.prod_norm_eq_of_L2 u.val

private theorem real_inner_eq_mul (a b : ℝ) : inner ℝ a b = a * b := by
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- The inner product on `H¹(I)` is the genuine integral `∫_I (u v + u' v')`, with integrable
integrand on `I` (Brezis, Section 8.2, p. 203). -/
theorem H1.inner_eq {I : Opens ℝ} (u v : H1 I) :
    Integrable (fun x => H1.value u x * H1.value v x + H1.weakDeriv u x * H1.weakDeriv v x)
      (volume.restrict (I : Set ℝ)) ∧
    inner ℝ u v =
      ∫ x in I, (H1.value u x * H1.value v x + H1.weakDeriv u x * H1.weakDeriv v x) := by
  let u₁ : Lp ℝ 2 (volume.restrict (I : Set ℝ)) := H1.value u
  let v₁ : Lp ℝ 2 (volume.restrict (I : Set ℝ)) := H1.value v
  let u₂ : Lp ℝ 2 (volume.restrict (I : Set ℝ)) := H1.weakDeriv u
  let v₂ : Lp ℝ 2 (volume.restrict (I : Set ℝ)) := H1.weakDeriv v
  have h₁ : Integrable (fun x => u₁ x * v₁ x) (volume.restrict (I : Set ℝ)) :=
    (L2.integrable_inner (𝕜 := ℝ) u₁ v₁).congr
      (Eventually.of_forall fun x => real_inner_eq_mul (u₁ x) (v₁ x))
  have h₂ : Integrable (fun x => u₂ x * v₂ x) (volume.restrict (I : Set ℝ)) :=
    (L2.integrable_inner (𝕜 := ℝ) u₂ v₂).congr
      (Eventually.of_forall fun x => real_inner_eq_mul (u₂ x) (v₂ x))
  refine ⟨h₁.add h₂, ?_⟩
  have hsub : inner ℝ u v = inner ℝ u₁ v₁ + inner ℝ u₂ v₂ :=
    WithLp.prod_inner_apply u.val v.val
  rw [hsub, L2.inner_def, L2.inner_def]
  have hi₁ : (∫ x in I, inner ℝ (u₁ x) (v₁ x)) = ∫ x in I, u₁ x * v₁ x :=
    integral_congr_ae (Eventually.of_forall fun x => real_inner_eq_mul (u₁ x) (v₁ x))
  have hi₂ : (∫ x in I, inner ℝ (u₂ x) (v₂ x)) = ∫ x in I, u₂ x * v₂ x :=
    integral_congr_ae (Eventually.of_forall fun x => real_inner_eq_mul (u₂ x) (v₂ x))
  rw [hi₁, hi₂, ← integral_add h₁ h₂]

private def h1AmbientEquiv (I : Opens ℝ) : H1Ambient I ≃L[ℝ] Ambient I 2 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (Lp ℝ 2 (volume.restrict (I : Set ℝ))) (Lp ℝ 2 (volume.restrict (I : Set ℝ)))).trans
    (WithLp.prodContinuousLinearEquiv 1 ℝ
      (Lp ℝ 2 (volume.restrict (I : Set ℝ))) (Lp ℝ 2 (volume.restrict (I : Set ℝ)))).symm

/-- The weak-derivative graph `h1Graph I` is closed in `L²(I) ×₂ L²(I)`
(Brezis, Proposition 8.1, p. 203). -/
theorem h1Graph_isClosed (I : Opens ℝ) : IsClosed (h1Graph I : Set (H1Ambient I)) :=
  (weakDerivGraph_isClosed I 2).preimage (h1AmbientEquiv I).continuous

/-- **Proposition 8.1 (Brezis, p. 203)**: `H¹(I)` is complete, hence a real Hilbert space via its
inherited `InnerProductSpace ℝ (H1 I)` instance. -/
instance h1_complete (I : Opens ℝ) : CompleteSpace (H1 I) :=
  (h1Graph_isClosed I).completeSpace_coe

/-- **Proposition 8.1 (Brezis, p. 203)**: `H¹(I)` is a separable Hilbert space. -/
theorem h1_separableSpace {I : Opens ℝ} : TopologicalSpace.SeparableSpace (H1 I) := by
  have : TopologicalSpace.SeparableSpace (W1p I 2) := separableSpace ENNReal.ofNat_ne_top
  exact (H1.equivW1p I).symm.surjective.denseRange.separableSpace (H1.equivW1p I).symm.continuous

end

end AnalysisBase.Sobolev.Interval
