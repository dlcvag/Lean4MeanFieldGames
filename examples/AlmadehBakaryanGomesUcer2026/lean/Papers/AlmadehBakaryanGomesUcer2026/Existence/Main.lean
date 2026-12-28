/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.RectangleParts
import AnalysisBase.BoundedVariation.SignedIntegral
import AnalysisBase.BoundedVariation.RectangleTrace
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions
import Papers.AlmadehBakaryanGomesUcer2026.ReferencePotential
import Papers.AlmadehBakaryanGomesUcer2026.Existence.AdmissibleSet
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Operator
import Papers.AlmadehBakaryanGomesUcer2026.Existence.OperatorBounds
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Approximate
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Compactness
import Papers.AlmadehBakaryanGomesUcer2026.Existence.TraceLateral
import Papers.AlmadehBakaryanGomesUcer2026.Existence.TraceTemporal
import Papers.AlmadehBakaryanGomesUcer2026.Existence.MintyLimits
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Minty

/-!
# Existence of weak solutions

Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*, Theorem 1.6
(`Existence theorem`, line 400), from Proposition 3.22 (`existence of psi`) by the change of
variables `φ = ψ + φ⁰`, `η = η̃ + φ⁰` (`homogenization`, line 835, and the end of Section 3).

The proof follows the paper, one lemma for each step.

1. (`Theorems.existence_weak`) Corollary 3.17 gives solutions `ψ_k` of the regularized variational
   inequalities with `ε_k = 1/(k+1)`, Corollary 3.20 gives the limit `ψ = L.lim` with its derivative
   measures, and Theorem 3.5 (`exists_rectangle_bv_traces`) its traces (`main_bv_traces`).
   Proposition 3.21 says that the temporal traces vanish and that the lateral ones have a sign.
2. (`main_isBVRect_add`) `φ = ψ + φ⁰` is of bounded variation, with `μ_t = D_tψ + φ⁰_t dz`,
   `μ_x = D_xψ + φ⁰_x dz` and traces `φ⁰(0,·)`, `φ⁰(T,·)`, `ψ(·,0)`, `ψ(·,1) + 1`: Gauss–Green for
   `ψ`, with the vanishing temporal traces, plus the classical integration by parts for `φ⁰`.
3. (`main_weak_inequality`) With `η̃ = η - φ⁰ ∈ S⁺` (`isTestPotential_iff_sub_phi0_mem_SPlus`),
   `F̃_j(η̃_t, η̃_x) = -F_j(-η_t, η_x)` and `F̃_m(η̃_t, η̃_x) = F_m(-η_t, η_x)`, Minty's inequality
   (`minty_inequality`) becomes the inequality of Definition 1.4: the terms in `φ⁰` alone cancel,
   the measure `φ⁰_t dz` moves from the integral against `μ_t` to the bulk integral, and the
   lateral traces of `ψ` are those of `φ` and of `φ - 1`.

The change of variables matches Definition 1.4 exactly: no sign or boundary term needed adjusting.
The pairing of a signed measure with a function is `integralSigned`, through the Jordan
decomposition. It is the library's `jordanIntegral`, and the identities for sums of measures and
densities that this needs (`main_integralSigned_add`, `main_density_cont`) are the library's, from
`AnalysisBase.BoundedVariation.SignedIntegral`, restated for `integralSigned`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open MeasureTheory Filter Topology Set AnalysisBase.Sobolev AnalysisBase.BoundedVariation
open scoped ENNReal

namespace RankingMFPChallenge.Existence

/-! ## 1. Integrals against signed measures -/

section Signed

/-- `integralSigned` is the library's pairing `jordanIntegral`. -/
theorem main_integralSigned_eq (μ : SignedMeasure SpaceTime) (f : SpaceTime → ℝ) :
    integralSigned μ f = jordanIntegral μ f := rfl

/-- `integralSigned` is additive in the measure. -/
theorem main_integralSigned_add {ν σ : SignedMeasure SpaceTime} {f : SpaceTime → ℝ}
    (hν : ν.Integrable f) (hσ : σ.Integrable f) :
    integralSigned (ν + σ) f = integralSigned ν f + integralSigned σ f :=
  jordanIntegral_add hν hσ

/-- The pairing with a measure carried by `Ω` only sees the values on `Ω`. -/
theorem main_integralSigned_congr {Ω : Set SpaceTime} (hΩ : MeasurableSet Ω)
    {μ : SignedMeasure SpaceTime} (hdisj : ∀ A, MeasurableSet A → Disjoint A Ω → μ A = 0)
    {f g : SpaceTime → ℝ} (h : EqOn f g Ω) : integralSigned μ f = integralSigned μ g :=
  jordanIntegral_congr hΩ hdisj h

/-- A function continuous on `Ω̄` is integrable against a measure carried by `Ω`. -/
theorem main_integrable_jordan {T : ℝ} {μ : SignedMeasure SpaceTime}
    (hdisj : ∀ A, MeasurableSet A → Disjoint A (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) → μ A = 0)
    {f : SpaceTime → ℝ} (hf : ContinuousOn f (closedRect T)) : μ.Integrable f :=
  integrable_signed_of_continuousOn_rect hdisj hf

/-- The signed measure `g dz` on `Ω = (0,T) × (0,1)`. -/
abbrev mainRho (T : ℝ) (g : SpaceTime → ℝ) : SignedMeasure SpaceTime :=
  (volume.restrict (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1)).withDensityᵥ g

/-- Integration of a function continuous on `Ω̄` against the signed measure `g dz`. -/
theorem main_density_cont {T : ℝ} {g f : SpaceTime → ℝ}
    (hg : IntegrableOn g (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume)
    (hf : ContinuousOn f (closedRect T)) :
    (mainRho T g).Integrable f ∧
      integralSigned (mainRho T g) f = ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, f z * g z :=
  jordanIntegral_withDensityᵥ_of_continuousOn_rect hg hf

/-- A function that vanishes almost everywhere on `(0,1)` has a vanishing weighted integral. -/
theorem main_interval_zero {f : ℝ → ℝ} (hf : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), f x = 0)
    (g : ℝ → ℝ) : (∫ x in (0 : ℝ)..1, f x * g x) = 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf] with x hx
  simp [hx]

end Signed

/-! ## 2. The change of variables on the data -/

section Data

variable {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ} {T : ℝ}

theorem main_partialT_sub (hT : 0 < T) {f g : SpaceTime → ℝ}
    (hf : ContDiffOn ℝ 1 f (closedRect T)) (hg : ContDiffOn ℝ 1 g (closedRect T))
    {z : SpaceTime} (hz : z ∈ closedRect T) :
    partialT T (f - g) z = partialT T f z - partialT T g z := by
  unfold partialT
  rw [fderivWithin_sub (uniqueDiffOn_closedRect_of_pos hT z hz)
    ((hf.differentiableOn one_ne_zero) z hz) ((hg.differentiableOn one_ne_zero) z hz)]
  rfl

/-- `F̃_j(t, x, η̃_t, η̃_x) = -F_j(x, -η_t, η_x)` for `η̃ = η - φ⁰`. -/
theorem main_Ftj_eq (hT : 0 < T) (hdata : HypothesisData m₀ mT) {η : SpaceTime → ℝ}
    (hη : ContDiffOn ℝ 1 η (closedRect T)) {z : SpaceTime} (hz : z ∈ closedRect T) :
    Ftj H T m₀ mT z.1 z.2 (partialT T (η - phi0 T m₀ mT) z) (partialX T (η - phi0 T m₀ mT) z) =
      -(FjAlong T H η z) := by
  have hφ : ContDiffOn ℝ 1 (phi0 T m₀ mT) (closedRect T) :=
    (contDiffOn_phi0 (T := T) hdata).of_le (by norm_num)
  have e1 : ∀ a b : ℝ, -(a - b) - b = -a := fun a b => by ring
  have e2 : ∀ c d : ℝ, c - d + d = c := fun c d => by ring
  rw [main_partialT_sub hT hη hφ hz, partialX_sub hT hη hφ hz]
  simp only [Ftj, FjAlong, Prod.mk.eta, e1, e2]

/-- `F̃_m(t, x, η̃_t, η̃_x) = F_m(x, -η_t, η_x)` for `η̃ = η - φ⁰`. -/
theorem main_Ftm_eq (hT : 0 < T) (hdata : HypothesisData m₀ mT) {η : SpaceTime → ℝ}
    (hη : ContDiffOn ℝ 1 η (closedRect T)) {z : SpaceTime} (hz : z ∈ closedRect T) :
    Ftm H T m₀ mT z.1 z.2 (partialT T (η - phi0 T m₀ mT) z) (partialX T (η - phi0 T m₀ mT) z) =
      FmAlong T H η z := by
  have hφ : ContDiffOn ℝ 1 (phi0 T m₀ mT) (closedRect T) :=
    (contDiffOn_phi0 (T := T) hdata).of_le (by norm_num)
  have e1 : ∀ a b : ℝ, -(a - b) - b = -a := fun a b => by ring
  have e2 : ∀ c d : ℝ, c - d + d = c := fun c d => by ring
  rw [main_partialT_sub hT hη hφ hz, partialX_sub hT hη hφ hz]
  simp only [Ftm, FmAlong, Prod.mk.eta, e1, e2]

end Data

/-! ## 3. Traces of the limit -/

section Traces

variable {m₀ mT : ℝ → ℝ} {T : ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

/-- The limit `ψ` of Corollary 3.20 is an `IsBVRect` with some integrable traces
(Theorem 3.5, `exists_rectangle_bv_traces`). -/
theorem main_bv_traces (hT : 0 < T) {ε : ℕ → ℝ} {ψ : ℕ → W hT (ENNReal.ofReal q)} {κ : ℝ}
    (L : CompactnessLimit T hT q m₀ mT ε ψ κ) :
    ∃ fa fb fc fd : ℝ → ℝ, IsBVRect T L.lim L.νt L.νx fa fb fc fd := by
  obtain ⟨fa, fb, fc, fd, hfa, hfb, hfc, hfd, hG⟩ :=
    exists_rectangle_bv_traces hT (zero_lt_one : (0 : ℝ) < 1) L.memBV L.carried_t L.carried_x
      (fun ζ h1 h2 h3 => L.lim_ibp ζ h1 h2 h3)
  refine ⟨fa, fb, fc, fd, L.integrableOn_lim, L.carried_t, L.carried_x, hfa, hfb, hfc, hfd,
    ?_, ?_⟩
  · intro ζ hζ
    obtain ⟨-, -, -, -, -, -, -, -, g1, -⟩ := hG ζ hζ
    have hc := hζ.continuous
    rw [traceTemp_integral_sub_mul (a := fun x => ζ (T, x)) (b := fun x => ζ (0, x))
      zero_le_one hfb hfa (by fun_prop) (by fun_prop)] at g1
    refine g1.trans ?_
    unfold integralSigned
    ring
  · intro ζ hζ
    obtain ⟨-, -, -, -, -, -, -, -, -, g2⟩ := hG ζ hζ
    have hc := hζ.continuous
    rw [traceTemp_integral_sub_mul (a := fun t => ζ (t, 1)) (b := fun t => ζ (t, 0))
      hT.le hfd hfc (by fun_prop) (by fun_prop)] at g2
    refine g2.trans ?_
    unfold integralSigned
    ring

end Traces

/-! ## 4. Step 2: `φ = ψ + φ⁰` is of bounded variation -/

section BV

variable {m₀ mT : ℝ → ℝ} {T : ℝ}

/-- If `ψ` is of bounded variation with vanishing temporal traces, then `φ = ψ + φ⁰` is, with
`μ_t = D_tψ + φ⁰_t dz`, `μ_x = D_xψ + φ⁰_x dz`, the temporal traces of `φ⁰`, `φL` and `φR + 1`
(`homogenization`, line 835). -/
theorem main_isBVRect_add (hT : 0 < T) (hdata : HypothesisData m₀ mT)
    {lim : SpaceTime → ℝ} {νt νx : SignedMeasure SpaceTime} {fa fb fc fd : ℝ → ℝ}
    (hbv : IsBVRect T lim νt νx fa fb fc fd)
    (hfa : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), fa x = 0)
    (hfb : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), fb x = 0) :
    IsBVRect T (fun z => lim z + phi0 T m₀ mT z)
      (νt + mainRho T (partialT T (phi0 T m₀ mT)))
      (νx + mainRho T (partialX T (phi0 T m₀ mT)))
      (fun x => phi0 T m₀ mT (0, x)) (fun x => phi0 T m₀ mT (T, x)) fc (fun t => fd t + 1) := by
  have hone : (0 : ℝ) < 1 := zero_lt_one
  have hΩ : MeasurableSet (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1 ⊆ closedRect T :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hK : IsCompact (closedRect T) := isCompact_Icc.prod isCompact_Icc
  have hφ1 : ContDiffOn ℝ 1 (phi0 T m₀ mT) (closedRect T) :=
    (contDiffOn_phi0 (T := T) hdata).of_le (by norm_num)
  have hφc : ContinuousOn (phi0 T m₀ mT) (closedRect T) := hφ1.continuousOn
  have hpart := AnalysisBase.Domains.rect_continuousOn_partials hT hone hφ1
  have hcs : ContinuousOn (partialT T (phi0 T m₀ mT)) (closedRect T) := hpart.1
  have hcu : ContinuousOn (partialX T (phi0 T m₀ mT)) (closedRect T) := hpart.2
  have his : IntegrableOn (partialT T (phi0 T m₀ mT)) (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume :=
    minty_integrableOn_cont hcs
  have hiu : IntegrableOn (partialX T (phi0 T m₀ mT)) (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume :=
    minty_integrableOn_cont hcu
  have hslT : ∀ t ∈ Icc (0 : ℝ) T, ContinuousOn (fun x => phi0 T m₀ mT (t, x)) (Icc (0 : ℝ) 1) :=
    fun t ht => hφc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨ht, hx⟩)
  have hcar : ∀ (ν : SignedMeasure SpaceTime) (g : SpaceTime → ℝ),
      IntegrableOn g (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume →
      (∀ A, MeasurableSet A → Disjoint A (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) → ν A = 0) →
      ∀ A, MeasurableSet A → Disjoint A (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) →
        (ν + mainRho T g) A = 0 := by
    intro ν g hg hν A hA hd
    rw [VectorMeasure.add_apply, hν A hA hd, zero_add, mainRho, withDensityᵥ_apply hg hA,
      Measure.restrict_restrict hA, hd.inter_eq, setIntegral_empty]
  refine ⟨hbv.integrable.add (minty_integrableOn_cont hφc), hcar νt _ his hbv.carried_t,
    hcar νx _ hiu hbv.carried_x, ?_, ?_, hbv.integrable_left, ?_, ?_, ?_⟩
  · exact (hslT 0 ⟨le_rfl, hT.le⟩).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact (hslT T ⟨hT.le, le_rfl⟩).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact hbv.integrable_right.add
      ((continuousOn_const (c := (1 : ℝ))).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  · -- the Gauss-Green formula in `t`
    intro ζ hζ
    have hζc : ContinuousOn ζ (closedRect T) := hζ.continuous.continuousOn
    have hζ1 : ContDiffOn ℝ 1 ζ (closedRect T) := hζ.contDiffOn
    have hd : Continuous (fun z => fderiv ℝ ζ z ((1 : ℝ), (0 : ℝ))) :=
      (hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hwithin : ∀ z ∈ closedRect T, partialT T ζ z = fderiv ℝ ζ z ((1 : ℝ), (0 : ℝ)) :=
      fun z hz => by
        unfold partialT
        rw [(hζ.differentiable one_ne_zero z).fderivWithin
          (uniqueDiffOn_closedRect_of_pos hT z hz)]
    obtain ⟨-, -, -, hibp⟩ := AnalysisBase.Domains.rect_ibp_fst hT hone hφ1 hζ1
    have hibp' : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, partialT T (phi0 T m₀ mT) z * ζ z) =
        -(∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, phi0 T m₀ mT z * partialT T ζ z) +
          ∫ x in (0 : ℝ)..1,
            (phi0 T m₀ mT (T, x) * ζ (T, x) - phi0 T m₀ mT (0, x) * ζ (0, x)) := hibp
    have hlim_int : IntegrableOn (fun z => lim z * fderiv ℝ ζ z ((1 : ℝ), (0 : ℝ)))
        (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume :=
      hbv.integrable.mul_continuousOn_of_subset hd.continuousOn hΩ hK hsub
    have hφd_int : IntegrableOn (fun z => phi0 T m₀ mT z * fderiv ℝ ζ z ((1 : ℝ), (0 : ℝ)))
        (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume :=
      minty_integrableOn_cont (hφc.mul hd.continuousOn)
    have hA : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, lim z * fderiv ℝ ζ z ((1 : ℝ), (0 : ℝ))) =
        -(integralSigned νt ζ) + (∫ x in (0 : ℝ)..1, fb x * ζ (T, x)) -
          ∫ x in (0 : ℝ)..1, fa x * ζ (0, x) := hbv.green_t ζ hζ
    have hfb0 := main_interval_zero hfb (fun x => ζ (T, x))
    have hfa0 := main_interval_zero hfa (fun x => ζ (0, x))
    have hS := main_density_cont (T := T) his hζc
    have hSum := main_integralSigned_add (main_integrable_jordan hbv.carried_t hζc) hS.1
    have hcomm : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, ζ z * partialT T (phi0 T m₀ mT) z) =
        ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, partialT T (phi0 T m₀ mT) z * ζ z := by
      simp only [mul_comm]
    have hint1 : IntervalIntegrable (fun x => phi0 T m₀ mT (T, x) * ζ (T, x)) volume 0 1 :=
      (((hslT T ⟨hT.le, le_rfl⟩).mul
        (hζ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        ).intervalIntegrable_of_Icc zero_le_one)
    have hint2 : IntervalIntegrable (fun x => phi0 T m₀ mT (0, x) * ζ (0, x)) volume 0 1 :=
      (((hslT 0 ⟨le_rfl, hT.le⟩).mul
        (hζ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        ).intervalIntegrable_of_Icc zero_le_one)
    have hbd := intervalIntegral.integral_sub hint1 hint2
    have hsplit : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
          (lim z + phi0 T m₀ mT z) * fderiv ℝ ζ z ((1 : ℝ), (0 : ℝ))) =
        (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, lim z * fderiv ℝ ζ z ((1 : ℝ), (0 : ℝ))) +
          ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
            phi0 T m₀ mT z * fderiv ℝ ζ z ((1 : ℝ), (0 : ℝ)) := by
      simp only [add_mul]
      exact integral_add hlim_int hφd_int
    have hwi : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, phi0 T m₀ mT z * partialT T ζ z) =
        ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
          phi0 T m₀ mT z * fderiv ℝ ζ z ((1 : ℝ), (0 : ℝ)) :=
      setIntegral_congr_fun hΩ fun z hz => by rw [hwithin z (hsub hz)]
    change (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
          (lim z + phi0 T m₀ mT z) * fderiv ℝ ζ z ((1 : ℝ), (0 : ℝ))) =
        -(integralSigned (νt + mainRho T (partialT T (phi0 T m₀ mT))) ζ) +
          (∫ x in (0 : ℝ)..1, phi0 T m₀ mT (T, x) * ζ (T, x)) -
            ∫ x in (0 : ℝ)..1, phi0 T m₀ mT (0, x) * ζ (0, x)
    linarith [hA, hfb0, hfa0, hS.2, hSum, hcomm, hibp', hbd, hsplit, hwi]
  · -- the Gauss-Green formula in `x`
    intro ζ hζ
    have hc := hζ.continuous
    have hζc : ContinuousOn ζ (closedRect T) := hζ.continuous.continuousOn
    have hζ1 : ContDiffOn ℝ 1 ζ (closedRect T) := hζ.contDiffOn
    have hd : Continuous (fun z => fderiv ℝ ζ z ((0 : ℝ), (1 : ℝ))) :=
      (hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hwithin : ∀ z ∈ closedRect T, partialX T ζ z = fderiv ℝ ζ z ((0 : ℝ), (1 : ℝ)) :=
      fun z hz => by
        unfold partialX
        rw [(hζ.differentiable one_ne_zero z).fderivWithin
          (uniqueDiffOn_closedRect_of_pos hT z hz)]
    obtain ⟨-, -, -, hibp⟩ := AnalysisBase.Domains.rect_ibp_snd hT hone hφ1 hζ1
    have hibp' : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, partialX T (phi0 T m₀ mT) z * ζ z) =
        -(∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, phi0 T m₀ mT z * partialX T ζ z) +
          ∫ t in (0 : ℝ)..T,
            (phi0 T m₀ mT (t, 1) * ζ (t, 1) - phi0 T m₀ mT (t, 0) * ζ (t, 0)) := hibp
    have hlim_int : IntegrableOn (fun z => lim z * fderiv ℝ ζ z ((0 : ℝ), (1 : ℝ)))
        (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume :=
      hbv.integrable.mul_continuousOn_of_subset hd.continuousOn hΩ hK hsub
    have hφd_int : IntegrableOn (fun z => phi0 T m₀ mT z * fderiv ℝ ζ z ((0 : ℝ), (1 : ℝ)))
        (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume :=
      minty_integrableOn_cont (hφc.mul hd.continuousOn)
    have hA : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, lim z * fderiv ℝ ζ z ((0 : ℝ), (1 : ℝ))) =
        -(integralSigned νx ζ) + (∫ t in (0 : ℝ)..T, fd t * ζ (t, 1)) -
          ∫ t in (0 : ℝ)..T, fc t * ζ (t, 0) := hbv.green_x ζ hζ
    have hS := main_density_cont (T := T) hiu hζc
    have hSum := main_integralSigned_add (main_integrable_jordan hbv.carried_x hζc) hS.1
    have hcomm : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, ζ z * partialX T (phi0 T m₀ mT) z) =
        ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, partialX T (phi0 T m₀ mT) z * ζ z := by
      simp only [mul_comm]
    have hbd : (∫ t in (0 : ℝ)..T,
        (phi0 T m₀ mT (t, 1) * ζ (t, 1) - phi0 T m₀ mT (t, 0) * ζ (t, 0))) =
          ∫ t in (0 : ℝ)..T, ζ (t, 1) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [phi0_at_one_x hT hdata, phi0_at_zero_x]
    have hfdint : IntervalIntegrable (fun t => fd t * ζ (t, 1)) volume 0 T :=
      traceLat_intervalIntegrable hT hbv.integrable_right (by fun_prop)
    have hcont1 : IntervalIntegrable (fun t => ζ (t, 1)) volume 0 T :=
      (hc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 T
    have hsplit2 : (∫ t in (0 : ℝ)..T, (fd t + 1) * ζ (t, 1)) =
        (∫ t in (0 : ℝ)..T, fd t * ζ (t, 1)) + ∫ t in (0 : ℝ)..T, ζ (t, 1) := by
      rw [← intervalIntegral.integral_add hfdint hcont1]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [add_mul, one_mul]
    have hsplit : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
          (lim z + phi0 T m₀ mT z) * fderiv ℝ ζ z ((0 : ℝ), (1 : ℝ))) =
        (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, lim z * fderiv ℝ ζ z ((0 : ℝ), (1 : ℝ))) +
          ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
            phi0 T m₀ mT z * fderiv ℝ ζ z ((0 : ℝ), (1 : ℝ)) := by
      simp only [add_mul]
      exact integral_add hlim_int hφd_int
    have hwi : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, phi0 T m₀ mT z * partialX T ζ z) =
        ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
          phi0 T m₀ mT z * fderiv ℝ ζ z ((0 : ℝ), (1 : ℝ)) :=
      setIntegral_congr_fun hΩ fun z hz => by rw [hwithin z (hsub hz)]
    change (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
          (lim z + phi0 T m₀ mT z) * fderiv ℝ ζ z ((0 : ℝ), (1 : ℝ))) =
        -(integralSigned (νx + mainRho T (partialX T (phi0 T m₀ mT))) ζ) +
          (∫ t in (0 : ℝ)..T, (fd t + 1) * ζ (t, 1)) - ∫ t in (0 : ℝ)..T, fc t * ζ (t, 0)
    linarith [hA, hS.2, hSum, hcomm, hibp', hbd, hsplit, hwi, hsplit2]

end BV

/-! ## 5. Step 3: Minty's inequality in the variables `φ`, `η` -/

section Weak

variable {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ} {T : ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

/-- The inequality of Definition 1.4 for `φ = ψ + φ⁰` and a test potential `η = η̃ + φ⁰`, from
Proposition 3.22 (`homogenization`, line 835). -/
theorem main_weak_inequality (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) {κ : ℝ} (hκ : 1 < κ)
    {ε : ℕ → ℝ} {ψ : ℕ → W hT (ENNReal.ofReal q)}
    (hvi : ∀ k, ∀ w ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT,
      0 ≤ regOperator H hT m₀ mT (one_lt_of_growth hg hq) (ε k) (ψ k) (w - ψ k))
    (L : CompactnessLimit T hT q m₀ mT ε ψ κ) {fa fb fc fd : ℝ → ℝ}
    (hbv : IsBVRect T L.lim L.νt L.νx fa fb fc fd) {η : SpaceTime → ℝ}
    (hη : IsTestPotential T m₀ mT η) :
    0 ≤ (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
          (-(FjAlong T H η z) * partialT T η z + FmAlong T H η z * partialX T η z
            + η z * partialX T η z))
        - (integralSigned (L.νt + mainRho T (partialT T (phi0 T m₀ mT)))
              (fun z => -(FjAlong T H η z))
            + integralSigned (L.νx + mainRho T (partialX T (phi0 T m₀ mT)))
              (fun z => FmAlong T H η z)
            + integralSigned (L.νx + mainRho T (partialX T (phi0 T m₀ mT))) η
            + lagrangian H 0 0 * (∫ t in (0 : ℝ)..T, fc t)
            + (lagrangian H 1 0 + 1) * ∫ t in (0 : ℝ)..T, (1 - (fd t + 1))) := by
  have hone : (0 : ℝ) < 1 := zero_lt_one
  have hJ : η - phi0 T m₀ mT ∈ SPlus T m₀ mT :=
    (isTestPotential_iff_sub_phi0_mem_SPlus hT hdata η).1 hη
  have hM := minty_inequality hH hdata hg hT hq hκ hvi L hbv hJ
  have hΩ : MeasurableSet (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1 ⊆ closedRect T :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hcl : ContDiffOn ℝ 1 η (closedRect T) := hη.contDiffOn
  have hφ1 : ContDiffOn ℝ 1 (phi0 T m₀ mT) (closedRect T) :=
    (contDiffOn_phi0 (T := T) hdata).of_le (by norm_num)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have hpη := AnalysisBase.Domains.rect_continuousOn_partials hT hone hcl
  have hpφ := AnalysisBase.Domains.rect_continuousOn_partials hT hone hφ1
  have cp : ContinuousOn (partialT T η) (closedRect T) := hpη.1
  have cr : ContinuousOn (partialX T η) (closedRect T) := hpη.2
  have cs : ContinuousOn (partialT T (phi0 T m₀ mT)) (closedRect T) := hpφ.1
  have cu : ContinuousOn (partialX T (phi0 T m₀ mT)) (closedRect T) := hpφ.2
  have cη : ContinuousOn η (closedRect T) := hcl.continuousOn
  have cf1 : ContinuousOn (fun z => -(FjAlong T H η z)) (closedRect T) :=
    (continuousOn_mintyA hH hT hdata hJ.1 hJ.2.2 h0).congr fun z hz => by
      rw [mintyA_zero]
      exact (main_Ftj_eq hT hdata hcl hz).symm
  have cf2 : ContinuousOn (fun z => FmAlong T H η z) (closedRect T) :=
    (continuousOn_mintyB hH hT hdata hJ.1 hJ.2.2 h0).congr fun z hz => by
      rw [mintyB_zero]
      exact (main_Ftm_eq hT hdata hcl hz).symm
  have his : IntegrableOn (partialT T (phi0 T m₀ mT)) (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume :=
    minty_integrableOn_cont cs
  have hiu : IntegrableOn (partialX T (phi0 T m₀ mT)) (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume :=
    minty_integrableOn_cont cu
  have iX : IntegrableOn (fun z => -(FjAlong T H η z) * partialT T η z +
      FmAlong T H η z * partialX T η z + η z * partialX T η z)
      (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume :=
    minty_integrableOn_cont (((cf1.mul cp).add (cf2.mul cr)).add (cη.mul cr))
  have iA : IntegrableOn (fun z => -(FjAlong T H η z) * partialT T (phi0 T m₀ mT) z)
      (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume := minty_integrableOn_cont (cf1.mul cs)
  have iB : IntegrableOn (fun z => FmAlong T H η z * partialX T (phi0 T m₀ mT) z)
      (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume := minty_integrableOn_cont (cf2.mul cu)
  have iC : IntegrableOn (fun z => η z * partialX T (phi0 T m₀ mT) z)
      (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume := minty_integrableOn_cont (cη.mul cu)
  have iAB : IntegrableOn (fun z => -(FjAlong T H η z) * partialT T (phi0 T m₀ mT) z +
      FmAlong T H η z * partialX T (phi0 T m₀ mT) z)
      (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume := iA.add iB
  have iS : IntegrableOn (fun z => -(FjAlong T H η z) * partialT T (phi0 T m₀ mT) z +
      FmAlong T H η z * partialX T (phi0 T m₀ mT) z + η z * partialX T (phi0 T m₀ mT) z)
      (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume := iAB.add iC
  -- the bulk term
  have hbulk : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
      (Ftj H T m₀ mT z.1 z.2 (partialT T (η - phi0 T m₀ mT) z)
          (partialX T (η - phi0 T m₀ mT) z) * partialT T (η - phi0 T m₀ mT) z +
        Ftm H T m₀ mT z.1 z.2 (partialT T (η - phi0 T m₀ mT) z)
          (partialX T (η - phi0 T m₀ mT) z) * partialX T (η - phi0 T m₀ mT) z +
        ((η - phi0 T m₀ mT) z + phi0 T m₀ mT z) * partialX T (η - phi0 T m₀ mT) z)) =
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
          (-(FjAlong T H η z) * partialT T η z + FmAlong T H η z * partialX T η z
            + η z * partialX T η z)) -
        ((∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
            -(FjAlong T H η z) * partialT T (phi0 T m₀ mT) z) +
          (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
            FmAlong T H η z * partialX T (phi0 T m₀ mT) z) +
          ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, η z * partialX T (phi0 T m₀ mT) z) := by
    have e1 : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        (Ftj H T m₀ mT z.1 z.2 (partialT T (η - phi0 T m₀ mT) z)
            (partialX T (η - phi0 T m₀ mT) z) * partialT T (η - phi0 T m₀ mT) z +
          Ftm H T m₀ mT z.1 z.2 (partialT T (η - phi0 T m₀ mT) z)
            (partialX T (η - phi0 T m₀ mT) z) * partialX T (η - phi0 T m₀ mT) z +
          ((η - phi0 T m₀ mT) z + phi0 T m₀ mT z) * partialX T (η - phi0 T m₀ mT) z)) =
        ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
          ((-(FjAlong T H η z) * partialT T η z + FmAlong T H η z * partialX T η z
              + η z * partialX T η z) -
            (-(FjAlong T H η z) * partialT T (phi0 T m₀ mT) z +
              FmAlong T H η z * partialX T (phi0 T m₀ mT) z +
              η z * partialX T (phi0 T m₀ mT) z)) := by
      refine setIntegral_congr_fun hΩ fun z hz => ?_
      have hz' := hsub hz
      beta_reduce
      rw [main_Ftj_eq hT hdata hcl hz', main_Ftm_eq hT hdata hcl hz',
        main_partialT_sub hT hcl hφ1 hz', partialX_sub hT hcl hφ1 hz']
      simp only [Pi.sub_apply]
      ring
    refine e1.trans ((integral_sub iX iS).trans ?_)
    congr 1
    refine (integral_add iAB iC).trans ?_
    congr 1
    exact integral_add iA iB
  -- the measure terms
  have hEt : integralSigned L.νt (fun z => Ftj H T m₀ mT z.1 z.2
        (partialT T (η - phi0 T m₀ mT) z) (partialX T (η - phi0 T m₀ mT) z)) =
      integralSigned L.νt (fun z => -(FjAlong T H η z)) :=
    main_integralSigned_congr hΩ L.carried_t fun z hz => main_Ftj_eq hT hdata hcl (hsub hz)
  have hEx : integralSigned L.νx (fun z => Ftm H T m₀ mT z.1 z.2
        (partialT T (η - phi0 T m₀ mT) z) (partialX T (η - phi0 T m₀ mT) z)) =
      integralSigned L.νx (fun z => FmAlong T H η z) :=
    main_integralSigned_congr hΩ L.carried_x fun z hz => main_Ftm_eq hT hdata hcl (hsub hz)
  have hE3 : integralSigned L.νx (fun z => (η - phi0 T m₀ mT) z + phi0 T m₀ mT z) =
      integralSigned L.νx η := by
    congr 1
    funext z
    simp
  have hmt := main_density_cont (T := T) his cf1
  have hmx := main_density_cont (T := T) hiu cf2
  have hm3 := main_density_cont (T := T) hiu cη
  have hst := main_integralSigned_add (main_integrable_jordan L.carried_t cf1) hmt.1
  have hsx := main_integralSigned_add (main_integrable_jordan L.carried_x cf2) hmx.1
  have hs3 := main_integralSigned_add (main_integrable_jordan L.carried_x cη) hm3.1
  have hlat : (∫ t in (0 : ℝ)..T, (1 - (fd t + 1))) = -∫ t in (0 : ℝ)..T, fd t := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp
  rw [hlat]
  linarith [hM, hbulk, hEt, hEx, hE3, hmt.2, hmx.2, hm3.2, hst, hsx, hs3]

end Weak

end RankingMFPChallenge.Existence

/-! ## 6. The theorem -/

namespace RankingMFPChallenge

open RankingMFPChallenge.Existence

/-- Paper Theorem 1.6 (`Existence theorem`, line 400): under Assumptions 1 to 4 the associated
problem has a weak solution in the sense of Definition 1.4. The solution is `φ = ψ + φ⁰` for the
limit `ψ` of the solutions `ψ_k` of the regularized variational inequalities with
`ε_k = 1/(k+1)` (Corollaries 3.17 and 3.20), and `ψ` satisfies Minty's inequality
(Proposition 3.22). -/
theorem Theorems.existence_weak (T : ℝ) (hT : 0 < T) (H DpH : ℝ → ℝ → ℝ)
    (m₀ mT : ℝ → ℝ) (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hgrowth : HypothesisLGrowth H) (hlower : HypothesisLLowerBound H) :
    ∃ φ : SpaceTime → ℝ, IsWeakSolution T H m₀ mT φ := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, hgrowth.l + 1 ≤ q := ⟨_, le_rfl⟩
  have hq1 : 1 < q := by linarith [hgrowth.one_lt_l]
  haveI : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq1.le⟩
  have hε0 : ∀ k : ℕ, 0 < (1 : ℝ) / ((k : ℝ) + 1) := fun k => by positivity
  have hε1 : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hεlim : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose ψ hψmem hψvi using
    fun k : ℕ => exists_regOperator_vi hH hdata hgrowth hT hq (hε0 k)
  obtain ⟨L⟩ := exists_compactness_limit hH hdata hgrowth hlower hT hq
    (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) hε0 hε1 hεlim ψ hψmem hψvi
  obtain ⟨fa, fb, fc, fd, hbv⟩ := main_bv_traces hT L
  obtain ⟨hfa, hfb⟩ := traceTemp_traces_zero hT hdata hlower.one_lt_κ L hbv
  obtain ⟨hc, hd⟩ := traceLat_lateral hT hdata L hbv
  have hiu : IntegrableOn (partialX T (phi0 T m₀ mT)) (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume :=
    minty_integrableOn_cont (AnalysisBase.Domains.rect_continuousOn_partials hT
      (zero_lt_one : (0 : ℝ) < 1) ((contDiffOn_phi0 (T := T) hdata).of_le (by norm_num))).2
  refine ⟨fun z => L.lim z + phi0 T m₀ mT z,
    L.νt + mainRho T (partialT T (phi0 T m₀ mT)), L.νx + mainRho T (partialX T (phi0 T m₀ mT)),
    fc, fun t => fd t + 1, main_isBVRect_add hT hdata hbv hfa hfb, ?_, hc, ?_, ?_⟩
  · intro A hA
    rw [VectorMeasure.add_apply, mainRho, withDensityᵥ_apply hiu hA, Measure.restrict_restrict hA]
    exact L.nonneg A hA
  · filter_upwards [hd] with t ht
    linarith
  · intro η hη
    exact main_weak_inequality hH hdata hgrowth hT hq hlower.one_lt_κ hψvi L hbv hη

end RankingMFPChallenge
end
