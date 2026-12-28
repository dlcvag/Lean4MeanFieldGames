/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.Spec.Sobolev.Cylinder
import AnalysisBase.Sobolev.TorusDensity
import AnalysisBase.Sobolev.Cylinder

/-!
# Interval BV representatives

The interval distributional derivative is characterized by a normalized BV representative with
minimal variation in its almost-everywhere class: `interval_derivative_iff_normalized`, with
`interval_signedMeasure_eq_zero`, `signed_cumulative_ibp` and the regularity of cumulative
primitives of signed measures on `ℝ`. The proofs use cumulative primitives and smooth-test
separation. Split from `SectionalBridge.lean`, which uses these results.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open AnalysisBase.Sobolev.Cylinder
open scoped ENNReal ContDiff Topology

namespace AnalysisBase.BoundedVariation

/-- Constant extension and the endpoint continuity conditions exclude all Stieltjes mass
outside the open interval. -/
theorem normalized_vectorMeasure_supported {T : ℝ} {v : ℝ → ℝ}
    (hv : BoundedVariationOn v univ)
    (hr : ∀ t, ContinuousWithinAt v (Ici t) t) (hT : ContinuousAt v T)
    (hleft : ∀ t ≤ 0, v t = v 0) (hright : ∀ t, T ≤ t → v t = v T) :
    hv.vectorMeasure.variation (Ioo 0 T)ᶜ = 0 := by
  have hl : v.leftLim 0 = v 0 := by
    apply ContinuousWithinAt.leftLim_eq
    exact continuousWithinAt_const.congr (fun t ht => hleft t ht) rfl
  have hvl : eVariationOn v (Iio 0) = 0 := by
    apply (eVariationOn.eq_zero_iff _).2
    intro x hx y hy
    rw [hleft x hx.le, hleft y hy.le, edist_self]
  have hvr : eVariationOn v (Ioi T) = 0 := by
    apply (eVariationOn.eq_zero_iff _).2
    intro x hx y hy
    rw [hright x hx.le, hright y hy.le, edist_self]
  have hml : hv.vectorMeasure.variation (Iic 0) = 0 := by
    apply le_antisymm _ zero_le
    simpa [hvl, (hr 0).rightLim_eq, hl] using
      (hv.variation_vectorMeasure_Iic_le (a := 0))
  have hmr : hv.vectorMeasure.variation (Ici T) = 0 := by
    apply le_antisymm _ zero_le
    simpa [hvr, (hr T).rightLim_eq, hT.continuousWithinAt.leftLim_eq] using
      (hv.variation_vectorMeasure_Ici_le (a := T))
  have hc : (Ioo 0 T)ᶜ = Iic 0 ∪ Ici T := by ext t; simp; grind
  rw [hc]
  exact measure_union_null hml hmr

/-- The variation of a normalized interval representative is the full mass of its
Stieltjes variation measure. -/
theorem normalized_vectorMeasure_variation {T : ℝ} {v : ℝ → ℝ}
    (hv : BoundedVariationOn v univ)
    (hr : ∀ t, ContinuousWithinAt v (Ici t) t) (hT : ContinuousAt v T)
    (hleft : ∀ t ≤ 0, v t = v 0) (hright : ∀ t, T ≤ t → v t = v T) :
    hv.vectorMeasure.variation univ = eVariationOn v (Ioo 0 T) := by
  rw [← measure_of_measure_compl_eq_zero
    (normalized_vectorMeasure_supported hv hr hT hleft hright),
    hv.variation_vectorMeasure_Ioo_right]
  exact eVariationOn.congr fun t _ => (hr t).rightLim_eq

private theorem variation_le_of_ae_eq_rightContinuous {v w : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hv : ∀ x ∈ s, ContinuousWithinAt v (Ici x) x)
    (hvw : v =ᵐ[volume.restrict s] w) : eVariationOn v s ≤ eVariationOn w s := by
  by_cases htop : eVariationOn w s = ⊤
  · simp [htop]
  have hw : BoundedVariationOn w s := htop
  have hd : Dense {x | x ∈ s → v x = w x} :=
    MeasureTheory.Measure.dense_of_ae ((ae_restrict_iff' hs.measurableSet).mp hvw)
  have heq : EqOn v w.rightLim s := by
    intro x hx
    have hmem : s ∈ 𝓝[>] x := mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hx)
    have hwlim : ∃ l, Tendsto w (𝓝[>] x) (𝓝 l) := by
      have h := hw.exists_tendsto_right x
      rwa [nhdsWithin_inter_of_mem hmem] at h
    have hfreq : ∃ᶠ y in 𝓝[>] x, y ∈ {y | y ∈ s → v y = w y} := by
      rw [frequently_nhdsWithin_iff]
      change ∃ᶠ y in 𝓝 x, y ∈ ({y | y ∈ s → v y = w y} ∩ Ioi x)
      rw [← mem_closure_iff_frequently]
      have hh : closure (Ioi x) ⊆ closure (Ioi x ∩ {y | y ∈ s → v y = w y}) :=
        closure_minimal (hd.open_subset_closure_inter isOpen_Ioi) isClosed_closure
      simpa only [inter_comm] using hh (by simp)
    exact tendsto_nhds_unique_of_frequently_eq
      ((hv x hx).mono Ioi_subset_Ici_self) (tendsto_rightLim_of_tendsto hwlim)
      ((hfreq.and_eventually hmem).mono fun y hy => hy.1 hy.2)
  calc
    eVariationOn v s = eVariationOn w.rightLim s := eVariationOn.congr heq
    _ ≤ eVariationOn w s := eVariationOn.eVariationOn_rightLim_le hs

/-- A right-continuous representative minimizes variation in its a.e. class on an open set. -/
theorem rightContinuous_variation_eq_iInf {v f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hv : ∀ x ∈ s, ContinuousWithinAt v (Ici x) x)
    (hvf : v =ᵐ[volume.restrict s] f) :
    eVariationOn v s = ⨅ w : ℝ → ℝ, ⨅ (_ : w =ᵐ[volume.restrict s] f),
      eVariationOn w s := by
  apply le_antisymm
  · refine le_iInf fun w => le_iInf fun hw => ?_
    exact variation_le_of_ae_eq_rightContinuous hs hv (hvf.trans hw.symm)
  · exact iInf₂_le_of_le v hvf le_rfl

private theorem measure_cumulative_regular (μ : Measure ℝ) [IsFiniteMeasure μ] :
    BoundedVariationOn (fun t => μ.real (Iic t)) univ ∧
      ∀ t, ContinuousWithinAt (fun s => μ.real (Iic s)) (Ici t) t := by
  have hm : Monotone (fun t : ℝ => μ.real (Iic t)) :=
    fun _ _ hab => measureReal_mono (Iic_subset_Iic.mpr hab)
  refine ⟨(hm.monotoneOn univ).boundedVariationOn (C := μ.real univ) ?_, ?_⟩
  · intro t _
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)
  · intro t
    have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi t) μ :=
      (integrable_const (1 : ℝ)).integrableOn
    have hc := hi.continuousWithinAt_Ici_primitive_Ioi
    have heq : (fun s : ℝ => μ.real (Iic s)) =
        (fun s : ℝ => μ.real univ - ∫ x in Ioi s, (1 : ℝ) ∂μ) := by
      funext s
      simpa only [setIntegral_const, smul_eq_mul, mul_one, compl_Ioi] using
        (measureReal_compl (μ := μ) (s := Ioi s) measurableSet_Ioi)
    rw [heq]
    exact continuousWithinAt_const.sub hc

private theorem boundedVariation_sub {f g : ℝ → ℝ}
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) :
    BoundedVariationOn (fun t => f t - g t) univ := by
  have hb : eVariationOn (fun t => f t - g t) univ ≤
      eVariationOn f univ + eVariationOn g univ := by
    rw [eVariationOn]
    apply iSup_le
    rintro ⟨n, u, hu, hmem⟩
    calc
      ∑ i ∈ Finset.range n, edist (f (u (i + 1)) - g (u (i + 1))) (f (u i) - g (u i))
          ≤ ∑ i ∈ Finset.range n,
              (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [sub_eq_add_neg, edist_neg_neg] using
          (edist_add_add_le (f (u (i + 1))) (-g (u (i + 1))) (f (u i)) (-g (u i)))
      _ = (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) +
          ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) := Finset.sum_add_distrib
      _ ≤ eVariationOn f univ + eVariationOn g univ :=
        add_le_add (eVariationOn.sum_le hu hmem) (eVariationOn.sum_le hu hmem)
  exact (hb.trans_lt (ENNReal.add_lt_top.mpr ⟨hf.lt_top, hg.lt_top⟩)).ne

/-- The cumulative primitive of a finite signed measure is BV and right-continuous. -/
theorem signed_cumulative_regular (ν : SignedMeasure ℝ) :
    BoundedVariationOn (fun t => ν (Iic t)) univ ∧
      ∀ t, ContinuousWithinAt (fun s => ν (Iic s)) (Ici t) t := by
  have heq : (fun t => ν (Iic t)) = (fun t =>
      ν.toJordanDecomposition.posPart.real (Iic t) -
        ν.toJordanDecomposition.negPart.real (Iic t)) := by
    funext t
    exact ν.apply_eq_posPart_real_sub_negPart_real measurableSet_Iic
  rw [heq]
  have hp := measure_cumulative_regular ν.toJordanDecomposition.posPart
  have hn := measure_cumulative_regular ν.toJordanDecomposition.negPart
  exact ⟨boundedVariation_sub hp.1 hn.1, fun t => (hp.2 t).sub (hn.2 t)⟩

/-- A signed measure supported in the open interval has a normalized cumulative BV primitive
with exactly that Stieltjes measure and the required total variation. -/
theorem supported_signed_cumulative {T : ℝ} (ν : SignedMeasure ℝ)
    (hν : ν.variation (Ioo 0 T)ᶜ = 0) :
    ∃ hv : BoundedVariationOn (fun t => ν (Iic t)) univ,
      (∀ t, ContinuousWithinAt (fun s => ν (Iic s)) (Ici t) t) ∧
      ContinuousAt (fun t => ν (Iic t)) T ∧
      (∀ t ≤ 0, ν (Iic t) = ν (Iic 0)) ∧
      (∀ t, T ≤ t → ν (Iic t) = ν (Iic T)) ∧
      ν = hv.vectorMeasure ∧
      ν.variation univ = eVariationOn (fun t => ν (Iic t)) (Ioo 0 T) := by
  let q := fun t => ν (Iic t)
  obtain ⟨hq, hqr⟩ := signed_cumulative_regular ν
  have hnull : ∀ s : Set ℝ, s ⊆ (Ioo 0 T)ᶜ → MeasurableSet s → ν s = 0 :=
    (VectorMeasure.variation_apply_eq_zero (μ := ν) measurableSet_Ioo.compl).mp hν
  have hleft : ∀ t ≤ 0, q t = 0 := by
    intro t ht
    apply hnull (Iic t) _ measurableSet_Iic
    intro x hx hi
    exact (not_lt_of_ge (hx.trans ht)) hi.1
  have hright : ∀ t, T ≤ t → q t = ν univ := by
    intro t ht
    have hz := hnull (Ioi t) (by
      intro x hx hi
      exact (not_lt_of_ge (ht.trans hx.le)) hi.2) measurableSet_Ioi
    simpa only [compl_Ioi, hz, sub_zero] using
      (VectorMeasure.of_compl (v := ν) (A := Ioi t) measurableSet_Ioi)
  have hbot : Tendsto q atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact (hleft t ht).symm
  have htop : Tendsto q atTop (𝓝 (ν univ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop T] with t ht
    exact (hright t ht).symm
  have hmeasure : hq.vectorMeasure = ν := by
    refine VectorMeasure.ext_of_generateFrom (Set.range (Iic : ℝ → Set ℝ)) ?_
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)) isPiSystem_Iic ?_
    · rintro s ⟨t, rfl⟩
      rw [hq.vectorMeasure_Iic, (hqr t).rightLim_eq, hbot.limUnder_eq, sub_zero]
    · rw [hq.vectorMeasure_univ, htop.limUnder_eq, hbot.limUnder_eq, sub_zero]
  have hTzero : ν {T} = 0 :=
    hnull {T} (by simp [Set.subset_def]) (measurableSet_singleton T)
  have hlimT : q.leftLim T = q T := by
    have hh := hq.vectorMeasure_singleton (a := T)
    rw [hmeasure, hTzero, (hqr T).rightLim_eq] at hh
    exact (sub_eq_zero.mp hh.symm).symm
  have hcontT : ContinuousAt q T := by
    apply continuousAt_iff_continuous_left'_right'.mpr
    constructor
    · have ht : Tendsto q (𝓝[<] T) (𝓝 (q.leftLim T)) := hq.tendsto_leftLim T
      change Tendsto q (𝓝[Iio T] T) (𝓝 (q T))
      rwa [hlimT] at ht
    · exact (hqr T).mono Ioi_subset_Ici_self
  have hl : ∀ t ≤ 0, q t = q 0 := fun t ht => (hleft t ht).trans (hleft 0 le_rfl).symm
  have hr : ∀ t, T ≤ t → q t = q T :=
    fun t ht => (hright t ht).trans (hright T le_rfl).symm
  refine ⟨hq, hqr, hcontT, hl, hr, hmeasure.symm, ?_⟩
  calc
    ν.variation univ = hq.vectorMeasure.variation univ := by rw [hmeasure]
    _ = eVariationOn q (Ioo 0 T) :=
      normalized_vectorMeasure_variation hq hqr hcontT hl hr

private theorem measure_cumulative_ibp (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun t => μ.real (Iic t) * deriv ψ t) volume ∧
      (∫ t, μ.real (Iic t) * deriv ψ t) = -(∫ s, ψ s ∂μ) := by
  classical
  have hd : Integrable (deriv ψ) volume :=
    (hψ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  let H : ℝ × ℝ → ℝ := {z : ℝ × ℝ | z.1 ≤ z.2}.indicator (fun z => deriv ψ z.2)
  have hbase : Integrable (fun z : ℝ × ℝ => deriv ψ z.2) (μ.prod volume) := by
    simpa only [one_mul] using (integrable_const (1 : ℝ) (μ := μ)).mul_prod hd
  have hH : Integrable H (μ.prod volume) :=
    hbase.indicator (measurableSet_le measurable_fst measurable_snd)
  have hfirst (t : ℝ) : (∫ s, H (s, t) ∂μ) = μ.real (Iic t) * deriv ψ t := by
    change (∫ s, (Iic t).indicator (fun _ => deriv ψ t) s ∂μ) = _
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul]
  have hsecond (s : ℝ) : (∫ t, H (s, t)) = -ψ s := by
    change (∫ t, (Ici s).indicator (deriv ψ) t) = _
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    exact HasCompactSupport.integral_Ioi_deriv_eq hψ hc s
  refine ⟨?_, ?_⟩
  · simpa only [hfirst] using hH.integral_prod_right
  · calc
      (∫ t, μ.real (Iic t) * deriv ψ t) = ∫ z, H z ∂μ.prod volume := by
        rw [integral_prod_symm H hH]
        simp only [hfirst]
      _ = ∫ s, ∫ t, H (s, t) ∂volume ∂μ := integral_prod H hH
      _ = -(∫ s, ψ s ∂μ) := by simp only [hsecond, integral_neg]

/-- The cumulative primitive of a finite signed measure has that measure as its weak derivative. -/
theorem signed_cumulative_ibp (ν : SignedMeasure ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ν.Integrable ψ ∧ Integrable (fun t => ν (Iic t) * deriv ψ t) volume ∧
      (∫ᵛ t, ψ t ∂•ν) = -(∫ t, ν (Iic t) * deriv ψ t) := by
  let P := ν.toJordanDecomposition.posPart
  let N := ν.toJordanDecomposition.negPart
  have hp := measure_cumulative_ibp P hψ hc
  have hn := measure_cumulative_ibp N hψ hc
  have hpv : P.toSignedMeasure.Integrable ψ := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
      (hψ.continuous.integrable_of_hasCompactSupport hc (μ := P))
  have hnv : N.toSignedMeasure.Integrable ψ := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
      (hψ.continuous.integrable_of_hasCompactSupport hc (μ := N))
  have hν : P.toSignedMeasure - N.toSignedMeasure = ν :=
    ν.toSignedMeasure_toJordanDecomposition
  have heq : (fun t => ν (Iic t) * deriv ψ t) =
      (fun t => P.real (Iic t) * deriv ψ t - N.real (Iic t) * deriv ψ t) := by
    funext t
    rw [ν.apply_eq_posPart_real_sub_negPart_real measurableSet_Iic, sub_mul]
  refine ⟨hν ▸ hpv.sub_vectorMeasure hnv, ?_, ?_⟩
  · rw [heq]
    exact hp.1.sub hn.1
  · have hflip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =
        (ContinuousLinearMap.lsmul ℝ ℝ).flip := by ext; simp
    change VectorMeasure.integral ν ψ (ContinuousLinearMap.lsmul ℝ ℝ) = _
    rw [hflip]
    conv_lhs => rw [← hν]
    rw [VectorMeasure.integral_sub_vectorMeasure hpv hnv,
      VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
      heq, integral_sub hp.1 hn.1, hp.2, hn.2]
    ring

private theorem cumulative_add_const_interval_ibp {T : ℝ} (ν : SignedMeasure ℝ) (c : ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hi : tsupport ψ ⊆ Ioo 0 T) :
    ν.Integrable ψ ∧
      Integrable (fun t => (ν (Iic t) + c) * deriv ψ t) (volume.restrict (Ioo 0 T)) ∧
      (∫ᵛ t, ψ t ∂•ν) = -(∫ t in Ioo 0 T, (ν (Iic t) + c) * deriv ψ t) := by
  obtain ⟨hνψ, hprod, hibp⟩ := signed_cumulative_ibp ν hψ hc
  have hd : Integrable (deriv ψ) volume :=
    hψ.continuous_deriv_one.integrable_of_hasCompactSupport hc.deriv
  have hdz (t : ℝ) (ht : t ∉ Ioo 0 T) : deriv ψ t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => ht (hi (tsupport_deriv_subset h)))
  have hψ0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hi h).1.false)
  have hd0 : (∫ t, deriv ψ t) = 0 := by
    calc
      _ = ∫ t in Ioi 0, deriv ψ t :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
          hdz t (fun h => ht h.1)).symm
      _ = -ψ 0 := HasCompactSupport.integral_Ioi_deriv_eq hψ hc 0
      _ = 0 := by rw [hψ0, neg_zero]
  have heq : (fun t => (ν (Iic t) + c) * deriv ψ t) =
      (fun t => ν (Iic t) * deriv ψ t + c * deriv ψ t) := by funext t; ring
  refine ⟨hνψ, ?_, ?_⟩
  · rw [heq]
    exact (hprod.add (hd.const_mul c)).restrict
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => by rw [hdz t ht, mul_zero]), heq,
      integral_add hprod (hd.const_mul c), integral_const_mul, hd0, mul_zero, add_zero]
    exact hibp

private theorem interval_test_primitive {T : ℝ} (hT : 0 < T)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hi : tsupport η ⊆ Ioo 0 T) (hz : ∫ t, η t = 0) :
    ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      tsupport H ⊆ Ioo 0 T ∧ deriv H = η := by
  let K := tsupport η ∪ ({T / 2} : Set ℝ)
  have hK : IsCompact K := hc.isCompact.union isCompact_singleton
  have hKi : K ⊆ Ioo 0 T := by
    intro x hx
    rcases hx with hx | hx
    · exact hi hx
    · have : x = T / 2 := by simpa only [mem_singleton_iff] using hx
      subst x
      constructor <;> linarith
  have hKn : K.Nonempty := ⟨T / 2, Or.inr rfl⟩
  obtain ⟨a, ha⟩ := hK.exists_isLeast hKn
  obtain ⟨b, hb⟩ := hK.exists_isGreatest hKn
  let l := a / 2
  let r := (b + T) / 2
  have ha0 := (hKi ha.1).1
  have hbT := (hKi hb.1).2
  have hab := ha.2 hb.1
  have hl0 : 0 < l := by dsimp [l]; linarith
  have hrT : r < T := by dsimp [r]; linarith
  have hlr : l ≤ r := by dsimp [l, r]; linarith
  have his : tsupport η ⊆ Ioo l r := by
    intro x hx
    have hax := ha.2 (Or.inl hx)
    have hxb := hb.2 (Or.inl hx)
    constructor <;> dsimp [l, r] <;> linarith
  have hηz (x : ℝ) (hx : x ∉ Ioo l r) : η x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (his h))
  let H : ℝ → ℝ := fun t => ∫ s in l..t, η s
  have hd (t : ℝ) : HasDerivAt H (η t) t :=
    intervalIntegral.integral_hasDerivAt_right (hη.continuous.intervalIntegrable _ _)
      (hη.continuous.stronglyMeasurableAtFilter _ _) hη.continuous.continuousAt
  have hde : deriv H = η := funext (fun t => (hd t).deriv)
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, hde ▸ hη⟩
  have hleft (t : ℝ) (ht : t ≤ l) : H t = 0 := by
    refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_ge ht] at hs
    exact hηz s (fun h => h.1.not_ge hs.2)
  have hright (t : ℝ) (ht : r ≤ t) : H t = 0 := by
    dsimp [H]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hη.continuous.intervalIntegrable l r) (hη.continuous.intervalIntegrable r t)]
    have hfirst : ∫ s in l..r, η s = 0 := by
      rw [intervalIntegral.integral_of_le hlr,
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc l r) fun s hs =>
          hηz s (fun h => hs ⟨h.1, h.2.le⟩), hz]
    have hlast : ∫ s in r..t, η s = 0 := by
      refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le ht] at hs
      exact hηz s (fun h => h.2.not_ge hs.1)
    rw [hfirst, hlast, add_zero]
  have hsupp : Function.support H ⊆ Icc l r := by
    intro t ht
    exact ⟨by by_contra h; exact ht (hleft t (le_of_not_ge h)),
      by by_contra h; exact ht (hright t (le_of_not_ge h))⟩
  refine ⟨H, hHs, HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp, ?_, hde⟩
  exact (closure_minimal hsupp isClosed_Icc).trans fun t ht =>
    ⟨hl0.trans_le ht.1, ht.2.trans_lt hrT⟩

private theorem interval_ae_eq_const {T : ℝ} (hT : 0 < T) {w : ℝ → ℝ}
    (hw : Integrable w (volume.restrict (Ioo 0 T)))
    (hz : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo 0 T → (∫ t in Ioo 0 T, w t * deriv ψ t) = 0) :
    ∃ c : ℝ, w =ᵐ[volume.restrict (Ioo 0 T)] fun _ => c := by
  let b : ContDiffBump (T / 2) := ⟨T / 8, T / 4, by linarith, by linarith⟩
  let ρ : ℝ → ℝ := b.normed volume
  have hρs : ContDiff ℝ ∞ ρ := b.contDiff_normed
  have hρc : HasCompactSupport ρ := b.hasCompactSupport_normed
  have hρi : Integrable ρ volume := b.integrable_normed
  have hρone : ∫ t, ρ t = 1 := b.integral_normed
  have hρin : tsupport ρ ⊆ Ioo 0 T := by
    rw [show tsupport ρ = Metric.closedBall (T / 2) (T / 4) from b.tsupport_normed_eq]
    intro t ht
    have ht' : |t - T / 2| ≤ T / 4 := by
      simpa only [Metric.mem_closedBall, Real.dist_eq] using ht
    obtain ⟨hl, hr⟩ := abs_le.mp ht'
    constructor <;> linarith
  have hmul (g : ℝ → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) :
      Integrable (fun t => w t * g t) (volume.restrict (Ioo 0 T)) := by
    obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
    exact hw.mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hC)
  let c : ℝ := ∫ t in Ioo 0 T, w t * ρ t
  have horth : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo 0 T → (∫ t in Ioo 0 T, η t • (w t - c)) = 0 := by
    intro η hη hηc hηin
    let α : ℝ := ∫ t, η t
    let η₀ : ℝ → ℝ := fun t => η t - α * ρ t
    have hηi : Integrable η volume := hη.continuous.integrable_of_hasCompactSupport hηc
    have hs : ContDiff ℝ ∞ η₀ := hη.sub (contDiff_const.mul hρs)
    have hc : HasCompactSupport η₀ := hηc.sub hρc.mul_left
    have hi : tsupport η₀ ⊆ Ioo 0 T :=
      (tsupport_sub η (fun t => α * ρ t)).trans
        (union_subset hηin (tsupport_mul_subset_right.trans hρin))
    have hint : ∫ t, η₀ t = 0 := by
      dsimp [η₀, α]
      rw [integral_sub hηi (hρi.const_mul _), integral_const_mul, hρone,
        mul_one, sub_self]
    obtain ⟨H, hHs, hHc, hHin, hHd⟩ := interval_test_primitive hT hs hc hi hint
    have hzero := hz H (hHs.of_le (by simp)) hHc hHin
    rw [hHd] at hzero
    have hwη := hmul η hη.continuous hηc
    have hwρ := hmul ρ hρs.continuous hρc
    have hηrestrict : (∫ t in Ioo 0 T, η t) = α :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
        image_eq_zero_of_notMem_tsupport (fun h => ht (hηin h))
    have hsplit : (∫ t in Ioo 0 T, w t * η₀ t) =
        (∫ t in Ioo 0 T, w t * η t) - α * c := by
      have heq : (fun t => w t * η₀ t) =
          fun t => w t * η t - α * (w t * ρ t) := by
        funext t; dsimp [η₀]; ring
      rw [heq, integral_sub hwη (hwρ.const_mul α), integral_const_mul]
    have hres : (∫ t in Ioo 0 T, η t • (w t - c)) =
        (∫ t in Ioo 0 T, w t * η t) - α * c := by
      have heq : (fun t => η t • (w t - c)) =
          fun t => w t * η t - c * η t := by
        funext t; simp only [smul_eq_mul]; ring
      rw [heq, integral_sub hwη (hηi.restrict.const_mul c), integral_const_mul,
        hηrestrict]
      ring
    exact hres.trans (hsplit.symm.trans hzero)
  have hae := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioo
    ((hw.sub (integrable_const c)).locallyIntegrable.locallyIntegrableOn (Ioo 0 T)) horth
  refine ⟨c, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htm
  exact sub_eq_zero.mp (ht htm)

/-- On an interval, a finite signed distributional derivative is exactly the Stieltjes measure
of a normalized BV representative, whose variation is the least over all representatives. -/
theorem interval_derivative_iff_normalized {T : ℝ} (hT : 0 < T)
    (f : ℝ → ℝ) (ν : SignedMeasure ℝ) :
    (Integrable f (volume.restrict (Ioo 0 T)) ∧
      ν.variation (Ioo 0 T)ᶜ = 0 ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Ioo 0 T →
        ν.Integrable ψ ∧
        Integrable (fun t => f t * deriv ψ t) (volume.restrict (Ioo 0 T)) ∧
        (∫ᵛ t, ψ t ∂•ν) = -(∫ t in Ioo 0 T, f t * deriv ψ t)) ↔
    ∃ v : ℝ → ℝ,
      v =ᵐ[volume.restrict (Ioo 0 T)] f ∧
      ∃ hv : BoundedVariationOn v univ,
        (∀ t, ContinuousWithinAt v (Ici t) t) ∧ ContinuousAt v T ∧
        (∀ t ≤ 0, v t = v 0) ∧ (∀ t, T ≤ t → v t = v T) ∧
        ν = hv.vectorMeasure ∧
        ν.variation univ = eVariationOn v (Ioo 0 T) ∧
        ν.variation univ =
          ⨅ w : ℝ → ℝ, ⨅ (_ : w =ᵐ[volume.restrict (Ioo 0 T)] f),
            eVariationOn w (Ioo 0 T) := by
  constructor
  · rintro ⟨hf, hν, hweak⟩
    obtain ⟨hq, hqr, hqT, hql, hqR, hqm, _⟩ := supported_signed_cumulative ν hν
    have hz : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Ioo 0 T →
        (∫ t in Ioo 0 T, (f t - ν (Iic t)) * deriv ψ t) = 0 := by
      intro ψ hψ hc hi
      have hfψ := hweak ψ hψ hc hi
      have hqψ := cumulative_add_const_interval_ibp ν 0 hψ hc hi
      simp only [add_zero] at hqψ
      simp_rw [sub_mul]
      rw [integral_sub hfψ.2.1 hqψ.2.1]
      linarith [hfψ.2.2, hqψ.2.2]
    obtain ⟨c, hc⟩ := interval_ae_eq_const hT (hf.sub hq.integrable) hz
    let v := fun t => ν (Iic t) + c
    have hvf : v =ᵐ[volume.restrict (Ioo 0 T)] f := by
      filter_upwards [hc] with t ht
      dsimp [v]
      change f t - ν (Iic t) = c at ht
      linarith
    have hv : BoundedVariationOn v univ := by
      change eVariationOn v univ ≠ ⊤
      simpa only [v, eVariationOn, edist_add_right] using
        (show eVariationOn (fun t => ν (Iic t)) univ ≠ ⊤ from hq)
    have hvr : ∀ t, ContinuousWithinAt v (Ici t) t :=
      fun t => (hqr t).add continuousWithinAt_const
    have hvT : ContinuousAt v T := hqT.add continuousAt_const
    have hvl : ∀ t ≤ 0, v t = v 0 := fun t ht => congrArg (· + c) (hql t ht)
    have hvR : ∀ t, T ≤ t → v t = v T := fun t ht => congrArg (· + c) (hqR t ht)
    have hvm : hv.vectorMeasure = ν := by
      apply VectorMeasure.ext_of_Icc
      intro a b hab
      have hlim : v.leftLim a = (fun t => ν (Iic t)).leftLim a + c :=
        leftLim_eq_of_tendsto ((hq.tendsto_leftLim a).add_const c)
      calc
        hv.vectorMeasure (Icc a b) = hq.vectorMeasure (Icc a b) := by
          rw [hv.vectorMeasure_Icc hab, hq.vectorMeasure_Icc hab,
            (hvr b).rightLim_eq, (hqr b).rightLim_eq, hlim]
          dsimp [v]
          ring
        _ = ν (Icc a b) := congrArg (fun m : SignedMeasure ℝ => m (Icc a b)) hqm.symm
    have hvar : ν.variation univ = eVariationOn v (Ioo 0 T) := by
      calc
        ν.variation univ = hv.vectorMeasure.variation univ := by rw [hvm]
        _ = _ := normalized_vectorMeasure_variation hv hvr hvT hvl hvR
    refine ⟨v, hvf, hv, hvr, hvT, hvl, hvR, hvm.symm, hvar, ?_⟩
    exact hvar.trans (rightContinuous_variation_eq_iInf isOpen_Ioo (fun t _ => hvr t) hvf)
  · rintro ⟨v, hvf, hv, hvr, hvT, hvl, hvR, hν, _, _⟩
    refine ⟨hv.integrable.congr hvf, ?_, ?_⟩
    · rw [hν]
      exact normalized_vectorMeasure_supported hv hvr hvT hvl hvR
    · intro ψ hψ hc hi
      have hbot : Tendsto v atBot (𝓝 (v 0)) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
        exact (hvl t ht).symm
      have heq (t : ℝ) : ν (Iic t) + v 0 = v t := by
        rw [hν, hv.vectorMeasure_Iic, (hvr t).rightLim_eq, hbot.limUnder_eq]
        ring
      have hibp := cumulative_add_const_interval_ibp ν (v 0) hψ hc hi
      simp_rw [heq] at hibp
      have hprod : (fun t => v t * deriv ψ t) =ᵐ[volume.restrict (Ioo 0 T)]
          (fun t => f t * deriv ψ t) := hvf.mul (ae_eq_refl _)
      exact ⟨hibp.1, hibp.2.1.congr hprod,
        hibp.2.2.trans (congrArg Neg.neg (integral_congr_ae hprod))⟩

/-- Interior tests determine a signed measure supported in the open interval. -/
theorem interval_signedMeasure_eq_zero {T : ℝ} (hT : 0 < T) (ν : SignedMeasure ℝ)
    (hν : ν.variation (Ioo 0 T)ᶜ = 0)
    (htest : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo 0 T → ν.Integrable ψ ∧ (∫ᵛ t, ψ t ∂•ν) = 0) : ν = 0 := by
  have hw : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo 0 T → ν.Integrable ψ ∧
      Integrable (fun t => (0 : ℝ) * deriv ψ t) (volume.restrict (Ioo 0 T)) ∧
      (∫ᵛ t, ψ t ∂•ν) = -(∫ t in Ioo 0 T, (0 : ℝ) * deriv ψ t) := by
    intro ψ hψ hc hi
    exact ⟨(htest ψ hψ hc hi).1, by simp, by simpa using (htest ψ hψ hc hi).2⟩
  obtain ⟨v, _, hv, _, _, _, _, _, _, hmin⟩ :=
    (interval_derivative_iff_normalized hT (fun _ => 0) ν).mp
      ⟨integrable_zero _ _ _, hν, hw⟩
  apply VectorMeasure.variation_eq_zero.mp
  apply Measure.measure_univ_eq_zero.mp
  apply le_antisymm _ zero_le
  rw [hmin]
  exact iInf₂_le_of_le (fun _ => 0) (ae_eq_refl _)
    (by simp [eVariationOn.eq_zero_iff])

end AnalysisBase.BoundedVariation
