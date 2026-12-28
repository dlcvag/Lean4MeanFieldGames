/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.TorusLattice
import AnalysisBase.Sobolev.TorusW11
import AnalysisBase.Sobolev.CylinderGreen

/-!
# Level-set locality, null-preimage locality, and the Lipschitz chain rule on the torus

This module proves the remaining calculus rules for first-order Sobolev functions on the
normalized torus `𝕋ᵈ = UnitAddTorus (Fin d)` from Evans and Gariepy, *Measure Theory and Fine
Properties of Functions*, revised edition (`evansgariepy2015`), §4.2.2, Theorem 4.4 (printed
p. 153, proof on pp. 154–155):

1. `torus_gradient_eq_zero_on_level_set` (`Torus-Weak-Gradient-Zero-On-Level-Set`):
   for `u ∈ W¹,ᵖ(𝕋ᵈ)` (`1 ≤ p ≤ ∞`) and `c ∈ ℝ`, `∂ᵢu = 0` almost everywhere on `{u = c}`.
2. `torus_gradient_eq_zero_on_null_preimage` (`Torus-Weak-Gradient-Zero-On-Null-Preimage`):
   for `u ∈ W¹,ᵖ(𝕋ᵈ)` (`1 ≤ p ≤ ∞`) and any Lebesgue-null set `N ⊆ ℝ`, `∂ᵢu = 0` almost
   everywhere on `u⁻¹(N)`.
3. `torus_lipschitz_chain_rule` (`Torus-Lipschitz-Chain-Rule`):
   for `1 ≤ p ≤ ∞`, `u ∈ W¹,ᵖ(𝕋ᵈ)`, and `G : ℝ → ℝ` Lipschitz, `G ∘ u` belongs to `W¹,ᵖ(𝕋ᵈ)`
   with coordinate weak derivatives `∂ᵢ(G ∘ u) = deriv G (u) * ∂ᵢu` almost everywhere.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal ContDiff
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

open Torus (toW11 value_toW11 gradient_toW11)
open TorusLattice (memLp_bounded_mul tendsto_bounded_mul_fixed tendsto_bounded_mul)

noncomputable section

/-- Coordinate weak derivatives vanish almost everywhere on every level set `{u = c}`
(Evans–Gariepy, §4.2.2, Theorem 4.4(iv)). -/
theorem torus_gradient_eq_zero_on_level_set {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) (c : ℝ) (i : Fin d) :
    ∀ᵐ x ∂torusMeasure d, Torus.value u x = c → Torus.gradient i u x = 0 := by
  let w : Torus.W1p d 1 := toW11 u - Torus.const d 1 c
  have hw_val : Torus.value w =ᵐ[torusMeasure d] fun x => Torus.value u x - c := by
    filter_upwards [Lp.coeFn_sub (Torus.value (toW11 u)) (Torus.value (Torus.const d 1 c)),
      value_toW11 u, Torus.value_const d 1 c] with x hsub hu hc
    change (Torus.value (toW11 u) - Torus.value (Torus.const d 1 c)) x = _
    rw [hsub, Pi.sub_apply, hu, hc]
  have hw_grad : Torus.gradient i w =ᵐ[torusMeasure d] Torus.gradient i u := by
    have heq : Torus.gradient i w = Torus.gradient i (toW11 u) := by
      simp [w, map_sub, Torus.gradient_const]
    rw [heq]
    exact gradient_toW11 u i
  filter_upwards [TorusLattice.gradient_eq_zero_on_zero w i,
    hw_val, hw_grad] with x hz hv hg hxc
  rw [← hg]
  exact hz (hv.trans (sub_eq_zero.mpr hxc))

private theorem hasWeakDeriv_comp_c1_smoothPeriodic {d : ℕ}
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (φ : SmoothPeriodic d) (i : Fin d) :
    HasWeakDeriv i (fun x => F (φ.toTorus x))
      (fun x => deriv F (φ.toTorus x) * φ.derivToTorus i x) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x => F (φ x)
  have hf : ContDiff ℝ 1 f := hF.comp (φ.smooth.of_le (by simp))
  have hfp : IsPeriodic f := fun k x => congrArg F (φ.periodic k x)
  have hderiv (x : EuclideanSpace ℝ (Fin d)) :
      partialDeriv i f x = deriv F (φ x) * partialDeriv i φ x := by
    have h := ((hF.differentiable (by decide) (φ x)).hasDerivAt.comp_hasFDerivAt x
      (φ.smooth.differentiable (by decide) x).hasFDerivAt).fderiv
    exact congrArg (fun L => L (EuclideanSpace.single i 1)) h
  have hf_top : MemLp (fun x => F (φ.toTorus x)) ⊤ (torusMeasure d) :=
    continuous_comp_torusSection_memLp_top hf.continuous
  have hg_top : MemLp (fun x => deriv F (φ.toTorus x) * φ.derivToTorus i x) ⊤ (torusMeasure d) := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
        deriv F (φ x) * partialDeriv i φ x) :=
      ((hF.continuous_deriv le_rfl).comp φ.smooth.continuous).mul (φ.continuous_partialDeriv i)
    exact continuous_comp_torusSection_memLp_top hcont
  refine ⟨hf_top.integrable (by simp), hg_top.integrable (by simp), fun ψ => ?_⟩
  simp_rw [φ.toTorus_lift, φ.derivToTorus_lift, ← hderiv]
  exact CylinderGreen.periodic_cell_integration_by_parts_c1 hf (ψ.smooth.of_le (by simp)) hfp ψ.periodic i

private theorem hasWeakDeriv_comp_c1_zero {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Torus.W1p d p) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hF0 : F 0 = 0) {C : ℝ≥0} (hC : ∀ t, ‖deriv F t‖₊ ≤ C) (i : Fin d) :
    HasWeakDeriv i (fun x => F (Torus.value u x))
      (fun x => deriv F (Torus.value u x) * Torus.gradient i u x) := by
  let φ n := TorusDensity.smoothConvolution (TorusDensity.torusSmoothKernel d n) (Torus.value u)
  let U n := Torus.ofSmooth p (φ n)
  have hU : Tendsto U atTop (𝓝 u) := TorusDensity.smoothApproximation_tendsto hp u
  have hV := Torus.value.continuous.tendsto u |>.comp hU
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hV).exists_seq_tendsto_ae
  have hLip : LipschitzWith C F := lipschitzWith_of_nnnorm_deriv_le
    (hF.differentiable (by decide)) hC
  have hD : Continuous (deriv F) := hF.continuous_deriv le_rfl
  let b x := deriv F (Torus.value u x)
  let a n x := deriv F (Torus.value (U (ns n)) x)
  have hb : AEStronglyMeasurable b (torusMeasure d) :=
    hD.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (Torus.value u))
  have ha n : AEStronglyMeasurable (a n) (torusMeasure d) :=
    hD.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (Torus.value (U (ns n))))
  have hbC : ∀ᵐ x ∂torusMeasure d, ‖b x‖ ≤ (C : ℝ) :=
    Eventually.of_forall fun x => hC (Torus.value u x)
  have haC n : ∀ᵐ x ∂torusMeasure d, ‖a n x‖ ≤ (C : ℝ) :=
    Eventually.of_forall fun x => hC (Torus.value (U (ns n)) x)
  have hab : ∀ᵐ x ∂torusMeasure d, Tendsto (fun n => a n x) atTop (𝓝 (b x)) := by
    filter_upwards [hae] with x hx
    exact hD.continuousAt.tendsto.comp hx
  let v := hLip.compLp hF0 (Torus.value u)
  let g j := (memLp_bounded_mul hb hbC (Torus.gradient j u)).toLp
    (fun x => b x * Torus.gradient j u x)
  let v_n n := hLip.compLp hF0 (Torus.value (U (ns n)))
  let g_n n j := (memLp_bounded_mul (ha n) (haC n) (Torus.gradient j (U (ns n)))).toLp
    (fun x => a n x * Torus.gradient j (U (ns n)) x)
  have hmem_n (n : ℕ) : (v_n n, g_n n) ∈ Torus.weakGradientGraph d p := by
    apply (Torus.mem_weakGradientGraph_iff _).mpr
    intro j
    have hv_ae : v_n n =ᵐ[torusMeasure d] fun x => F ((φ (ns n)).toTorus x) := by
      filter_upwards [hLip.coeFn_compLp hF0 (Torus.value (U (ns n))),
        Torus.value_ofSmooth p (φ (ns n))] with x hx hv
      change v_n n x = F (Torus.value (U (ns n)) x) at hx
      change Torus.value (U (ns n)) x = (φ (ns n)).toTorus x at hv
      rw [hx, hv]
    have hg_ae : g_n n j =ᵐ[torusMeasure d]
        fun x => deriv F ((φ (ns n)).toTorus x) * (φ (ns n)).derivToTorus j x := by
      filter_upwards [MemLp.coeFn_toLp
          (memLp_bounded_mul (ha n) (haC n) (Torus.gradient j (U (ns n)))),
        Torus.value_ofSmooth p (φ (ns n)),
        Torus.gradient_ofSmooth p (φ (ns n)) j] with x hx hv hg
      change g_n n j x = a n x * Torus.gradient j (U (ns n)) x at hx
      change Torus.value (U (ns n)) x = (φ (ns n)).toTorus x at hv
      change Torus.gradient j (U (ns n)) x = (φ (ns n)).derivToTorus j x at hg
      simp only [hx, a, hv, hg]
    exact (hasWeakDeriv_congr hv_ae hg_ae).mpr
      (hasWeakDeriv_comp_c1_smoothPeriodic hF (φ (ns n)) j)
  have hvlim : Tendsto v_n atTop (𝓝 v) :=
    (hLip.continuous_compLp hF0).tendsto _ |>.comp (hV.comp hns.tendsto_atTop)
  have hglim j : Tendsto (fun n => g_n n j) atTop (𝓝 (g j)) :=
    tendsto_bounded_mul hp ha hb haC hbC hab
      ((Torus.gradient j).continuous.tendsto u |>.comp (hU.comp hns.tendsto_atTop))
  have hmem : (v, g) ∈ Torus.weakGradientGraph d p :=
    (Torus.weakGradientGraph_closed d p).mem_of_tendsto
      (hvlim.prodMk_nhds (tendsto_pi_nhds.mpr hglim)) (Eventually.of_forall hmem_n)
  have hw := (Torus.mem_weakGradientGraph_iff (v, g)).mp hmem i
  exact (hasWeakDeriv_congr (hLip.coeFn_compLp hF0 (Torus.value u))
    (MemLp.coeFn_toLp (memLp_bounded_mul hb hbC (Torus.gradient i u)))).mp hw

private theorem hasWeakDeriv_comp_c1 {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Torus.W1p d p) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {C : ℝ≥0} (hC : ∀ t, ‖deriv F t‖₊ ≤ C) (i : Fin d) :
    HasWeakDeriv i (fun x => F (Torus.value u x))
      (fun x => deriv F (Torus.value u x) * Torus.gradient i u x) := by
  let G t := F t - F 0
  have hG : ContDiff ℝ 1 G := hF.sub contDiff_const
  have hG0 : G 0 = 0 := sub_self _
  have hGD t : deriv G t = deriv F t := deriv_sub_const (F 0)
  have hGC t : ‖deriv G t‖₊ ≤ C := by rw [hGD]; exact hC t
  have hLip := lipschitzWith_of_nnnorm_deriv_le (hG.differentiable (by decide)) hGC
  have hf : MemLp (fun x => G (Torus.value u x)) p (torusMeasure d) :=
    hLip.comp_memLp hG0 (Lp.memLp (Torus.value u))
  have hb : AEStronglyMeasurable (fun x => deriv G (Torus.value u x)) (torusMeasure d) :=
    (hG.continuous_deriv le_rfl).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (Torus.value u))
  have hbC : ∀ᵐ x ∂torusMeasure d, ‖deriv G (Torus.value u x)‖ ≤ (C : ℝ) :=
    Eventually.of_forall fun x => hGC (Torus.value u x)
  let w := Torus.ofWeakGradient (fun x => G (Torus.value u x))
    (fun j x => deriv G (Torus.value u x) * Torus.gradient j u x) hf
    (fun j => memLp_bounded_mul hb hbC (Torus.gradient j u))
    (hasWeakDeriv_comp_c1_zero hp u hG hG0 hGC)
  have hwv : Torus.value w =ᵐ[torusMeasure d] fun x => G (Torus.value u x) := MemLp.coeFn_toLp hf
  have hwg : Torus.gradient i w =ᵐ[torusMeasure d]
      fun x => deriv G (Torus.value u x) * Torus.gradient i u x :=
    MemLp.coeFn_toLp (memLp_bounded_mul hb hbC (Torus.gradient i u))
  have hzv : Torus.value (w + Torus.const d p (F 0)) =ᵐ[torusMeasure d]
      fun x => F (Torus.value u x) := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (Torus.value w) (Torus.value (Torus.const d p (F 0))),
      hwv, Torus.value_const d p (F 0)] with x hs hw hc
    simp only [Pi.add_apply] at hs
    rw [hs, hw, hc]
    exact sub_add_cancel _ _
  have hzg : Torus.gradient i (w + Torus.const d p (F 0)) =ᵐ[torusMeasure d]
      fun x => deriv F (Torus.value u x) * Torus.gradient i u x := by
    rw [map_add, Torus.gradient_const, add_zero]
    simpa only [hGD] using hwg
  exact (hasWeakDeriv_congr hzv hzg).mp (Torus.hasWeakDeriv (w + Torus.const d p (F 0)) i)

private theorem hasDerivAt_primitive {ψ : ℝ → ℝ} (hψ : Continuous ψ) (t : ℝ) :
    HasDerivAt (fun s => ∫ τ in (0 : ℝ)..s, ψ τ) (ψ t) t :=
  intervalIntegral.integral_hasDerivAt_right (hψ.intervalIntegrable 0 t)
    hψ.aestronglyMeasurable.stronglyMeasurableAtFilter hψ.continuousAt

private theorem contDiff_one_primitive {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    ContDiff ℝ 1 (fun s => ∫ τ in (0 : ℝ)..s, ψ τ) := by
  have hd : ∀ t, HasDerivAt (fun s => ∫ τ in (0 : ℝ)..s, ψ τ) (ψ t) t :=
    hasDerivAt_primitive hψ
  have hderiv_eq : deriv (fun s => ∫ τ in (0 : ℝ)..s, ψ τ) = ψ :=
    funext fun t => (hd t).deriv
  exact contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, hderiv_eq.symm ▸ hψ⟩

private theorem hasWeakDeriv_primitive_continuous {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Torus.W1p d p) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {C : ℝ≥0} (hC : ∀ t, ‖ψ t‖₊ ≤ C) (i : Fin d) :
    HasWeakDeriv i (fun x => ∫ τ in (0 : ℝ)..Torus.value u x, ψ τ)
      (fun x => ψ (Torus.value u x) * Torus.gradient i u x) := by
  have hderiv_eq : deriv (fun s => ∫ τ in (0 : ℝ)..s, ψ τ) = ψ :=
    funext fun t => (hasDerivAt_primitive hψ t).deriv
  have hFC : ∀ t, ‖deriv (fun s => ∫ τ in (0 : ℝ)..s, ψ τ) t‖₊ ≤ C := by
    intro t
    rw [hderiv_eq]
    exact hC t
  simpa only [hderiv_eq] using
    hasWeakDeriv_comp_c1 hp u (contDiff_one_primitive hψ) hFC i

private theorem abs_integral_indicator_open_le {U : Set ℝ} (hU : IsOpen U)
    (hU_fin : volume U ≠ ⊤) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hψ_nonneg : ∀ t, 0 ≤ ψ t) (hψ_le : ∀ t, ψ t ≤ U.indicator (fun _ => (1 : ℝ)) t) (t : ℝ) :
    ‖∫ τ in (0 : ℝ)..t, ψ τ‖ ≤ (volume U).toReal := by
  have hind_int : Integrable (U.indicator (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const hU_fin).integrable_indicator hU.measurableSet
  have hIoc (a b : ℝ) (hab : a ≤ b) :
      0 ≤ (∫ τ in a..b, ψ τ) ∧ (∫ τ in a..b, ψ τ) ≤ (volume U).toReal := by
    rw [intervalIntegral.integral_of_le hab]
    have hψ_int : IntegrableOn ψ (Ioc a b) volume := (hψ.intervalIntegrable a b).1
    refine ⟨setIntegral_nonneg measurableSet_Ioc (fun s _ => hψ_nonneg s), ?_⟩
    calc
      (∫ τ in Ioc a b, ψ τ) ≤ ∫ τ in Ioc a b, U.indicator (fun _ => (1 : ℝ)) τ :=
        setIntegral_mono_on hψ_int hind_int.integrableOn measurableSet_Ioc
          (fun s _ => hψ_le s)
      _ ≤ ∫ τ, U.indicator (fun _ => (1 : ℝ)) τ :=
        setIntegral_le_integral hind_int
          (Eventually.of_forall fun s => indicator_nonneg (fun _ _ => zero_le_one) s)
      _ = (volume U).toReal := by
        rw [integral_indicator_const (1 : ℝ) hU.measurableSet, Measure.real,
          smul_eq_mul, mul_one]
  rcases le_total 0 t with ht | ht
  · obtain ⟨h0, hle⟩ := hIoc 0 t ht
    rwa [Real.norm_of_nonneg h0]
  · obtain ⟨h0, hle⟩ := hIoc t 0 ht
    rw [intervalIntegral.integral_symm, norm_neg, Real.norm_of_nonneg h0]
    exact hle

private theorem abs_integral_indicator_open_mul_test_le {d : ℕ}
    (u : Torus.W1p d 1) {U : Set ℝ} (hU : IsOpen U) (hU_fin : volume U ≠ ⊤)
    (i : Fin d) (φ : SmoothPeriodic d) :
    ‖∫ x, U.indicator (fun _ => (1 : ℝ)) (Torus.value u x) * Torus.gradient i u x *
        φ.toTorus x ∂torusMeasure d‖ ≤
      (volume U).toReal * ∫ x, ‖φ.derivToTorus i x‖ ∂torusMeasure d := by
  have hUc_ne : Uᶜ.Nonempty := by
    rw [nonempty_compl]
    rintro rfl
    exact hU_fin Real.volume_univ
  have hUc_closed : IsClosed Uᶜ := hU.isClosed_compl
  let ψ (n : ℕ) (t : ℝ) : ℝ := min (((n : ℝ) + 1) * Metric.infDist t Uᶜ) 1
  have hψ_cont (n : ℕ) : Continuous (ψ n) :=
    (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ)).min continuous_const
  have hψ_nonneg (n : ℕ) (t : ℝ) : 0 ≤ ψ n t :=
    le_min (mul_nonneg (by positivity) Metric.infDist_nonneg) zero_le_one
  have hψ_le_one (n : ℕ) (t : ℝ) : ψ n t ≤ 1 := min_le_right _ _
  have hψ_zero (n : ℕ) {t : ℝ} (ht : t ∉ U) : ψ n t = 0 := by
    have h0 : Metric.infDist t Uᶜ = 0 := Metric.infDist_zero_of_mem ht
    simp [ψ, h0]
  have hψ_le_ind (n : ℕ) (t : ℝ) : ψ n t ≤ U.indicator (fun _ => (1 : ℝ)) t := by
    by_cases ht : t ∈ U
    · rw [indicator_of_mem ht]
      exact hψ_le_one n t
    · rw [indicator_of_notMem ht, hψ_zero n ht]
  have hψ_norm (n : ℕ) (t : ℝ) : ‖ψ n t‖₊ ≤ (1 : ℝ≥0) := by
    change ‖ψ n t‖ ≤ (1 : ℝ)
    rw [Real.norm_of_nonneg (hψ_nonneg n t)]
    exact hψ_le_one n t
  have hψ_tendsto (t : ℝ) :
      Tendsto (fun n => ψ n t) atTop (𝓝 (U.indicator (fun _ => (1 : ℝ)) t)) := by
    by_cases ht : t ∈ U
    · rw [indicator_of_mem ht]
      have hpos : 0 < Metric.infDist t Uᶜ :=
        (hUc_closed.notMem_iff_infDist_pos hUc_ne).mp (notMem_compl_iff.mpr ht)
      have htop : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Metric.infDist t Uᶜ) atTop atTop :=
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_mul_const hpos
      apply tendsto_const_nhds.congr'
      filter_upwards [htop.eventually (eventually_ge_atTop 1)] with n hn
      exact (min_eq_right hn).symm
    · rw [indicator_of_notMem ht]
      simpa only [hψ_zero _ ht] using tendsto_const_nhds
  have hbound_n (n : ℕ) :
      ‖∫ x, ψ n (Torus.value u x) * Torus.gradient i u x * φ.toTorus x ∂torusMeasure d‖ ≤
        (volume U).toReal * ∫ x, ‖φ.derivToTorus i x‖ ∂torusMeasure d := by
    have hw := hasWeakDeriv_primitive_continuous ENNReal.one_ne_top u
      (hψ_cont n) (hψ_norm n) i
    have heq := hw.integral_eq φ
    rw [heq, norm_neg]
    have hdφ_int : Integrable (fun x => ‖φ.derivToTorus i x‖) (torusMeasure d) :=
      ((φ.derivToTorus_memLp_top i).integrable (by simp)).norm
    calc
      ‖∫ x, (∫ τ in (0 : ℝ)..Torus.value u x, ψ n τ) * φ.derivToTorus i x ∂torusMeasure d‖ ≤
          ∫ x, ‖(∫ τ in (0 : ℝ)..Torus.value u x, ψ n τ) * φ.derivToTorus i x‖ ∂torusMeasure d :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, (volume U).toReal * ‖φ.derivToTorus i x‖ ∂torusMeasure d := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hdφ_int.const_mul _) (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (abs_integral_indicator_open_le hU hU_fin (hψ_cont n) (hψ_nonneg n) (hψ_le_ind n) _)
          (norm_nonneg _)
      _ = (volume U).toReal * ∫ x, ‖φ.derivToTorus i x‖ ∂torusMeasure d :=
        integral_const_mul _ _
  have hdom : Integrable (fun x => ‖Torus.gradient i u x * φ.toTorus x‖) (torusMeasure d) :=
    (((Lp.memLp (Torus.gradient i u)).integrable le_rfl).mul_of_top_left φ.toTorus_memLp_top).norm
  have hlim : Tendsto
      (fun n => ∫ x, ψ n (Torus.value u x) * Torus.gradient i u x * φ.toTorus x ∂torusMeasure d)
      atTop
      (𝓝 (∫ x, U.indicator (fun _ => (1 : ℝ)) (Torus.value u x) *
        Torus.gradient i u x * φ.toTorus x ∂torusMeasure d)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖Torus.gradient i u x * φ.toTorus x‖) (fun n => ?_) hdom (fun n => ?_) ?_
    · exact (((hψ_cont n).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (Torus.value u))).mul
        (Lp.aestronglyMeasurable (Torus.gradient i u))).mul
        (φ.toTorus_memLp_top.aestronglyMeasurable)
    · refine Eventually.of_forall fun x => ?_
      rw [mul_assoc, norm_mul, Real.norm_of_nonneg (hψ_nonneg n _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hψ_le_one n _)
    · refine Eventually.of_forall fun x => ?_
      exact ((hψ_tendsto (Torus.value u x)).mul_const _).mul_const _
  exact le_of_tendsto (continuous_norm.tendsto _ |>.comp hlim) (Eventually.of_forall hbound_n)

/-- Coordinate weak derivatives vanish almost everywhere on the preimage of any Lebesgue-null
set `N ⊆ ℝ` (adapted from Evans–Gariepy, §4.2.2, Theorem 4.4). -/
theorem torus_gradient_eq_zero_on_null_preimage {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) {N : Set ℝ} (hN : volume N = 0) (i : Fin d) :
    ∀ᵐ x ∂torusMeasure d, Torus.value u x ∈ N → Torus.gradient i u x = 0 := by
  let u₁ : Torus.W1p d 1 := toW11 u
  have hex (k : ℕ) : ∃ U : Set ℝ, N ⊆ U ∧ IsOpen U ∧ volume U < ((k : ℝ≥0∞) + 1)⁻¹ := by
    have hpos : (0 : ℝ≥0∞) < ((k : ℝ≥0∞) + 1)⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)
    rcases N.exists_isOpen_lt_of_lt (((k : ℝ≥0∞) + 1)⁻¹) (hN.symm ▸ hpos) with
      ⟨U, hNU, hUo, hU⟩
    exact ⟨U, hNU, hUo, hU⟩
  choose U hNU hUo hU using hex
  let V (m : ℕ) : Set ℝ := ⋂ k ∈ Finset.range (m + 1), U k
  let G : Set ℝ := ⋂ k : ℕ, U k
  have hV_open (m : ℕ) : IsOpen (V m) :=
    isOpen_biInter_finset fun k _ => hUo k
  have hV_sub_U (m : ℕ) : V m ⊆ U m :=
    biInter_subset_of_mem (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hV_vol (m : ℕ) : volume (V m) < ((m : ℝ≥0∞) + 1)⁻¹ :=
    (measure_mono (hV_sub_U m)).trans_lt (hU m)
  have hV_fin (m : ℕ) : volume (V m) ≠ ⊤ := (hV_vol m).ne_top
  have hG_meas : MeasurableSet G := MeasurableSet.iInter fun k => (hUo k).measurableSet
  have hNG : N ⊆ G := subset_iInter hNU
  have hV_tendsto (t : ℝ) :
      Tendsto (fun m => (V m).indicator (fun _ => (1 : ℝ)) t) atTop
        (𝓝 (G.indicator (fun _ => (1 : ℝ)) t)) := by
    by_cases ht : t ∈ G
    · rw [indicator_of_mem ht]
      apply tendsto_const_nhds.congr'
      refine Eventually.of_forall fun m => ?_
      have htV : t ∈ V m := mem_iInter₂.mpr fun k _ => mem_iInter.mp ht k
      exact (indicator_of_mem htV (fun _ => (1 : ℝ))).symm
    · rw [indicator_of_notMem ht]
      obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, t ∉ U k₀ := by
        simpa only [G, mem_iInter, not_forall] using ht
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k₀] with m hm
      have htV : t ∉ V m := fun h =>
        hk₀ (mem_iInter₂.mp h k₀ (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
      exact (indicator_of_notMem htV (fun _ => (1 : ℝ))).symm
  have hG_ind_meas : AEStronglyMeasurable
      (fun x => G.indicator (fun _ => (1 : ℝ)) (Torus.value u₁ x)) (torusMeasure d) :=
    ((measurable_const.indicator hG_meas).comp
      (Lp.stronglyMeasurable (Torus.value u₁)).measurable).aestronglyMeasurable
  have hG_int : Integrable
      (fun x => G.indicator (fun _ => (1 : ℝ)) (Torus.value u₁ x) * Torus.gradient i u₁ x)
      (torusMeasure d) := by
    have hmem : MemLp
        (fun x => G.indicator (fun _ => (1 : ℝ)) (Torus.value u₁ x) * Torus.gradient i u₁ x)
        1 (torusMeasure d) :=
      memLp_bounded_mul (C := 1) hG_ind_meas (Eventually.of_forall fun x => by
        by_cases hx : Torus.value u₁ x ∈ G <;> simp [hx]) (Torus.gradient i u₁)
    exact hmem.integrable le_rfl
  have hw_zero : HasWeakDeriv i (0 : UnitAddTorus (Fin d) → ℝ)
      (fun x => G.indicator (fun _ => (1 : ℝ)) (Torus.value u₁ x) * Torus.gradient i u₁ x) := by
    apply Torus.hasWeakDeriv_of_integral_eq (integrable_zero _ _ _) hG_int
    intro φ
    simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero]
    have hV_ind_meas (m : ℕ) : AEStronglyMeasurable
        (fun x => (V m).indicator (fun _ => (1 : ℝ)) (Torus.value u₁ x)) (torusMeasure d) :=
      ((measurable_const.indicator (hV_open m).measurableSet).comp
        (Lp.stronglyMeasurable (Torus.value u₁)).measurable).aestronglyMeasurable
    have hdom : Integrable (fun x => ‖Torus.gradient i u₁ x * φ.toTorus x‖) (torusMeasure d) :=
      (((Lp.memLp (Torus.gradient i u₁)).integrable le_rfl).mul_of_top_left
        φ.toTorus_memLp_top).norm
    have hlim : Tendsto
        (fun m => ∫ x, (V m).indicator (fun _ => (1 : ℝ)) (Torus.value u₁ x) *
          Torus.gradient i u₁ x * φ.toTorus x ∂torusMeasure d)
        atTop
        (𝓝 (∫ x, G.indicator (fun _ => (1 : ℝ)) (Torus.value u₁ x) *
          Torus.gradient i u₁ x * φ.toTorus x ∂torusMeasure d)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x => ‖Torus.gradient i u₁ x * φ.toTorus x‖) (fun m => ?_) hdom (fun m => ?_) ?_
      · exact ((hV_ind_meas m).mul (Lp.aestronglyMeasurable (Torus.gradient i u₁))).mul
          φ.toTorus_memLp_top.aestronglyMeasurable
      · refine Eventually.of_forall fun x => ?_
        rw [mul_assoc, norm_mul]
        have hle : ‖(V m).indicator (fun _ => (1 : ℝ)) (Torus.value u₁ x)‖ ≤ 1 := by
          by_cases hx : Torus.value u₁ x ∈ V m <;> simp [hx]
        exact mul_le_of_le_one_left (norm_nonneg _) hle
      · refine Eventually.of_forall fun x => ?_
        exact ((hV_tendsto (Torus.value u₁ x)).mul_const _).mul_const _
    let M : ℝ := ∫ x, ‖φ.derivToTorus i x‖ ∂torusMeasure d
    have hbound (m : ℕ) :
        ‖∫ x, (V m).indicator (fun _ => (1 : ℝ)) (Torus.value u₁ x) *
            Torus.gradient i u₁ x * φ.toTorus x ∂torusMeasure d‖ ≤
          (((m : ℝ) + 1)⁻¹) * M := by
      refine (abs_integral_indicator_open_mul_test_le u₁ (hV_open m) (hV_fin m) i φ).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => norm_nonneg _)
      have hle := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (by simp)) (hV_vol m).le
      simpa [ENNReal.toReal_inv, ENNReal.toReal_add, ENNReal.natCast_ne_top] using hle
    have hzero : Tendsto
        (fun m => ∫ x, (V m).indicator (fun _ => (1 : ℝ)) (Torus.value u₁ x) *
          Torus.gradient i u₁ x * φ.toTorus x ∂torusMeasure d)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hM : Tendsto (fun m : ℕ => (((m : ℝ) + 1)⁻¹) * M) atTop (𝓝 0) := by
        simpa [one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const M
      exact squeeze_zero (fun _ => norm_nonneg _) hbound hM
    exact tendsto_nhds_unique hlim hzero
  have hae_zero :
      (fun x => G.indicator (fun _ => (1 : ℝ)) (Torus.value u₁ x) *
        Torus.gradient i u₁ x) =ᵐ[torusMeasure d] (0 : UnitAddTorus (Fin d) → ℝ) :=
    hw_zero.unique (hasWeakDeriv_zero i)
  filter_upwards [hae_zero, value_toW11 u, gradient_toW11 u i] with x hz hv hg hxN
  change G.indicator (fun _ => (1 : ℝ)) (Torus.value u₁ x) * Torus.gradient i u₁ x = 0 at hz
  have hxG : Torus.value u₁ x ∈ G := by
    rw [hv]
    exact hNG hxN
  rw [indicator_of_mem hxG, one_mul, hg] at hz
  exact hz

private theorem tendsto_steklov_diff {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (f (x + ((n : ℝ) + 1)⁻¹) - f x))
      atTop (𝓝 f') := by
  have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Eventually.of_forall fun n => inv_ne_zero (by positivity))
  have hcomp := h.tendsto_slope_zero.comp h0
  simpa only [Function.comp_def, inv_inv, smul_eq_mul] using hcomp

private def steklovApprox (G : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ((n : ℝ) + 1) *
    ((∫ τ in (0 : ℝ)..(t + ((n : ℝ) + 1)⁻¹), G τ) - ∫ τ in (0 : ℝ)..t, G τ)

private theorem hasDerivAt_steklovApprox {G : ℝ → ℝ} (hG : Continuous G) (n : ℕ) (t : ℝ) :
    HasDerivAt (steklovApprox G n)
      (((n : ℝ) + 1) * (G (t + ((n : ℝ) + 1)⁻¹) - G t)) t := by
  have h1 : HasDerivAt (fun s => ∫ τ in (0 : ℝ)..(s + ((n : ℝ) + 1)⁻¹), G τ)
      (G (t + ((n : ℝ) + 1)⁻¹)) t := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hasDerivAt_primitive hG (t + ((n : ℝ) + 1)⁻¹)).comp t
        ((hasDerivAt_id t).add_const (((n : ℝ) + 1)⁻¹))
  have h2 : HasDerivAt (fun s => ∫ τ in (0 : ℝ)..s, G τ) (G t) t :=
    hasDerivAt_primitive hG t
  exact (h1.sub h2).const_mul ((n : ℝ) + 1)

private theorem deriv_steklovApprox {G : ℝ → ℝ} (hG : Continuous G) (n : ℕ) (t : ℝ) :
    deriv (steklovApprox G n) t = ((n : ℝ) + 1) * (G (t + ((n : ℝ) + 1)⁻¹) - G t) :=
  (hasDerivAt_steklovApprox hG n t).deriv

private theorem contDiff_one_steklovApprox {G : ℝ → ℝ} (hG : Continuous G) (n : ℕ) :
    ContDiff ℝ 1 (steklovApprox G n) := by
  have hderiv_eq : deriv (steklovApprox G n) =
      fun t => ((n : ℝ) + 1) * (G (t + ((n : ℝ) + 1)⁻¹) - G t) :=
    funext (deriv_steklovApprox hG n)
  refine contDiff_one_iff_deriv.mpr
    ⟨fun t => (hasDerivAt_steklovApprox hG n t).differentiableAt, ?_⟩
  rw [hderiv_eq]
  exact continuous_const.mul ((hG.comp (continuous_id.add continuous_const)).sub hG)

private theorem nnnorm_deriv_steklovApprox_le {G : ℝ → ℝ} {K : ℝ≥0}
    (hG : LipschitzWith K G) (n : ℕ) (t : ℝ) :
    ‖deriv (steklovApprox G n) t‖₊ ≤ K := by
  change ‖deriv (steklovApprox G n) t‖ ≤ (K : ℝ)
  rw [deriv_steklovApprox hG.continuous n t, norm_mul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdist : ‖G (t + ((n : ℝ) + 1)⁻¹) - G t‖ ≤ (K : ℝ) * ((n : ℝ) + 1)⁻¹ := by
    have h := hG.norm_sub_le (t + ((n : ℝ) + 1)⁻¹) t
    rwa [add_sub_cancel_left, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at h
  calc
    ((n : ℝ) + 1) * ‖G (t + ((n : ℝ) + 1)⁻¹) - G t‖ ≤
        ((n : ℝ) + 1) * ((K : ℝ) * ((n : ℝ) + 1)⁻¹) :=
      mul_le_mul_of_nonneg_left hdist hpos.le
    _ = (K : ℝ) := by
      have hne : ((n : ℝ) + 1) ≠ 0 := hpos.ne'
      field_simp [hne]

private theorem tendsto_steklovApprox {G : ℝ → ℝ} (hG : Continuous G) (t : ℝ) :
    Tendsto (fun n => steklovApprox G n t) atTop (𝓝 (G t)) :=
  tendsto_steklov_diff (hasDerivAt_primitive hG t)

private theorem tendsto_deriv_steklovApprox {G : ℝ → ℝ} (hG : Continuous G)
    {t : ℝ} (ht : DifferentiableAt ℝ G t) :
    Tendsto (fun n => deriv (steklovApprox G n) t) atTop (𝓝 (deriv G t)) := by
  simp_rw [deriv_steklovApprox hG _ t]
  exact tendsto_steklov_diff ht.hasDerivAt

private theorem hasWeakDeriv_comp_lipschitz_zero_finite {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Torus.W1p d p) {G : ℝ → ℝ} {K : ℝ≥0}
    (hG : LipschitzWith K G) (hG0 : G 0 = 0) (i : Fin d) :
    HasWeakDeriv i (fun x => G (Torus.value u x))
      (fun x => deriv G (Torus.value u x) * Torus.gradient i u x) := by
  let F (n : ℕ) (t : ℝ) : ℝ := steklovApprox G n t - steklovApprox G n 0
  have hF_c1 (n : ℕ) : ContDiff ℝ 1 (F n) :=
    (contDiff_one_steklovApprox hG.continuous n).sub contDiff_const
  have hF0 (n : ℕ) : F n 0 = 0 := sub_self _
  have hF_deriv (n : ℕ) (t : ℝ) : deriv (F n) t = deriv (steklovApprox G n) t :=
    deriv_sub_const _
  have hF_bound (n : ℕ) (t : ℝ) : ‖deriv (F n) t‖₊ ≤ K := by
    rw [hF_deriv]
    exact nnnorm_deriv_steklovApprox_le hG n t
  have hF_lip (n : ℕ) : LipschitzWith K (F n) :=
    lipschitzWith_of_nnnorm_deriv_le ((hF_c1 n).differentiable (by decide)) (hF_bound n)
  have hF_tendsto (t : ℝ) : Tendsto (fun n => F n t) atTop (𝓝 (G t)) := by
    simpa only [F, hG0, sub_zero] using
      (tendsto_steklovApprox hG.continuous t).sub (tendsto_steklovApprox hG.continuous 0)
  let a (n : ℕ) (x : UnitAddTorus (Fin d)) : ℝ := deriv (F n) (Torus.value u x)
  let b (x : UnitAddTorus (Fin d)) : ℝ := deriv G (Torus.value u x)
  have ha (n : ℕ) : AEStronglyMeasurable (a n) (torusMeasure d) :=
    ((hF_c1 n).continuous_deriv le_rfl).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (Torus.value u))
  have hb : AEStronglyMeasurable b (torusMeasure d) :=
    ((measurable_deriv G).comp
      (Lp.stronglyMeasurable (Torus.value u)).measurable).aestronglyMeasurable
  have haC (n : ℕ) : ∀ᵐ x ∂torusMeasure d, ‖a n x‖ ≤ (K : ℝ) :=
    Eventually.of_forall fun x => hF_bound n (Torus.value u x)
  have hbC : ∀ᵐ x ∂torusMeasure d, ‖b x‖ ≤ (K : ℝ) :=
    Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hG
  have hN : volume {t : ℝ | ¬DifferentiableAt ℝ G t} = 0 :=
    mem_ae_iff.mp hG.ae_differentiableAt_real
  have hgrad_tendsto : ∀ᵐ x ∂torusMeasure d, ∀ j : Fin d,
      Tendsto (fun n => a n x * Torus.gradient j u x) atTop
        (𝓝 (b x * Torus.gradient j u x)) := by
    have hnull : ∀ j : Fin d, ∀ᵐ x ∂torusMeasure d,
        Torus.value u x ∈ {t : ℝ | ¬DifferentiableAt ℝ G t} → Torus.gradient j u x = 0 :=
      fun j => torus_gradient_eq_zero_on_null_preimage u hN j
    filter_upwards [ae_all_iff.mpr hnull] with x hx j
    by_cases hdiff : DifferentiableAt ℝ G (Torus.value u x)
    · have hlim : Tendsto (fun n => a n x) atTop (𝓝 (b x)) := by
        simp only [a, b, hF_deriv]
        exact tendsto_deriv_steklovApprox hG.continuous hdiff
      exact hlim.mul_const (Torus.gradient j u x)
    · have hj0 : Torus.gradient j u x = 0 := hx j hdiff
      simp [hj0]
  have hFn_memLp (n : ℕ) : MemLp (fun x => F n (Torus.value u x)) p (torusMeasure d) :=
    (hF_lip n).comp_memLp (hF0 n) (Lp.memLp (Torus.value u))
  have hG_memLp : MemLp (fun x => G (Torus.value u x)) p (torusMeasure d) :=
    hG.comp_memLp hG0 (Lp.memLp (Torus.value u))
  let v := hG_memLp.toLp (fun x => G (Torus.value u x))
  let g j := (memLp_bounded_mul hb hbC (Torus.gradient j u)).toLp
    (fun x => b x * Torus.gradient j u x)
  let U (n : ℕ) : Torus.Ambient d p :=
    ((hFn_memLp n).toLp (fun x => F n (Torus.value u x)),
      fun j => (memLp_bounded_mul (ha n) (haC n) (Torus.gradient j u)).toLp
        (fun x => a n x * Torus.gradient j u x))
  have hU_mem (n : ℕ) : U n ∈ Torus.weakGradientGraph d p := by
    apply (Torus.mem_weakGradientGraph_iff _).mpr
    intro j
    apply (hasWeakDeriv_congr (MemLp.coeFn_toLp (hFn_memLp n))
      (MemLp.coeFn_toLp (memLp_bounded_mul (ha n) (haC n) (Torus.gradient j u)))).mpr
    exact hasWeakDeriv_comp_c1_zero hp u (hF_c1 n) (hF0 n) (hF_bound n) j
  have hvlim : Tendsto (fun n => (U n).1) atTop (𝓝 v) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hFn_memLp _ hG_memLp).mpr
    apply tendsto_Lp_finite_of_tendsto_ae (Fact.out : 1 ≤ p) hp
      (fun n => (hFn_memLp n).aestronglyMeasurable) hG_memLp
    · apply (unifIntegrable_const (Fact.out : 1 ≤ p) hp
        ((Lp.memLp (Torus.value u)).const_mul (K : ℝ))).ae_mono
        (fun n => (hFn_memLp n).aestronglyMeasurable)
      intro n
      refine Eventually.of_forall fun x => ?_
      simp only [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      have hlip0 := (hF_lip n).norm_sub_le (Torus.value u x) 0
      simpa only [hF0 n, sub_zero, Pi.mul_apply, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (NNReal.coe_nonneg K)] using hlip0
    · exact Eventually.of_forall fun x => hF_tendsto (Torus.value u x)
  have hglim (j : Fin d) : Tendsto (fun n => (U n).2 j) atTop (𝓝 (g j)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
      (fun n => memLp_bounded_mul (ha n) (haC n) (Torus.gradient j u)) _
      (memLp_bounded_mul hb hbC (Torus.gradient j u))).mpr
    apply tendsto_Lp_finite_of_tendsto_ae (Fact.out : 1 ≤ p) hp
      (fun n => (ha n).mul (Lp.aestronglyMeasurable (Torus.gradient j u)))
      (memLp_bounded_mul hb hbC (Torus.gradient j u))
    · apply (unifIntegrable_const (Fact.out : 1 ≤ p) hp
        ((Lp.memLp (Torus.gradient j u)).const_mul (K : ℝ))).ae_mono
        (fun n => (ha n).mul (Lp.aestronglyMeasurable (Torus.gradient j u)))
      intro n
      filter_upwards [haC n] with x hx
      simp only [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      simp only [Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hx.trans (le_abs_self (K : ℝ))) (norm_nonneg _)
    · filter_upwards [hgrad_tendsto] with x hx
      exact hx j
  have hmem : (v, g) ∈ Torus.weakGradientGraph d p :=
    (Torus.weakGradientGraph_closed d p).mem_of_tendsto
      (hvlim.prodMk_nhds (tendsto_pi_nhds.mpr hglim)) (Eventually.of_forall hU_mem)
  have hw := (Torus.mem_weakGradientGraph_iff (v, g)).mp hmem i
  exact (hasWeakDeriv_congr (MemLp.coeFn_toLp hG_memLp)
    (MemLp.coeFn_toLp (memLp_bounded_mul hb hbC (Torus.gradient i u)))).mp hw

/-- The Lipschitz chain rule for `G` vanishing at zero, for every `1 ≤ p ≤ ∞`: the torus has
finite measure, so `u` lies in `W¹,¹(𝕋ᵈ)`, and the weak derivative identity transfers from the
`p = 1` case. -/
private theorem hasWeakDeriv_comp_lipschitz_zero {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) {G : ℝ → ℝ} {K : ℝ≥0}
    (hG : LipschitzWith K G) (hG0 : G 0 = 0) (i : Fin d) :
    HasWeakDeriv i (fun x => G (Torus.value u x))
      (fun x => deriv G (Torus.value u x) * Torus.gradient i u x) := by
  have hw := hasWeakDeriv_comp_lipschitz_zero_finite ENNReal.one_ne_top (toW11 u) hG hG0 i
  have hv : (fun x => G (Torus.value (toW11 u) x)) =ᵐ[torusMeasure d]
      fun x => G (Torus.value u x) := by
    filter_upwards [value_toW11 u] with x hx
    rw [hx]
  have hg : (fun x => deriv G (Torus.value (toW11 u) x) * Torus.gradient i (toW11 u) x)
      =ᵐ[torusMeasure d] fun x => deriv G (Torus.value u x) * Torus.gradient i u x := by
    filter_upwards [value_toW11 u, gradient_toW11 u i] with x hvu hgu
    rw [hvu, hgu]
  exact (hasWeakDeriv_congr hv hg).mp hw

/-- The weak chain rule for Lipschitz scalar functions on the torus, for every `1 ≤ p ≤ ∞`. -/
theorem hasWeakDeriv_comp_lipschitz {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) {G : ℝ → ℝ} {K : ℝ≥0}
    (hG : LipschitzWith K G) (i : Fin d) :
    HasWeakDeriv i (fun x => G (Torus.value u x))
      (fun x => deriv G (Torus.value u x) * Torus.gradient i u x) := by
  let G₀ t := G t - G 0
  have hG₀ : LipschitzWith K G₀ := by
    simpa only [add_zero] using hG.sub (LipschitzWith.const (G 0))
  have hG₀_zero : G₀ 0 = 0 := sub_self _
  have hGD (t : ℝ) : deriv G₀ t = deriv G t := deriv_sub_const (G 0)
  have hf : MemLp (fun x => G₀ (Torus.value u x)) p (torusMeasure d) :=
    hG₀.comp_memLp hG₀_zero (Lp.memLp (Torus.value u))
  have hb : AEStronglyMeasurable (fun x => deriv G₀ (Torus.value u x)) (torusMeasure d) :=
    ((measurable_deriv G₀).comp
      (Lp.stronglyMeasurable (Torus.value u)).measurable).aestronglyMeasurable
  have hbC : ∀ᵐ x ∂torusMeasure d, ‖deriv G₀ (Torus.value u x)‖ ≤ (K : ℝ) :=
    Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hG₀
  let w := Torus.ofWeakGradient (fun x => G₀ (Torus.value u x))
    (fun j x => deriv G₀ (Torus.value u x) * Torus.gradient j u x) hf
    (fun j => memLp_bounded_mul hb hbC (Torus.gradient j u))
    (hasWeakDeriv_comp_lipschitz_zero u hG₀ hG₀_zero)
  have hwv : Torus.value w =ᵐ[torusMeasure d] fun x => G₀ (Torus.value u x) :=
    MemLp.coeFn_toLp hf
  have hwg : Torus.gradient i w =ᵐ[torusMeasure d]
      fun x => deriv G₀ (Torus.value u x) * Torus.gradient i u x :=
    MemLp.coeFn_toLp (memLp_bounded_mul hb hbC (Torus.gradient i u))
  have hzv : Torus.value (w + Torus.const d p (G 0)) =ᵐ[torusMeasure d]
      fun x => G (Torus.value u x) := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (Torus.value w) (Torus.value (Torus.const d p (G 0))),
      hwv, Torus.value_const d p (G 0)] with x hs hw hc
    simp only [Pi.add_apply] at hs
    rw [hs, hw, hc]
    exact sub_add_cancel _ _
  have hzg : Torus.gradient i (w + Torus.const d p (G 0)) =ᵐ[torusMeasure d]
      fun x => deriv G (Torus.value u x) * Torus.gradient i u x := by
    rw [map_add, Torus.gradient_const, add_zero]
    simpa only [hGD] using hwg
  exact (hasWeakDeriv_congr hzv hzg).mp (Torus.hasWeakDeriv (w + Torus.const d p (G 0)) i)

private theorem memLp_comp_lipschitz {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) {G : ℝ → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G) :
    MemLp (fun x => G (Torus.value u x)) p (torusMeasure d) := by
  have hG₀ : LipschitzWith K (fun t => G t - G 0) := by
    simpa only [add_zero] using hG.sub (LipschitzWith.const (G 0))
  have h := (hG₀.comp_memLp (sub_self _) (Lp.memLp (Torus.value u))).add (memLp_const (G 0))
  convert h using 1
  ext x
  exact (sub_add_cancel _ _).symm

private theorem memLp_comp_lipschitz_gradient {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) {G : ℝ → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G) (i : Fin d) :
    MemLp (fun x => deriv G (Torus.value u x) * Torus.gradient i u x) p (torusMeasure d) :=
  memLp_bounded_mul
    (((measurable_deriv G).comp
      (Lp.stronglyMeasurable (Torus.value u)).measurable).aestronglyMeasurable)
    (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hG)
    (Torus.gradient i u)

/-- Compose a Sobolev element on the torus with any Lipschitz scalar function. -/
def compLipschitz {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) {G : ℝ → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G) :
    Torus.W1p d p :=
  Torus.ofWeakGradient (fun x => G (Torus.value u x))
    (fun i x => deriv G (Torus.value u x) * Torus.gradient i u x)
    (memLp_comp_lipschitz u hG) (memLp_comp_lipschitz_gradient u hG)
    (hasWeakDeriv_comp_lipschitz u hG)

/-- Lipschitz Sobolev composition has the pointwise representative `G ∘ u` almost everywhere. -/
theorem value_compLipschitz {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) {G : ℝ → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G) :
    Torus.value (compLipschitz u hG) =ᵐ[torusMeasure d] fun x => G (Torus.value u x) :=
  MemLp.coeFn_toLp (memLp_comp_lipschitz u hG)

/-- Lipschitz Sobolev composition satisfies the coordinate chain rule almost everywhere. -/
theorem gradient_compLipschitz {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) {G : ℝ → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G)
    (i : Fin d) :
    Torus.gradient i (compLipschitz u hG) =ᵐ[torusMeasure d]
      fun x => deriv G (Torus.value u x) * Torus.gradient i u x :=
  MemLp.coeFn_toLp (memLp_comp_lipschitz_gradient u hG i)

/-- Lipschitz chain rule in `W¹,ᵖ(𝕋ᵈ)` (`1 ≤ p ≤ ∞`), adapted from Evans–Gariepy, §4.2.2,
Theorem 4.4(ii): for `u ∈ W¹,ᵖ(𝕋ᵈ)` and `G : ℝ → ℝ` Lipschitz, `G ∘ u` belongs to `W¹,ᵖ(𝕋ᵈ)`
with coordinate weak derivatives `∂ᵢ(G ∘ u) = deriv G (u) * ∂ᵢu` almost everywhere. -/
theorem torus_lipschitz_chain_rule {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) {G : ℝ → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G) :
    ∃ v : Torus.W1p d p,
      (Torus.value v =ᵐ[torusMeasure d] fun x => G (Torus.value u x)) ∧
        ∀ i : Fin d,
          Torus.gradient i v =ᵐ[torusMeasure d]
            fun x => deriv G (Torus.value u x) * Torus.gradient i u x :=
  ⟨compLipschitz u hG, value_compLipschitz u hG, gradient_compLipschitz u hG⟩

end

end AnalysisBase.Sobolev
