/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.HalfMollifierAe
import AnalysisBase.BoundedVariation.HalfKernelLebesgueCylinder

/-!
# Weighted limsup for half mollifications (`mh-limsup`)

The proof of `eq:mh-limsup` in `main.tex` 2436-2455: for `h` with `h⁺ ∈ L^{β'}` and `h⁻ ∈ L¹`
(extended by `0` outside `(0,T) × 𝕋ᵈ`), and a weight `m ∈ L^β`, `m ≥ 0`,
`limsup ∫ m (K_n * h) ≤ ∫ m h`. In Lean's integral (which is `0` for a non-integrable function)
the statement is: if `∫ m (K_n * h)` is bounded below along `n`, then `m h` is integrable and
`∫ m (K_n * h) ≤ ∫ m h + ε` eventually.

* `tendsto_integral_mul_of_Lp`: `L^q` convergence against a weight in `L^p` (Hölder);
* `integrable_le_of_fatou`: Fatou's lemma, with the integrability of the limit;
* `limsup_integral_mul_halfMollify`: the statement above.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Domains.PeriodicYoung
open scoped ENNReal ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

section Generic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Hölder**: if `g_n → g₀` in `L^q` and `m ∈ L^p` with `p, q` conjugate, then
`∫ m g_n → ∫ m g₀`. -/
theorem tendsto_integral_mul_of_Lp {p q : ℝ≥0∞} [p.HolderConjugate q] {m : X → ℝ}
    (hm : MemLp m p μ) {g : ℕ → X → ℝ} {g₀ : X → ℝ} (hg : ∀ n, MemLp (g n) q μ)
    (hg₀ : MemLp g₀ q μ)
    (hlim : Tendsto (fun n => eLpNorm (g n - g₀) q μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, m x * g n x ∂μ) atTop (𝓝 (∫ x, m x * g₀ x ∂μ)) := by
  have hint : ∀ n, Integrable (fun x => m x * g n x) μ := fun n => hm.integrable_mul (hg n)
  have hint₀ : Integrable (fun x => m x * g₀ x) μ := hm.integrable_mul hg₀
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hb : ∀ n, ‖(∫ x, m x * g n x ∂μ) - ∫ x, m x * g₀ x ∂μ‖ ≤
      (eLpNorm m p μ * eLpNorm (g n - g₀) q μ).toReal := by
    intro n
    rw [← integral_sub (hint n) hint₀]
    have h1 : ∀ x, m x * g n x - m x * g₀ x = (m • (g n - g₀)) x := fun x => by
      simp [mul_sub]
    simp_rw [h1]
    have hmem : MemLp (m • (g n - g₀)) 1 μ := (hm.smul (p := p) (q := q) (r := 1) ((hg n).sub hg₀))
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [integral_norm_eq_lintegral_enorm hmem.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_enorm hmem.aestronglyMeasurable]
    refine ENNReal.toReal_mono ?_ ?_
    · exact ENNReal.mul_ne_top hm.eLpNorm_ne_top ((hg n).sub hg₀).eLpNorm_ne_top
    · exact eLpNorm_smul_le_mul_eLpNorm hm.aestronglyMeasurable
        ((hg n).sub hg₀).aestronglyMeasurable
  refine squeeze_zero (fun n => norm_nonneg _) hb ?_
  have := ENNReal.Tendsto.const_mul hlim (Or.inr hm.eLpNorm_ne_top)
  rw [mul_zero] at this
  have h2 := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp this
  simpa only [Function.comp_def, ENNReal.toReal_zero, mul_zero] using h2

/-- **Fatou's lemma with integrability of the limit**: nonnegative integrable `f_n → F` almost
everywhere with `∫ f_n ≤ B` frequently give `F` integrable and `∫ F ≤ B`. -/
theorem integrable_le_of_fatou {f : ℕ → X → ℝ} {F : X → ℝ} (hfi : ∀ n, Integrable (f n) μ)
    (hf0 : ∀ n, 0 ≤ᵐ[μ] f n) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    {B : ℝ} (hB : ∃ᶠ n in atTop, ∫ x, f n x ∂μ ≤ B) :
    Integrable F μ ∧ ∫ x, F x ∂μ ≤ B := by
  have hF0 : 0 ≤ᵐ[μ] F := by
    filter_upwards [hlim, ae_all_iff.2 hf0] with x hx hx0
    exact ge_of_tendsto' hx fun n => hx0 n
  have hFm : AEStronglyMeasurable F μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hfi n).aestronglyMeasurable) hlim
  have hB0 : 0 ≤ B := by
    obtain ⟨n, hn⟩ := hB.exists
    exact (integral_nonneg_of_ae (hf0 n)).trans hn
  have hlint : ∫⁻ x, ENNReal.ofReal (F x) ∂μ ≤ ENNReal.ofReal B := by
    calc ∫⁻ x, ENNReal.ofReal (F x) ∂μ
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal (f n x)) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with x hx
          exact (Tendsto.liminf_eq ((ENNReal.continuous_ofReal.tendsto _).comp hx)).symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop :=
          lintegral_liminf_le' fun n => (hfi n).aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal B := by
          refine liminf_le_of_frequently_le' (hB.mono fun n hn => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hfi n) (hf0 n)]
          exact ENNReal.ofReal_le_ofReal hn
  refine ⟨⟨hFm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hF0]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hF0 hFm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq (ENNReal.toReal_ofReal hB0)

end Generic

section Mollify

variable {d : ℕ}

/-- The integrand of the half mollification is integrable when the lift is locally integrable
and the kernel is continuous with compact support. -/
theorem integrable_halfMollify_integrand {k : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : Continuous k) (hkc : HasCompactSupport k) {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : LocallyIntegrable (periodicLift f) volume) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v => periodicLift f (z + v) * k v) volume := by
  have h := (hkc.comp_homeomorph (Homeomorph.neg _)).convolutionExists_right
    (ContinuousLinearMap.lsmul ℝ ℝ) hf (hk.comp continuous_neg) z
  have h2 : Integrable (fun t => periodicLift f t * k (-(z - t))) volume := by
    simpa [ConvolutionExistsAt] using h
  have h3 := h2.comp_add_left z
  refine h3.congr (Eventually.of_forall fun v => ?_)
  simp only [show -(z - (z + v)) = v by abel]

/-- Linearity of the half mollification for locally integrable lifts. -/
theorem halfMollify_sub {k : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hk : Continuous k)
    (hkc : HasCompactSupport k) {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : LocallyIntegrable (periodicLift f) volume)
    (hg : LocallyIntegrable (periodicLift g) volume) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    halfMollify k (f - g) z = halfMollify k f z - halfMollify k g z := by
  unfold halfMollify
  rw [← integral_sub (integrable_halfMollify_integrand hk hkc hf z)
    (integrable_halfMollify_integrand hk hkc hg z)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [periodicLift, Pi.sub_apply, sub_mul]

end Mollify

section Limsup

variable {d : ℕ}

/-- **`mh-limsup`** (`main.tex` 2436-2455). Let `h` be a function on the cylinder with
`h⁺ ∈ L^q`, `h⁻ ∈ L¹`, extended by `0` outside `(0,T) × 𝕋ᵈ`, `K_n` the half kernels with
`ξₙ, τₙ ↓ 0`, and `m ∈ L^p`, `m ≥ 0`, with `p, q` conjugate. If `∫ m (K_n * h)` is bounded below
along `n` then `m h` is integrable and `∫ m (K_n * h) ≤ ∫ m h + ε` eventually, for every `ε > 0`
(that is, `limsup ∫ m (K_n * h) ≤ ∫ m h`). -/
theorem limsup_integral_mul_halfMollify {T : ℝ} (hT : 0 < T) {ξ τ : ℕ → ℝ} (hξ : Antitone ξ)
    (hτ : Antitone τ) (hξ0 : ∀ n, 0 < ξ n) (hτ0 : ∀ n, 0 < τ n) (hξl : Tendsto ξ atTop (𝓝 0))
    (hτl : Tendsto τ atTop (𝓝 0)) {ζt : ℝ → ℝ} {ζx : EuclideanSpace ℝ (Fin d) → ℝ} {Mt Mx : ℝ}
    (hζtd : ContDiff ℝ ∞ ζt) (hζxd : ContDiff ℝ ∞ ζx)
    (hζt : Function.support ζt ⊆ Ioo 0 1) (hζx : Function.support ζx ⊆ Metric.closedBall 0 1)
    (hζt0 : ∀ s, 0 ≤ ζt s) (hζx0 : ∀ y, 0 ≤ ζx y) (hMt : ∀ s, ζt s ≤ Mt) (hMx : ∀ y, ζx y ≤ Mx)
    (hζt1 : ∫ s, ζt s = 1) (hζx1 : ∫ y, ζx y = 1) {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hqt : q ≠ ⊤) {m : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hm : MemLp m p (cylinderMeasure d T)) (hm0 : 0 ≤ᵐ[cylinderMeasure d T] m)
    {h : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hP : MemLp (fun z => max (h z) 0) q (cylinderMeasure d T))
    (hN : MemLp (fun z => max (-h z) 0) 1 (cylinderMeasure d T)) :
    (∃ c : ℝ, ∀ᶠ n in atTop, c ≤ ∫ z, m z * halfMollify (halfKernel ζt ζx (τ n) (ξ n))
      (extendTerminal T h (fun _ => 0)) (cylinderSection d z) ∂cylinderMeasure d T) →
    Integrable (fun z => m z * h z) (cylinderMeasure d T) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (∫ z, m z * halfMollify (halfKernel ζt ζx (τ n) (ξ n))
        (extendTerminal T h (fun _ => 0)) (cylinderSection d z) ∂cylinderMeasure d T) ≤
          (∫ z, m z * h z ∂cylinderMeasure d T) + ε := by
  set μ := cylinderMeasure d T with hμ
  set ν : Measure (ℝ × UnitAddTorus (Fin d)) :=
    (volume.restrict (Ioo (-2) (T + 2))).prod (torusMeasure d) with hν
  set K : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun n => halfKernel ζt ζx (τ n) (ξ n) with hK
  have hKc : ∀ n, Continuous (K n) := fun n => (contDiff_halfKernel hζtd hζxd).continuous
  have hKcs : ∀ n, HasCompactSupport (K n) := fun n =>
    hasCompactSupport_halfKernel hζt hζx (hτ0 n) (hξ0 n)
  have hK0 : ∀ n v, 0 ≤ K n v := fun n v => halfKernel_nonneg hζt0 hζx0 (hτ0 n) (hξ0 n) v
  have hK1 : ∀ n, ∫ v, K n v = 1 := fun n => integral_halfKernel hζt1 hζx1 (hτ0 n) (hξ0 n)
  have hKs : ∀ n v, K n v ≠ 0 → ‖v‖ ≤ τ n + ξ n := fun n v hv =>
    norm_le_of_halfKernel_ne_zero hζt hζx (hτ0 n) (hξ0 n) hv
  set ext : (ℝ × UnitAddTorus (Fin d) → ℝ) → ℝ × UnitAddTorus (Fin d) → ℝ :=
    fun f => extendTerminal T f (fun _ => (0 : ℝ)) with hext
  set hP' : ℝ × UnitAddTorus (Fin d) → ℝ := fun z => max (h z) 0 with hP'def
  set hN' : ℝ × UnitAddTorus (Fin d) → ℝ := fun z => max (-h z) 0 with hN'def
  have hdec' : ∀ z, h z = hP' z - hN' z := fun z => (max_zero_sub_max_neg_zero_eq_self (h z)).symm
  have hPint : Integrable hP' μ := memLp_one_iff_integrable.1 (hP.mono_exponent hq1)
  have hNint : Integrable hN' μ := memLp_one_iff_integrable.1 hN
  have hzero : MemLp (fun _ : UnitAddTorus (Fin d) => (0 : ℝ)) ⊤ (torusMeasure d) := memLp_const 0
  have hzint : Integrable (fun _ : UnitAddTorus (Fin d) => (0 : ℝ)) (torusMeasure d) :=
    integrable_zero _ _ _
  have hlocP : LocallyIntegrable (periodicLift (ext hP')) volume :=
    locallyIntegrable_extendTerminal hT hPint hzint
  have hlocN : LocallyIntegrable (periodicLift (ext hN')) volume :=
    locallyIntegrable_extendTerminal hT hNint hzint
  have hextdec : ext h = ext hP' - ext hN' := by
    funext z
    simp only [hext, extendTerminal, Pi.sub_apply]
    split_ifs <;> first | simp | exact hdec' z
  have hMh : ∀ n z, halfMollify (K n) (ext h) z =
      halfMollify (K n) (ext hP') z - halfMollify (K n) (ext hN') z := fun n z => by
    rw [hextdec]; exact halfMollify_sub (hKc n) (hKcs n) hlocP hlocN z
  have hcontP : ∀ n, Continuous (halfMollify (K n) (ext hP')) := fun n =>
    (contDiff_halfMollify (contDiff_halfKernel hζtd hζxd) (hKcs n) hlocP).continuous
  have hcontN : ∀ n, Continuous (halfMollify (K n) (ext hN')) := fun n =>
    (contDiff_halfMollify (contDiff_halfKernel hζtd hζxd) (hKcs n) hlocN).continuous
  have hboundP : ∀ n, MemLp (fun z => halfMollify (K n) (ext hP') (cylinderSection d z)) ⊤ μ :=
    fun n => continuous_comp_cylinderSection_memLp_top (hcontP n)
  have hboundN : ∀ n, MemLp (fun z => halfMollify (K n) (ext hN') (cylinderSection d z)) ⊤ μ :=
    fun n => continuous_comp_cylinderSection_memLp_top (hcontN n)
  have hmint : Integrable m μ := hm.integrable hp1
  have hmbdd : ∀ {g : ℝ × UnitAddTorus (Fin d) → ℝ}, MemLp g ⊤ μ →
      Integrable (fun z => m z * g z) μ := by
    intro g hg
    obtain ⟨C, hC⟩ := exists_ae_bound_of_memLp_top hg
    exact hmint.mul_bdd hg.aestronglyMeasurable hC
  have ht : ∀ᵐ z ∂μ, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hsub : Ioo 0 T ⊆ Ioo (-2) (T + 2) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hacμ : μ ≪ ν :=
    Measure.AbsolutelyContinuous.prod (Measure.restrict_mono hsub le_rfl).absolutelyContinuous
      (Measure.AbsolutelyContinuous.refl _)
  -- the `L^q` convergence of the positive part
  have hfP : MemLp (ext hP') q ν := memLp_extendTerminal hT hP hzero
  have hLpP := tendsto_eLpNorm_halfMollify_cylinder_aesm hq1 hqt (T := T) hfP (l := atTop)
    (k := K) (fun n v => hK0 n v) hKc hKcs hK1 (r := fun n => τ n + ξ n)
    (by simpa using hτl.add hξl) hKs
  have hlimP : Tendsto (fun n => eLpNorm ((fun z => halfMollify (K n) (ext hP')
      (cylinderSection d z)) - hP') q μ) atTop (𝓝 0) := by
    refine hLpP.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [ht] with z hz
    simp only [Pi.sub_apply, hext, extendTerminal_of_mem hz.1 hz.2]
  have hconvP := tendsto_integral_mul_of_Lp (p := p) (q := q) hm
    (g := fun n z => halfMollify (K n) (ext hP') (cylinderSection d z)) (g₀ := hP')
    (fun n => (hboundP n).mono_exponent le_top) hP hlimP
  -- the almost everywhere convergence of the negative part
  have hfN : MemLp (ext hN') 1 ν := memLp_extendTerminal hT hN hzero
  set θ := hfN.aestronglyMeasurable.mk (ext hN') with hθ
  have hθm : Measurable θ := hfN.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hθae : ext hN' =ᵐ[ν] θ := hfN.aestronglyMeasurable.ae_eq_mk
  have hθL : MemLp θ (ENNReal.ofReal 1) ν := by
    simpa using hfN.ae_eq hθae
  have hleb := tendsto_halfMollify_halfKernel_cylinder hξ hτ hξ0 hτ0 hξl hτl (σ := 1) le_rfl
    hθm hθL (G := id) continuous_id (A := 1) zero_le_one
    (fun s => by simp only [id, Real.rpow_one, Real.norm_eq_abs, one_mul]; linarith [abs_nonneg s])
    hζt hζx hζt0 hζx0 hMt hMx hζtd.continuous hζxd.continuous hζt1 hζx1
  have hconvN : ∀ᵐ z ∂μ, Tendsto (fun n => halfMollify (K n) (ext hN')
      (cylinderSection d z)) atTop (𝓝 (hN' z)) := by
    filter_upwards [hleb, ht, hacμ.ae_eq hθae] with z hz hzt hzeq
    have hθz : θ z = hN' z := by
      rw [← hzeq]; simp only [hext, extendTerminal_of_mem hzt.1 hzt.2]
    have hev : ∀ᶠ n in atTop, τ n + ξ n < 1 := by
      have := hτl.add hξl
      rw [add_zero] at this
      exact this.eventually (gt_mem_nhds one_pos)
    rw [← hθz]
    refine (hz.congr' ?_)
    filter_upwards [hev] with n hn
    symm
    refine halfMollify_congr_ae (I := Ioo (-2) (T + 2)) measurableSet_Ioo hθae (K n)
      (cylinderSection d z) (fun v hv => ?_)
    have h1 : ‖v‖ < 1 := lt_of_le_of_lt (hKs n v hv) hn
    have h2 : ‖v.1‖ < 1 := lt_of_le_of_lt (norm_fst_le _) h1
    rw [Real.norm_eq_abs, abs_lt] at h2
    simp only [cylinderSection]
    exact ⟨by linarith [hzt.1, h2.1], by linarith [hzt.2, h2.2]⟩
  have hextN0 : ∀ z, 0 ≤ ext hN' z := fun z => by
    simp only [hext, extendTerminal]
    split_ifs
    · exact le_rfl
    · exact le_max_right _ _
    · exact le_rfl
  have hMN0 : ∀ n z, 0 ≤ halfMollify (K n) (ext hN') z := fun n z =>
    integral_nonneg fun v => mul_nonneg (hextN0 _) (hK0 n v)
  have fatou : ∀ {B : ℝ}, (∃ᶠ n in atTop, ∫ z, m z * halfMollify (K n) (ext hN')
      (cylinderSection d z) ∂μ ≤ B) →
      Integrable (fun z => m z * hN' z) μ ∧ ∫ z, m z * hN' z ∂μ ≤ B := fun {B} hB =>
    integrable_le_of_fatou (f := fun n z => m z * halfMollify (K n) (ext hN') (cylinderSection d z))
      (fun n => hmbdd (hboundN n))
      (fun n => by filter_upwards [hm0] with z hz; exact mul_nonneg hz (hMN0 n _))
      (by filter_upwards [hconvN] with z hz; exact hz.const_mul (m z)) hB
  -- the decomposition of the integrals
  have hsum : ∀ n, ∫ z, m z * halfMollify (K n) (ext h) (cylinderSection d z) ∂μ =
      (∫ z, m z * halfMollify (K n) (ext hP') (cylinderSection d z) ∂μ) -
        ∫ z, m z * halfMollify (K n) (ext hN') (cylinderSection d z) ∂μ := by
    intro n
    rw [← integral_sub (hmbdd (hboundP n)) (hmbdd (hboundN n))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hMh, mul_sub]
  rintro ⟨c, hc⟩
  set LP : ℝ := ∫ z, m z * hP' z ∂μ with hLP
  have hPe : ∀ᶠ n in atTop, ∫ z, m z * halfMollify (K n) (ext hP') (cylinderSection d z) ∂μ <
      LP + 1 := hconvP.eventually (gt_mem_nhds (by linarith))
  obtain ⟨hNi, -⟩ : Integrable (fun z => m z * hN' z) μ ∧ _ := fatou (B := LP + 1 - c) (by
    refine (hPe.and hc).frequently.mono fun n ⟨h1, h2⟩ => ?_
    have := hsum n
    simp only [hK] at this
    linarith)
  set LN : ℝ := ∫ z, m z * hN' z ∂μ with hLN
  have hPi : Integrable (fun z => m z * hP' z) μ := hm.integrable_mul hP
  have hmh : (fun z => m z * h z) = fun z => m z * hP' z - m z * hN' z := by
    funext z; rw [hdec' z]; ring
  have hmhi : Integrable (fun z => m z * h z) μ := by rw [hmh]; exact hPi.sub hNi
  have hmhint : ∫ z, m z * h z ∂μ = LP - LN := by rw [hmh, integral_sub hPi hNi]
  refine ⟨hmhi, fun ε hε => ?_⟩
  have hPe2 : ∀ᶠ n in atTop, ∫ z, m z * halfMollify (K n) (ext hP') (cylinderSection d z) ∂μ <
      LP + ε / 2 := hconvP.eventually (gt_mem_nhds (by linarith))
  have hNe : ∀ᶠ n in atTop, LN - ε / 2 < ∫ z, m z * halfMollify (K n) (ext hN')
      (cylinderSection d z) ∂μ := by
    by_contra hh
    have hfr : ∃ᶠ n in atTop, ∫ z, m z * halfMollify (K n) (ext hN') (cylinderSection d z) ∂μ ≤
        LN - ε / 2 := by
      rw [Filter.Frequently]
      intro h'
      exact hh (h'.mono fun n hn => not_le.1 hn)
    have := (fatou hfr).2
    linarith
  filter_upwards [hPe2, hNe] with n h1 h2
  have := hsum n
  simp only [hK] at this h1 h2 ⊢
  rw [hmhint]
  linarith

end Limsup

end

end AnalysisBase.BoundedVariation
