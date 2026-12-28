/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.BoxSobolevMollifier
import AnalysisBase.Sobolev.BoxSobolevDilation
import AnalysisBase.Sobolev.BoxSobolev

/-!
# Density of smooth functions in `W^{1,p}` of a convex open set

Brezis, Theorem 9.2 and Proposition 9.3, in the star-shaped (here convex) case. If `U` is a
bounded convex open set in a finite-dimensional real normed space `E` with Haar measure `μ`,
`f ∈ L^p(U)`, `1 ≤ p < ∞`, has weak derivatives `gᵢ ∈ L^p(U)` along finitely many vectors `eᵢ`
(`HasWeakDerivOn`), then there are functions `ψ` of class `C^∞` on all of `E` with `ψ → f` and
`∂_{eᵢ} ψ → gᵢ` in `L^p(U)`.

The proof dilates `U` about one of its points (`f ∘ dil c r` is defined on a neighbourhood of the
closure of `U`, `BoxSobolevDilation`) and mollifies (`BoxSobolevMollifier`). The statement is
needed for a box in `Fin N → ℝ` (all coordinate directions) and for a time cylinder
`(0,T) × box` in `ℝ × (Fin N → ℝ)` (spatial directions only, no time derivative).

* `fderiv_convolution_of_hasWeakDerivOn`: mollification commutes with a weak derivative away from
  the boundary.
* `exists_smooth_approx_of_convex`: the density theorem.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff Convolution
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev.BoxSobolev

noncomputable section

set_option linter.unusedSectionVars false

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem HasWeakDerivOn.congr_on {U : Set E} (hU : MeasurableSet U) {e : E} {f g f' g' : E → ℝ}
    (hf : ∀ x ∈ U, f x = f' x) (hg : ∀ x ∈ U, g x = g' x) (h : HasWeakDerivOn μ U e f g) :
    HasWeakDerivOn μ U e f' g' := by
  intro φ hφ hφc hφs
  have e1 : ∫ x in U, g' x * φ x ∂μ = ∫ x in U, g x * φ x ∂μ :=
    setIntegral_congr_fun hU fun x hx => by simp [hg x hx]
  have e2 : ∫ x in U, f' x * fderiv ℝ φ x e ∂μ = ∫ x in U, f x * fderiv ℝ φ x e ∂μ :=
    setIntegral_congr_fun hU fun x hx => by simp [hf x hx]
  rw [e1, e2]
  exact h φ hφ hφc hφs

/-- **Mollification commutes with a weak derivative.** If `F`, `G` vanish off the open set `V`,
`G` is the weak `e`-derivative of `F` on `V`, `ρ` is smooth with support in the closed ball of
radius `s` about `0`, and the closed ball of radius `s` about `x` lies in `V`, then the
`e`-derivative of `ρ ⋆ F` at `x` is `(ρ ⋆ G) x`. -/
theorem fderiv_convolution_of_hasWeakDerivOn {V : Set E} {e : E} {F G : E → ℝ}
    (hF : LocallyIntegrable F μ) (hG : LocallyIntegrable G μ)
    (hFV : ∀ x ∉ V, F x = 0) (hGV : ∀ x ∉ V, G x = 0) (hw : HasWeakDerivOn μ V e F G)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) {s : ℝ}
    (hρs : tsupport ρ ⊆ Metric.closedBall 0 s) {x : E} (hx : Metric.closedBall x s ⊆ V) :
    fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] F) x e =
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] G) x := by
  have hd := hρc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (hρ.of_le (by simp)) hF x
  rw [hd.fderiv]
  set φ : E → ℝ := fun y => ρ (x - y) with hφ
  have hφs : ContDiff ℝ ∞ φ := hρ.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := hρc.comp_homeomorph (Homeomorph.subLeft x)
  have hφt : tsupport φ ⊆ V := by
    intro y hy
    have e1 : tsupport φ = (Homeomorph.subLeft x) ⁻¹' tsupport ρ := by
      unfold tsupport
      have : φ = ρ ∘ (Homeomorph.subLeft x) := rfl
      rw [this, Function.support_comp_eq_preimage, (Homeomorph.subLeft x).preimage_closure]
    rw [e1] at hy
    apply hx
    have := hρs hy
    simp only [Homeomorph.subLeft_apply, Metric.mem_closedBall, dist_zero_right] at this
    simpa [dist_eq_norm, ← norm_neg (x - y)] using this
  have hder : ∀ y, fderiv ℝ φ y e = -fderiv ℝ ρ (x - y) e := by
    intro y
    have h1 : HasFDerivAt φ ((fderiv ℝ ρ (x - y)).comp (-(ContinuousLinearMap.id ℝ E))) y :=
      ((hρ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y
        ((hasFDerivAt_id y).const_sub x)
    rw [h1.fderiv]
    simp
  have key := hw φ hφs hφc hφt
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hGV y hy]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hFV y hy])] at key
  have hce : ConvolutionExistsAt (fderiv ℝ ρ) F x
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL E) μ :=
    (hρc.fderiv (𝕜 := ℝ)).convolutionExists_left _ (hρ.continuous_fderiv (by simp)) hF x
  rw [convolution_def, ContinuousLinearMap.integral_apply hce, convolution_def]
  simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have h1 : ∫ t, fderiv ℝ ρ t e * F (x - t) ∂μ = ∫ y, fderiv ℝ ρ (x - y) e * F y ∂μ := by
    have := integral_sub_left_eq_self (fun y => fderiv ℝ ρ (x - y) e * F y) μ x
    simpa using this
  have h2 : ∫ t, ρ t * G (x - t) ∂μ = ∫ y, ρ (x - y) * G y ∂μ := by
    have := integral_sub_left_eq_self (fun y => ρ (x - y) * G y) μ x
    simpa using this
  rw [h1, h2]
  have key' : ∫ y, G y * ρ (x - y) ∂μ = ∫ y, F y * fderiv ℝ ρ (x - y) e ∂μ := by
    have := key
    simp only [hder, mul_neg, integral_neg, neg_neg] at this
    exact this
  calc ∫ y, fderiv ℝ ρ (x - y) e * F y ∂μ = ∫ y, F y * fderiv ℝ ρ (x - y) e ∂μ :=
        integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
    _ = ∫ y, G y * ρ (x - y) ∂μ := key'.symm
    _ = ∫ y, ρ (x - y) * G y ∂μ :=
        integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

/-- **Smooth approximation in `W^{1,p}` of a convex open set** (Brezis, Theorem 9.2 for a
star-shaped set, with finitely many directional derivatives): there are functions `ψ`, smooth on
the whole space, that approximate `f` and each weak derivative `gᵢ` simultaneously in `L^p(U)`. -/
theorem exists_smooth_approx_of_convex {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) {U : Set E} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hUb : Bornology.IsBounded U) {f : E → ℝ} {e : ι → E} {g : ι → E → ℝ}
    (hf : MemLp f p (μ.restrict U)) (hg : ∀ i, MemLp (g i) p (μ.restrict U))
    (hw : ∀ i, HasWeakDerivOn μ U (e i) f (g i)) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧
      eLpNorm (fun x => ψ x - f x) p (μ.restrict U) ≤ ε ∧
      ∀ i, eLpNorm (fun x => fderiv ℝ ψ x (e i) - g i x) p (μ.restrict U) ≤ ε := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact ⟨fun _ => 0, contDiff_const, by simp, fun i => by simp⟩
  have hUm : MeasurableSet U := hUo.measurableSet
  set f' : E → ℝ := U.indicator f with hf'
  set g' : ι → E → ℝ := fun i => U.indicator (g i) with hg'
  have hf'L : MemLp f' p μ := (memLp_indicator_iff_restrict hUm.nullMeasurableSet).2 hf
  have hg'L : ∀ i, MemLp (g' i) p μ := fun i =>
    (memLp_indicator_iff_restrict hUm.nullMeasurableSet).2 (hg i)
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  -- the ratio of the dilation
  have hA := tendsto_eLpNorm_comp_dil_sub hp hp_top c hf'L
  have hB := fun i => tendsto_eLpNorm_smul_comp_dil_sub hp hp_top c (hg'L i)
  rw [ENNReal.tendsto_nhds_zero] at hA
  have hA2 := hA (ε / 2) (ENNReal.half_pos hε)
  have hB2 : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ i,
      eLpNorm (fun x => r * g' i (dil c r x) - g' i x) p μ ≤ ε / 2 := by
    rw [eventually_all]
    intro i
    have := hB i
    rw [ENNReal.tendsto_nhds_zero] at this
    exact this (ε / 2) (ENNReal.half_pos hε)
  obtain ⟨r, ⟨hrA, hrB⟩, hr01⟩ : ∃ r : ℝ, (eLpNorm (fun x => f' (dil c r x) - f' x) p μ ≤ ε / 2 ∧
      ∀ i, eLpNorm (fun x => r * g' i (dil c r x) - g' i x) p μ ≤ ε / 2) ∧ r ∈ Set.Ioo 0 1 :=
    (((hA2.and hB2).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  have hr0 : 0 < r := hr01.1
  have hr1 : r < 1 := hr01.2
  set V : Set E := dil c r ⁻¹' U with hV
  have hVo : IsOpen V := hUo.preimage (continuous_dil c r)
  have hVm : MeasurableSet V := hVo.measurableSet
  have hKV : closure U ⊆ V := by
    intro x hx
    have := hUc.combo_interior_closure_mem_interior (x := c) (y := x)
      (by rwa [hUo.interior_eq]) hx (sub_pos.2 hr1) hr0.le (by ring)
    rw [hUo.interior_eq] at this
    change dil c r x ∈ U
    convert this using 1
    simp only [dil, smul_sub, sub_smul, one_smul]; abel
  have hUV : U ⊆ V := subset_closure.trans hKV
  -- the extended functions
  set F : E → ℝ := fun x => f' (dil c r x) with hFdef
  set G : ι → E → ℝ := fun i x => r * g' i (dil c r x) with hGdef
  have hFL : MemLp F p μ := memLp_comp_dil hp_top c hr0 hf'L
  have hGL : ∀ i, MemLp (G i) p μ := fun i => (memLp_comp_dil hp_top c hr0 (hg'L i)).const_mul r
  have hFV : ∀ x ∉ V, F x = 0 := fun x hx => by
    simp [hFdef, hf', Set.indicator_of_notMem (show dil c r x ∉ U from hx)]
  have hGV : ∀ i, ∀ x ∉ V, G i x = 0 := fun i x hx => by
    simp [hGdef, hg', Set.indicator_of_notMem (show dil c r x ∉ U from hx)]
  have hwV : ∀ i, HasWeakDerivOn μ V (e i) F (G i) := fun i =>
    ((hw i).comp_dil c hr0).congr_on hVm
      (fun x hx => by simp [hFdef, hf', Set.indicator_of_mem (show dil c r x ∈ U from hx)])
      (fun x hx => by simp [hGdef, hg', Set.indicator_of_mem (show dil c r x ∈ U from hx)])
  -- room around the closure of `U`
  obtain ⟨δ, hδ0, hδ⟩ := hUb.isCompact_closure.exists_cthickening_subset_open hVo hKV
  -- the mollifier
  obtain ⟨hρs, hρsupp, hρint, hρnn⟩ := mollifier_props E μ
  have hconvF := mollifier_tendsto_lp_of_haar hp hp_top hρs hρsupp hρint hρnn hFL
  have hconvG := fun i => mollifier_tendsto_lp_of_haar hp hp_top hρs hρsupp hρint hρnn (hGL i)
  have hevF := hconvF.2.2.2
  rw [ENNReal.tendsto_nhds_zero] at hevF
  have hevF2 := hevF (ε / 2) (ENNReal.half_pos hε)
  have hevG : ∀ᶠ n : ℕ in atTop, ∀ i,
      eLpNorm (fun x => ((mollifier E μ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (G i)) x - G i x)
        p μ ≤ ε / 2 := by
    rw [eventually_all]
    intro i
    have := (hconvG i).2.2.2
    rw [ENNReal.tendsto_nhds_zero] at this
    exact this (ε / 2) (ENNReal.half_pos hε)
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ := by
    have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact this.eventually (gt_mem_nhds hδ0)
  obtain ⟨n, hnF, hnG, hnδ⟩ := (hevF2.and (hevG.and hsmall)).exists
  set ρ := mollifier E μ n with hρdef
  set ψ : E → ℝ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] F with hψ
  have hρc : HasCompactSupport ρ :=
    (isCompact_closedBall (0 : E) _).of_isClosed_subset (isClosed_tsupport _) (hρsupp n)
  have hψs : ContDiff ℝ ∞ ψ := hconvF.1 n
  have hψc : Continuous ψ := hψs.continuous
  -- the derivative on `U`
  have hderiv : ∀ i, ∀ x ∈ U,
      fderiv ℝ ψ x (e i) = (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (G i)) x := by
    intro i x hx
    refine fderiv_convolution_of_hasWeakDerivOn (hFL.locallyIntegrable hp)
      ((hGL i).locallyIntegrable hp) hFV (hGV i) (hwV i) (hρs n) hρc (hρsupp n) ?_
    exact (Metric.closedBall_subset_cthickening (subset_closure hx) _).trans
      ((Metric.cthickening_mono hnδ.le _).trans hδ)
  refine ⟨ψ, hψs, ?_, fun i => ?_⟩
  · -- the function
    have e1 : eLpNorm (fun x => ψ x - f x) p (μ.restrict U) ≤
        eLpNorm (fun x => ψ x - F x) p (μ.restrict U) +
          eLpNorm (fun x => F x - f x) p (μ.restrict U) :=
      eLpNorm_sub_le_add hp ψ f F
    refine e1.trans ?_
    have e2 : eLpNorm (fun x => ψ x - F x) p (μ.restrict U) ≤ ε / 2 :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hnF
    have e3 : eLpNorm (fun x => F x - f x) p (μ.restrict U) ≤ ε / 2 := by
      have : (fun x => F x - f x) =ᵐ[μ.restrict U] fun x => f' (dil c r x) - f' x := by
        filter_upwards [ae_restrict_mem hUm] with x hx
        simp [hFdef, hf', Set.indicator_of_mem hx]
      rw [eLpNorm_congr_ae this]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hrA
    calc _ ≤ ε / 2 + ε / 2 := add_le_add e2 e3
      _ = ε := ENNReal.add_halves ε
  · -- the derivatives
    have hconvc : Continuous (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (G i)) :=
      hρc.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hρs n).continuous
        ((hGL i).locallyIntegrable hp)
    have e0 : (fun x => fderiv ℝ ψ x (e i) - g i x) =ᵐ[μ.restrict U]
        fun x => (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (G i)) x - g' i x := by
      filter_upwards [ae_restrict_mem hUm] with x hx
      rw [hderiv i x hx]
      simp [hg', Set.indicator_of_mem hx]
    rw [eLpNorm_congr_ae e0]
    have e1 : eLpNorm (fun x => (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (G i)) x - g' i x) p
        (μ.restrict U) ≤
        eLpNorm (fun x => (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (G i)) x - G i x) p
          (μ.restrict U) + eLpNorm (fun x => G i x - g' i x) p (μ.restrict U) :=
      eLpNorm_sub_le_add hp _ (g' i) (G i)
    refine e1.trans ?_
    have e2 := (eLpNorm_mono_measure _ (Measure.restrict_le_self (μ := μ) (s := U))).trans (hnG i)
    have e3 : eLpNorm (fun x => G i x - g' i x) p (μ.restrict U) ≤ ε / 2 :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hrB i)
    calc _ ≤ ε / 2 + ε / 2 := add_le_add e2 e3
      _ = ε := ENNReal.add_halves ε

end

/-! ### The box -/

section Box

variable {n : ℕ} {a b : Fin (n + 1) → ℝ}

theorem convex_boxOpen (a b : Fin (n + 1) → ℝ) : Convex ℝ (boxOpen a b) := by
  unfold boxOpen
  exact convex_pi fun i _ => convex_Ioo _ _

theorem isBounded_boxOpen (a b : Fin (n + 1) → ℝ) : Bornology.IsBounded (boxOpen a b) :=
  (Metric.isBounded_Icc a b).subset (boxOpen_subset_Icc a b)

/-- The weak derivative on the box is a weak derivative on the open set `boxOpen a b` along the
coordinate vector. -/
theorem HasBoxWeakDeriv.hasWeakDerivOn {i : Fin (n + 1)} {f g : (Fin (n + 1) → ℝ) → ℝ}
    (h : HasBoxWeakDeriv a b i f g) :
    HasWeakDerivOn (volume : Measure (Fin (n + 1) → ℝ)) (boxOpen a b) (Pi.single i 1) f g :=
  fun φ hφ hc hs => by
    have := h.2.2 ⟨φ, hφ, hc, hs⟩
    simpa [BoxTest.pderiv, boxMeasure] using this

/-- The norm of a Sobolev element is the maximum of the norms of the function and of the
partial derivatives. -/
theorem norm_boxW1p_le_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (w : BoxW1p a b p) {r : ℝ} (hr : 0 ≤ r) :
    ‖w‖ ≤ r ↔ ‖value w‖ ≤ r ∧ ∀ i, ‖gradient i w‖ ≤ r := by
  change ‖w.val‖ ≤ r ↔ _
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hr]
  rfl

/-- **Density of smooth functions in `W^{1,p}` of a box** (Brezis, Theorem 9.2; Evans §5.3.3):
every element of `W^{1,p}(Ω)`, `1 ≤ p < ∞`, is a limit of (the Sobolev elements of) functions
that are smooth on the whole space. -/
theorem exists_contDiff_approx (hlt : ∀ i, a i < b i) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (u : BoxW1p a b p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : (Fin (n + 1) → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ),
      ‖ofContDiffAt (fun i => (hlt i).le) (fun x _ => hψ.contDiffAt.of_le (by simp)) p - u‖ <
        ε := by
  have hp : 1 ≤ p := Fact.out
  have hle : a ≤ b := fun i => (hlt i).le
  have hne : (boxOpen a b).Nonempty := by
    refine ⟨fun i => (a i + b i) / 2, ?_⟩
    rw [mem_boxOpen]
    intro i
    constructor <;> linarith [hlt i]
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by simp [hε]
  obtain ⟨ψ, hψ, h1, h2⟩ := exists_smooth_approx_of_convex
    (μ := (volume : Measure (Fin (n + 1) → ℝ)))
    (ι := Fin (n + 1)) hp hp_top (isOpen_boxOpen a b) (convex_boxOpen a b) (isBounded_boxOpen a b)
    (f := ⇑(value u)) (e := fun i => Pi.single i 1) (g := fun i => ⇑(gradient i u))
    (Lp.memLp _) (fun i => Lp.memLp _) (fun i => (hasWeakDeriv u i).hasWeakDerivOn) hε2
  refine ⟨ψ, hψ, ?_⟩
  set v := ofContDiffAt (fun i => (hlt i).le) (fun x _ => hψ.contDiffAt.of_le (by simp)) p
    with hv
  have hr : 0 ≤ ε / 2 := by positivity
  have hnorm : ‖v - u‖ ≤ ε / 2 := by
    rw [norm_boxW1p_le_iff _ hr]
    refine ⟨?_, fun i => ?_⟩
    · rw [map_sub, Lp.norm_def,
        eLpNorm_congr_ae (g := fun x => ψ x - (value u) x)]
      · exact ENNReal.toReal_le_of_le_ofReal hr h1
      · filter_upwards [Lp.coeFn_sub (value v) (value u),
          value_ofContDiffAt (fun i => (hlt i).le) (fun x _ => hψ.contDiffAt.of_le (by simp)) p]
          with x hx1 hx2
        rw [hx1, Pi.sub_apply, hx2]
    · rw [map_sub, Lp.norm_def,
        eLpNorm_congr_ae (g := fun x => fderiv ℝ ψ x (Pi.single i 1) - (gradient i u) x)]
      · exact ENNReal.toReal_le_of_le_ofReal hr (h2 i)
      · filter_upwards [Lp.coeFn_sub (gradient i v) (gradient i u),
          gradient_ofContDiffAt (fun i => (hlt i).le) (fun x _ => hψ.contDiffAt.of_le (by simp))
            p i] with x hx1 hx2
        rw [hx1, Pi.sub_apply, hx2]
  linarith

end Box

end

end AnalysisBase.Sobolev.BoxSobolev
