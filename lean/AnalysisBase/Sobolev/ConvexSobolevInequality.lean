/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.ConvexExtension
import AnalysisBase.Sobolev.OpenWeakMollify
import AnalysisBase.Sobolev.ConvexDensity

/-!
# The Gagliardo–Nirenberg–Sobolev inequality on a convex `C²` domain

Mathlib proves the Gagliardo–Nirenberg–Sobolev inequality
`‖u‖_{L^{p'}} ≤ C ‖Du‖_{L^p}`, `p'⁻¹ = p⁻¹ - n⁻¹`, for `C¹` functions with compact support
(`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq`). This file extends it to `W^{1,p}(E)` functions
with compact support (by mollification and Fatou's lemma), and then to `W^{1,p}(Ω)` for a bounded
convex `C²` domain `Ω` through the extension operator of `ConvexExtension`.

* `eLpNorm_le_of_memW1pOn_univ`: if `(F, G) ∈ W^{1,p}(E)` and `F` has compact support, then
  `‖F‖_{L^{p'}(E)} ≤ C_{GNS} ‖G‖_{L^p(E)}`, with Mathlib's constant.
* `sobolev_inequality_convex`: **Sobolev inequality on `Ω`.** For `1 ≤ p` and `p'⁻¹ = p⁻¹ - n⁻¹`
  there is `C < ∞` with `‖u‖_{L^{p'}(Ω)} ≤ C (‖u‖_{L^p(Ω)} + ‖g‖_{L^p(Ω)})` for all
  `(u, g) ∈ W^{1,p}(Ω)`.
-/

open MeasureTheory Filter Set Topology Metric ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution

namespace AnalysisBase.Sobolev.OpenWeak

open AnalysisBase.Domains

noncomputable section

set_option linter.unusedSectionVars false

section WholeSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Convergence in `L^p` of an `E →L[ℝ] ℝ`-valued sequence from convergence of its components on
a basis.** -/
theorem tendsto_eLpNorm_sub_of_apply {p : ℝ≥0∞} (hp : 1 ≤ p) {Hn : ℕ → E → E →L[ℝ] ℝ}
    {H : E → E →L[ℝ] ℝ} (hmeas : ∀ n, AEStronglyMeasurable (fun x => Hn n x - H x) μ)
    (hi : ∀ i, Tendsto (fun n => eLpNorm (fun x => Hn n x (Module.finBasis ℝ E i) -
      H x (Module.finBasis ℝ E i)) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => Hn n x - H x) p μ) atTop (𝓝 0) := by
  obtain ⟨C, hCtop, hC⟩ := exists_eLpNorm_le_sum_apply (E := E) hp
  have hlim := ENNReal.Tendsto.const_mul (a := C)
    (tendsto_finsetSum Finset.univ fun i _ => hi i) (Or.inr hCtop)
  rw [Finset.sum_const_zero, mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k => bot_le) fun k => hC μ _ (hmeas k)

/-- **The Gagliardo–Nirenberg–Sobolev inequality for compactly supported `W^{1,p}(E)` functions.**
Let `1 ≤ p`, `p'⁻¹ = p⁻¹ - n⁻¹` with `n = dim E > 0`, `F` with compact support and weak
gradient `G` in `L^p(E)`. Then `‖F‖_{L^{p'}} ≤ C ‖G‖_{L^p}`, where `C` is Mathlib's constant of the
`C¹` inequality `eLpNorm_le_eLpNorm_fderiv_of_eq`. The proof mollifies `F`, applies the `C¹`
inequality to `ρₙ ⋆ F`, and passes to the limit along an almost everywhere convergent subsequence
with Fatou's lemma. -/
theorem eLpNorm_le_of_memW1pOn_univ {p p' : ℝ≥0} (hp : 1 ≤ p) (hn : 0 < Module.finrank ℝ E)
    (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹) {F : E → ℝ} {G : E → E →L[ℝ] ℝ}
    (hW : MemW1pOn μ univ p F G) (hF : HasCompactSupport F) :
    eLpNorm F p' μ ≤ SNormLESNormFDerivOfEqConst ℝ μ p * eLpNorm G p μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hpt : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  obtain ⟨hFm, hGm, hweak⟩ := hW
  rw [Measure.restrict_univ] at hFm hGm
  have hFm1 : MemLp (fun x => (1 : ℝ) * F x) p μ := by simpa using hFm
  have hgv : ∀ v, MemLp (fun x => (1 : ℝ) * G x v) p μ := fun v => by
    simpa using memLp_apply_of_memLp hGm v
  obtain ⟨hsm, -, hF1, hG1⟩ := tendsto_mollify (U := univ) (V := univ) hweak MeasurableSet.univ
    (δ := 1) one_pos (χ := fun _ => (1 : ℝ)) (fun _ _ _ _ => rfl) (fun _ _ => mem_univ _) hp1
    hpt hFm1 hgv
  simp only [Measure.restrict_univ] at hF1 hG1
  have hcs : ∀ n, HasCompactSupport (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => (1 : ℝ) * F y) := fun n => by
    have hcg : HasCompactSupport (fun y => (1 : ℝ) * F y) := by simpa using hF
    exact HasCompactSupport.convolution (L := lsmul ℝ ℝ) (μ := μ)
      (BoxSobolev.mollifierBump E n).hasCompactSupport_normed hcg
  -- the `C¹` inequality for the mollifications
  have hgns : ∀ n, eLpNorm (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => (1 : ℝ) * F y) p' μ ≤
      SNormLESNormFDerivOfEqConst ℝ μ p *
        eLpNorm (fderiv ℝ (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => (1 : ℝ) * F y)) p μ := fun n =>
    eLpNorm_le_eLpNorm_fderiv_of_eq μ ((hsm n).of_le (by simp)) (hcs n) hp hn hp'
  -- convergence of the derivatives in `L^p` in operator norm
  have hmeas : ∀ n, AEStronglyMeasurable (fun x =>
      fderiv ℝ (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => (1 : ℝ) * F y) x - G x) μ := fun n =>
    ((((hsm n).continuous_fderiv (by simp)).aestronglyMeasurable)).sub hGm.aestronglyMeasurable
  have hDG := tendsto_eLpNorm_sub_of_apply hp1 hmeas fun i => hG1 (Module.finBasis ℝ E i)
  -- almost everywhere convergence along a subsequence
  have hmeasF : ∀ n, AEStronglyMeasurable (mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => (1 : ℝ) * F y) μ :=
    fun n => ((hsm n).continuous).aestronglyMeasurable
  have hFconv : Tendsto (fun n => eLpNorm ((mol μ · ⋆[lsmul ℝ ℝ, μ] fun y => (1 : ℝ) * F y) n - F)
      p μ) atTop (𝓝 0) := by
    refine hF1.congr fun n => ?_
    rfl
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (by exact_mod_cast (zero_lt_one.trans_le hp1).ne' : (p : ℝ≥0∞) ≠ 0) hFconv).exists_seq_tendsto_ae
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := (p' : ℝ≥0∞)) (fun i => hmeasF (ns i)) F
    hFm.aestronglyMeasurable hae
  refine hfatou.trans ?_
  -- bound the liminf
  have hb : Tendsto (fun i => SNormLESNormFDerivOfEqConst ℝ μ p *
      (eLpNorm G p μ + eLpNorm (fun x =>
        fderiv ℝ (mol μ (ns i) ⋆[lsmul ℝ ℝ, μ] fun y => (1 : ℝ) * F y) x - G x) p μ)) atTop
      (𝓝 (SNormLESNormFDerivOfEqConst ℝ μ p * (eLpNorm G p μ + 0))) := by
    refine ENNReal.Tendsto.const_mul (tendsto_const_nhds.add (hDG.comp hns.tendsto_atTop))
      (Or.inr ENNReal.coe_ne_top) |>.congr fun i => rfl
  rw [add_zero] at hb
  calc atTop.liminf (fun i => eLpNorm (mol μ (ns i) ⋆[lsmul ℝ ℝ, μ] fun y => (1 : ℝ) * F y) p' μ)
      ≤ atTop.liminf (fun i => SNormLESNormFDerivOfEqConst ℝ μ p *
        (eLpNorm G p μ + eLpNorm (fun x =>
          fderiv ℝ (mol μ (ns i) ⋆[lsmul ℝ ℝ, μ] fun y => (1 : ℝ) * F y) x - G x) p μ)) := by
        refine liminf_le_liminf (Eventually.of_forall fun i => ?_)
        refine (hgns (ns i)).trans (mul_le_mul' le_rfl ?_)
        have := eLpNorm_add_le (f := G) (g := fun x =>
          fderiv ℝ (mol μ (ns i) ⋆[lsmul ℝ ℝ, μ] fun y => (1 : ℝ) * F y) x - G x)
          (μ := μ) (p := (p : ℝ≥0∞)) hp1
        refine le_trans (le_of_eq ?_) this
        congr 1
        funext x
        simp
    _ = SNormLESNormFDerivOfEqConst ℝ μ p * eLpNorm G p μ := hb.liminf_eq

end WholeSpace

/-! ### The Sobolev inequality on `Ω` -/

section Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Set E} {δ : ℝ} {U : Set E}

/-- **The Gagliardo–Nirenberg–Sobolev inequality on a bounded convex `C²` domain.**
Let `Ω` be a bounded convex domain with a `C²` collar `h : C2Collar Ω δ U`, `1 ≤ p`, and
`p'⁻¹ = p⁻¹ - n⁻¹` (`n = dim E`). There is `C < ∞` such that for all `(u, g) ∈ W^{1,p}(Ω)`,
`‖u‖_{L^{p'}(Ω)} ≤ C (‖u‖_{L^p(Ω)} + ‖g‖_{L^p(Ω)})`. -/
theorem sobolev_inequality_convex (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) {p p' : ℝ≥0} (hp : 1 ≤ p)
    (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {u : E → ℝ} {g : E → E →L[ℝ] ℝ}, MemW1pOn μ Ω p u g →
      eLpNorm u p' (μ.restrict Ω) ≤
        C * (eLpNorm u p (μ.restrict Ω) + eLpNorm g p (μ.restrict Ω)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hn : 0 < Module.finrank ℝ E := Module.finrank_pos
  obtain ⟨M, hM⟩ := h.exists_hessian_bound
  obtain ⟨χ, hχ, hχc, hχs, hχ1, hext⟩ :=
    exists_sobolevExtension (μ := μ) h hconv hb h.delta_pos le_rfl hM
  obtain ⟨Cx, hCx, hX⟩ := hext (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top
  refine ⟨SNormLESNormFDerivOfEqConst ℝ μ p * Cx, ENNReal.mul_lt_top ENNReal.coe_lt_top hCx,
    fun {u g} hu => ?_⟩
  obtain ⟨hW, hEu, -, hz, hbound⟩ := hX hu
  have hFc : HasCompactSupport (extOp Ω χ u) :=
    HasCompactSupport.intro hχc (fun x hx => (hz x hx).1)
  have hS := eLpNorm_le_of_memW1pOn_univ hp hn hp' hW hFc
  have hae : u =ᵐ[μ.restrict Ω] extOp Ω χ u :=
    ae_restrict_of_forall_mem h.isOpen_domain.measurableSet fun x hx => (hEu x hx).symm
  calc eLpNorm u p' (μ.restrict Ω) = eLpNorm (extOp Ω χ u) p' (μ.restrict Ω) :=
        eLpNorm_congr_ae hae
    _ ≤ eLpNorm (extOp Ω χ u) p' μ := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ SNormLESNormFDerivOfEqConst ℝ μ p * eLpNorm (extOpG Ω χ u g) p μ := hS
    _ ≤ SNormLESNormFDerivOfEqConst ℝ μ p *
        (eLpNorm (extOp Ω χ u) p μ + eLpNorm (extOpG Ω χ u g) p μ) :=
        mul_le_mul' le_rfl le_add_self
    _ ≤ SNormLESNormFDerivOfEqConst ℝ μ p *
        (Cx * (eLpNorm u p (μ.restrict Ω) + eLpNorm g p (μ.restrict Ω))) :=
        mul_le_mul' le_rfl hbound
    _ = _ := by rw [mul_assoc]

end Domain

end

end AnalysisBase.Sobolev.OpenWeak
