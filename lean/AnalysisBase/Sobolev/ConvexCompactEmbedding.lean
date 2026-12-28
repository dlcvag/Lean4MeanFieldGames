/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.ConvexEmbeddings
import AnalysisBase.Lp.Lyapunov

/-!
# Compactness of `W^{1,p}(Ω) → L^q(Ω)` for `q < p'`

Let `Ω` be a bounded convex `C²` domain, `1 ≤ p < n = dim E`, `p'⁻¹ = p⁻¹ - n⁻¹` and
`1 ≤ q < p'`. A sequence bounded in `W^{1,p}(Ω)` has a subsequence converging in `L^q(Ω)`.

By Rellich's theorem (`rellich_convex`) a subsequence converges in `L^p(Ω)`. For `q ≤ p` this
gives the claim by Hölder's inequality. For `p < q < p'` the differences of the subsequence are
bounded in `L^{p'}(Ω)` by the Sobolev inequality and tend to `0` in `L^p`, so by Lyapunov's
interpolation inequality they tend to `0` in `L^q`: the subsequence is Cauchy in the complete space
`L^q(Ω)`.

* `exists_limit_of_tendsto_sub`: a sequence in `L^q` whose differences tend to `0` converges.
* `compact_embedding_convex`: the compactness statement.
-/

open MeasureTheory Filter Set Topology Metric
open scoped ENNReal NNReal

namespace AnalysisBase.Sobolev.OpenWeak

open AnalysisBase.Domains AnalysisBase.Lp

noncomputable section

set_option linter.unusedSectionVars false

/-- A sequence in `L^q`, `q ≥ 1`, whose differences `w k - w l` tend to `0` in `L^q` as
`k, l → ∞` converges in `L^q` to some function in `L^q`. -/
theorem exists_limit_of_tendsto_sub {α : Type*} [MeasurableSpace α] {ν : Measure α} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] {w : ℕ → α → ℝ} (hw : ∀ k, MemLp (w k) q ν)
    (h : Tendsto (fun x : ℕ × ℕ => eLpNorm (w x.1 - w x.2) q ν) atTop (𝓝 0)) :
    ∃ v : α → ℝ, MemLp v q ν ∧ Tendsto (fun k => eLpNorm (w k - v) q ν) atTop (𝓝 0) := by
  have hcs : CauchySeq (fun k => (hw k).toLp (w k)) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at h1
    refine h1.congr fun x => ?_
    simp only [Function.comp_apply]
    rw [Lp.dist_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hw x.1).coeFn_toLp, (hw x.2).coeFn_toLp] with y h1 h2
    simp [h1, h2]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨⇑a, Lp.memLp a, ?_⟩
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 ha).congr fun k => ?_
  refine eLpNorm_congr_ae ?_
  filter_upwards [(hw k).coeFn_toLp] with y h1
  simp [h1]

section Compactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Set E} {δ : ℝ} {U : Set E}

/-- **Compactness of the Sobolev embedding `W^{1,p}(Ω) → L^q(Ω)`, `q < p'`.** Let `Ω` be a bounded
convex `C²` domain, `1 ≤ p`, `p'⁻¹ = p⁻¹ - n⁻¹` (`n = dim E`) and `1 ≤ q < p'`. If
`(uₙ, gₙ) ∈ W^{1,p}(Ω)` with `‖uₙ‖_{L^p(Ω)} + ‖gₙ‖_{L^p(Ω)} ≤ K < ∞`, a subsequence of `(uₙ)`
converges in `L^q(Ω)`. -/
theorem compact_embedding_convex (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) {p p' : ℝ≥0} (hp : 1 ≤ p)
    (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹) {q : ℝ≥0} (hq1 : 1 ≤ q)
    (hq : (q : ℝ≥0∞) < p') {u : ℕ → E → ℝ} {g : ℕ → E → E →L[ℝ] ℝ}
    (hW : ∀ n, MemW1pOn μ Ω p (u n) (g n)) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hbd : ∀ n, eLpNorm (u n) p (μ.restrict Ω) + eLpNorm (g n) p (μ.restrict Ω) ≤ K) :
    ∃ (φ : ℕ → ℕ) (v : E → ℝ), StrictMono φ ∧ MemLp v q (μ.restrict Ω) ∧
      Tendsto (fun k => eLpNorm (u (φ k) - v) q (μ.restrict Ω)) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hpt : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hq1' : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hq1
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨hq1'⟩
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨hp1⟩
  obtain ⟨φ, v, hφ, hv, hlim⟩ := rellich_convex h hconv hb hp1 hpt hW hK hbd
  have hm : (μ.restrict Ω) univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top
  have hfin : IsFiniteMeasure (μ.restrict Ω) := ⟨hm⟩
  have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have hp0 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans_le hp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans_le hq1
  -- Case `q ≤ p`: Hölder
  rcases le_or_gt q p with hqp | hpq
  · have hqp' : (q : ℝ≥0∞) ≤ p := by exact_mod_cast hqp
    refine ⟨φ, v, hφ, hv.mono_exponent hqp', ?_⟩
    have hexp : 0 ≤ 1 / (q : ℝ≥0∞).toReal - 1 / (p : ℝ≥0∞).toReal := by
      simp only [ENNReal.coe_toReal]
      exact sub_nonneg.2 (one_div_le_one_div_of_le hq0 (by exact_mod_cast hqp))
    have hMt : (μ.restrict Ω) univ ^ (1 / (q : ℝ≥0∞).toReal - 1 / (p : ℝ≥0∞).toReal) < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg hexp hm.ne
    have hlim2 := ENNReal.Tendsto.mul_const hlim (Or.inr hMt.ne)
    rw [zero_mul] at hlim2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim2
      (fun k => bot_le) fun k => ?_
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp'
      (((hW (φ k)).1.aestronglyMeasurable).sub hv.aestronglyMeasurable)
  -- Case `p < q < p'`: interpolation
  obtain ⟨C₀, hC₀, hS⟩ := sobolev_inequality_convex (μ := μ) h hconv hb hp hp'
  have hqp'' : (q : ℝ≥0∞) ≤ p' := hq.le
  have hqp'R : (q : ℝ) < p' := by exact_mod_cast hq
  have hwq : ∀ k, MemLp (u (φ k)) q (μ.restrict Ω) := fun k => by
    have h1 : eLpNorm (u (φ k)) p' (μ.restrict Ω) ≤ C₀ * K :=
      (hS (hW (φ k))).trans (mul_le_mul' le_rfl (hbd (φ k)))
    have h2 : MemLp (u (φ k)) p' (μ.restrict Ω) :=
      lt_of_le_of_lt h1 (ENNReal.mul_lt_top hC₀ hK.lt_top)
    exact h2.mono_exponent hqp''
  -- the interpolation exponent
  have hp'R : (p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹ := by
    rw [hp', NNReal.coe_inv]
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hndef
  set θ : ℝ := n * ((p : ℝ)⁻¹ - (q : ℝ)⁻¹) with hθ
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  have hp'0 : (0 : ℝ) < p' := by linarith
  have hinvpq : (q : ℝ)⁻¹ < (p : ℝ)⁻¹ := inv_strictAnti₀ hp0 hpq'
  have hinvqp' : (p' : ℝ)⁻¹ < (q : ℝ)⁻¹ := inv_strictAnti₀ hq0 hqp'R
  have hθ0 : 0 < θ := mul_pos hn (sub_pos.2 hinvpq)
  have hpinv : (p : ℝ)⁻¹ = (p' : ℝ)⁻¹ + n⁻¹ := by linarith [hp'R]
  have hθ1 : θ < 1 := by
    have h1 : θ = 1 + n * ((p' : ℝ)⁻¹ - (q : ℝ)⁻¹) := by
      have : n * n⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
      rw [hθ, hpinv]
      linear_combination this
    nlinarith [mul_pos hn (sub_pos.2 hinvqp')]
  have hθ1' : 0 < 1 - θ := sub_pos.2 hθ1
  have hrel : ((q : ℝ≥0∞))⁻¹ =
      ENNReal.ofReal (1 - θ) * (p : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (p' : ℝ≥0∞)⁻¹ := by
    have ht : θ * n⁻¹ = (p : ℝ)⁻¹ - (q : ℝ)⁻¹ := by
      rw [hθ]
      field_simp
    have e : (q : ℝ)⁻¹ = (1 - θ) * (p : ℝ)⁻¹ + θ * (p' : ℝ)⁻¹ := by
      rw [hp'R]
      linear_combination ht
    have hpi : 0 < (p : ℝ)⁻¹ := inv_pos.2 hp0
    have hp'i : 0 < (p' : ℝ)⁻¹ := inv_pos.2 hp'0
    calc ((q : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((q : ℝ)⁻¹) := by
          rw [ENNReal.ofReal_inv_of_pos hq0, ENNReal.ofReal_coe_nnreal]
      _ = ENNReal.ofReal ((1 - θ) * (p : ℝ)⁻¹ + θ * (p' : ℝ)⁻¹) := by rw [e]
      _ = ENNReal.ofReal (1 - θ) * ENNReal.ofReal ((p : ℝ)⁻¹) +
          ENNReal.ofReal θ * ENNReal.ofReal ((p' : ℝ)⁻¹) := by
          rw [ENNReal.ofReal_add (mul_nonneg hθ1'.le hpi.le) (mul_nonneg hθ0.le hp'i.le),
            ENNReal.ofReal_mul hθ1'.le, ENNReal.ofReal_mul hθ0.le]
      _ = _ := by
          rw [ENNReal.ofReal_inv_of_pos hp0, ENNReal.ofReal_inv_of_pos hp'0,
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  have hp0' : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp0.ne'
  have hp'0' : (p' : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp'0.ne'
  -- the bound of the differences in `L^{p'}`
  have hU : IsOpen Ω := h.isOpen_domain
  have hdiffbound : ∀ k l, eLpNorm (u (φ k) + (-1 : ℝ) • u (φ l)) p (μ.restrict Ω) +
      eLpNorm (g (φ k) + (-1 : ℝ) • g (φ l)) p (μ.restrict Ω) ≤ K + K := by
    intro k l
    have a1 := eLpNorm_add_le (f := u (φ k)) (g := (-1 : ℝ) • u (φ l)) (μ := μ.restrict Ω)
      (p := p) hp1
    have a2 := eLpNorm_add_le (f := g (φ k)) (g := (-1 : ℝ) • g (φ l)) (μ := μ.restrict Ω)
      (p := p) hp1
    rw [eLpNorm_const_smul] at a1 a2
    simp only [enorm_neg, enorm_one, one_mul] at a1 a2
    calc _ ≤ (eLpNorm (u (φ k)) p (μ.restrict Ω) + eLpNorm (u (φ l)) p (μ.restrict Ω)) +
          (eLpNorm (g (φ k)) p (μ.restrict Ω) + eLpNorm (g (φ l)) p (μ.restrict Ω)) :=
          add_le_add a1 a2
      _ = (eLpNorm (u (φ k)) p (μ.restrict Ω) + eLpNorm (g (φ k)) p (μ.restrict Ω)) +
          (eLpNorm (u (φ l)) p (μ.restrict Ω) + eLpNorm (g (φ l)) p (μ.restrict Ω)) := by ring
      _ ≤ K + K := add_le_add (hbd _) (hbd _)
  have hdiffp' : ∀ k l, eLpNorm (u (φ k) - u (φ l)) p' (μ.restrict Ω) ≤ C₀ * (K + K) := by
    intro k l
    have hD := (hW (φ k)).add hU ((hW (φ l)).smul (-1 : ℝ))
    have hFeq : u (φ k) - u (φ l) = u (φ k) + (-1 : ℝ) • u (φ l) := by
      funext x
      simp [sub_eq_add_neg]
    rw [hFeq]
    exact (hS hD).trans (mul_le_mul' le_rfl (hdiffbound k l))
  -- the `L^p` differences tend to `0`
  have hfst : Tendsto (fun x : ℕ × ℕ => x.1) atTop atTop := by
    rw [← Filter.prod_atTop_atTop_eq]
    exact Filter.tendsto_fst
  have hsnd : Tendsto (fun x : ℕ × ℕ => x.2) atTop atTop := by
    rw [← Filter.prod_atTop_atTop_eq]
    exact Filter.tendsto_snd
  have ha : Tendsto (fun x : ℕ × ℕ => eLpNorm (u (φ x.1) - u (φ x.2)) p (μ.restrict Ω)) atTop
      (𝓝 0) := by
    have h1 := (hlim.comp hfst).add (hlim.comp hsnd)
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun x => bot_le) fun x => ?_
    have hFeq : u (φ x.1) - u (φ x.2) = (u (φ x.1) - v) - (u (φ x.2) - v) := by
      funext y
      simp
    simp only [Function.comp_apply]
    rw [hFeq]
    exact eLpNorm_sub_le hp1
  -- interpolation
  have hB : (C₀ * (K + K)) ^ θ ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg hθ0.le
      (ENNReal.mul_lt_top hC₀ (ENNReal.add_lt_top.2 ⟨hK.lt_top, hK.lt_top⟩)).ne).ne
  have hlim3 : Tendsto (fun x : ℕ × ℕ =>
      eLpNorm (u (φ x.1) - u (φ x.2)) p (μ.restrict Ω) ^ (1 - θ) * (C₀ * (K + K)) ^ θ) atTop
      (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul_const
      ((ENNReal.continuous_rpow_const (y := 1 - θ)).tendsto 0 |>.comp ha) (Or.inr hB)
    rwa [Function.comp_def, ENNReal.zero_rpow_of_pos hθ1', zero_mul] at h1
  have hdiff0 : Tendsto (fun x : ℕ × ℕ =>
      eLpNorm (u (φ x.1) - u (φ x.2)) q (μ.restrict Ω)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim3
      (fun x => bot_le) fun x => ?_
    have hFm : AEStronglyMeasurable (u (φ x.1) - u (φ x.2)) (μ.restrict Ω) :=
      ((hwq x.1).sub (hwq x.2)).aestronglyMeasurable
    refine (eLpNorm_lyapunov (p₀ := p) (p₁ := p') (p_θ := q) hp0' hp'0' hθ0.le hθ1.le hrel
      hFm).trans ?_
    exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hdiffp' x.1 x.2) hθ0.le)
  obtain ⟨w, hw, hwlim⟩ := exists_limit_of_tendsto_sub (fun k => hwq k) hdiff0
  exact ⟨φ, w, hφ, hw, hwlim⟩

end Compactness

end

end AnalysisBase.Sobolev.OpenWeak
