/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.BoxSobolevTrace
import AnalysisBase.Sobolev.BoxRellich

/-!
# Rellich's theorem for `W^{1,p}` of a box

A bounded sequence in `W^{1,p}(Ω)`, `1 ≤ p < ∞`, on a nondegenerate box has a subsequence that
converges in `L^p(Ω)` (Evans, §5.7, Theorem 1 with `q = p`; Brezis, Theorem 9.16). The proof
approximates each term by a smooth function (`BoxSobolevDensity`) and applies the `C¹` Rellich
theorem `box_c1_rellich_subsequence`.

* `boxW1p_rellich`: the compactness statement.
* `tendsto_value_of_weak`: if a bounded sequence converges weakly in `W^{1,p}`, then the functions
  converge strongly in `L^p` to the function of the weak limit (identification of the limit).
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev.BoxSobolev

noncomputable section

set_option linter.unusedSectionVars false

variable {n : ℕ} {a b : Fin (n + 1) → ℝ}

theorem eLpNorm_coe_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (w : Lp ℝ p μ) : eLpNorm (⇑w) p μ = ENNReal.ofReal ‖w‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]


/-- **Rellich's theorem for `W^{1,p}` of a box.** A bounded sequence in `W^{1,p}(Ω)`,
`1 ≤ p < ∞`, has a subsequence whose functions converge in `L^p(Ω)`. -/
theorem boxW1p_rellich (hlt : ∀ i, a i < b i) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {u : ℕ → BoxW1p a b p} (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (f : Lp ℝ p (boxMeasure a b)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => value (u (φ k))) atTop (𝓝 f) := by
  have hp : 1 ≤ p := Fact.out
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hu
  have hex : ∀ k : ℕ, ∃ ψ : smoothSub n,
      dist (u k) (smoothToW hlt p ψ) < 1 / ((k : ℝ) + 1) :=
    fun k => (denseRange_smoothToW hlt hp_top).exists_dist_lt (u k) (by positivity)
  choose ψ hψ using hex
  have hnorm : ∀ k, ‖smoothToW hlt p (ψ k)‖ ≤ C + 1 := by
    intro k
    have h1 := hψ k
    rw [dist_eq_norm] at h1
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    calc ‖smoothToW hlt p (ψ k)‖ = ‖u k - (u k - smoothToW hlt p (ψ k))‖ := by simp
      _ ≤ ‖u k‖ + ‖u k - smoothToW hlt p (ψ k)‖ := norm_sub_le _ _
      _ ≤ C + 1 := add_le_add (hC _ ⟨k, rfl⟩) (h1.le.trans h2)
  have hlp : ∀ k, MemLp (ψ k).1 p (volume.restrict (Icc a b)) := by
    intro k
    have hc : ContinuousOn (ψ k).1 (Icc a b) := (contDiff_smoothSub (ψ k)).continuous.continuousOn
    have := (memLp_top_boxMeasure_of_continuousOn a b hc).mono_exponent
      (le_top : p ≤ ⊤)
    rwa [boxMeasure_eq_restrict_Icc] at this
  have hbound : ∀ k, eLpNorm (ψ k).1 p (volume.restrict (Icc a b)) +
      ∑ i : Fin (n + 1), eLpNorm (fun x => fderiv ℝ (ψ k).1 x (Pi.single i 1)) p
        (volume.restrict (Icc a b)) ≤ ENNReal.ofReal (((n : ℝ) + 2) * (C + 1)) := by
    intro k
    have hM : ENNReal.ofReal ‖smoothToW hlt p (ψ k)‖ ≤ ENNReal.ofReal (C + 1) :=
      ENNReal.ofReal_le_ofReal (hnorm k)
    rw [← boxMeasure_eq_restrict_Icc]
    have h0 := (eLpNorm_smooth_le_norm hlt (ψ k)).trans hM
    have h1 := fun i => (eLpNorm_partial_smooth_le_norm hlt (ψ k) i).trans hM
    calc _ ≤ ENNReal.ofReal (C + 1) + ∑ _i : Fin (n + 1), ENNReal.ofReal (C + 1) :=
          add_le_add h0 (Finset.sum_le_sum fun i _ => h1 i)
      _ = ENNReal.ofReal (((n : ℝ) + 2) * (C + 1)) := by
        have hC1 : 0 ≤ C + 1 := by
          have := hnorm 0
          linarith [norm_nonneg (smoothToW hlt p (ψ 0))]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add n.cast_nonneg (by norm_num),
          ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
        push_cast
        ring
  obtain ⟨f, φ, hφ, hconv⟩ := box_c1_rellich_subsequence a b
    (u := fun k => (ψ k).1) (fun k => (contDiff_smoothSub (ψ k)).of_le (by simp)) hlp hbound
  obtain ⟨F, hF⟩ : ∃ F : (Fin (n + 1) → ℝ) → ℝ, F = ⇑f := ⟨_, rfl⟩
  have hfm : MemLp F p (boxMeasure a b) := by
    rw [hF, boxMeasure_eq_restrict_Icc]; exact Lp.memLp f
  refine ⟨hfm.toLp F, φ, hφ, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hconv
  have h2' : Tendsto (fun k => eLpNorm (fun x => (ψ (φ k)).1 x - F x) p
      (volume.restrict (Icc a b))) atTop (𝓝 0) := by
    refine h2.congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hlp (φ k))] with x hx
    simp [hx, hF]
  rw [← boxMeasure_eq_restrict_Icc] at h2'
  have h1 : Tendsto (fun k => ENNReal.ofReal ((((φ k : ℕ) : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    simpa using ENNReal.tendsto_ofReal this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h1.add h2')
    (fun k => bot_le) (fun k => ?_)
  have hk1 : eLpNorm (fun x => ⇑(value (u (φ k))) x - (ψ (φ k)).1 x) p (boxMeasure a b) ≤
      ENNReal.ofReal ((((φ k : ℕ) : ℝ) + 1)⁻¹) := by
    have e1 : (fun x => ⇑(value (u (φ k))) x - (ψ (φ k)).1 x) =ᵐ[boxMeasure a b]
        ⇑(value (u (φ k) - smoothToW hlt p (ψ (φ k)))) := by
      filter_upwards [Lp.coeFn_sub (value (u (φ k))) (value (smoothToW hlt p (ψ (φ k)))),
        value_ofContDiffAt (fun i => (hlt i).le) (contDiffAt_smooth (ψ (φ k))) p] with x h1 h2
      rw [map_sub, h1, Pi.sub_apply]
      exact congrArg (fun y => value (u (φ k)) x - y) h2.symm
    rw [eLpNorm_congr_ae e1, eLpNorm_coe_eq]
    refine ENNReal.ofReal_le_ofReal ((norm_value_le _).trans ?_)
    have := hψ (φ k)
    rw [dist_eq_norm, one_div] at this
    exact this.le
  have hf' : (⇑(hfm.toLp F) : (Fin (n + 1) → ℝ) → ℝ) =ᵐ[boxMeasure a b] F :=
    MemLp.coeFn_toLp hfm
  have e3 : eLpNorm (⇑(value (u (φ k))) - ⇑(hfm.toLp F)) p (boxMeasure a b) =
      eLpNorm (fun x => ⇑(value (u (φ k))) x - F x) p (boxMeasure a b) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [hf'] with x hx
    simp [hx]
  rw [e3]
  refine (eLpNorm_sub_le_add hp (fun x => ⇑(value (u (φ k))) x) (fun x => F x)
    (fun x => (ψ (φ k)).1 x)).trans ?_
  exact add_le_add hk1 le_rfl

/-- **Identification of the weak limit.** If a bounded sequence converges weakly in `W^{1,p}(Ω)`,
then its functions converge strongly in `L^p(Ω)` to the function of the weak limit. -/
theorem tendsto_value_of_weak (hlt : ∀ i, a i < b i) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {u : ℕ → BoxW1p a b p} {v : BoxW1p a b p} (hu : Bornology.IsBounded (Set.range u))
    (hweak : ∀ F : StrongDual ℝ (BoxW1p a b p), Tendsto (fun k => F (u k)) atTop (𝓝 (F v))) :
    Tendsto (fun k => value (u k)) atTop (𝓝 (value v)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hbd : Bornology.IsBounded (Set.range (u ∘ ns)) :=
    hu.subset (Set.range_comp_subset_range ns u)
  obtain ⟨f, φ, hφ, hf⟩ := boxW1p_rellich hlt hp_top hbd
  refine ⟨φ, ?_⟩
  have hfv : f = value v := by
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun G => ?_
    have h1 : Tendsto (fun k => G (value (u (ns (φ k))))) atTop (𝓝 (G f)) :=
      (G.continuous.tendsto f).comp hf
    have h2 : Tendsto (fun k => G (value (u (ns (φ k))))) atTop (𝓝 (G (value v))) :=
      (hweak (G.comp value)).comp (hns.comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  rw [hfv] at hf
  exact hf

end

end AnalysisBase.Sobolev.BoxSobolev
