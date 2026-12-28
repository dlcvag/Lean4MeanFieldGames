/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.LocalEnergySimonBound
import Papers.GomesRicciardi2026.LocalEnergySimonApprox
import Papers.GomesRicciardi2026.LocalEnergySimonTime
import Papers.GomesRicciardi2026.RelaxedExistenceMain

/-!
# The slices of a recovery sequence converge for almost every time, by Simon's theorem
(packet P15, `lem81`, paper 2246-2262)

Record: `docs/proposals/GR-UNIQUENESS-PAPER-WAY.md`. No new definition.

`slice_converge_simon` is the paper's argument as printed: `u^n` is bounded in `L¹(0,T;W^{1,r}(Ω))`
and `u^n_t` in `L¹(Q_T)`, so by Simon's compactness theorem a subsequence of `u^n` converges to `u`
in `L¹(0,T;L^{q'}(Ω))` and the slices converge in `L^{q'}(Ω)` for almost every `t`, by `hp4`
(`hp4_critical`); then `∫ u^n(t) m(t) → ∫ u(t) m(t)` by Hölder (2246-2258).

How each step is done:
* the recovery sequence is `C¹` on the closed cylinder; Simon's theorem of the library is for
  functions `C¹` on `ℝ^{N+1}`. `exists_global_c1_approx_all` gives global `C¹` approximants `ζ_k`
  within `1/(k+1)` uniformly on `Q̄_T`, with the gradient and the time derivative close in `L^r` and
  `L¹`; `simon_Lp_compact_approx` (library) is Simon's theorem for such sequences;
* the bound of `∇u^n` in `L^r` and of `u^n` in `L¹` are the strong convergences of
  `cor:strong_grad`; the bound of the values in `L¹(0,T;L^r)` is the Sobolev-Poincare inequality on
  `Ω` (`simon_hyps_of_bounds`); the bound of `u^n_t` in `L¹` is `dt_L1_bound`;
* the limit `F` of Simon is `u` because `u^n → u` in `L¹(Q_T)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ENNReal

namespace GomesRicciardiChallenge

section SimonMain

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ}
  {q r C Cd : ℝ}

/-- The core: as `slice_converge_simon`, with the convergences of `cor:strong_grad` replaced by the
bounds by `1` that they give from some index on. -/
theorem slice_converge_simon_core (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd)
    (hp4 : HypothesisUniqueness (n + 1) q r)
    {d : RelaxedData (n + 1)} (hd : d.IsAdmissible a b T H uT q r)
    {v : ℕ → C1Cyl a b T} {S : ℕ → SpaceTime (n + 1) → ℝ}
    (hvT : ∀ k, v k ∈ termSet a b T uT)
    (hHJ : ∀ k, ∀ z ∈ cylinder a b T, -((v k).dt z) + H z.2 ((v k).grad z) ≤ S k z)
    (hSmem : ∀ k, MemLp (S k) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T))
    (hS1 : Tendsto (fun k => eLpNorm (fun z => S k z - d.α z) (ENNReal.ofReal (conjExp q))
      (cylMeasure a b T)) atTop (𝓝 0))
    (hv1 : Tendsto (fun k => eLpNorm (fun z => (v k).val z - d.v z) 1 (cylMeasure a b T)) atTop
      (𝓝 0))
    (hv1b : ∀ k, eLpNorm (fun z => (v k).val z - d.v z) 1 (cylMeasure a b T) ≤ 1)
    (hvrb : ∀ k i, eLpNorm (fun z => (v k).grad z i - d.g z i)
      (ENNReal.ofReal r) (cylMeasure a b T) ≤ 1)
    {I0 : ℝ} (hI : Tendsto (fun k => ∫ x, (v k).val (0, x) * m0 x ∂(boxMeasure a b)) atTop
      (𝓝 I0))
    {m : SpaceTime (n + 1) → ℝ} (hmq : MemLp m (ENNReal.ofReal q) (cylMeasure a b T)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      Integrable (fun x => m (t, x) * d.v (t, x)) (boxMeasure a b) ∧
      Tendsto (fun k => ∫ x, m (t, x) * (v (ψ k)).val (t, x) ∂(boxMeasure a b)) atTop
        (𝓝 (∫ x, m (t, x) * d.v (t, x) ∂(boxMeasure a b))) := by
  classical
  have hab := hp.box_nondeg
  have hT := hp.time_pos
  have hq := hp.q_gt
  have hr1 : 1 ≤ r := hp.r_gt.le
  have hr0 : 0 < r := by linarith
  set μ := cylMeasure a b T with hμ
  set ν := boxMeasure a b with hν
  have hνe : ν = volume.restrict (Icc a b) := AnalysisBase.Domains.boxMeasure_eq_restrict_Icc a b
  have hμfin : IsFiniteMeasure μ := by
    rw [hμ, cylMeasure_eq_volume_prod]; infer_instance
  have hνfin : IsFiniteMeasure ν := by
    rw [hνe]; exact ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hr1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.2 hr1
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨hr1'⟩
  -- the measurable representative of `d.v`
  have hua : AEStronglyMeasurable d.v μ := hd.bv.integrable_u.aestronglyMeasurable
  set u : SpaceTime (n + 1) → ℝ := hua.mk d.v with hudef
  have hum : Measurable u := hua.stronglyMeasurable_mk.measurable
  have hue : d.v =ᵐ[μ] u := hua.ae_eq_mk
  -- the bound of the time derivatives
  obtain ⟨Bt, hBt⟩ := dt_L1_bound hp hpos hd.alpha_mem hvT hHJ hSmem hS1 hI
  -- the global `C¹` approximants
  have hex : ∀ k : ℕ, ∃ ζ : SpaceTime (n + 1) → ℝ, ContDiff ℝ 1 ζ ∧
      (∀ z ∈ closedCylinder a b T, |ζ z - (v k).val z| ≤ 1 / ((k : ℝ) + 1)) ∧
      (∀ i : Fin (n + 1), Integrable (fun z => |fderiv ℝ ζ z (0, Pi.single i 1) -
        (v k).grad z i| ^ r) μ ∧ ∫ z, |fderiv ℝ ζ z (0, Pi.single i 1) - (v k).grad z i| ^ r ∂μ
          ≤ 1 / ((k : ℝ) + 1)) ∧
      (Integrable (fun z => |fderiv ℝ ζ z (1, 0) - (v k).dt z|) μ ∧
        ∫ z, |fderiv ℝ ζ z (1, 0) - (v k).dt z| ∂μ ≤ 1 / ((k : ℝ) + 1)) :=
    fun k => exists_global_c1_approx_all hT hab (v k) hr1 (by positivity)
  choose ζ hζd hζu hζg hζt using hex
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hε
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hε1 : ∀ k, ε k ≤ 1 := fun k => by
    simp only [hε]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hae_closed : ∀ᵐ z ∂μ, z ∈ closedCylinder a b T := by
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    exact cylinder_subset_closedCylinder a b T hz
  have hζm : ∀ k, AEStronglyMeasurable (ζ k) μ := fun k => (hζd k).continuous.aestronglyMeasurable
  have hdζ : ∀ k i, AEStronglyMeasurable (fun z => fderiv ℝ (ζ k) z (0, Pi.single i 1)) μ :=
    fun k i => ((((hζd k).continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable
      ).aestronglyMeasurable
  have hdζt : ∀ k, AEStronglyMeasurable (fun z => fderiv ℝ (ζ k) z (1, 0)) μ :=
    fun k => ((((hζd k).continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable
      ).aestronglyMeasurable
  -- the bounds on the cylinder
  have hvm : ∀ k, AEStronglyMeasurable (fun z => (v k).val z) μ := fun k =>
    (v k).measurable_val.aestronglyMeasurable
  have hgm : ∀ k i, AEStronglyMeasurable (fun z => (v k).grad z i) μ := fun k i =>
    (v k).aestronglyMeasurable_der_apply (0, Pi.single i 1)
  have hgd : ∀ i, AEStronglyMeasurable (fun z => d.g z i) μ := fun i =>
    (hd.bv.integrable_g i).aestronglyMeasurable
  -- (a) the values
  have hζv : ∀ k, eLpNorm (fun z => ζ k z - (v k).val z) 1 μ ≤ μ Set.univ := by
    intro k
    have := eLpNorm_le_of_ae_bound (p := 1) (μ := μ) (f := fun z => ζ k z - (v k).val z)
      (C := 1) ((hζm k).sub (hvm k)) (by
        filter_upwards [hae_closed] with z hz
        rw [Real.norm_eq_abs]; exact (hζu k z hz).trans (hε1 k))
    simpa using this
  set M0 : ℝ≥0∞ := μ Set.univ + 1 + eLpNorm d.v 1 μ with hM0
  have hM0t : M0 ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.one_ne_top⟩, ?_⟩
    exact (memLp_one_iff_integrable.2 hd.bv.integrable_u).ne
  have h0 : ∀ k, ∫⁻ z, ‖ζ k z‖ₑ ∂μ ≤ M0 := by
    intro k
    rw [← eLpNorm_one_eq_lintegral_enorm (hζm k)]
    have e : ζ k = (fun z => ζ k z - (v k).val z) + (fun z => (v k).val z - d.v z) + d.v := by
      funext z; simp
    calc eLpNorm (ζ k) 1 μ = eLpNorm ((fun z => ζ k z - (v k).val z) +
          (fun z => (v k).val z - d.v z) + d.v) 1 μ := by rw [← e]
      _ ≤ eLpNorm ((fun z => ζ k z - (v k).val z) + (fun z => (v k).val z - d.v z)) 1 μ +
          eLpNorm d.v 1 μ := eLpNorm_add_le le_rfl
      _ ≤ (eLpNorm (fun z => ζ k z - (v k).val z) 1 μ +
          eLpNorm (fun z => (v k).val z - d.v z) 1 μ) + eLpNorm d.v 1 μ := by
          gcongr; exact eLpNorm_add_le le_rfl
      _ ≤ M0 := by
          have := hζv k
          have := hv1b k
          simp only [hM0]
          gcongr
  -- (b) the gradients
  set E : Fin (n + 1) → ℝ≥0∞ := fun i => eLpNorm (fun z => d.g z i) (ENNReal.ofReal r) μ with hE
  have hEt : ∀ i, E i ≠ ⊤ := fun i => (hd.grad_mem i).ne
  have hspace : ∀ k i, eLpNorm (fun z => fderiv ℝ (ζ k) z (0, Pi.single i 1) - (v k).grad z i)
      (ENNReal.ofReal r) μ ≤ 1 := by
    intro k i
    obtain ⟨hint, hle⟩ := hζg k i
    have hm : AEStronglyMeasurable (fun z => fderiv ℝ (ζ k) z (0, Pi.single i 1) -
        (v k).grad z i) μ := (hdζ k i).sub (hgm k i)
    rw [eLpNorm_ofReal_eq hr0 hm, lintegral_enorm_rpow_eq hr0 hint]
    calc ENNReal.ofReal (∫ z, |fderiv ℝ (ζ k) z (0, Pi.single i 1) - (v k).grad z i| ^ r ∂μ) ^
          (1 / r) ≤ ENNReal.ofReal 1 ^ (1 / r) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hle.trans (hε1 k))) (by positivity)
      _ = 1 := by simp
  set M1 : ℝ≥0∞ := ∑ i, (1 + 1 + E i) ^ r with hM1
  have hM1t : M1 ≠ ⊤ := by
    refine ENNReal.sum_ne_top.2 fun i _ => ENNReal.rpow_ne_top_of_nonneg hr0.le ?_
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.one_ne_top⟩,
      hEt i⟩
  have hx : ∀ k i, ∫⁻ z, ‖fderiv ℝ (ζ k) z (0, Pi.single i 1)‖ₑ ^ r ∂μ ≤ M1 := by
    intro k i
    rw [lintegral_enorm_rpow_eq_eLpNorm hr0 (hdζ k i)]
    have e : (fun z => fderiv ℝ (ζ k) z (0, Pi.single i 1)) =
        (fun z => fderiv ℝ (ζ k) z (0, Pi.single i 1) - (v k).grad z i) +
          (fun z => (v k).grad z i - d.g z i) + (fun z => d.g z i) := by
      funext z; simp
    have h3 : eLpNorm (fun z => fderiv ℝ (ζ k) z (0, Pi.single i 1)) (ENNReal.ofReal r) μ ≤
        1 + 1 + E i := by
      calc _ = eLpNorm ((fun z => fderiv ℝ (ζ k) z (0, Pi.single i 1) - (v k).grad z i) +
            (fun z => (v k).grad z i - d.g z i) + (fun z => d.g z i)) (ENNReal.ofReal r) μ := by
              rw [← e]
        _ ≤ eLpNorm ((fun z => fderiv ℝ (ζ k) z (0, Pi.single i 1) - (v k).grad z i) +
            (fun z => (v k).grad z i - d.g z i)) (ENNReal.ofReal r) μ + E i :=
            eLpNorm_add_le hr1'
        _ ≤ (eLpNorm (fun z => fderiv ℝ (ζ k) z (0, Pi.single i 1) - (v k).grad z i)
              (ENNReal.ofReal r) μ + eLpNorm (fun z => (v k).grad z i - d.g z i)
              (ENNReal.ofReal r) μ) + E i := by
            gcongr; exact eLpNorm_add_le hr1'
        _ ≤ 1 + 1 + E i := by
            gcongr
            · exact hspace k i
            · exact hvrb k i
    exact (ENNReal.rpow_le_rpow h3 hr0.le).trans
      (Finset.single_le_sum (f := fun i => (1 + 1 + E i) ^ r) (fun _ _ => zero_le)
        (Finset.mem_univ i))
  -- (c) the time derivatives
  have hdtI : ∀ k, Integrable (fun z => (v k).dt z) μ := fun k => by
    rw [hμ, cylMeasure_eq_volume_prod]; exact (v k).integrable_dt_prod
  set M2 : ℝ≥0∞ := 1 + ENNReal.ofReal Bt with hM2
  have ht : ∀ k, ∫⁻ z, ‖fderiv ℝ (ζ k) z (1, 0)‖ₑ ∂μ ≤ M2 := by
    intro k
    obtain ⟨hint, hle⟩ := hζt k
    rw [← eLpNorm_one_eq_lintegral_enorm (hdζt k)]
    have e : (fun z => fderiv ℝ (ζ k) z (1, 0)) = (fun z => fderiv ℝ (ζ k) z (1, 0) - (v k).dt z) +
        (fun z => (v k).dt z) := by funext z; simp
    rw [e]
    refine (eLpNorm_add_le le_rfl).trans ?_
    rw [hM2]
    gcongr
    · have hm : AEStronglyMeasurable (fun z => fderiv ℝ (ζ k) z (1, 0) - (v k).dt z) μ :=
        (hdζt k).sub (hdtI k).aestronglyMeasurable
      have hg : Integrable (fun z => fderiv ℝ (ζ k) z (1, 0) - (v k).dt z) μ :=
        (integrable_norm_iff hm).1 (by simpa [Real.norm_eq_abs] using hint)
      rw [eLpNorm_one_eq_lintegral_enorm hm, ← ofReal_integral_norm_eq_lintegral_enorm hg]
      simp only [Real.norm_eq_abs]
      calc ENNReal.ofReal (∫ z, |fderiv ℝ (ζ k) z (1, 0) - (v k).dt z| ∂μ) ≤ ENNReal.ofReal 1 :=
            ENNReal.ofReal_le_ofReal (hle.trans (hε1 k))
        _ = 1 := ENNReal.ofReal_one
    · rw [eLpNorm_one_eq_lintegral_enorm (hdtI k).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm (hdtI k)]
      simp only [Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (hBt k)
  have hMt : M0 + M1 + M2 ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hM0t, hM1t⟩, ?_⟩
    exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩
  obtain ⟨CS, hS0, hSx, hSt⟩ := simon_hyps_of_bounds (a := a) (b := b) (T := T) hab hr1 hζd hMt
    (fun k => (h0 k).trans (le_self_add.trans le_self_add))
    (fun k i => (hx k i).trans (le_add_self.trans le_self_add))
    (fun k => (ht k).trans le_add_self)
  -- Simon's theorem
  have hq0 : 0 < conjExp q := by linarith [one_lt_conjExp hq]
  have hp1 : 1 ≤ ENNReal.ofReal (conjExp q) := ENNReal.one_le_ofReal.2 (one_lt_conjExp hq).le
  have hclose : ∀ k, ∀ z ∈ Icc (Fin.cons 0 a : Fin (n + 1 + 1) → ℝ) (Fin.cons T b),
      |toCons (v k).val z - toCons (ζ k) z| ≤ ε k := by
    intro k z hz
    have h1 := hz.1
    have h2 := hz.2
    have a0 : (0 : ℝ) ≤ z 0 := by simpa using h1 0
    have a1 : z 0 ≤ T := by simpa using h2 0
    have a2 : a ≤ fun i => z i.succ := fun i => by simpa using h1 i.succ
    have a3 : (fun i => z i.succ) ≤ b := fun i => by simpa using h2 i.succ
    have hmem : ((z 0, fun i => z i.succ) : SpaceTime (n + 1)) ∈ closedCylinder a b T := by
      rw [closedCylinder_eq_Icc_gen]
      exact ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
    have := hζu k _ hmem
    rw [abs_sub_comm]
    exact this
  obtain ⟨F, φ, hFm, hφ, -, hFconv, ψ, hψ, hψae⟩ :=
    AnalysisBase.TimeSpaces.simon_Lp_compact_approx (a := a) (b := b) hab T
      (r := ENNReal.ofReal r) ENNReal.ofReal_ne_top hp1 ENNReal.ofReal_ne_top
      (hp4_critical hq hp4) (ζ := fun k => toCons (ζ k)) (fun k => contDiff_toCons (hζd k))
      hS0 hSx hSt (w := fun k => toCons (v k).val)
      (fun k => measurable_toCons (v k).measurable_val) hε0 hclose
  rw [← hνe] at hFconv hψae
  set p' : ℝ≥0∞ := ENNReal.ofReal (conjExp q) with hp'
  have hwm : ∀ k, Measurable (toCons (v k).val) := fun k =>
    measurable_toCons (v k).measurable_val
  have hum' : Measurable (toCons u) := measurable_toCons hum
  have hc0 : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p'.toReal := by
    rw [hp', ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_one]
    have := inv_le_one_of_one_le₀ (one_lt_conjExp hq).le
    simp only [one_div, inv_one]; linarith
  set c : ℝ≥0∞ := ν Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p'.toReal) with hc
  have hct : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hc0 (measure_ne_top _ _)
  -- the identification of the limit: `F = u` (the limit of Simon is `u`, since `u^n → u` in `L¹`)
  set s' : ℕ → ℝ → ℝ≥0∞ := fun k t =>
    eLpNorm (fun x => toCons (v (φ k)).val (Fin.cons t x) - F (Fin.cons t x)) 1 ν with hs'
  set s : ℕ → ℝ → ℝ≥0∞ := fun k t =>
    eLpNorm (fun x => toCons (v (φ k)).val (Fin.cons t x) - toCons u (Fin.cons t x)) 1 ν with hs
  set Lf : ℝ → ℝ≥0∞ := fun t =>
    eLpNorm (fun x => F (Fin.cons t x) - toCons u (Fin.cons t x)) 1 ν with hLf
  have hs'm : ∀ k, Measurable (s' k) := fun k =>
    AnalysisBase.TimeSpaces.measurable_sliceNorm ν ((hwm _).sub hFm) one_ne_zero
      ENNReal.one_ne_top
  have hsm : ∀ k, Measurable (s k) := fun k =>
    AnalysisBase.TimeSpaces.measurable_sliceNorm ν ((hwm _).sub hum') one_ne_zero
      ENNReal.one_ne_top
  have hLm : Measurable Lf :=
    AnalysisBase.TimeSpaces.measurable_sliceNorm ν (hFm.sub hum') one_ne_zero ENNReal.one_ne_top
  have hs'le : ∀ k t, s' k t ≤ eLpNorm (fun x => toCons (v (φ k)).val (Fin.cons t x) -
      F (Fin.cons t x)) p' ν * c := fun k t =>
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1
      ((((hwm _).sub hFm).comp
        (AnalysisBase.TimeSpaces.continuous_cons t).measurable).aestronglyMeasurable)
  have hLle : ∀ k t, Lf t ≤ s' k t + s k t := by
    intro k t
    have e : (fun x => F (Fin.cons t x) - toCons u (Fin.cons t x)) =
        (fun x => toCons (v (φ k)).val (Fin.cons t x) - toCons u (Fin.cons t x)) -
          (fun x => toCons (v (φ k)).val (Fin.cons t x) - F (Fin.cons t x)) := by
      funext x; simp
    simp only [hLf]
    rw [e]
    calc _ ≤ s k t + s' k t := eLpNorm_sub_le le_rfl
      _ = s' k t + s k t := add_comm _ _
  have hsint : Tendsto (fun k => ∫⁻ t in Icc 0 T, s k t) atTop (𝓝 0) := by
    have e : ∀ k, ∫⁻ t in Icc 0 T, s k t = eLpNorm (fun z => (v (φ k)).val z - u z) 1 μ := by
      intro k
      have hmk : Measurable (fun z => (v (φ k)).val z - u z) := (v (φ k)).measurable_val.sub hum
      have := lintegral_slice_eLpNorm_one (a := a) (b := b) (T := T) hmk
      rw [eLpNorm_one_eq_lintegral_enorm hmk.aestronglyMeasurable, ← this]
      refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      simp only [hs, toCons_cons]
      rfl
    simp only [e]
    have := hv1.comp hφ.tendsto_atTop
    refine this.congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [hue] with z hz
    simp only [hz]
  have hs'int : Tendsto (fun k => ∫⁻ t in Icc 0 T, s' k t) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul_const hFconv (Or.inr hct)
    rw [zero_mul] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun k => bot_le)
      (fun k => ?_)
    rw [← lintegral_mul_const' c _ hct]
    exact lintegral_mono fun t => hs'le k t
  have hLint : ∫⁻ t in Icc 0 T, Lf t = 0 := by
    have hx : ∀ k, ∫⁻ t in Icc 0 T, Lf t ≤
        (∫⁻ t in Icc 0 T, s' k t) + ∫⁻ t in Icc 0 T, s k t := fun k => by
      rw [← lintegral_add_left (hs'm k)]
      exact lintegral_mono fun t => hLle k t
    have hlim := hs'int.add hsint
    rw [add_zero] at hlim
    exact le_antisymm (ge_of_tendsto' hlim hx) bot_le
  have hL0 : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Lf t = 0 :=
    (lintegral_eq_zero_iff hLm).1 hLint
  -- the conclusion
  refine ⟨fun j => φ (ψ j), hφ.comp hψ, ?_⟩
  have hmq' := ae_memLp_slice (a := a) (b := b) (T := T) (p := ENNReal.ofReal q)
    (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top hmq
  have hue' := ae_slice_congr (a := a) (b := b) (T := T) hue
  have hψae' : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), Tendsto (fun j => eLpNorm
      (fun x => toCons (v (φ (ψ j))).val (Fin.cons t x) - F (Fin.cons t x)) p' ν) atTop (𝓝 0) :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hψae
  have hL0' : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), Lf t = 0 :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hL0
  filter_upwards [hψae', hL0', hmq', hue', ae_restrict_mem measurableSet_Ioo] with t htψ htL htm
    htu ht
  have hmeasL : AEStronglyMeasurable (fun x => F (Fin.cons t x) - toCons u (Fin.cons t x)) ν :=
    ((hFm.sub hum').comp
      (AnalysisBase.TimeSpaces.continuous_cons t).measurable).aestronglyMeasurable
  have htF : (fun x => F (Fin.cons t x)) =ᵐ[ν] fun x => u (t, x) := by
    have := (eLpNorm_eq_zero_iff one_ne_zero).1 htL
    filter_upwards [this] with x hx
    have hx' : F (Fin.cons t x) - toCons u (Fin.cons t x) = 0 := hx
    rw [toCons_cons] at hx'
    linarith
  have hconv : Tendsto (fun j => eLpNorm (fun x => (v (φ (ψ j))).val (t, x) - u (t, x)) p' ν)
      atTop (𝓝 0) := by
    refine htψ.congr fun j => eLpNorm_congr_ae ?_
    filter_upwards [htF] with x hx
    simp only [toCons_cons, hx]
  have hVb : ∀ j, MemLp (fun x => (v (φ (ψ j))).val (t, x)) p' ν := by
    intro j
    have hcont : ContinuousOn (fun x => (v (φ (ψ j))).val (t, x)) (Icc a b) :=
      (v (φ (ψ j))).continuousOn_val_Icc.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨⟨ht.1.le, ht.2.le⟩, hx⟩)
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hcont
    refine MemLp.of_bound (((v (φ (ψ j))).measurable_val.comp
      measurable_prodMk_left).aestronglyMeasurable) B ?_
    rw [hνe]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hB x hx
  obtain ⟨hint, hlim⟩ := pairing_tendsto_of_Lp (μ := ν) hq htm (V := fun j x =>
    (v (φ (ψ j))).val (t, x)) (U := fun x => u (t, x)) hVb
    ((hum.comp measurable_prodMk_left).aestronglyMeasurable) hconv
  refine ⟨hint.congr ?_, ?_⟩
  · filter_upwards [htu] with x hx
    simp only [hx]
  · have hI' : ∫ x, m (t, x) * d.v (t, x) ∂ν = ∫ x, m (t, x) * u (t, x) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [htu] with x hx
      simp only [hx]
    rw [hI']
    exact hlim

/-- **The slices of the recovery sequence converge for almost every time** (paper 2246-2258): a
subsequence of the recovery sequence of `cor:strong_grad` has `∫_Ω m(t) v_k(t) → ∫_Ω m(t) u(t)` for
almost every `t`, and `m(t) u(t)` is integrable. Simon's compactness theorem and `hp4` (see the
file header). -/
theorem slice_converge_simon (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd)
    (hp4 : HypothesisUniqueness (n + 1) q r)
    {d : RelaxedData (n + 1)} (hd : d.IsAdmissible a b T H uT q r)
    {v : ℕ → C1Cyl a b T} {S : ℕ → SpaceTime (n + 1) → ℝ}
    (hvT : ∀ k, v k ∈ termSet a b T uT)
    (hHJ : ∀ k, ∀ z ∈ cylinder a b T, -((v k).dt z) + H z.2 ((v k).grad z) ≤ S k z)
    (hSmem : ∀ k, MemLp (S k) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T))
    (hS1 : Tendsto (fun k => eLpNorm (fun z => S k z - d.α z) (ENNReal.ofReal (conjExp q))
      (cylMeasure a b T)) atTop (𝓝 0))
    (hv1 : Tendsto (fun k => eLpNorm (fun z => (v k).val z - d.v z) 1 (cylMeasure a b T)) atTop
      (𝓝 0))
    (hvr : ∀ i, Tendsto (fun k => eLpNorm (fun z => (v k).grad z i - d.g z i)
      (ENNReal.ofReal r) (cylMeasure a b T)) atTop (𝓝 0))
    {I0 : ℝ} (hI : Tendsto (fun k => ∫ x, (v k).val (0, x) * m0 x ∂(boxMeasure a b)) atTop
      (𝓝 I0))
    {m : SpaceTime (n + 1) → ℝ} (hmq : MemLp m (ENNReal.ofReal q) (cylMeasure a b T)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      Integrable (fun x => m (t, x) * d.v (t, x)) (boxMeasure a b) ∧
      Tendsto (fun k => ∫ x, m (t, x) * (v (ψ k)).val (t, x) ∂(boxMeasure a b)) atTop
        (𝓝 (∫ x, m (t, x) * d.v (t, x) ∂(boxMeasure a b))) := by
  -- from some index on the strong convergences give the bounds by `1`
  have hev : ∀ᶠ k in atTop, eLpNorm (fun z => (v k).val z - d.v z) 1 (cylMeasure a b T) < 1 ∧
      ∀ i, eLpNorm (fun z => (v k).grad z i - d.g z i) (ENNReal.ofReal r)
        (cylMeasure a b T) < 1 :=
    (hv1.eventually (gt_mem_nhds zero_lt_one)).and
      (Filter.eventually_all.2 fun i => (hvr i).eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 hev
  have hsh : Tendsto (fun k : ℕ => k + k0) atTop atTop := tendsto_add_atTop_nat k0
  obtain ⟨ψ, hψ, hae⟩ := slice_converge_simon_core hp hpos hp4 hd (v := fun k => v (k + k0))
    (S := fun k => S (k + k0)) (fun k => hvT _) (fun k => hHJ _) (fun k => hSmem _)
    (hS1.comp hsh) (hv1.comp hsh) (fun k => (hk0 (k + k0) (by omega)).1.le)
    (fun k i => (hk0 (k + k0) (by omega)).2 i |>.le) (hI.comp hsh) hmq
  exact ⟨fun j => ψ j + k0, hψ.add_const k0, hae⟩

end SimonMain

end GomesRicciardiChallenge
end
