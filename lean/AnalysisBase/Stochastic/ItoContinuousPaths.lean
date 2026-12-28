/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral
import AnalysisBase.Stochastic.ItoIsometry
import AnalysisBase.Stochastic.ItoDensity
import AnalysisBase.Stochastic.ItoIntegralSplit
import AnalysisBase.Stochastic.ElementaryIntegralProcess
import AnalysisBase.Stochastic.MartingaleUniformLimit

/-!
# The Itô integral has a continuous version (Øksendal, Theorem 3.2.5)

For a real Brownian motion `B` for a filtration `ℱ` with continuous paths and a process
`f ∈ V(0, T)`, the Itô integral `t ↦ ∫_0^t f dB` of Øksendal, *Stochastic Differential
Equations*, Definition 3.1.6, has a version whose paths are continuous on `[0, T]`
(Theorem 3.2.5).

The proof is Øksendal's. Choose elementary processes `φₙ` with
`‖φₙ - f‖_{L²(dt ⊗ P)} ≤ 8⁻ⁿ` on `[0, T] × Ω`, by the density of the elementary processes. The
indefinite integral `Iₙ(t) = ∫_0^t φₙ dB` of `φₙ` is the explicit process
`elementaryIntegralProcess B φₙ t`: the restriction of `φₙ` to `[0, t]` is the elementary
process of the parts of its generators on `[0, t]`, whose integrals are those of the indefinite
integral. So `Iₙ` is a martingale with continuous paths, and by the Itô isometry on `[0, t]`,
`‖Iₙ(t) - ∫_0^t f dB‖_{L²(P)} ≤ ‖φₙ - f‖ ≤ 8⁻ⁿ` for `t ≤ T` and
`E[(Iₙ₊₁(T) - Iₙ(T))²] ≤ 4 · 64⁻ⁿ`. Doob's maximal inequality and Borel–Cantelli then make `Iₙ`
converge uniformly on `[0, T]` almost surely, and its limit is the continuous version.

## Main results

* `AnalysisBase.Stochastic.itoIntegralRestrict_elementaryEmbedding_ae_eq`: the Itô integral on
  `[S, t]` of an elementary process on `[S, T]` is its indefinite integral at time `t`.
* `AnalysisBase.Stochastic.itoIntegral_eq_itoIntegralRestrict`: the Itô integral on `[S, t]` of
  `f ∈ V(S, T)` is the integral of the restriction of its class to `[S, t] × Ω`.
* `AnalysisBase.Stochastic.norm_itoIntegralRestrict_le`: the integral on a subinterval of the
  restriction of a class is at most the class in norm.
* `AnalysisBase.Stochastic.exists_continuousOn_version_itoIntegral`: the Itô integral has a
  version with continuous paths on `[0, T]` (Øksendal, Theorem 3.2.5).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ## The indefinite integral of an elementary process is its Itô integral on `[S, t]` -/

section Bridge

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω}

/-- `itoIntegralRestrict` is `itoIntegralCLM` at the restriction of the class. -/
lemma itoIntegralRestrict_apply [SFinite P]
    (hdense : ∀ a b : ℝ≥0, itoClass ℱ P a b ≤ elementaryClosure ℱ P a b) {S T S' T' : ℝ≥0}
    (hS : S' ≤ S) (hT : T ≤ T') (Z : elementaryClosure ℱ P S' T') :
    itoIntegralRestrict B ℱ P hdense hS hT Z =
      itoIntegralCLM B ℱ P S T ⟨restrictL2 (timeVolume_prod_le hS hT) Z,
        restrictL2_mem_elementaryClosure hdense hS hT Z.2⟩ :=
  rfl

/-- The restriction of a class to a smaller measure is at most the class in norm. -/
lemma norm_restrictL2_le {α : Type*} {mα : MeasurableSpace α} {μ ν : Measure α} (h : ν ≤ μ)
    (Z : Lp ℝ 2 μ) : ‖restrictL2 h Z‖ ≤ ‖Z‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (restrictL2_ae_eq h Z)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top Z) (eLpNorm_mono_measure _ h)

/-- **The Itô integral on a subinterval is a contraction**: given density, the Itô integral on
`[S, T]` of the restriction of a class `Z` in the closure of the elementary processes on
`[S', T']` has `L²(P)` norm at most that of `Z`. -/
theorem norm_itoIntegralRestrict_le [SFinite P] (hB : IsFilteredPreBrownianReal B ℱ P)
    (hdense : ∀ a b : ℝ≥0, itoClass ℱ P a b ≤ elementaryClosure ℱ P a b) {S T S' T' : ℝ≥0}
    (hS : S' ≤ S) (hT : T ≤ T') (Z : elementaryClosure ℱ P S' T') :
    ‖itoIntegralRestrict B ℱ P hdense hS hT Z‖ ≤ ‖(Z : Lp ℝ 2 ((timeVolume S' T').prod P))‖ := by
  rw [itoIntegralRestrict_apply, norm_itoIntegralCLM hB]
  exact norm_restrictL2_le _ _

/-- The restriction to `[S, U] × Ω` of an elementary process on `[S, T]` is the elementary process
of the parts of its generators on `[S, U]`. -/
lemma restrictL2_elementaryEmbedding [IsFiniteMeasure P] {S U T : ℝ≥0} (hSU : S ≤ U)
    (hUT : U ≤ T) (Φ : ElementaryGen ℱ S T →₀ ℝ) :
    restrictL2 (timeVolume_prod_le le_rfl hUT) (elementaryEmbedding ℱ P S T Φ) =
      elementaryEmbedding ℱ P S U (Φ.mapDomain fun g ↦ g.splitLeft U hSU) := by
  induction Φ using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.mapDomain_zero]
  | add φ ψ hφ hψ => rw [map_add, map_add, hφ, hψ, Finsupp.mapDomain_add, map_add]
  | single g c =>
    rw [Finsupp.mapDomain_single, elementaryEmbedding, Finsupp.linearCombination_single,
      map_smul, g.restrictL2_toLp_splitLeft hSU hUT, elementaryEmbedding,
      Finsupp.linearCombination_single]

/-- The integrand `e' (B_{b ∧ U} - B_{a ∧ U})` of the part on `[S, U]` of a generator
`e 1_{[a, b)}` is its indefinite integral at time `U`, at every `ω`. -/
lemma ElementaryGen.splitLeft_integrand_eq {S T : ℝ≥0} (g : ElementaryGen ℱ S T) (B : ℝ≥0 → Ω → ℝ)
    {U : ℝ≥0} (hSU : S ≤ U) (ω : Ω) :
    (g.splitLeft U hSU).e ω * (B (g.splitLeft U hSU).b ω - B (g.splitLeft U hSU).a ω) =
      g.integralProcess B U ω := by
  change (if g.a ≤ U then g.e else 0) ω * (B (min g.b U) ω - B (min g.a U) ω) =
    g.e ω * (B (min g.b U) ω - B (min g.a U) ω)
  split_ifs with h
  · rfl
  · have h1 : min g.a U = U := min_eq_right (not_le.1 h).le
    have h2 : min g.b U = U := min_eq_right ((not_le.1 h).le.trans g.a_le_b)
    rw [h1, h2, sub_self, mul_zero, mul_zero]

/-- `itoIntegralCLM` at a class equal to an elementary process is its elementary integral. -/
lemma itoIntegralCLM_eq_elementaryIntegral_of_eq (hB : IsFilteredPreBrownianReal B ℱ P)
    {S T : ℝ≥0} {X : Lp ℝ 2 ((timeVolume S T).prod P)} (hX : X ∈ elementaryClosure ℱ P S T)
    {φ : ElementaryGen ℱ S T →₀ ℝ} (h : X = elementaryEmbedding ℱ P S T φ) :
    itoIntegralCLM B ℱ P S T ⟨X, hX⟩ = elementaryIntegral B ℱ P S T φ := by
  subst h
  exact itoIntegralCLM_elementaryEmbedding hB φ

/-- **The indefinite integral of an elementary process is its Itô integral**: given density, the
Itô integral on `[S, t]` of an elementary process `φ` on `[S, T]`, `S ≤ t ≤ T`, is almost surely
its indefinite integral `elementaryIntegralProcess B φ t` (Øksendal, proof of Theorem 3.2.5). -/
theorem itoIntegralRestrict_elementaryEmbedding_ae_eq [IsFiniteMeasure P]
    (hB : IsFilteredPreBrownianReal B ℱ P)
    (hdense : ∀ a b : ℝ≥0, itoClass ℱ P a b ≤ elementaryClosure ℱ P a b) {S t T : ℝ≥0}
    (hSt : S ≤ t) (htT : t ≤ T) (Φ : ElementaryGen ℱ S T →₀ ℝ) :
    itoIntegralRestrict B ℱ P hdense (le_refl S) htT ⟨elementaryEmbedding ℱ P S T Φ,
        Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ Φ)⟩ =ᵐ[P]
      elementaryIntegralProcess B Φ t := by
  rw [itoIntegralRestrict_apply, itoIntegralCLM_eq_elementaryIntegral_of_eq hB _
    (restrictL2_elementaryEmbedding hSt htT Φ)]
  filter_upwards [elementaryIntegral_ae_eq hB (Φ.mapDomain fun g ↦ g.splitLeft t hSt)] with ω hω
  rw [hω, elementaryIntegralProcess,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  simp only [ElementaryGen.splitLeft_integrand_eq]

/-- **The Itô integral on `[S, t]` of `f ∈ V(S, T)`**, `t ≤ T`, is, given density, the Itô integral
on `[S, t]` of the restriction to `[S, t] × Ω` of the class of `f` on `[S, T]`. -/
theorem itoIntegral_eq_itoIntegralRestrict [IsFiniteMeasure P]
    (hdense : ∀ a b : ℝ≥0, itoClass ℱ P a b ≤ elementaryClosure ℱ P a b) {S t T : ℝ≥0}
    (htT : t ≤ T) {f : ℝ≥0 → Ω → ℝ} (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume S T).prod P)) :
    itoIntegral B ℱ P S t f = itoIntegralRestrict B ℱ P hdense (le_refl S) htT
      ⟨hf.toLp _, hdense S T (mem_itoClass.2 ⟨f, hfm, hfa, hf.coeFn_toLp⟩)⟩ := by
  have hft : MemLp (Function.uncurry f) 2 ((timeVolume S t).prod P) :=
    hf.mono_measure (timeVolume_prod_le le_rfl htT)
  have hcl : hft.toLp _ ∈ elementaryClosure ℱ P S t :=
    hdense S t (mem_itoClass.2 ⟨f, hfm, hfa, hft.coeFn_toLp⟩)
  rw [itoIntegral, dite_eq_left hft, dite_eq_left hcl, itoIntegralRestrict_apply]
  exact congrArg _ (Subtype.ext (restrictL2_toLp _ hf hft).symm)

end Bridge

/-! ## Theorem 3.2.5 -/

/-- **The Itô integral has a continuous version** (Øksendal, Theorem 3.2.5): for a real Brownian
motion `B` for `ℱ` with almost surely continuous paths and `f ∈ V(0, T)`, there is a process `J`,
measurable at each time and with continuous paths on `[0, T]`, such that
`J t = ∫_0^t f dB` almost surely for every `t ∈ [0, T]`. -/
theorem exists_continuousOn_version_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P)) :
    ∃ J : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (J t)) ∧
      (∀ ω, ContinuousOn (fun t ↦ J t ω) (Set.Icc 0 T)) ∧
      ∀ t ∈ Set.Icc 0 T, J t =ᵐ[P] itoIntegral B ℱ P 0 t f := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hdense : ∀ a b : ℝ≥0, itoClass ℱ P a b ≤ elementaryClosure ℱ P a b :=
    fun a b ↦ (elementaryClosure_eq_itoClass ℱ P a b).ge
  have hX : hf.toLp _ ∈ elementaryClosure ℱ P 0 T :=
    hdense 0 T (mem_itoClass.2 ⟨f, hfm, hfa, hf.coeFn_toLp⟩)
  -- Elementary processes `φₙ` with `‖φₙ - f‖ < 8⁻ⁿ` in `L²(dt ⊗ P)` on `[0, T] × Ω`.
  have happrox : ∀ n : ℕ, ∃ Φ : ElementaryGen ℱ 0 T →₀ ℝ,
      ‖elementaryEmbedding ℱ P 0 T Φ - hf.toLp _‖ < (1 / 8 : ℝ) ^ n := by
    intro n
    obtain ⟨Φ, hΦ⟩ := (denseRange_elementaryEmbedding_codRestrict ℱ P 0 T).exists_dist_lt
      ⟨hf.toLp _, hX⟩ (by positivity : (0 : ℝ) < (1 / 8) ^ n)
    refine ⟨Φ, ?_⟩
    rw [Subtype.dist_eq, dist_comm, dist_eq_norm] at hΦ
    exact hΦ
  choose Φ hΦ using happrox
  have hE : ∀ n, elementaryEmbedding ℱ P 0 T (Φ n) ∈ elementaryClosure ℱ P 0 T := fun n ↦
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ (Φ n))
  -- At time `T`, the indefinite integral of `φₙ` is its elementary integral.
  have hIT : ∀ n, elementaryIntegralProcess B (Φ n) T =ᵐ[P]
      elementaryIntegral B ℱ P 0 T (Φ n) := by
    intro n
    rw [elementaryIntegralProcess_of_le B (Φ n) le_rfl]
    exact (elementaryIntegral_ae_eq hB (Φ n)).symm
  have hL2 : ∀ n, MemLp (elementaryIntegralProcess B (Φ n) T) 2 P := fun n ↦
    (Lp.memLp (elementaryIntegral B ℱ P 0 T (Φ n))).ae_eq (hIT n).symm
  -- `E[(Iₙ₊₁(T) - Iₙ(T))²] ≤ 4 · 64⁻ⁿ`, by the Itô isometry for elementary processes.
  have hsq : ∀ n, ∫ ω, (elementaryIntegralProcess B (Φ (n + 1)) T ω -
      elementaryIntegralProcess B (Φ n) T ω) ^ 2 ∂P ≤ 4 * (1 / 64 : ℝ) ^ n := by
    intro n
    have hae : (fun ω ↦ (elementaryIntegralProcess B (Φ (n + 1)) T ω -
        elementaryIntegralProcess B (Φ n) T ω) ^ 2) =ᵐ[P]
        fun ω ↦ (elementaryIntegral B ℱ P 0 T (Φ (n + 1) - Φ n) ω) ^ 2 := by
      filter_upwards [hIT n, hIT (n + 1), Lp.coeFn_sub (elementaryIntegral B ℱ P 0 T (Φ (n + 1)))
        (elementaryIntegral B ℱ P 0 T (Φ n))] with ω h1 h2 h3
      rw [map_sub, h3, Pi.sub_apply, ← h1, ← h2]
    have hb : ‖elementaryIntegral B ℱ P 0 T (Φ (n + 1) - Φ n)‖ ≤ 2 * (1 / 8 : ℝ) ^ n := by
      rw [norm_elementaryIntegral hB, map_sub]
      calc _ = ‖(elementaryEmbedding ℱ P 0 T (Φ (n + 1)) - hf.toLp _) +
            (hf.toLp _ - elementaryEmbedding ℱ P 0 T (Φ n))‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖elementaryEmbedding ℱ P 0 T (Φ (n + 1)) - hf.toLp _‖ +
            ‖hf.toLp _ - elementaryEmbedding ℱ P 0 T (Φ n)‖ := norm_add_le _ _
        _ ≤ (1 / 8 : ℝ) ^ (n + 1) + (1 / 8 : ℝ) ^ n := by
          rw [norm_sub_rev (hf.toLp _)]
          exact add_le_add (hΦ (n + 1)).le (hΦ n).le
        _ ≤ 2 * (1 / 8 : ℝ) ^ n := by
          rw [pow_succ]
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 8) n]
    calc ∫ ω, (elementaryIntegralProcess B (Φ (n + 1)) T ω -
          elementaryIntegralProcess B (Φ n) T ω) ^ 2 ∂P
        = ‖elementaryIntegral B ℱ P 0 T (Φ (n + 1) - Φ n)‖ ^ 2 := by
          rw [integral_congr_ae hae, ← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          simp only [RCLike.inner_apply, conj_trivial]
          ring
      _ ≤ (2 * (1 / 8 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = 4 * (1 / 64 : ℝ) ^ n := by
          rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
          norm_num
  -- For `t ≤ T`, `‖Iₙ(t) - ∫_0^t f dB‖_{L²(P)} ≤ ‖φₙ - f‖ < 8⁻ⁿ`.
  have hconv : ∀ t ∈ Set.Icc 0 T, Tendsto (fun n ↦ eLpNorm
      (elementaryIntegralProcess B (Φ n) t - ⇑(itoIntegral B ℱ P 0 t f)) 2 P) atTop (𝓝 0) := by
    intro t ht
    have htT : t ≤ T := ht.2
    have hY := itoIntegral_eq_itoIntegralRestrict (B := B) hdense htT hfm hfa hf
    have hbound : ∀ n, eLpNorm (elementaryIntegralProcess B (Φ n) t -
        ⇑(itoIntegral B ℱ P 0 t f)) 2 P ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ n) := by
      intro n
      have hae : elementaryIntegralProcess B (Φ n) t - ⇑(itoIntegral B ℱ P 0 t f) =ᵐ[P]
          ⇑(itoIntegralRestrict B ℱ P hdense (le_refl (0 : ℝ≥0)) htT ⟨_, hE n⟩ -
            itoIntegralRestrict B ℱ P hdense (le_refl (0 : ℝ≥0)) htT ⟨_, hX⟩) := by
        filter_upwards [itoIntegralRestrict_elementaryEmbedding_ae_eq hB hdense zero_le htT (Φ n),
          Lp.coeFn_sub (itoIntegralRestrict B ℱ P hdense (le_refl (0 : ℝ≥0)) htT ⟨_, hE n⟩)
            (itoIntegralRestrict B ℱ P hdense (le_refl (0 : ℝ≥0)) htT ⟨_, hX⟩)] with ω h1 h2
        rw [h2, Pi.sub_apply, Pi.sub_apply, hY, h1]
      have hW : ‖itoIntegralRestrict B ℱ P hdense (le_refl (0 : ℝ≥0)) htT
          (⟨_, hE n⟩ - ⟨_, hX⟩)‖ ≤ (1 / 8 : ℝ) ^ n :=
        (norm_itoIntegralRestrict_le hB hdense _ _ _).trans (hΦ n).le
      rw [eLpNorm_congr_ae hae, ← map_sub, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        ← Lp.norm_def]
      exact ENNReal.ofReal_le_ofReal hW
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n ↦ zero_le)
      hbound
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact exists_continuousOn_limit_of_martingale
    (I := fun n ↦ elementaryIntegralProcess B (Φ n)) (Y := fun t ↦ ⇑(itoIntegral B ℱ P 0 t f))
    (fun n ↦ martingale_elementaryIntegralProcess hB (Φ n))
    (fun n ↦ hBc.mono fun ω hω ↦ continuous_elementaryIntegralProcess (Φ n) hω)
    hL2 hsq hconv

end AnalysisBase.Stochastic
