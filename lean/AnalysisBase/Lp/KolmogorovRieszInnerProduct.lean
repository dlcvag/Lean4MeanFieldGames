/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.KolmogorovRieszCorollaries

/-!
# Kolmogorov–Riesz compactness on a finite-dimensional inner product space

The library's Kolmogorov–Riesz theorem (`kolmogorov_riesz_tight`) is stated on
`EuclideanSpace ℝ (Fin d)` with Lebesgue measure. This file transfers it to an arbitrary
finite-dimensional real inner product space `E` with an additive Haar measure `μ`, through the
linear isometry `(stdOrthonormalBasis ℝ E).repr` and the fact that `μ` is a constant multiple of
the volume (`exists_eq_smul_volume`).

* `exists_subseq_tendsto_eLpNorm_of_translation`: a sequence in `L^p(μ)`, `1 ≤ p < ∞`, that is
  bounded, supported in a fixed ball and uniformly continuous under translation has a subsequence
  converging in `L^p(μ)`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AnalysisBase.Lp

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An additive Haar measure on a finite-dimensional inner product space is a finite nonzero
multiple of the volume. -/
theorem exists_eq_smul_volume (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ = c • (volume : Measure E) := by
  refine ⟨(Measure.addHaarScalarFactor μ volume : ℝ≥0), ?_, ENNReal.coe_ne_top, ?_⟩
  · exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne'
  · conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ volume]
    ext s hs
    rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]

/-- **Kolmogorov–Riesz on a finite-dimensional inner product space.** Let `1 ≤ p < ∞` and let
`f n ∈ L^p(μ)` be bounded in `L^p`, vanish outside the ball of radius `R`, and be uniformly
continuous under translation. Then a subsequence converges in `L^p(μ)`. -/
theorem exists_subseq_tendsto_eLpNorm_of_translation (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {R : ℝ} {f : ℕ → E → ℝ}
    (hf : ∀ n, MemLp (f n) p μ) (hsupp : ∀ n x, R < ‖x‖ → f n x = 0)
    {K : ℝ≥0∞} (hK : K ≠ ⊤) (hb : ∀ n, eLpNorm (f n) p μ ≤ K)
    (htr : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ v : E, ‖v‖ < δ → ∀ n,
      eLpNorm (fun x => f n (x + v) - f n x) p μ < ENNReal.ofReal ε) :
    ∃ (φ : ℕ → ℕ) (g : E → ℝ), StrictMono φ ∧ MemLp g p μ ∧
      Tendsto (fun k => eLpNorm (f (φ k) - g) p μ) atTop (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  obtain ⟨c, hc0, hct, hμ⟩ := exists_eq_smul_volume μ
  set e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (stdOrthonormalBasis ℝ E).repr with he
  have hmps : MeasurePreserving e.symm volume volume :=
    (stdOrthonormalBasis ℝ E).measurePreserving_repr_symm
  have hmpe : MeasurePreserving e volume volume := (stdOrthonormalBasis ℝ E).measurePreserving_repr
  set κ : ℝ≥0∞ := c ^ (1 / p).toReal with hκ
  have hκ0 : κ ≠ 0 := by
    have : 0 ≤ (1 / p).toReal := ENNReal.toReal_nonneg
    exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc0) hct).ne'
  have hκt : κ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hct
  -- `μ` and `volume` have the same null sets
  have hμv : (volume : Measure E) ≤ c⁻¹ • μ := by
    rw [hμ, smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul]
  have hvμ : μ ≤ c • (volume : Measure E) := hμ.le
  have hacv : (volume : Measure E) ≪ μ := by
    refine Measure.absolutelyContinuous_of_le_smul (c := c⁻¹) hμv
  have hacμ : μ ≪ (volume : Measure E) := Measure.absolutelyContinuous_of_le_smul hvμ
  have hfv : ∀ n, MemLp (f n) p (volume : Measure E) := fun n =>
    (hf n).of_measure_le_smul (ENNReal.inv_ne_top.2 hc0) hμv
  -- the transfer of the norm
  have key : ∀ g : E → ℝ, MemLp g p μ →
      eLpNorm g p μ = κ * eLpNorm (g ∘ e.symm) p volume := by
    intro g hg
    have hgv : AEStronglyMeasurable g (volume : Measure E) :=
      hg.aestronglyMeasurable.mono_ac hacv
    rw [hμ, eLpNorm_smul_measure_of_ne_top hpt g c hgv, smul_eq_mul,
      eLpNorm_comp_measurePreserving hgv hmps]
  have keyv : ∀ g : E → ℝ, MemLp g p (volume : Measure E) →
      MemLp g p μ := fun g hg => by
    have := hg.smul_measure (c := c) hct
    rwa [← hμ] at this
  set f' : ℕ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun n => f n ∘ e.symm with hf'
  have hf'm : ∀ n, MemLp (f' n) p
      (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
    fun n => (hfv n).comp_measurePreserving hmps
  -- the hypotheses of Kolmogorov–Riesz
  have hbdd : Bornology.IsBounded (Set.range fun i => (hf'm i).toLp (f' i)) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(κ⁻¹ * K).toReal, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hκ0) hK) ?_
    rw [← ENNReal.mul_le_iff_le_inv hκ0 hκt, ← key _ (hf i)]
    exact hb i
  have htrans : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ h : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖h‖ < δ → ∀ i,
        eLpNorm (fun x => f' i (x + h) - f' i x) p volume < ENNReal.ofReal ε := by
    intro ε hε
    have hκr : 0 < κ.toReal := ENNReal.toReal_pos hκ0 hκt
    obtain ⟨δ, hδ, hδ'⟩ := htr (κ.toReal * ε) (mul_pos hκr hε)
    refine ⟨δ, hδ, fun h hh i => ?_⟩
    have hv : ‖e.symm h‖ < δ := by rwa [LinearIsometryEquiv.norm_map]
    have h1 := hδ' (e.symm h) hv i
    have hmeas : MemLp (fun x => f i (x + e.symm h) - f i x) p μ :=
      ((hf i).comp_measurePreserving (measurePreserving_add_right μ (e.symm h))).sub (hf i)
    rw [key _ hmeas] at h1
    have e1 : ((fun x => f i (x + e.symm h) - f i x) ∘ e.symm) =
        fun x => f' i (x + h) - f' i x := by
      funext x
      simp [hf']
    rw [e1] at h1
    rw [ENNReal.ofReal_mul hκr.le, ENNReal.ofReal_toReal hκt] at h1
    exact (ENNReal.mul_lt_mul_iff_right hκ0 hκt).1 h1
  have htight : ∀ ε : ℝ, 0 < ε → ∃ Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      Bornology.IsBounded Ω ∧ MeasurableSet Ω ∧ ∀ i,
        eLpNorm (f' i) p (volume.restrict Ωᶜ) < ENNReal.ofReal ε := by
    intro ε hε
    refine ⟨Metric.closedBall 0 R, Metric.isBounded_closedBall,
      Metric.isClosed_closedBall.measurableSet, fun i => ?_⟩
    have h0 : f' i =ᵐ[volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ
        (Fin (Module.finrank ℝ E))) R)ᶜ] 0 := by
      refine ae_restrict_of_forall_mem Metric.isClosed_closedBall.measurableSet.compl fun x hx => ?_
      have : R < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
      simp only [hf', Function.comp, Pi.zero_apply]
      exact hsupp i _ (by rwa [LinearIsometryEquiv.norm_map])
    rw [eLpNorm_congr_ae h0, eLpNorm_zero]
    exact ENNReal.ofReal_pos.2 hε
  have hcpt := kolmogorov_riesz_tight hf'm hbdd htrans htight
  obtain ⟨a, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq
    (x := fun n => (hf'm n).toLp (f' n)) fun n => subset_closure ⟨n, rfl⟩
  set g' : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := ⇑a with hg'
  have hg'm : MemLp g' p (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
    Lp.memLp a
  set g : E → ℝ := g' ∘ e with hg
  have hgv : MemLp g p (volume : Measure E) := hg'm.comp_measurePreserving hmpe
  have hgμ : MemLp g p μ := keyv g hgv
  refine ⟨φ, g, hφ, hgμ, ?_⟩
  have hconv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hlim
  have h2 : Tendsto (fun k => eLpNorm (f' (φ k) - g') p volume) atTop (𝓝 0) := by
    refine hconv.congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hf'm (φ k))] with x hx
    simp [hx, hg']
  have h3 : ∀ k, eLpNorm (f (φ k) - g) p μ = κ * eLpNorm (f' (φ k) - g') p volume := fun k => by
    rw [key _ ((hf _).sub hgμ)]
    congr 2
    funext x
    simp [hf', hg]
  simp_rw [h3]
  simpa using ENNReal.Tendsto.const_mul h2 (Or.inr hκt)

end

end AnalysisBase.Lp
