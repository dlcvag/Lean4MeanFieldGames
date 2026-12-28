/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedForms

/-!
# Localization of the Hamilton–Jacobi inequality (packet P5, step 3; paper 1321–1330)

Record: `docs/proposals/GR-RELAX-1.md`. The paper's remark after `var3`
(`eq:local`) says that `eq:distribution` holds on every closed set `K ⊆ Ω̄`: for nonnegative
`φ ∈ C^{1,0}_c((0,T] × K)`,
`∫_0^T ∫_K (vφ_t + H(x,∇v)φ) ≤ ∫_0^T ∫_K αφ + ∫_K u_T φ(T)`, "any `φ` can be extended to a
function in
`C^{1,0}_c((0,T] × Ω̄)`; then take `φ η_δ` with `η_δ ∈ C^∞(Ω̄)`, `η_δ ⇀* χ_K`" (`gap:localization`).

* `cutoffK`: the cutoff `η_n(x) = max(0, 1 - (n+1) dist(x, K))`: continuous, `0 ≤ η_n ≤ 1`, equal to
  `1` on `K`, and `η_n → χ_K` **pointwise** for a closed `K`. The class `C^{1,0}` asks only
  continuity in space, so no smooth `η_δ` and no weak-star limit is needed: dominated convergence
  does the passage to the limit (this simplifies the paper's wording and is the only deviation).
* `localTest`: `φ η_n` is again a test of the class `C^{1,0}` (nonnegative if `φ` is).
* `local_form` (`eq:local`): the inequality on `K` for every nonnegative test `φ` of the class,
  that is, for every `φ` that is the restriction to `[0,T] × K` of a test defined on all of
  space-time.

**Tacit hypothesis and what is not proved.** The paper's `φ ∈ C^{1,0}_c((0,T] × K)` is a function
on `[0,T] × K` only; the structure `TestTimeC1` is a function on all of space-time (as in the
challenge's `hj_sub`), so `local_form` is stated for restrictions. That every nonnegative `C^{1,0}`
function on `[0,T] × K` is such a restriction (a time-regular, nonnegative extension from the closed
set `K`, by a Dugundji-type operator; for a closed box `K`, by clamping coordinates) is *not*
proved: it is the extension half of `gap:localization`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ} {uT : Point N → ℝ}
  {q r : ℝ}

/-- The cutoff `η_n(x) = max(0, 1 - (n+1) dist(x, K))`. -/
def cutoffK (K : Set (Point N)) (n : ℕ) (x : Point N) : ℝ :=
  max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x K)

theorem continuous_cutoffK (K : Set (Point N)) (n : ℕ) : Continuous (cutoffK K n) := by
  unfold cutoffK
  exact continuous_const.max (continuous_const.sub (continuous_const.mul
    (Metric.continuous_infDist_pt K)))

theorem cutoffK_nonneg (K : Set (Point N)) (n : ℕ) (x : Point N) : 0 ≤ cutoffK K n x :=
  le_max_left _ _

theorem cutoffK_le_one (K : Set (Point N)) (n : ℕ) (x : Point N) : cutoffK K n x ≤ 1 := by
  unfold cutoffK
  refine max_le zero_le_one ?_
  have : 0 ≤ ((n : ℝ) + 1) * Metric.infDist x K :=
    mul_nonneg (by positivity) Metric.infDist_nonneg
  linarith

theorem cutoffK_of_mem {K : Set (Point N)} {x : Point N} (hx : x ∈ K) (n : ℕ) :
    cutoffK K n x = 1 := by
  unfold cutoffK
  rw [Metric.infDist_zero_of_mem hx]; simp

theorem tendsto_cutoffK {K : Set (Point N)} (hK : IsClosed K) (hne : K.Nonempty) (x : Point N) :
    Tendsto (fun n => cutoffK K n x) atTop (𝓝 (K.indicator (fun _ => (1 : ℝ)) x)) := by
  by_cases hx : x ∈ K
  · simp only [indicator_of_mem hx]
    exact tendsto_const_nhds.congr fun n => (cutoffK_of_mem hx n).symm
  · simp only [indicator_of_notMem hx]
    have hpos : 0 < Metric.infDist x K := (hK.notMem_iff_infDist_pos hne).mp hx
    refine tendsto_const_nhds.congr' ?_
    have : ∀ᶠ n : ℕ in atTop, 1 / Metric.infDist x K < n :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop _
    filter_upwards [this] with n hn
    symm
    unfold cutoffK
    rw [div_lt_iff₀ hpos] at hn
    refine max_eq_left ?_
    nlinarith

/-- Dominated convergence for the cutoffs: `∫ w η_n(p z) → ∫_{p ∈ K} w`. -/
theorem tendsto_integral_cutoff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : Ω → Point N} (hp : Measurable p) {K : Set (Point N)} (hK : IsClosed K)
    (hne : K.Nonempty) {w : Ω → ℝ}
    (hw : Integrable w μ) :
    Tendsto (fun n : ℕ => ∫ z, w z * cutoffK K n (p z) ∂μ) atTop
      (𝓝 (∫ z in p ⁻¹' K, w z ∂μ)) := by
  rw [← integral_indicator (hp hK.measurableSet)]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖w z‖)
    (fun n => hw.aestronglyMeasurable.mul
      ((continuous_cutoffK K n).measurable.comp hp).aestronglyMeasurable)
    hw.norm (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · rw [norm_mul, Real.norm_of_nonneg (cutoffK_nonneg _ _ _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (cutoffK_le_one _ _ _)
  · by_cases hz : z ∈ p ⁻¹' K
    · simp only [indicator_of_mem hz, mem_preimage] at *
      exact tendsto_const_nhds.congr fun n => by rw [cutoffK_of_mem hz, mul_one]
    · simp only [indicator_of_notMem hz]
      have := (tendsto_cutoffK hK hne (p z)).const_mul (w z)
      simpa [indicator_of_notMem (show p z ∉ K from hz)] using this

/-- `φ η_n` is again a test of the class `C^{1,0}`. -/
def localTest (K : Set (Point N)) (n : ℕ) (φ : TestTimeC1 N) : TestTimeC1 N where
  toFun := fun z => φ.toFun z * cutoffK K n z.2
  dt := fun z => φ.dt z * cutoffK K n z.2
  continuous := φ.continuous.mul ((continuous_cutoffK K n).comp continuous_snd)
  continuous_dt := φ.continuous_dt.mul ((continuous_cutoffK K n).comp continuous_snd)
  hasDerivAt := fun t x => (φ.hasDerivAt t x).mul_const (cutoffK K n x)
  vanishes_near_zero := by
    obtain ⟨δ, hδ, h⟩ := φ.vanishes_near_zero
    exact ⟨δ, hδ, fun t ht x => by simp [h t ht x]⟩

/-- **Localization `eq:local`.** For every closed `K` and every nonnegative test `φ` of the class
`C^{1,0}`, `eq:distribution` holds with the integrals over `K` (the cylinder integrals over
`(0,T) × (K ∩ Ω)`, the terminal one over `K ∩ Ω`). -/
theorem local_form (hq : 1 < q) {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r)
    (huT : Integrable uT (boxMeasure a b)) {K : Set (Point N)} (hK : IsClosed K)
    (φ : TestTimeC1 N) (hφ0 : ∀ z, 0 ≤ φ.toFun z) :
    (∫ z in Prod.snd ⁻¹' K, (d.v z * φ.dt z + H z.2 (d.g z) * φ.toFun z) ∂(cylMeasure a b T)) ≤
      (∫ z in Prod.snd ⁻¹' K, d.α z * φ.toFun z ∂(cylMeasure a b T))
        + ∫ x in K, uT x * φ.toFun (T, x) ∂(boxMeasure a b) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have hbv := hd.bv.toHasBoxBV
  have hα := hd.integrable_alpha hq
  obtain ⟨Cφ, hCφ⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) T ×ˢ Icc a b))
    |>.exists_bound_of_continuousOn φ.continuous.continuousOn
  obtain ⟨Cd, hCd⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) T ×ˢ Icc a b))
    |>.exists_bound_of_continuousOn φ.continuous_dt.continuousOn
  have hae : ∀ᵐ z ∂(cylMeasure a b T), z ∈ cylinder a b T :=
    ae_restrict_mem (measurableSet_cylinder a b T)
  have hmem : ∀ z ∈ cylinder a b T, z ∈ Icc (0 : ℝ) T ×ˢ Icc a b :=
    fun z hz => AnalysisBase.BoundedVariation.boxBV_cylinder_subset_Icc a b T hz
  have hHφ := (hd.hj φ hφ0).1
  have hvφ : Integrable (fun z => d.v z * φ.dt z) (cylMeasure a b T) :=
    hbv.integrable_u.mul_bdd φ.continuous_dt.aestronglyMeasurable (c := Cd)
      (hae.mono fun z hz => hCd z (hmem z hz))
  have hαφ : Integrable (fun z => d.α z * φ.toFun z) (cylMeasure a b T) :=
    hα.mul_bdd φ.continuous.aestronglyMeasurable (c := Cφ)
      (hae.mono fun z hz => hCφ z (hmem z hz))
  have hTφ : Integrable (fun x => uT x * φ.toFun (T, x)) (boxMeasure a b) := by
    obtain ⟨CT, hCT⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
      (φ.continuous.comp (Continuous.prodMk_right T)).continuousOn
    refine huT.mul_bdd (φ.continuous.comp (Continuous.prodMk_right T)).aestronglyMeasurable
      (c := CT) ?_
    filter_upwards [ae_boxOpen a b] with x hx
    exact hCT x (AnalysisBase.Domains.boxOpen_subset_Icc a b hx)
  have hw1 : Integrable (fun z => d.v z * φ.dt z + H z.2 (d.g z) * φ.toFun z)
      (cylMeasure a b T) := hvφ.add hHφ
  have hineq : ∀ n : ℕ,
      (∫ z, (d.v z * φ.dt z + H z.2 (d.g z) * φ.toFun z) * cutoffK K n z.2
          ∂(cylMeasure a b T)) ≤
        (∫ z, d.α z * φ.toFun z * cutoffK K n z.2 ∂(cylMeasure a b T))
          + ∫ x, uT x * φ.toFun (T, x) * cutoffK K n x ∂(boxMeasure a b) := by
    intro n
    have h0 := (hd.hj (localTest K n φ) (fun z =>
      show 0 ≤ φ.toFun z * cutoffK K n z.2 from
        mul_nonneg (hφ0 z) (cutoffK_nonneg _ _ _))).2
    have e1 : (∫ z, (d.v z * φ.dt z + H z.2 (d.g z) * φ.toFun z) * cutoffK K n z.2
        ∂(cylMeasure a b T)) =
        ∫ z, (d.v z * (localTest K n φ).dt z + H z.2 (d.g z) * (localTest K n φ).toFun z)
          ∂(cylMeasure a b T) :=
      integral_congr_ae (Eventually.of_forall fun z => by simp only [localTest]; ring)
    have e2 : (∫ z, d.α z * φ.toFun z * cutoffK K n z.2 ∂(cylMeasure a b T)) =
        ∫ z, d.α z * (localTest K n φ).toFun z ∂(cylMeasure a b T) :=
      integral_congr_ae (Eventually.of_forall fun z => by simp only [localTest]; ring)
    have e3 : (∫ x, uT x * φ.toFun (T, x) * cutoffK K n x ∂(boxMeasure a b)) =
        ∫ x, uT x * (localTest K n φ).toFun (T, x) ∂(boxMeasure a b) :=
      integral_congr_ae (Eventually.of_forall fun x => by simp only [localTest]; ring)
    rw [e1, e2, e3]
    exact h0
  have t1 := tendsto_integral_cutoff (μ := cylMeasure a b T) (p := Prod.snd) measurable_snd hK hne
    hw1
  have t2 := tendsto_integral_cutoff (μ := cylMeasure a b T) (p := Prod.snd) measurable_snd hK hne
    hαφ
  have t3 := tendsto_integral_cutoff (μ := boxMeasure a b) (p := id) measurable_id hK hne hTφ
  simp only [id_eq, preimage_id] at t3
  exact le_of_tendsto_of_tendsto' t1 (t2.add t3) hineq

end GomesRicciardiChallenge
end
