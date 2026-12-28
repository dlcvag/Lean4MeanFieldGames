import LpSpaces.Translation
import LpSpaces.LpType
import LpSpaces.Mollification
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Kolmogorov–Riesz–Fréchet Compactness Criterion

The classical Kolmogorov–Riesz–Fréchet theorem characterizes precompact
(equivalently: totally-bounded) sets in `Lp(ℝ^d)` for `1 ≤ p < ∞` by two
conditions:

1. **Uniform tightness** (uniformly small at infinity): for every `ε > 0`
   there exists a measurable set `s` of finite measure such that
   `‖𝟙_{sᶜ} · f‖_p ≤ ε` for every `f ∈ F`. This is exactly Mathlib's
   `MeasureTheory.UnifTight` predicate (see
   `Mathlib/MeasureTheory/Function/UnifTight.lean`).
2. **Uniform translation equicontinuity**: for every `ε > 0` there exists
   `δ > 0` such that for all `‖h‖ < δ` and all `f ∈ F`,
   `‖τ_h f − f‖_p ≤ ε`, where `τ_h f := f(· + h)`.

The forward direction (formalized here) is the easier "necessary
conditions": any totally-bounded family in `Lp(ℝ^d)` automatically
satisfies both conditions, by the standard finite-cover ε/3 argument. It
combines:

- single-function tightness (`MemLp.exists_eLpNorm_indicator_compl_lt`,
  Mathlib);
- single-function translation continuity (`translation_continuous_Lp`,
  this project's `Translation.lean`);
- a finite ε/3-net of `F`, available because `F` is totally bounded.

The backward direction (the criterion ⟹ totally bounded) is the deeper
half — it requires a discretized Arzelà–Ascoli argument applied to the
mollified family on a large compact ball. Both directions are now fully
formalized in this file. The backward direction is built from five
supporting lemmas plus three assembly stages:

- `enorm_convolution_le_eLpNorm_mul_eLpNorm` (Lemma 1, private):
  pointwise Hölder bound `‖(η ⋆ f)(x)‖ₑ ≤ ‖η‖_q · ‖f‖_p` for real
  Hölder-conjugate exponents `1 < p, q < ∞`.
- `sup_norm_convolution_le` (Lemma 2): real-valued sup-norm wrapper of
  Lemma 1.
- `convolution_uniformContinuous_on_ball` (Lemma 3, private): sup-norm
  equicontinuity of the mollified family.
- `unifBallTight_of_unifTight` (Lemma 4, private): closed-ball reduction
  of `UnifTight` (using `UnifIntegrable` essentially).
- `uniform_eLpNorm_normedConvolution_sub_le` (Lemma 5): uniform Lp
  convergence of mollification along a translation-equicontinuous family.

Assembly stages:
- `sup_norm_net_on_ball` (Sub-piece A, private): pigeon-hole Arzelà–Ascoli
  on `closedBall 0 R` combining the uniform sup-bound from Lemma 2 and
  equicontinuity from Lemma 3 to give a finite sup-norm ε-net of the
  mollified family.
- `Lp_ball_net_of_mollified` (Sub-piece B, private): convert the sup-norm
  net to an Lp(B)-net via `eLpNorm_le_of_ae_bound`.
- `totallyBounded_of_unifTight_of_uniformTranslationEquicontinuous`
  (Sub-piece C, the main theorem): combine all pieces in an ε/6
  decomposition splitting `f i − f j` on `B` and `Bᶜ`.

## Out of scope

- Aubin–Lions (time-dependent compactness, on top of Kolmogorov–Riesz).
- General Banach-valued Bochner Kolmogorov–Riesz (we stick to scalar
  `Lp(ℝ^d, ℝ)`).

## Main definitions

* `LpSpaces.UniformTranslationEquicontinuous p F`: the family
  `F : ι → (E → ℝ)` is uniformly equicontinuous under translation in
  `Lp(ℝ^d)`.

## Main results

* `LpSpaces.unifTight_of_totallyBounded`: a totally-bounded family in
  `Lp(ℝ^d)` is uniformly tight.
* `LpSpaces.uniformTranslationEquicontinuous_of_totallyBounded`: a
  totally-bounded family in `Lp(ℝ^d)` is uniformly equicontinuous under
  translation.
* `LpSpaces.sup_norm_convolution_le`: pointwise Hölder bound for the
  convolution `η ⋆ f`, real form.
* `LpSpaces.uniform_eLpNorm_normedConvolution_sub_le`: uniform Lp
  convergence of mollification on a uniformly translation-equicontinuous
  family.
* `LpSpaces.totallyBounded_of_unifTight_of_uniformTranslationEquicontinuous`:
  the main backward direction — for `1 < p < ∞`, a uniformly tight,
  uniformly integrable, uniformly translation-equicontinuous, uniformly
  L^p-bounded family is totally bounded.
-/

noncomputable section

open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ENNReal NNReal Topology Convolution

namespace LpSpaces

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ## Uniform translation equicontinuity -/

/-- A family of bare functions `f : ι → (E → ℝ)` is **uniformly
equicontinuous under translation in `Lp(ℝ^d)`** if for every `ε > 0`
there exists `δ > 0` such that for all translation vectors `h` with
`‖h‖ < δ` and all indices `i`,
```
eLpNorm (fun x => f i (x + h) - f i x) p volume ≤ ε.
```

This is the second of the two Kolmogorov–Riesz–Fréchet conditions
characterizing precompact sets in `Lp(ℝ^d)`. -/
def UniformTranslationEquicontinuous {ι : Type*} (p : ℝ≥0∞) (f : ι → E → ℝ) : Prop :=
  ∀ ⦃ε : ℝ≥0∞⦄, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ ⦃h : E⦄, ‖h‖ < δ → ∀ i,
      eLpNorm (fun x => f i (x + h) - f i x) p volume ≤ ε

/-! ## Helper: distance in `Lp` controls bare-function eLpNorm -/

/-- A controlled bridge from the `Lp` Banach distance back to the
bare-function `eLpNorm` of a difference. If `Fi` is a Mathlib `Lp`
representative of `f i` and `t : Lp` with `dist Fi t ≤ rR` for some
`r ∈ ℝ≥0∞` finite, then
`eLpNorm (fun x => f i x − ⇑t x) p volume ≤ r`. -/
private lemma eLpNorm_sub_le_of_dist_le
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : E → ℝ} (hf : MemLp f p volume) (t : Lp ℝ p (volume : Measure E))
    {r : ℝ≥0∞} (hr_top : r ≠ ⊤)
    (h_dist : dist (hf.toLp f) t ≤ r.toReal) :
    eLpNorm (fun x => f x - ⇑t x) p volume ≤ r := by
  set Fi := hf.toLp f
  rw [dist_eq_norm, Lp.norm_def] at h_dist
  have h_ae : ⇑(Fi - t) =ᵐ[volume] fun x => Fi x - ⇑t x := Lp.coeFn_sub _ _
  rw [eLpNorm_congr_ae h_ae] at h_dist
  have h_finite : eLpNorm (fun x => Fi x - ⇑t x) p volume ≠ ⊤ := by
    rw [← eLpNorm_congr_ae h_ae]
    exact (Lp.memLp _).eLpNorm_lt_top.ne
  have hf_ae : ⇑Fi =ᵐ[volume] f := MemLp.coeFn_toLp hf
  have h_swap : (fun x => f x - ⇑t x) =ᵐ[volume] fun x => Fi x - ⇑t x := by
    filter_upwards [hf_ae] with x hx
    rw [hx]
  rw [eLpNorm_congr_ae h_swap]
  rw [← ENNReal.ofReal_toReal h_finite, ← ENNReal.ofReal_toReal hr_top]
  exact ENNReal.ofReal_le_ofReal h_dist

/-! ## Forward direction: totally bounded ⟹ uniform tightness -/

/-- **Forward direction (uniform tightness).** Any totally-bounded family
of bare functions in `Lp(ℝ^d)` (with `1 ≤ p < ∞`) is uniformly tight:
for every `ε > 0` there exists a finite-measure set `s` such that
`‖𝟙_{sᶜ} · f i‖_p ≤ ε` for every `i`.

This is the first half of the Kolmogorov–Riesz–Fréchet criterion's
forward direction. Proof: an ε/2 finite cover of the family in Lp +
single-function tightness for each cover center
(`MemLp.exists_eLpNorm_indicator_compl_lt`) + the elementary identity
`‖𝟙_{sᶜ} · (f − f₀)‖_p ≤ ‖f − f₀‖_p`. -/
theorem unifTight_of_totallyBounded
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {ι : Type*} {f : ι → E → ℝ}
    (hf_mem : ∀ i, MemLp (f i) p volume)
    (hF_tb :
      TotallyBounded ((fun i => (hf_mem i).toLp (f i)) '' (Set.univ : Set ι))) :
    MeasureTheory.UnifTight f p volume := by
  have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
  intro ε₀ hε₀
  -- ε₀ : ℝ≥0, with 0 < ε₀.
  set ε : ℝ≥0∞ := (ε₀ : ℝ≥0∞) with hε_def
  have hε_pos : 0 < ε := by rw [hε_def]; exact_mod_cast hε₀
  have hε_ne_zero : ε ≠ 0 := hε_pos.ne'
  have hε_top : ε ≠ ⊤ := by rw [hε_def]; exact ENNReal.coe_ne_top
  -- η := ε / 2.
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hε2_pos : 0 < (ε / 2 : ℝ≥0∞) := ENNReal.div_pos hε_ne_zero h2_top
  have hε2_top : (ε / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top hε_top h2
  have hε2_toReal_pos : 0 < (ε / 2 : ℝ≥0∞).toReal :=
    ENNReal.toReal_pos hε2_pos.ne' hε2_top
  set ηR : ℝ := (ε / 2 : ℝ≥0∞).toReal with hηR_def
  have hηR_pos : 0 < ηR := hε2_toReal_pos
  -- Apply totally-bounded characterization.
  rw [Metric.totallyBounded_iff] at hF_tb
  obtain ⟨T, hT_finite, hT_cover⟩ := hF_tb ηR hηR_pos
  classical
  -- Single-function tightness for each cover center.
  have h_indiv : ∀ t ∈ T, ∃ s : Set E, MeasurableSet s ∧ volume s < ⊤ ∧
      eLpNorm ((sᶜ).indicator (⇑t)) p volume < (ε / 2 : ℝ≥0∞) := fun t _ =>
    MemLp.exists_eLpNorm_indicator_compl_lt (μ := volume) hp_top (Lp.memLp t)
      hε2_pos.ne'
  choose! sT hsT_meas hsT_finite hsT_bd using h_indiv
  -- Take the union over the finite set T.
  have hT_finite' : T.Finite := hT_finite
  set S : Set E := ⋃ t ∈ T, sT t with hS_def
  have hS_meas : MeasurableSet S :=
    MeasurableSet.biUnion hT_finite'.countable (fun t ht => hsT_meas t ht)
  have hS_finite : volume S < ⊤ :=
    measure_biUnion_lt_top hT_finite' (fun t ht => hsT_finite t ht)
  refine ⟨S, hS_finite.ne, fun i => ?_⟩
  -- For each `i`, find a center `t ∈ T` ηR-close to `(hf_mem i).toLp (f i)`.
  set Fi := (hf_mem i).toLp (f i) with hFi_def
  have hFi_mem : Fi ∈ ((fun i => (hf_mem i).toLp (f i)) '' (Set.univ : Set ι)) :=
    ⟨i, Set.mem_univ _, rfl⟩
  obtain ⟨t, ht_T, hFi_t_close⟩ := Set.mem_iUnion₂.1 (hT_cover hFi_mem)
  have h_dist : dist Fi t < ηR := mem_ball.mp hFi_t_close
  -- Convert dist to eLpNorm bound on the bare-function difference.
  have h_eLpNorm_fi_t :
      eLpNorm (fun x => f i x - ⇑t x) p volume ≤ (ε / 2 : ℝ≥0∞) := by
    have h_dist_le : dist Fi t ≤ (ε / 2 : ℝ≥0∞).toReal := by
      rw [← hηR_def]; exact h_dist.le
    exact eLpNorm_sub_le_of_dist_le (hf_mem i) t hε2_top h_dist_le
  -- Set inclusion: sT t ⊆ S.
  have hsT_sub_S : sT t ⊆ S := fun x hx => Set.mem_iUnion₂.mpr ⟨t, ht_T, hx⟩
  have hSc_sub : (S : Set E)ᶜ ⊆ (sT t)ᶜ := Set.compl_subset_compl.mpr hsT_sub_S
  -- Triangle inequality split:
  -- 𝟙_{Sᶜ} · f_i = 𝟙_{Sᶜ} · (f_i - ⇑t) + 𝟙_{Sᶜ} · ⇑t a.e.
  have hf_i_ae : f i =ᵐ[volume] ⇑Fi := (MemLp.coeFn_toLp (hf_mem i)).symm
  have h_split_ae :
      Sᶜ.indicator (f i) =ᵐ[volume]
        Sᶜ.indicator (fun x => f i x - ⇑t x) + Sᶜ.indicator ⇑t := by
    filter_upwards with x
    by_cases hxS : x ∈ S
    · simp [Set.indicator_of_notMem (show x ∉ Sᶜ from fun h => h hxS)]
    · simp [Set.indicator_of_mem (show x ∈ Sᶜ from hxS)]
  have h_aestrong_diff : AEStronglyMeasurable
      (Sᶜ.indicator (fun x => f i x - ⇑t x)) volume := by
    refine AEStronglyMeasurable.indicator ?_ hS_meas.compl
    refine ((hf_mem i).aestronglyMeasurable).sub ?_
    exact (Lp.memLp t).aestronglyMeasurable
  have h_aestrong_t : AEStronglyMeasurable (Sᶜ.indicator ⇑t) volume :=
    AEStronglyMeasurable.indicator (Lp.memLp t).aestronglyMeasurable hS_meas.compl
  have h_triangle :
      eLpNorm (Sᶜ.indicator (f i)) p volume ≤
        eLpNorm (Sᶜ.indicator (fun x => f i x - ⇑t x)) p volume +
        eLpNorm (Sᶜ.indicator ⇑t) p volume := by
    rw [eLpNorm_congr_ae h_split_ae]
    exact eLpNorm_add_le h_aestrong_diff h_aestrong_t hp
  -- Bound piece 1: indicator of difference ≤ full difference, ≤ ε/2.
  have h_piece1 :
      eLpNorm (Sᶜ.indicator (fun x => f i x - ⇑t x)) p volume ≤ (ε / 2 : ℝ≥0∞) :=
    (eLpNorm_indicator_le _).trans h_eLpNorm_fi_t
  -- Bound piece 2: indicator on Sᶜ ≤ indicator on (sT t)ᶜ, < ε/2.
  have h_piece2 :
      eLpNorm (Sᶜ.indicator ⇑t) p volume ≤ (ε / 2 : ℝ≥0∞) := by
    have h_pt : ∀ x, ‖Sᶜ.indicator ⇑t x‖ ≤ ‖(sT t)ᶜ.indicator ⇑t x‖ :=
      norm_indicator_le_of_subset hSc_sub _
    refine (eLpNorm_mono h_pt).trans ?_
    exact (hsT_bd t ht_T).le
  -- Combine.
  calc eLpNorm (Sᶜ.indicator (f i)) p volume
      ≤ eLpNorm (Sᶜ.indicator (fun x => f i x - ⇑t x)) p volume +
        eLpNorm (Sᶜ.indicator ⇑t) p volume := h_triangle
    _ ≤ (ε / 2 : ℝ≥0∞) + (ε / 2 : ℝ≥0∞) := add_le_add h_piece1 h_piece2
    _ = ε := ENNReal.add_halves ε

/-! ## Forward direction: totally bounded ⟹ uniform translation
equicontinuity -/

set_option maxHeartbeats 800000 in
/-- **Forward direction (uniform translation equicontinuity).** Any
totally-bounded family of bare functions in `Lp(ℝ^d)` (with `1 ≤ p < ∞`)
is uniformly equicontinuous under translation: for every `ε > 0` there
exists `δ > 0` such that for all `‖h‖ < δ` and all indices `i`,
`‖τ_h (f i) − f i‖_p ≤ ε`.

This is the second half of the Kolmogorov–Riesz–Fréchet criterion's
forward direction. Proof: combine an ε/3 finite Lp-cover of the family
with single-function translation continuity for each cover center
(`translation_continuous_Lp` from `Translation.lean`), using the
ε/3 + ε/3 + ε/3 triangle decomposition along with the translation
invariance `‖τ_h g‖_p = ‖g‖_p`. -/
theorem uniformTranslationEquicontinuous_of_totallyBounded
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {ι : Type*} {f : ι → E → ℝ}
    (hf_mem : ∀ i, MemLp (f i) p volume)
    (hF_tb :
      TotallyBounded ((fun i => (hf_mem i).toLp (f i)) '' (Set.univ : Set ι))) :
    UniformTranslationEquicontinuous p f := by
  have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
  intro ε hε
  rcases eq_or_ne ε ⊤ with hε_top | hε_top
  · refine ⟨1, one_pos, ?_⟩
    intro h _ i
    rw [hε_top]; exact le_top
  have hε_ne_zero : ε ≠ 0 := hε.ne'
  -- η := ε / 3.
  set η : ℝ≥0∞ := ε / 3 with hη_def
  have h3_ne_zero : (3 : ℝ≥0∞) ≠ 0 := three_ne_zero
  have h3_top : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hη_pos : 0 < η := ENNReal.div_pos hε_ne_zero h3_top
  have hη_top : η ≠ ⊤ := ENNReal.div_ne_top hε_top h3_ne_zero
  have hη_toReal_pos : 0 < η.toReal := ENNReal.toReal_pos hη_pos.ne' hη_top
  set ηR : ℝ := η.toReal with hηR_def
  have hηR_pos : 0 < ηR := hη_toReal_pos
  rw [Metric.totallyBounded_iff] at hF_tb
  obtain ⟨T, hT_finite, hT_cover⟩ := hF_tb ηR hηR_pos
  classical
  -- For each center t ∈ T, single-function translation continuity gives a δ_t.
  have h_indiv : ∀ t ∈ T, ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃h : E⦄, ‖h‖ < δ →
        eLpNorm (fun x => ⇑t (x + h) - ⇑t x) p volume ≤ η := fun t _ => by
    have htMem : MemLp (⇑t) p volume := Lp.memLp t
    have htrans := translation_continuous_Lp (d := d) hp_top hp htMem
    rw [ENNReal.tendsto_nhds_zero] at htrans
    have := htrans η hη_pos
    rw [Metric.eventually_nhds_iff] at this
    obtain ⟨δ, hδ_pos, hδ⟩ := this
    refine ⟨δ, hδ_pos, fun h hh => ?_⟩
    have hdist : dist h 0 < δ := by rw [dist_zero_right]; exact hh
    exact hδ hdist
  choose! δT hδT_pos hδT_bd using h_indiv
  by_cases hT_empty : T = ∅
  · -- T empty: cover is empty, image is empty, ι is empty. The conclusion is vacuous.
    refine ⟨1, one_pos, fun h _ i => ?_⟩
    exfalso
    have hFi_mem : (hf_mem i).toLp (f i) ∈
        ((fun i => (hf_mem i).toLp (f i)) '' (Set.univ : Set ι)) := ⟨i, Set.mem_univ _, rfl⟩
    obtain ⟨c, hc_T, _⟩ := Set.mem_iUnion₂.1 (hT_cover hFi_mem)
    rw [hT_empty] at hc_T; exact hc_T
  have hT_nonempty : T.Nonempty := Set.nonempty_iff_ne_empty.mpr hT_empty
  -- Convert T to a finset and take the minimum of δT.
  obtain ⟨Tfin, hTfin_eq⟩ := hT_finite.exists_finset_coe
  have hTfin_nonempty : Tfin.Nonempty := by
    rw [← Finset.coe_nonempty, hTfin_eq]; exact hT_nonempty
  set δ_min : ℝ := (Tfin.image (fun t => δT t)).min'
    (Finset.Nonempty.image hTfin_nonempty _) with hδmin_def
  have hδ_min_pos : 0 < δ_min := by
    rw [hδmin_def]
    refine (Finset.lt_min'_iff _ _).mpr ?_
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨t, ht_in_Tfin, ht_eq⟩ := hx
    rw [← ht_eq]
    have ht_in_T : t ∈ T := hTfin_eq ▸ (ht_in_Tfin : t ∈ (Tfin : Set _))
    exact hδT_pos t ht_in_T
  have hδ_min_le : ∀ t ∈ T, δ_min ≤ δT t := by
    intro t ht
    rw [hδmin_def]
    refine Finset.min'_le _ _ ?_
    rw [Finset.mem_image]
    have ht' : t ∈ Tfin := by
      have : t ∈ (Tfin : Set _) := hTfin_eq.symm ▸ ht
      exact this
    exact ⟨t, ht', rfl⟩
  refine ⟨δ_min, hδ_min_pos, fun h hh i => ?_⟩
  set Fi := (hf_mem i).toLp (f i) with hFi_def
  have hFi_mem : Fi ∈ ((fun i => (hf_mem i).toLp (f i)) '' (Set.univ : Set ι)) :=
    ⟨i, Set.mem_univ _, rfl⟩
  obtain ⟨t, ht_T, hFi_t_close⟩ := Set.mem_iUnion₂.1 (hT_cover hFi_mem)
  have h_dist : dist Fi t < ηR := mem_ball.mp hFi_t_close
  -- eLpNorm bound for f_i - ⇑t.
  have h_eLpNorm_fi_t :
      eLpNorm (fun x => f i x - ⇑t x) p volume ≤ η := by
    have h_dist_le : dist Fi t ≤ η.toReal := by
      rw [← hηR_def]; exact h_dist.le
    exact eLpNorm_sub_le_of_dist_le (hf_mem i) t hη_top h_dist_le
  -- Translation invariance applied to f_i - ⇑t.
  have h_eLpNorm_fi_t_translated :
      eLpNorm (fun x => f i (x + h) - ⇑t (x + h)) p volume ≤ η := by
    have h_eq : eLpNorm (fun x => f i (x + h) - ⇑t (x + h)) p volume =
        eLpNorm (fun x => f i x - ⇑t x) p volume := by
      have := eLpNorm_translation_eq (d := d) (p := p)
        (f := fun y => f i y - ⇑t y) h
      simpa using this
    rw [h_eq]; exact h_eLpNorm_fi_t
  -- Translation continuity at h for ⇑t.
  have h_eLpNorm_t_trans :
      eLpNorm (fun x => ⇑t (x + h) - ⇑t x) p volume ≤ η := by
    have hh_lt : ‖h‖ < δT t := lt_of_lt_of_le hh (hδ_min_le t ht_T)
    exact hδT_bd t ht_T hh_lt
  -- Triangle decomposition:
  -- f_i(x+h) - f_i(x) = (f_i(x+h) - t(x+h)) + (t(x+h) - t(x)) + (t(x) - f_i(x)).
  set g₁ : E → ℝ := fun x => f i (x + h) - ⇑t (x + h)
  set g₂ : E → ℝ := fun x => ⇑t (x + h) - ⇑t x
  set g₃ : E → ℝ := fun x => ⇑t x - f i x
  have h_decomp : ∀ x, f i (x + h) - f i x = g₁ x + g₂ x + g₃ x := fun x => by
    show f i (x + h) - f i x = _ + _ + _
    simp only [g₁, g₂, g₃]
    ring
  have h_strong_fi : AEStronglyMeasurable (f i) volume :=
    (hf_mem i).aestronglyMeasurable
  have h_strong_t : AEStronglyMeasurable (⇑t) volume :=
    (Lp.memLp t).aestronglyMeasurable
  have h_mp : MeasurePreserving (fun x : E => x + h) volume volume :=
    translation_measurePreserving h
  have h_strong_fi_trans : AEStronglyMeasurable (fun x => f i (x + h)) volume :=
    h_strong_fi.comp_measurePreserving h_mp
  have h_strong_t_trans : AEStronglyMeasurable (fun x => ⇑t (x + h)) volume :=
    h_strong_t.comp_measurePreserving h_mp
  have h_strong_g₁ : AEStronglyMeasurable g₁ volume :=
    h_strong_fi_trans.sub h_strong_t_trans
  have h_strong_g₂ : AEStronglyMeasurable g₂ volume :=
    h_strong_t_trans.sub h_strong_t
  have h_strong_g₃ : AEStronglyMeasurable g₃ volume :=
    h_strong_t.sub h_strong_fi
  have h_strong_sum_12 : AEStronglyMeasurable (g₁ + g₂) volume :=
    h_strong_g₁.add h_strong_g₂
  have h_eLpNorm_decomp :
      eLpNorm (fun x => f i (x + h) - f i x) p volume =
        eLpNorm (fun x => g₁ x + g₂ x + g₃ x) p volume :=
    eLpNorm_congr_ae (Filter.Eventually.of_forall h_decomp)
  have h_triangle1 :
      eLpNorm (fun x => g₁ x + g₂ x + g₃ x) p volume ≤
      eLpNorm (fun x => g₁ x + g₂ x) p volume + eLpNorm g₃ p volume := by
    have heq : (fun x => g₁ x + g₂ x + g₃ x) = (fun x => g₁ x + g₂ x) + g₃ := by
      funext x; rfl
    rw [heq]
    exact eLpNorm_add_le h_strong_sum_12 h_strong_g₃ hp
  have h_triangle2 :
      eLpNorm (fun x => g₁ x + g₂ x) p volume ≤
        eLpNorm g₁ p volume + eLpNorm g₂ p volume := by
    have heq : (fun x => g₁ x + g₂ x) = g₁ + g₂ := by funext x; rfl
    rw [heq]
    exact eLpNorm_add_le h_strong_g₁ h_strong_g₂ hp
  have h_g₁ : eLpNorm g₁ p volume ≤ η := h_eLpNorm_fi_t_translated
  have h_g₂ : eLpNorm g₂ p volume ≤ η := h_eLpNorm_t_trans
  have h_g₃ : eLpNorm g₃ p volume ≤ η := by
    have h_eq : g₃ = -(fun x => f i x - ⇑t x) := by funext x; simp [g₃]
    rw [h_eq, eLpNorm_neg]
    exact h_eLpNorm_fi_t
  -- Combine: total ≤ 3η = ε.
  have h_three_η : (η + η) + η = ε := by
    rw [hη_def, ENNReal.div_add_div_same, ENNReal.div_add_div_same]
    -- Goal: (ε + ε + ε) / 3 = ε.
    rw [show (ε + ε + ε : ℝ≥0∞) = ε * 3 from by ring,
        mul_div_assoc, ENNReal.div_self h3_ne_zero h3_top, mul_one]
  calc eLpNorm (fun x => f i (x + h) - f i x) p volume
      = eLpNorm (fun x => g₁ x + g₂ x + g₃ x) p volume := h_eLpNorm_decomp
    _ ≤ eLpNorm (fun x => g₁ x + g₂ x) p volume + eLpNorm g₃ p volume := h_triangle1
    _ ≤ (eLpNorm g₁ p volume + eLpNorm g₂ p volume) + eLpNorm g₃ p volume :=
        add_le_add h_triangle2 le_rfl
    _ ≤ (η + η) + η := add_le_add (add_le_add h_g₁ h_g₂) h_g₃
    _ = ε := h_three_η

/-! ## Backward direction infrastructure -/

/-! ### Lemma 1 — pointwise Hölder bound for convolution

For Hölder-conjugate real exponents `p, q ≥ 1`, the convolution `η ⋆ f`
is pointwise bounded by `‖η‖_q · ‖f‖_p`. This is the crucial ingredient
for the sup-norm bound on the mollified family in the K-R-F backward
direction. -/

/-- Pointwise enorm bound for convolution: `‖(η ⋆ f)(x)‖ₑ ≤ ∫⁻ t, ‖η(x-t)‖ₑ * ‖f(t)‖ₑ`.
This is the "swap" form, integrating over the second factor's argument. -/
private lemma enorm_convolution_lsmul_le_swap
    (η f : E → ℝ) (hη_meas : Measurable η) (hf_meas : Measurable f) (x : E) :
    ‖(η ⋆[lsmul ℝ ℝ, (volume : Measure E)] f) x‖ₑ ≤
      ∫⁻ t, ‖η (x - t)‖ₑ * ‖f t‖ₑ ∂(volume : Measure E) := by
  -- The original integrand is η(t) · f(x-t). After change of variable t ↦ x-t we get
  -- ∫⁻ t, ‖η(t)‖ * ‖f(x-t)‖ = ∫⁻ s, ‖η(x-s)‖ * ‖f s‖.
  have h1 := enorm_convolution_lsmul_le η f x
  refine h1.trans ?_
  -- Now bound `∫⁻ t, ‖η t‖ₑ * ‖f(x-t)‖ₑ ≤ ∫⁻ s, ‖η(x-s)‖ₑ * ‖f s‖ₑ` via change of var.
  have hmp : MeasurePreserving (fun t : E => x - t) volume volume :=
    measurePreserving_const_sub (d := d) x
  set g : E → ℝ≥0∞ := fun t => ‖η t‖ₑ * ‖f (x - t)‖ₑ with hg_def
  have hg_meas : Measurable g := by
    refine Measurable.mul hη_meas.enorm ?_
    exact (hf_meas.comp (measurable_id.const_sub x)).enorm
  have h_swap : ∫⁻ t, g t ∂(volume : Measure E) =
      ∫⁻ s, g (x - s) ∂(volume : Measure E) :=
    (hmp.lintegral_comp hg_meas).symm
  have h_simplify : ∀ s : E, g (x - s) = ‖η (x - s)‖ₑ * ‖f s‖ₑ := by
    intro s
    simp only [hg_def, sub_sub_cancel]
  -- Both ∫⁻ t, g t and ∫⁻ s, g (x-s) reduce to the desired form.
  show ∫⁻ t, ‖η t‖ₑ * ‖f (x - t)‖ₑ ∂volume ≤
    ∫⁻ t, ‖η (x - t)‖ₑ * ‖f t‖ₑ ∂volume
  rw [show (∫⁻ t, ‖η t‖ₑ * ‖f (x - t)‖ₑ ∂(volume : Measure E)) = ∫⁻ t, g t ∂volume from rfl]
  rw [h_swap]
  exact le_of_eq (lintegral_congr h_simplify)

/-- **Lemma 1 (Hölder convolution bound).** For real Hölder-conjugate
exponents `p, q ≥ 1` and `f, η : E → ℝ`, the convolution `η ⋆ f` is
pointwise bounded by `‖η‖_q · ‖f‖_p`. We use the "η integrand on x - t"
form: `(η ⋆ f)(x) = ∫ η(x-t) · f(t) dt` and apply Hölder. -/
private lemma enorm_convolution_le_eLpNorm_mul_eLpNorm
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {η f : E → ℝ} (hη_meas : Measurable η) (hf_meas : Measurable f)
    (x : E) :
    ‖(η ⋆[lsmul ℝ ℝ, (volume : Measure E)] f) x‖ₑ ≤
      eLpNorm η (ENNReal.ofReal q) volume *
        eLpNorm f (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hp_ne_zero : (ENNReal.ofReal p : ℝ≥0∞) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero]; linarith
  have hp_ne_top : (ENNReal.ofReal p : ℝ≥0∞) ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_ne_zero : (ENNReal.ofReal q : ℝ≥0∞) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero]; linarith
  have hq_ne_top : (ENNReal.ofReal q : ℝ≥0∞) ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
  -- Pointwise enorm bound for the convolution.
  have hpt := enorm_convolution_lsmul_le_swap (d := d) η f hη_meas hf_meas x
  refine hpt.trans ?_
  -- Apply Hölder: ∫⁻ t, ‖η(x-t)‖ₑ · ‖f t‖ₑ
  --   ≤ (∫⁻ t, ‖η(x-t)‖ₑ ^ q)^(1/q) · (∫⁻ t, ‖f t‖ₑ ^ p)^(1/p).
  set u : E → ℝ≥0∞ := fun t => ‖η (x - t)‖ₑ with hu_def
  set v : E → ℝ≥0∞ := fun t => ‖f t‖ₑ with hv_def
  have hu_meas : AEMeasurable u volume :=
    (hη_meas.comp (measurable_id.const_sub x)).enorm.aemeasurable
  have hv_meas : AEMeasurable v volume := hf_meas.enorm.aemeasurable
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure E)
    hpq.symm hu_meas hv_meas
  -- The (u * v) form is just pointwise product, equal to our integrand.
  have h_int_eq : ∫⁻ t, u t * v t ∂(volume : Measure E) =
      ∫⁻ t, ‖η (x - t)‖ₑ * ‖f t‖ₑ ∂volume := by
    refine lintegral_congr (fun t => ?_); rfl
  have h_mul_eq : ∫⁻ t, (u * v) t ∂(volume : Measure E) =
      ∫⁻ t, ‖η (x - t)‖ₑ * ‖f t‖ₑ ∂volume := h_int_eq
  rw [← h_mul_eq]
  refine hHolder.trans_eq ?_
  -- Compute the two factors in terms of eLpNorm.
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne_zero hq_ne_top,
      hp_toReal, hq_toReal]
  -- Reduce ∫⁻ t, ‖η(x-t)‖ₑ ^ q = ∫⁻ t, ‖η t‖ₑ ^ q via measure-preserving change.
  have hmp : MeasurePreserving (fun t : E => x - t) volume volume :=
    measurePreserving_const_sub (d := d) x
  have h_eta_int :
      ∫⁻ t, ‖η (x - t)‖ₑ ^ q ∂(volume : Measure E) =
        ∫⁻ t, ‖η t‖ₑ ^ q ∂volume := by
    have hcomp : ∫⁻ t, ‖η (x - t)‖ₑ ^ q ∂(volume : Measure E) =
        ∫⁻ t, ((‖η ·‖ₑ ^ q) ∘ (fun t : E => x - t)) t ∂volume := rfl
    rw [hcomp]
    exact hmp.lintegral_comp (hη_meas.enorm.pow_const _)
  rw [h_eta_int]

/-! ### Lemma 2 — sup-norm convolution bound (real form) -/

/-- **Lemma 2 (sup-norm convolution bound, real form).** Real-valued
wrapper of Lemma 1: when both `‖η‖_q` and `‖f‖_p` are finite, the
convolution is pointwise bounded by their product.

This is the tool we use to bound `‖η ⋆ f i‖_∞` uniformly in `i` in the
K-R-F backward direction. -/
lemma sup_norm_convolution_le
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {η f : E → ℝ} (hη_meas : Measurable η) (hf_meas : Measurable f)
    (hη_finite : eLpNorm η (ENNReal.ofReal q) volume ≠ ⊤)
    (hf_finite : eLpNorm f (ENNReal.ofReal p) volume ≠ ⊤)
    (x : E) :
    |(η ⋆[lsmul ℝ ℝ, (volume : Measure E)] f) x| ≤
      (eLpNorm η (ENNReal.ofReal q) volume).toReal *
        (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
  -- The enorm of a real number equals ENNReal.ofReal of its absolute value.
  have habs_eq : ‖(η ⋆[lsmul ℝ ℝ, (volume : Measure E)] f) x‖ₑ =
      ENNReal.ofReal |(η ⋆[lsmul ℝ ℝ, (volume : Measure E)] f) x| := by
    rw [Real.enorm_eq_ofReal_abs]
  have h1 := enorm_convolution_le_eLpNorm_mul_eLpNorm (d := d) hpq hη_meas hf_meas x
  rw [habs_eq] at h1
  -- Convert ENNReal inequality to real inequality.
  have h_prod_ne_top :
      eLpNorm η (ENNReal.ofReal q) volume *
        eLpNorm f (ENNReal.ofReal p) volume ≠ ⊤ :=
    ENNReal.mul_ne_top hη_finite hf_finite
  have h2 : ENNReal.ofReal |(η ⋆[lsmul ℝ ℝ, (volume : Measure E)] f) x| ≤
      ENNReal.ofReal
        ((eLpNorm η (ENNReal.ofReal q) volume).toReal *
          (eLpNorm f (ENNReal.ofReal p) volume).toReal) := by
    rw [show ENNReal.ofReal
        ((eLpNorm η (ENNReal.ofReal q) volume).toReal *
          (eLpNorm f (ENNReal.ofReal p) volume).toReal) =
        eLpNorm η (ENNReal.ofReal q) volume *
          eLpNorm f (ENNReal.ofReal p) volume from ?_]
    · exact h1
    · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hη_finite,
          ENNReal.ofReal_toReal hf_finite]
  have h_nn : 0 ≤ (eLpNorm η (ENNReal.ofReal q) volume).toReal *
      (eLpNorm f (ENNReal.ofReal p) volume).toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  exact (ENNReal.ofReal_le_ofReal_iff h_nn).mp h2

/-! ### Lemma 5 — uniform Lp convergence of mollification

Uniform variant of `tendsto_eLpNorm_normedConvolution_sub`: from
`UniformTranslationEquicontinuous` we extract a single δ > 0 such that
all bumps with `rOut < δ` give an Lp-error `≤ ε` simultaneously across
the whole family. -/

/-- A version of `translation_continuous_Lp_sub` for a single function `f`,
parametrized to produce the explicit δ. We need the more flexible "subtract"
form `f(x-y) - f(x)`, derived from `f(x+h) - f(x)` via `h := -y`. -/
private lemma uniform_translation_sub_of_uec
    {p : ℝ} (hp : 1 ≤ p)
    {ι : Type*} {f : ι → E → ℝ}
    (h_uec : UniformTranslationEquicontinuous (.ofReal p) f)
    {ε : ℝ≥0∞} (hε_pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃y : E⦄, ‖y‖ < δ → ∀ i,
      eLpNorm (fun x => f i (x - y) - f i x) (.ofReal p) volume ≤ ε := by
  -- Use the `+ h` form with h := -y; ‖-y‖ = ‖y‖.
  obtain ⟨δ, hδ_pos, hδ⟩ := h_uec hε_pos
  refine ⟨δ, hδ_pos, fun y hy i => ?_⟩
  have h_eq : (fun x : E => f i (x - y) - f i x) =
      (fun x => f i (x + (-y)) - f i x) := by
    funext x; rw [show x + (-y) = x - y from by rw [sub_eq_add_neg]]
  rw [h_eq]
  refine hδ ?_ i
  rw [norm_neg]; exact hy

/-- **Lemma 5 (uniform Lp convergence of mollification).** Given a
uniformly translation-equicontinuous family `f : ι → E → ℝ` in
`Lp(ℝ^d)` with `1 ≤ p < ∞`, for every `ε > 0` there is a single `δ > 0`
such that for *every* normalized bump `η` with `η.rOut < δ` and *every*
index `i`, `‖η.normed ⋆ f i − f i‖_p ≤ ε`.

This is the uniform variant of `tendsto_eLpNorm_normedConvolution_sub`
(`Mollification.lean`); the same proof structure applies, with the
single-function translation continuity replaced by the uniform
`h_uec` hypothesis. -/
theorem uniform_eLpNorm_normedConvolution_sub_le
    [FiniteDimensional ℝ E]
    {p : ℝ} (hp : 1 ≤ p)
    {ι : Type*} {f : ι → E → ℝ}
    (hf_mem : ∀ i, MemLp (f i) (.ofReal p) volume)
    (h_uec : UniformTranslationEquicontinuous (.ofReal p) f)
    {ε : ℝ≥0∞} (hε_pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (η : ContDiffBump (0 : E)), η.rOut < δ → ∀ i,
      eLpNorm
        (fun x => ((η.normed volume) ⋆[lsmul ℝ ℝ, (volume : Measure E)] f i) x - f i x)
        (.ofReal p) volume ≤ ε := by
  have hp_pos : 0 < p := lt_of_lt_of_le one_pos hp
  have hp_ne_zero : (ENNReal.ofReal p : ℝ≥0∞) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero]; linarith
  have hp_ne_top : (ENNReal.ofReal p : ℝ≥0∞) ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hp₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp
  -- Get the uniform δ from translation equicontinuity.
  obtain ⟨δ, hδ_pos, hδ_bd⟩ := uniform_translation_sub_of_uec hp h_uec hε_pos
  refine ⟨δ, hδ_pos, fun η hη_lt i => ?_⟩
  -- Mostly identical to single-function proof.
  set fi : E → ℝ := f i
  have hfi : MemLp fi (.ofReal p) volume := hf_mem i
  -- Use a strongly measurable representative.
  set f' : E → ℝ := hfi.1.mk fi with hf'_def
  have hf'_meas : Measurable f' := hfi.1.stronglyMeasurable_mk.measurable
  have hf'_ae : f' =ᵐ[volume] fi := (hfi.1.ae_eq_mk).symm
  have hf'_memLp : MemLp f' (.ofReal p) volume := hfi.ae_eq hf'_ae.symm
  set φN : E → ℝ := η.normed volume with hφN_def
  have hφN_cont : Continuous φN := η.continuous_normed
  have hφN_meas : Measurable φN := hφN_cont.measurable
  have hφN_nn : ∀ y, 0 ≤ φN y := η.nonneg_normed
  have hφN_cs : HasCompactSupport φN := η.hasCompactSupport_normed
  have hsupp_sub : Function.support φN ⊆ Metric.ball (0 : E) δ := by
    rw [η.support_normed_eq]
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy ⊢
    exact lt_trans hy hη_lt
  have hφN_int_one : ∫ y, φN y ∂(volume : Measure E) = 1 := η.integral_normed
  obtain ⟨C, hC⟩ := hφN_cont.bounded_above_of_compact_support hφN_cs
  have hK_compact : IsCompact (tsupport φN) := hφN_cs
  have hK_meas : MeasurableSet (tsupport φN) := hK_compact.isClosed.measurableSet
  have hK_finite : (volume : Measure E) (tsupport φN) < ⊤ := hK_compact.measure_lt_top
  have hK_finite_restrict :
      IsFiniteMeasure ((volume : Measure E).restrict (tsupport φN)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact hK_finite
  -- Pointwise enorm bound for the convolution difference.
  have hptwise : ∀ x : E,
      ‖((φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') x) - f' x‖ₑ ≤
        ∫⁻ y, ENNReal.ofReal (φN y) * ‖f' (x - y) - f' x‖ₑ
          ∂(volume : Measure E) := by
    intro x
    have hshift_mp : MeasurePreserving (fun t : E => x - t) volume volume :=
      measurePreserving_const_sub (d := d) x
    have hf'_shift_memLp : MemLp (fun y => f' (x - y)) (.ofReal p) volume :=
      hf'_memLp.comp_measurePreserving hshift_mp
    have hf'_shift_strong : AEStronglyMeasurable (fun y => f' (x - y)) volume :=
      hf'_shift_memLp.1
    have hf'_shift_restrict_L1 :
        Integrable (fun y => f' (x - y)) ((volume : Measure E).restrict (tsupport φN)) := by
      have hshiftLp := hf'_shift_memLp.restrict (tsupport φN)
      exact hshiftLp.integrable hp₁
    have hprod_supp : Function.support (fun y => φN y * f' (x - y)) ⊆ tsupport φN := by
      intro y hy
      rw [Function.mem_support] at hy
      by_contra h
      have hφN_zero : φN y = 0 := image_eq_zero_of_notMem_tsupport h
      apply hy
      rw [hφN_zero, zero_mul]
    have hφN_bound_ae :
        ∀ᵐ y ∂((volume : Measure E).restrict (tsupport φN)), ‖φN y‖ ≤ C :=
      Filter.Eventually.of_forall (fun y => hC y)
    have hφN_restr : AEStronglyMeasurable φN
        ((volume : Measure E).restrict (tsupport φN)) :=
      hφN_cont.aestronglyMeasurable
    have hprod_IOn :
        IntegrableOn (fun y => φN y * f' (x - y)) (tsupport φN) volume := by
      exact hf'_shift_restrict_L1.bdd_mul hφN_restr hφN_bound_ae
    have hint1 : Integrable (fun y => φN y * f' (x - y)) volume :=
      (integrableOn_iff_integrable_of_support_subset hprod_supp).mp hprod_IOn
    have hint2 : Integrable (fun y => φN y * f' x) volume :=
      (η.integrable_normed).mul_const _
    have hconv_eq : (φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') x =
        ∫ y, φN y * f' (x - y) ∂volume := by
      rw [convolution_def]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
      simp [lsmul_apply, smul_eq_mul]
    have hconst_eq : (∫ y, φN y * f' x ∂(volume : Measure E)) = f' x := by
      rw [integral_mul_const, hφN_int_one, one_mul]
    have hsub :
        ((φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') x) - f' x =
          ∫ y, φN y * (f' (x - y) - f' x) ∂volume := by
      have hRHS : ∫ y, φN y * (f' (x - y) - f' x) ∂(volume : Measure E) =
          (∫ y, φN y * f' (x - y) ∂volume) - ∫ y, φN y * f' x ∂volume := by
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
        ring
      rw [hRHS, hconv_eq, hconst_eq]
    rw [hsub]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine lintegral_mono (fun y => ?_)
    rw [show ‖φN y * (f' (x - y) - f' x)‖ₑ = ‖φN y‖ₑ * ‖f' (x - y) - f' x‖ₑ from
      enorm_mul _ _]
    rw [Real.enorm_of_nonneg (hφN_nn y)]
  -- Step 2: Minkowski integral + translation continuity.
  set g : E → E → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (φN y) * ‖f' (x - y) - f' x‖ₑ with hg_def
  have hg_uncurry_meas : Measurable (Function.uncurry g) := by
    show Measurable (fun q : E × E =>
      ENNReal.ofReal (φN q.2) * ‖f' (q.1 - q.2) - f' q.1‖ₑ)
    refine Measurable.mul ?_ ?_
    · exact (ENNReal.measurable_ofReal.comp hφN_meas).comp measurable_snd
    · exact ((hf'_meas.comp (measurable_fst.sub measurable_snd)).sub
        (hf'_meas.comp measurable_fst)).enorm
  have hMink :=
    lintegral_Lp_lintegral_le (μ := (volume : Measure E)) (ν := (volume : Measure E))
      hp hg_uncurry_meas
  have h_inner_eq : ∀ y : E,
      (∫⁻ x, (g x y) ^ p ∂(volume : Measure E)) ^ (1 / p) =
        ENNReal.ofReal (φN y) *
          eLpNorm (fun x => f' (x - y) - f' x) (.ofReal p) volume := by
    intro y
    simp only [hg_def]
    have hΔ_meas : Measurable (fun x : E => f' (x - y) - f' x) :=
      (hf'_meas.comp (measurable_id.sub_const y)).sub hf'_meas
    have h_innerint :
        ∫⁻ x, (ENNReal.ofReal (φN y) * ‖f' (x - y) - f' x‖ₑ) ^ p
          ∂(volume : Measure E) =
        ENNReal.ofReal (φN y) ^ p *
          ∫⁻ x, ‖f' (x - y) - f' x‖ₑ ^ p ∂volume := by
      have heq : ∀ x, (ENNReal.ofReal (φN y) * ‖f' (x - y) - f' x‖ₑ) ^ p =
          ENNReal.ofReal (φN y) ^ p * ‖f' (x - y) - f' x‖ₑ ^ p := by
        intro x
        exact ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
      calc ∫⁻ x, (ENNReal.ofReal (φN y) * ‖f' (x - y) - f' x‖ₑ) ^ p ∂volume
          = ∫⁻ x, ENNReal.ofReal (φN y) ^ p * ‖f' (x - y) - f' x‖ₑ ^ p ∂volume :=
            lintegral_congr heq
        _ = ENNReal.ofReal (φN y) ^ p * ∫⁻ x, ‖f' (x - y) - f' x‖ₑ ^ p ∂volume :=
            lintegral_const_mul _ (hΔ_meas.enorm.pow_const _)
    rw [h_innerint]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 1/p)]
    rw [← ENNReal.rpow_mul, mul_one_div, div_self hp_pos.ne', ENNReal.rpow_one]
    congr 1
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top, hp_toReal]
  -- Pointwise outer bound: for each y, integrand ≤ ENNReal.ofReal(φN y) * ε.
  have h_pointwise_bd : ∀ y : E,
      ENNReal.ofReal (φN y) *
          eLpNorm (fun x => f' (x - y) - f' x) (.ofReal p) volume ≤
        ENNReal.ofReal (φN y) * ε := by
    intro y
    by_cases hy : y ∈ Metric.ball (0 : E) δ
    · -- Need: eLpNorm ≤ ε for f'(·-y) - f'.
      -- We have h_uec for `fi := f i`, but f' =ᵐ fi. Use congr.
      have hy_norm : ‖y‖ < δ := by
        rw [Metric.mem_ball, dist_zero_right] at hy; exact hy
      -- Translate the eLpNorm bound from f to f'.
      have h_uec_fi := hδ_bd hy_norm i
      -- f' (x-y) - f' x =ᵐ fi (x-y) - fi x.
      have h_shift_ae : (fun x => f' (x - y)) =ᵐ[volume] (fun x => fi (x - y)) := by
        have hmp : MeasurePreserving (fun x : E => x - y) volume volume :=
          measurePreserving_sub_right (d := d) y
        exact hmp.quasiMeasurePreserving.ae_eq_comp hf'_ae
      have h_diff_ae : (fun x => f' (x - y) - f' x) =ᵐ[volume]
          (fun x => fi (x - y) - fi x) := by
        filter_upwards [h_shift_ae, hf'_ae] with x hx1 hx2
        rw [hx1, hx2]
      have h_eLp_eq : eLpNorm (fun x => f' (x - y) - f' x) (.ofReal p) volume =
          eLpNorm (fun x => fi (x - y) - fi x) (.ofReal p) volume :=
        eLpNorm_congr_ae h_diff_ae
      rw [h_eLp_eq]
      exact mul_le_mul_left' h_uec_fi _
    · have hφN_zero : φN y = 0 := by
        by_contra hne
        have hy_supp : y ∈ Function.support φN := hne
        have : y ∈ Metric.ball (0 : E) δ := hsupp_sub hy_supp
        exact hy this
      rw [hφN_zero, ENNReal.ofReal_zero, zero_mul, zero_mul]
  -- Outer integral ≤ ε · ∫ φN = ε.
  have h_outer_bd :
      ∫⁻ y,
        (∫⁻ x, (g x y) ^ p ∂(volume : Measure E)) ^ (1 / p) ∂volume ≤ ε := by
    have hmeas_φofReal :
        Measurable (fun y : E => ENNReal.ofReal (φN y)) :=
      ENNReal.measurable_ofReal.comp hφN_meas
    have hint_eq_one :
        ∫⁻ y, ENNReal.ofReal (φN y) ∂(volume : Measure E) = 1 := by
      have heq : (fun y => ENNReal.ofReal (φN y)) = (fun y => ‖φN y‖ₑ) := by
        funext y; rw [Real.enorm_of_nonneg (hφN_nn y)]
      rw [heq]
      -- Use integral_normed = 1.
      rw [show (∫⁻ y, ‖φN y‖ₑ ∂(volume : Measure E)) =
        ∫⁻ y, ENNReal.ofReal (φN y) ∂volume from by
          refine lintegral_congr (fun y => ?_); rw [Real.enorm_of_nonneg (hφN_nn y)]]
      rw [← ofReal_integral_eq_lintegral_ofReal η.integrable_normed
        (Filter.Eventually.of_forall hφN_nn), η.integral_normed, ENNReal.ofReal_one]
    calc ∫⁻ y, (∫⁻ x, (g x y) ^ p ∂(volume : Measure E)) ^ (1 / p) ∂volume
        = ∫⁻ y, ENNReal.ofReal (φN y) *
            eLpNorm (fun x => f' (x - y) - f' x) (.ofReal p) volume ∂volume :=
          lintegral_congr h_inner_eq
      _ ≤ ∫⁻ y, ENNReal.ofReal (φN y) * ε ∂(volume : Measure E) :=
          lintegral_mono h_pointwise_bd
      _ = (∫⁻ y, ENNReal.ofReal (φN y) ∂volume) * ε :=
          lintegral_mul_const _ hmeas_φofReal
      _ = 1 * ε := by rw [hint_eq_one]
      _ = ε := one_mul _
  -- Main eLpNorm bound for f'.
  have hmain_eLp :
      eLpNorm (fun x =>
        ((φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') x) - f' x)
          (.ofReal p) volume ≤ ε := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top, hp_toReal]
    have hstep1 :
        ∫⁻ x, ‖((φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') x) - f' x‖ₑ ^ p
            ∂(volume : Measure E) ≤
          ∫⁻ x, (∫⁻ y, g x y ∂volume) ^ p ∂volume := by
      refine lintegral_mono (fun x => ?_)
      exact ENNReal.rpow_le_rpow (hptwise x) hp_pos.le
    have hstep2 :
        (∫⁻ x, ‖((φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') x) - f' x‖ₑ ^ p
            ∂(volume : Measure E)) ^ (1 / p) ≤
          (∫⁻ x, (∫⁻ y, g x y ∂volume) ^ p ∂volume) ^ (1 / p) :=
      ENNReal.rpow_le_rpow hstep1 (by positivity : (0:ℝ) ≤ 1/p)
    exact hstep2.trans (hMink.trans h_outer_bd)
  -- Transfer back to f i.
  have htransfer :
      eLpNorm (fun x =>
        ((η.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure E)] fi) x) - fi x)
          (.ofReal p) volume =
      eLpNorm (fun x =>
        ((φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') x) - f' x)
          (.ofReal p) volume := by
    refine eLpNorm_congr_ae ?_
    have hconv_ae :
        (fun x => (η.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure E)] fi) x) =ᵐ[volume]
        (fun x => (φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') x) := by
      refine Filter.Eventually.of_forall (fun x => ?_)
      simp only [convolution_def, hφN_def]
      refine integral_congr_ae ?_
      have hmp : MeasurePreserving (fun t : E => x - t) volume volume :=
        measurePreserving_const_sub (d := d) x
      have hshift : (fun t => fi (x - t)) =ᵐ[volume] (fun t => f' (x - t)) :=
        hmp.quasiMeasurePreserving.ae_eq_comp hf'_ae.symm
      filter_upwards [hshift] with t ht
      simp [ht]
    filter_upwards [hconv_ae, hf'_ae] with x hcx hfx
    rw [hcx, hfx]
  rw [htransfer]
  exact hmain_eLp

/-! ### Lemma 3 — sup-norm equicontinuity of the mollified family

For a normalized bump `η.normed` and a family `f : ι → E → ℝ` uniformly
bounded in `L^p`, the convolutions `η.normed ⋆ f i` are uniformly
equicontinuous in `x`. The proof is Hölder applied to the difference
`((φN ⋆ f i)(x) - (φN ⋆ f i)(y)) = ∫ [φN(x - s) - φN(y - s)] f i(s) ds`,
combined with translation continuity of `φN` in `L^q`. -/

/-- **Lemma 3 (uniform equicontinuity of the mollified family).** For
real Hölder-conjugate exponents `1 < p, q < ∞` and a uniformly
`L^p`-bounded family `f : ι → E → ℝ`, the convolutions
`η.normed ⋆ f i` are uniformly equicontinuous as functions of `x`:
for every `ε > 0` there is `δ > 0` such that for all `i` and all
`x, y` with `‖x - y‖ < δ`,
```
|(η.normed ⋆ f i)(x) - (η.normed ⋆ f i)(y)| < ε.
```

Proof: Write `(φN ⋆ f i)(x) - (φN ⋆ f i)(y) = ∫ Δ(s) f i(s) ds` where
`Δ(s) := φN(x - s) - φN(y - s)`. Apply Lemma 1 (Hölder pointwise bound)
to obtain `|·| ≤ ‖Δ‖_q · ‖f i‖_p ≤ ‖Δ‖_q · M`. By translation invariance,
`‖Δ‖_q = ‖φN(·) - φN(· + (y-x))‖_q`, which tends to 0 as `y - x → 0` by
`translation_continuous_Lp` applied to `φN`. -/
private lemma convolution_uniformContinuous_on_ball
    [FiniteDimensional ℝ E]
    (η : ContDiffBump (0 : E)) {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hpq : Real.HolderConjugate p q)
    {ι : Type*} {f : ι → E → ℝ}
    (hf_mem : ∀ i, MemLp (f i) (.ofReal p) volume)
    (M : ℝ) (hM : ∀ i, eLpNorm (f i) (.ofReal p) volume ≤ ENNReal.ofReal M) :
    ∀ ε > 0, ∃ δ > 0, ∀ i, ∀ x y : E, ‖x - y‖ < δ →
      |(η.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure E)] f i) x -
       (η.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure E)] f i) y| < ε := by
  intro ε hε_pos
  set φN : E → ℝ := η.normed volume with hφN_def
  have hφN_cont : Continuous φN := η.continuous_normed
  have hφN_meas : Measurable φN := hφN_cont.measurable
  have hφN_cs : HasCompactSupport φN := η.hasCompactSupport_normed
  -- φN is in MemLp for any exponent since it's continuous + compact support.
  have hφN_memLp_q : MemLp φN (ENNReal.ofReal q) volume :=
    hφN_cont.memLp_of_hasCompactSupport hφN_cs
  -- M_eff = max(M, 1) so we can divide cleanly.
  set Meff : ℝ := max M 1 with hMeff_def
  have hMeff_pos : 0 < Meff := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM_le_Meff : ENNReal.ofReal M ≤ ENNReal.ofReal Meff :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  -- We need ε / (Meff + 1) for translation continuity of φN.
  set ε' : ℝ := ε / (Meff + 1) with hε'_def
  have hε'_pos : 0 < ε' := div_pos hε_pos (by linarith)
  -- Translation continuity of φN in L^q.
  have hp_q_top : (ENNReal.ofReal q : ℝ≥0∞) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_q_one_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hq.le
  have h_trans :=
    translation_continuous_Lp (d := d) hp_q_top hp_q_one_le hφN_memLp_q
  rw [ENNReal.tendsto_nhds_zero] at h_trans
  -- Find δ such that for ‖h‖ < δ, ‖φN(·+h) - φN‖_q ≤ ε'.
  have hε'_ennreal_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ε' := by
    rw [ENNReal.ofReal_pos]; exact hε'_pos
  obtain ⟨δ, hδ_pos, hδ_bd⟩ := by
    have := (Metric.eventually_nhds_iff.mp (h_trans (ENNReal.ofReal ε') hε'_ennreal_pos))
    exact this
  refine ⟨δ, hδ_pos, fun i x y hxy_lt => ?_⟩
  -- Use a measurable representative of f i.
  set fi : E → ℝ := f i
  have hfi_memLp : MemLp fi (ENNReal.ofReal p) volume := hf_mem i
  set f' : E → ℝ := hfi_memLp.1.mk fi with hf'_def
  have hf'_meas : Measurable f' := hfi_memLp.1.stronglyMeasurable_mk.measurable
  have hf'_ae : f' =ᵐ[volume] fi := (hfi_memLp.1.ae_eq_mk).symm
  have hf'_memLp : MemLp f' (ENNReal.ofReal p) volume := hfi_memLp.ae_eq hf'_ae.symm
  have hf'_eLpNorm : eLpNorm f' (ENNReal.ofReal p) volume =
      eLpNorm fi (ENNReal.ofReal p) volume := eLpNorm_congr_ae hf'_ae
  -- The convolutions agree pointwise: (φN ⋆ fi)(x) = (φN ⋆ f')(x) for every x.
  have hconv_eq : ∀ z : E,
      (φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] fi) z =
      (φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') z := by
    intro z
    simp only [convolution_def]
    refine integral_congr_ae ?_
    have hmp : MeasurePreserving (fun t : E => z - t) volume volume :=
      measurePreserving_const_sub (d := d) z
    have h_shift : (fun t => fi (z - t)) =ᵐ[volume] (fun t => f' (z - t)) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hf'_ae.symm
    filter_upwards [h_shift] with t ht
    simp only [lsmul_apply, smul_eq_mul]
    rw [ht]
  -- Reduce to bounding (φN ⋆ f')(x) - (φN ⋆ f')(y).
  rw [hconv_eq x, hconv_eq y]
  -- Δ(s) := φN(x - s) - φN(y - s).
  set Δ : E → ℝ := fun s => φN (x - s) - φN (y - s) with hΔ_def
  have hΔ_meas : Measurable Δ :=
    (hφN_meas.comp (measurable_id.const_sub x)).sub
      (hφN_meas.comp (measurable_id.const_sub y))
  -- The difference of the convolutions equals (Δ ⋆ f') x in the standard form.
  -- Concretely: (Δ ⋆[lsmul ℝ ℝ, volume] f') x = ∫ Δ(t) f'(x - t) dt.
  -- We need: ∫ φN(t) f'(x-t) dt - ∫ φN(t) f'(y-t) dt = ∫ Δ(s) f'(x-s) ds via (s = t).
  -- Reduce both sides via change of variable to integrate over the "swap" form.
  -- First, we show pointwise:
  -- (φN ⋆ f')(x) - (φN ⋆ f')(y) = ∫ φN(x-s) f'(s) ds - ∫ φN(y-s) f'(s) ds.
  -- Then combine into ∫ Δ(s) f'(s) ds.
  -- Finally bound this by Hölder applied to Δ and f'.
  -- We need integrability of all parts.
  -- φN is bounded continuous compact-supported, so it's in any MemLp space.
  have hφN_memLp_p : MemLp φN (ENNReal.ofReal p) volume :=
    hφN_cont.memLp_of_hasCompactSupport hφN_cs
  have hp_p_top : (ENNReal.ofReal p : ℝ≥0∞) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_p_pos : 0 < (ENNReal.ofReal p : ℝ≥0∞) := by
    rw [ENNReal.ofReal_pos]; linarith
  -- The "swap" form for the convolution evaluated at z:
  -- (φN ⋆ f')(z) = ∫ φN(z - s) f'(s) ds.
  have hswap : ∀ z : E,
      (φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') z =
        ∫ s, φN (z - s) * f' s ∂(volume : Measure E) := by
    intro z
    rw [convolution_def]
    have hmp : MeasurePreserving (fun t : E => z - t) volume volume :=
      measurePreserving_const_sub (d := d) z
    have hME : MeasurableEmbedding (fun t : E => z - t) :=
      measurableEmbedding_subLeft z
    -- ∫ t, (lsmul (φN t)) (f' (z - t)) dt = ∫ t, φN t * f' (z - t) dt
    have h1 : ∫ t, (lsmul ℝ ℝ (φN t)) (f' (z - t)) ∂(volume : Measure E) =
        ∫ t, φN t * f' (z - t) ∂volume := by
      refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
      simp [lsmul_apply, smul_eq_mul]
    rw [h1]
    -- ∫ t, φN t * f' (z - t) dt = ∫ s, φN (z - s) * f' (z - (z - s)) ds = ∫ s, φN (z-s) * f' s ds.
    have hcomp : (fun t : E => φN t * f' (z - t)) =
        (fun s : E => φN (z - s) * f' s) ∘ (fun t : E => z - t) := by
      funext t; simp only [Function.comp_apply, sub_sub_cancel]
    rw [hcomp]
    exact hmp.integral_comp hME (fun s => φN (z - s) * f' s)
  -- Now: (φN ⋆ f')(x) - (φN ⋆ f')(y) = ∫ Δ(s) f'(s) ds.
  -- Need integrability of φN(x-·)*f' and φN(y-·)*f'.
  -- φN(x-·) is continuous compact support → in MemLp _ q. By Hölder, φN(x-·) * f' is integrable.
  -- We'll just use ∫ - ∫ = ∫ (· - ·).
  have hφN_shift_q : ∀ z : E,
      MemLp (fun s => φN (z - s)) (ENNReal.ofReal q) volume := fun z => by
    have hmp : MeasurePreserving (fun s : E => z - s) volume volume :=
      measurePreserving_const_sub (d := d) z
    exact hφN_memLp_q.comp_measurePreserving hmp
  -- Pointwise multiplication of MemLp_q and MemLp_p (Hölder conjugate) gives integrable.
  have hp_q_pos : 0 < (ENNReal.ofReal q : ℝ≥0∞) := by
    rw [ENNReal.ofReal_pos]; linarith
  -- Provide HolderConjugate (= HolderTriple .. 1) instance from Real.HolderConjugate.
  haveI hpq_HT : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1 :=
    hpq.symm.ennrealOfReal
  have hint_φNxf : Integrable (fun s => φN (x - s) * f' s) volume := by
    have h_holder := MemLp.integrable_mul (p := ENNReal.ofReal q) (q := ENNReal.ofReal p)
      (hφN_shift_q x) hf'_memLp
    convert h_holder using 1
  have hint_φNyf : Integrable (fun s => φN (y - s) * f' s) volume := by
    have h_holder := MemLp.integrable_mul (p := ENNReal.ofReal q) (q := ENNReal.ofReal p)
      (hφN_shift_q y) hf'_memLp
    convert h_holder using 1
  have hdiff_eq :
      (φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') x -
        (φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') y =
      ∫ s, Δ s * f' s ∂(volume : Measure E) := by
    rw [hswap x, hswap y]
    rw [← integral_sub hint_φNxf hint_φNyf]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun s => ?_))
    simp only [hΔ_def]
    ring
  rw [hdiff_eq]
  -- Now bound |∫ Δ(s) f'(s) ds| ≤ ‖Δ‖_q · ‖f'‖_p.
  -- Use enorm_convolution_le_eLpNorm_mul_eLpNorm with x = 0 on (Δ ⋆ f')(0).
  -- Actually `(Δ ⋆[lsmul, volume] f') 0 = ∫ Δ(t) f'(0 - t) dt = ∫ Δ(t) f'(-t) dt`.
  -- That's not exactly ∫ Δ s f' s.  Easier: do Hölder directly.
  -- Use that |∫ Δ * f'| ≤ ‖Δ‖_q.toReal * ‖f'‖_p.toReal via a direct Hölder.
  -- Convert to enorm form.
  have habs_le_int : |∫ s, Δ s * f' s ∂(volume : Measure E)| ≤
      ∫ s, |Δ s * f' s| ∂(volume : Measure E) :=
    abs_integral_le_integral_abs
  -- Now bound ∫ |Δ s * f' s| via lintegral form + Hölder.
  -- Use that ofReal( ∫ |g| ) = ∫⁻ ‖g‖ₑ when g is integrable and nonneg.
  -- Actually simpler: bound ‖∫⁻ ‖Δ‖ₑ * ‖f'‖ₑ‖ ≤ ‖Δ‖_q * ‖f'‖_p.
  have hΔ_memLp_q : MemLp Δ (ENNReal.ofReal q) volume := by
    refine MemLp.sub ?_ ?_
    · exact hφN_shift_q x
    · exact hφN_shift_q y
  have hΔ_finite : eLpNorm Δ (ENNReal.ofReal q) volume ≠ ⊤ := hΔ_memLp_q.eLpNorm_lt_top.ne
  have hf'_finite : eLpNorm f' (ENNReal.ofReal p) volume ≠ ⊤ := hf'_memLp.eLpNorm_lt_top.ne
  -- Apply Lemma 1 / sup-norm bound: bound |∫ Δ * f'| ≤ ‖Δ‖_q.toReal * ‖f'‖_p.toReal.
  -- To use sup_norm_convolution_le, evaluate (Δ ⋆ f') at appropriate point.
  -- Specifically: ‖(Δ ⋆ f')(0)‖ = |∫ Δ(t) f'(-t) dt|, not what we want.
  -- Instead: directly bound ∫ |Δ * f'| ≤ ‖Δ‖_q * ‖f'‖_p via Hölder on lintegral.
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure E)
    hpq.symm hΔ_meas.enorm.aemeasurable hf'_meas.enorm.aemeasurable
  -- ∫⁻ ‖Δ‖ * ‖f'‖ ≤ (∫⁻ ‖Δ‖^q)^{1/q} * (∫⁻ ‖f'‖^p)^{1/p}.
  -- Convert to eLpNorm.
  have hp_p_ne_zero : (ENNReal.ofReal p : ℝ≥0∞) ≠ 0 := hp_p_pos.ne'
  have hp_q_ne_zero : (ENNReal.ofReal q : ℝ≥0∞) ≠ 0 := hp_q_pos.ne'
  have hp_p_toReal : (ENNReal.ofReal p).toReal = p :=
    ENNReal.toReal_ofReal (by linarith)
  have hp_q_toReal : (ENNReal.ofReal q).toReal = q :=
    ENNReal.toReal_ofReal (by linarith)
  have hHolder' :
      ∫⁻ s, ‖Δ s‖ₑ * ‖f' s‖ₑ ∂(volume : Measure E) ≤
        eLpNorm Δ (ENNReal.ofReal q) volume *
        eLpNorm f' (ENNReal.ofReal p) volume := by
    refine hHolder.trans_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_p_ne_zero hp_p_top,
        eLpNorm_eq_lintegral_rpow_enorm_toReal hp_q_ne_zero hp_q_top,
        hp_p_toReal, hp_q_toReal]
  -- Bound ∫ |Δ s * f' s| ≤ (∫⁻ ‖Δ‖ₑ ‖f'‖ₑ).toReal.
  have hint_Δf' : Integrable (fun s => Δ s * f' s) volume := by
    have h_sub := hint_φNxf.sub hint_φNyf
    refine h_sub.congr (Filter.Eventually.of_forall (fun s => ?_))
    simp only [hΔ_def, Pi.sub_apply]
    ring
  have habs_le_lintegral :
      ENNReal.ofReal (∫ s, |Δ s * f' s| ∂(volume : Measure E)) ≤
        ∫⁻ s, ‖Δ s‖ₑ * ‖f' s‖ₑ ∂(volume : Measure E) := by
    have hint_abs : Integrable (fun s => |Δ s * f' s|) volume := hint_Δf'.abs
    rw [ofReal_integral_eq_lintegral_ofReal hint_abs
        (Filter.Eventually.of_forall (fun s => abs_nonneg _))]
    refine lintegral_mono (fun s => ?_)
    rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
        Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  -- Combine bounds.
  have habs_bd_ennreal :
      ENNReal.ofReal |∫ s, Δ s * f' s ∂(volume : Measure E)| ≤
        eLpNorm Δ (ENNReal.ofReal q) volume *
        eLpNorm f' (ENNReal.ofReal p) volume := by
    refine le_trans ?_ (habs_le_lintegral.trans hHolder')
    have : |∫ s, Δ s * f' s ∂volume| ≤ ∫ s, |Δ s * f' s| ∂volume :=
      habs_le_int
    exact ENNReal.ofReal_le_ofReal this
  -- Now bound ‖Δ‖_q ≤ ε' (= ε / (Meff + 1)) via translation continuity.
  -- Δ(s) = φN(x - s) - φN(y - s). Substitute u := x - s; then y - s = u + (y - x).
  -- So ‖Δ‖_q = ‖fun u => φN u - φN (u + (y-x))‖_q.
  set h₀ : E := y - x with hh₀_def
  have hh₀_norm : ‖h₀‖ < δ := by
    rw [hh₀_def, norm_sub_rev]; exact hxy_lt
  have hΔ_norm_eq :
      eLpNorm Δ (ENNReal.ofReal q) volume =
        eLpNorm (fun u => φN u - φN (u + h₀)) (ENNReal.ofReal q) volume := by
    -- Δ(s) = φN(x - s) - φN(y - s). Change variable u = x - s.
    have hmp : MeasurePreserving (fun s : E => x - s) volume volume :=
      measurePreserving_const_sub (d := d) x
    have heq : Δ = (fun u => φN u - φN (u + h₀)) ∘ (fun s : E => x - s) := by
      funext s
      simp only [hΔ_def, Function.comp_apply, hh₀_def]
      congr 2
      abel
    rw [heq]
    have hg_aestrong : AEStronglyMeasurable
        (fun u : E => φN u - φN (u + h₀)) volume :=
      (hφN_cont.aestronglyMeasurable).sub
        ((hφN_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    exact eLpNorm_comp_measurePreserving hg_aestrong hmp
  have hΔ_norm_le : eLpNorm Δ (ENNReal.ofReal q) volume ≤ ENNReal.ofReal ε' := by
    rw [hΔ_norm_eq]
    -- Use translation continuity: bound for ‖h₀‖ < δ.
    -- hδ_bd : ∀ x, dist x 0 < δ → eLpNorm (fun u => φN(u + x) - φN u) q ≤ ofReal ε'.
    have h_dist : dist h₀ 0 < δ := by
      rw [dist_zero_right]; exact hh₀_norm
    have h_bd_form := hδ_bd h_dist
    -- h_bd_form is ‖φN(·+h₀) - φN‖_q ≤ ε'. Need ‖φN(·) - φN(·+h₀)‖_q.
    -- These are equal: norm preserves negation (eLpNorm_neg).
    have heq : (fun u => φN u - φN (u + h₀)) =
        -(fun u => φN (u + h₀) - φN u) := by
      funext u
      show φN u - φN (u + h₀) = -(φN (u + h₀) - φN u)
      ring
    rw [heq, eLpNorm_neg]
    exact h_bd_form
  -- Now combine: bound ENNReal.ofReal |·| ≤ ‖Δ‖_q * ‖f'‖_p ≤ ε' * M_eff (in ENNReal).
  have hf'_le : eLpNorm f' (ENNReal.ofReal p) volume ≤ ENNReal.ofReal Meff := by
    rw [hf'_eLpNorm]
    exact (hM i).trans hM_le_Meff
  have hbound_ennreal :
      ENNReal.ofReal |∫ s, Δ s * f' s ∂(volume : Measure E)| ≤
        ENNReal.ofReal ε' * ENNReal.ofReal Meff := by
    refine habs_bd_ennreal.trans ?_
    exact mul_le_mul' hΔ_norm_le hf'_le
  -- Convert to real inequality.
  have h_prod_ofReal : ENNReal.ofReal ε' * ENNReal.ofReal Meff =
      ENNReal.ofReal (ε' * Meff) := by
    rw [ENNReal.ofReal_mul hε'_pos.le]
  rw [h_prod_ofReal] at hbound_ennreal
  have habs_real : |∫ s, Δ s * f' s ∂(volume : Measure E)| ≤ ε' * Meff := by
    have h_abs_nn : 0 ≤ |∫ s, Δ s * f' s ∂volume| := abs_nonneg _
    have h_prod_nn : 0 ≤ ε' * Meff := mul_nonneg hε'_pos.le hMeff_pos.le
    have := (ENNReal.ofReal_le_ofReal_iff h_prod_nn).mp hbound_ennreal
    exact this
  -- Finally: ε' * Meff = ε * Meff / (Meff + 1) < ε.
  have h_final : ε' * Meff < ε := by
    rw [hε'_def, div_mul_eq_mul_div]
    rw [div_lt_iff₀ (by linarith : (0:ℝ) < Meff + 1)]
    have : ε * Meff < ε * (Meff + 1) := by
      have : 0 < ε := hε_pos
      nlinarith
    exact this
  linarith [habs_real]

/-! ### Lemma 4 — closed-ball reduction of UnifTight

From `UnifTight` (Mathlib's general finite-measure-set form) plus
`UnifIntegrable`, derive the closed-ball form of tightness needed for
Kolmogorov–Riesz–Fréchet. The proof: from UnifTight get a finite-measure
set `s` with tail bound `≤ ε/2`. From UnifIntegrable get a `δ > 0` such
that `‖𝟙_A f i‖_p ≤ ε/2` whenever `volume A < δ`. Then choose `R` so
that `volume(s \ closedBall 0 R) < δ`; the standard triangle gives the
bound. -/

/-- **Lemma 4 (closed-ball reduction of UnifTight).** Given a uniformly
tight and uniformly integrable family in `L^p(ℝ^d)`, for every ε > 0
there is a closed ball outside which all members of the family have
`L^p`-norm at most ε. -/
private lemma unifBallTight_of_unifTight
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {ι : Type*} {f : ι → E → ℝ} (hf_mem : ∀ i, MemLp (f i) p volume)
    (h_tight : MeasureTheory.UnifTight f p volume)
    (h_unifInt : MeasureTheory.UnifIntegrable f p volume) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ i,
      eLpNorm ((Metric.closedBall (0:E) R)ᶜ.indicator (f i)) p volume ≤ ε := by
  have hp_one : (1 : ℝ≥0∞) ≤ p := Fact.out
  intro ε hε_pos
  rcases eq_or_ne ε ⊤ with hε_top | hε_top
  · refine ⟨1, one_pos, fun i => ?_⟩; rw [hε_top]; exact le_top
  -- Halve ε.
  have h2_ne_zero : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hε_ne_zero : ε ≠ 0 := hε_pos.ne'
  have hε2_pos : 0 < (ε / 2 : ℝ≥0∞) := ENNReal.div_pos hε_ne_zero h2_top
  have hε2_top : (ε / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top hε_top h2_ne_zero
  have hε2_ne_zero : (ε / 2 : ℝ≥0∞) ≠ 0 := hε2_pos.ne'
  have h_three_halves : (ε / 2 : ℝ≥0∞) + (ε / 2 : ℝ≥0∞) = ε := ENNReal.add_halves ε
  -- Step 1: UnifTight gives a finite-measure set s with `‖𝟙_{sᶜ} f i‖_p ≤ ε/2`.
  have hε2_nnreal_pos : 0 < (ε / 2 : ℝ≥0∞).toNNReal := by
    rw [ENNReal.toNNReal_pos_iff]
    exact ⟨hε2_pos, lt_top_iff_ne_top.mpr hε2_top⟩
  obtain ⟨s, hs_meas, hs_finite, hs_bd⟩ :=
    h_tight.exists_measurableSet_indicator hε2_ne_zero
  -- Step 2: UnifIntegrable gives δ such that `‖𝟙_A f i‖_p ≤ ε/2` when `volume A < δ`.
  -- Use real form of UnifIntegrable: convert `ε/2` to a positive real.
  set ε2R : ℝ := (ε / 2 : ℝ≥0∞).toReal with hε2R_def
  have hε2R_pos : 0 < ε2R := ENNReal.toReal_pos hε2_ne_zero hε2_top
  obtain ⟨δ, hδ_pos, hδ_bd⟩ := h_unifInt hε2R_pos
  -- Step 3: Choose R such that volume(s \ closedBall 0 R) < δ.
  set δR : ℝ≥0∞ := ENNReal.ofReal δ with hδR_def
  have hδR_pos : 0 < δR := by rw [hδR_def, ENNReal.ofReal_pos]; exact hδ_pos
  -- volume(s ∩ closedBall 0 R)ᶜ = volume(s \ closedBall 0 R) → 0 as R → ∞.
  -- More precisely, s = ⋃_n (s ∩ closedBall 0 n), and volumes are increasing.
  -- So volume(s \ closedBall 0 n) = volume s - volume(s ∩ closedBall 0 n) → 0.
  have h_closure_finite : ∀ n : ℕ, volume (s ∩ Metric.closedBall (0 : E) n) ≤ volume s :=
    fun n => measure_mono Set.inter_subset_left
  have h_diff_tendsto : Tendsto
      (fun n : ℕ => volume (s \ Metric.closedBall (0 : E) n)) atTop (𝓝 0) := by
    -- s \ closedBall 0 n decreases to ∅ (since ⋃_n closedBall 0 n = univ).
    have hmono : Antitone (fun n : ℕ => s \ Metric.closedBall (0 : E) n) := by
      intro m n hmn x hx
      refine ⟨hx.1, fun hx' => hx.2 ?_⟩
      exact Metric.closedBall_subset_closedBall (by exact_mod_cast hmn) hx'
    have h_inter_empty : ⋂ n : ℕ, s \ Metric.closedBall (0 : E) n = ∅ := by
      ext x; simp only [Set.mem_iInter, Set.mem_diff, Metric.mem_closedBall, dist_zero_right,
        Set.mem_empty_iff_false, iff_false, not_forall]
      by_cases hx : x ∈ s
      · -- ∃ n with ‖x‖ ≤ n.
        obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
        exact ⟨n, fun h => h.2 hn⟩
      · exact ⟨0, fun h => hx h.1⟩
    have h_first_finite : volume ((fun n : ℕ => s \ Metric.closedBall (0:E) n) 0) ≠ ⊤ := by
      simp only []
      exact ne_top_of_le_ne_top hs_finite.ne (measure_mono Set.diff_subset)
    have h_iInter_eq := MeasureTheory.tendsto_measure_iInter_atTop
      (μ := (volume : Measure E)) (s := fun n : ℕ => s \ Metric.closedBall (0 : E) n)
      (fun n => (hs_meas.diff measurableSet_closedBall).nullMeasurableSet)
      hmono ⟨0, h_first_finite⟩
    rw [h_inter_empty] at h_iInter_eq
    simp only [measure_empty] at h_iInter_eq
    exact h_iInter_eq
  -- Find N such that volume(s \ closedBall 0 N) < δR.
  rw [ENNReal.tendsto_atTop_zero] at h_diff_tendsto
  obtain ⟨N, hN_bd⟩ := h_diff_tendsto δR hδR_pos
  refine ⟨(N : ℝ) + 1, by positivity, fun i => ?_⟩
  set R : ℝ := (N : ℝ) + 1 with hR_def
  have hR_pos : 0 < R := by positivity
  -- Compute eLpNorm bound.
  -- closedBall 0 R ⊇ closedBall 0 N (since N ≤ R).
  have hN_le_R : (N : ℝ) ≤ R := by simp [hR_def]
  -- volume(s \ closedBall 0 R) ≤ volume(s \ closedBall 0 N) ≤ δR.
  have hN_bd' : volume (s \ Metric.closedBall (0 : E) N) ≤ δR := hN_bd N le_rfl
  have hR_diff : s \ Metric.closedBall (0 : E) R ⊆ s \ Metric.closedBall (0 : E) N := by
    intro x hx
    refine ⟨hx.1, fun hxN => hx.2 ?_⟩
    exact Metric.closedBall_subset_closedBall hN_le_R hxN
  have h_R_diff_vol : volume (s \ Metric.closedBall (0 : E) R) ≤ δR :=
    (measure_mono hR_diff).trans hN_bd'
  -- Triangle: 𝟙_{Bᶜ} f i = 𝟙_{Bᶜ ∩ s} f i + 𝟙_{Bᶜ ∩ sᶜ} f i.
  set Bc : Set E := (Metric.closedBall (0 : E) R)ᶜ with hBc_def
  have hBc_meas : MeasurableSet Bc :=
    (measurableSet_closedBall : MeasurableSet (Metric.closedBall (0:E) R)).compl
  -- Indicator decomp: 𝟙_{Bc} = 𝟙_{Bc ∩ s} + 𝟙_{Bc ∩ sᶜ}.
  have h_split : ∀ x : E,
      Bc.indicator (f i) x =
        (Bc ∩ s).indicator (f i) x + (Bc ∩ sᶜ).indicator (f i) x := by
    intro x
    by_cases hxBc : x ∈ Bc
    · by_cases hxs : x ∈ s
      · have h1 : x ∈ Bc ∩ s := ⟨hxBc, hxs⟩
        have h2 : x ∉ Bc ∩ sᶜ := fun h => h.2 hxs
        rw [Set.indicator_of_mem hxBc, Set.indicator_of_mem h1,
            Set.indicator_of_notMem h2, add_zero]
      · have h1 : x ∉ Bc ∩ s := fun h => hxs h.2
        have h2 : x ∈ Bc ∩ sᶜ := ⟨hxBc, hxs⟩
        rw [Set.indicator_of_mem hxBc, Set.indicator_of_notMem h1,
            Set.indicator_of_mem h2, zero_add]
    · have h1 : x ∉ Bc ∩ s := fun h => hxBc h.1
      have h2 : x ∉ Bc ∩ sᶜ := fun h => hxBc h.1
      rw [Set.indicator_of_notMem hxBc, Set.indicator_of_notMem h1,
          Set.indicator_of_notMem h2, add_zero]
  have h_aestrong_fi : AEStronglyMeasurable (f i) volume := (hf_mem i).aestronglyMeasurable
  have h_aestrong_1 : AEStronglyMeasurable ((Bc ∩ s).indicator (f i)) volume :=
    h_aestrong_fi.indicator (hBc_meas.inter hs_meas)
  have h_aestrong_2 : AEStronglyMeasurable ((Bc ∩ sᶜ).indicator (f i)) volume :=
    h_aestrong_fi.indicator (hBc_meas.inter hs_meas.compl)
  have h_triangle :
      eLpNorm (Bc.indicator (f i)) p volume ≤
        eLpNorm ((Bc ∩ s).indicator (f i)) p volume +
          eLpNorm ((Bc ∩ sᶜ).indicator (f i)) p volume := by
    have h_eq : Bc.indicator (f i) =
        (Bc ∩ s).indicator (f i) + (Bc ∩ sᶜ).indicator (f i) := by
      funext x; exact h_split x
    rw [h_eq]
    exact eLpNorm_add_le h_aestrong_1 h_aestrong_2 hp_one
  -- Bound piece 1: 𝟙_{Bc ∩ s} f i = 𝟙_{s \ closedBall 0 R} f i. By UnifIntegrable, ≤ ε/2.
  have h_piece1 :
      eLpNorm ((Bc ∩ s).indicator (f i)) p volume ≤ (ε / 2 : ℝ≥0∞) := by
    have hset_eq : Bc ∩ s = s \ Metric.closedBall (0 : E) R := by
      ext x
      simp only [hBc_def, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_diff]
      tauto
    rw [hset_eq]
    have h_meas : MeasurableSet (s \ Metric.closedBall (0:E) R) :=
      hs_meas.diff measurableSet_closedBall
    have h_vol_le : volume (s \ Metric.closedBall (0:E) R) ≤ ENNReal.ofReal δ :=
      h_R_diff_vol
    have h_real_bd :
        eLpNorm ((s \ Metric.closedBall (0:E) R).indicator (f i)) p volume ≤
        ENNReal.ofReal ε2R :=
      hδ_bd i (s \ Metric.closedBall (0:E) R) h_meas h_vol_le
    rw [hε2R_def, ENNReal.ofReal_toReal hε2_top] at h_real_bd
    exact h_real_bd
  -- Bound piece 2: 𝟙_{Bc ∩ sᶜ} f i ≤ 𝟙_{sᶜ} f i.
  have h_piece2 :
      eLpNorm ((Bc ∩ sᶜ).indicator (f i)) p volume ≤ (ε / 2 : ℝ≥0∞) := by
    have h_pt : ∀ x, ‖(Bc ∩ sᶜ).indicator (f i) x‖ ≤ ‖sᶜ.indicator (f i) x‖ :=
      norm_indicator_le_of_subset Set.inter_subset_right _
    refine (eLpNorm_mono h_pt).trans ?_
    exact hs_bd i
  -- Combine.
  calc eLpNorm (Bc.indicator (f i)) p volume
      ≤ _ + _ := h_triangle
    _ ≤ (ε / 2 : ℝ≥0∞) + (ε / 2 : ℝ≥0∞) := add_le_add h_piece1 h_piece2
    _ = ε := h_three_halves

/-! ### Sub-piece A — sup-norm finite ε-net of the mollified family on a closed ball

Pigeon-hole assembly: combining the uniform sup-bound (Lemma 2) and the
sup-norm equicontinuity (Lemma 3) yields a finite sup-norm ε-net of the
restricted family `{(η.normed ⋆ f i)|_{closedBall 0 R} : i}`. -/

/-- **Sub-piece A (finite sup-norm net on a ball).** For Hölder-conjugate
exponents `1 < p, q < ∞`, a uniformly `L^p`-bounded family `f : ι → E → ℝ`
gives, for every `ε > 0`, a finite set of indices `T` such that for every
`i`, some `j ∈ T` satisfies `|·| ≤ ε` uniformly on `closedBall 0 R`.

The proof is the standard pigeon-hole Arzelà–Ascoli argument: cover the
ball by finitely many small balls (using equicontinuity), discretize the
function values into finitely many bins (using the sup-bound), and group
indices by their discretization. -/
private lemma sup_norm_net_on_ball
    [FiniteDimensional ℝ E]
    (η : ContDiffBump (0 : E)) {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hpq : Real.HolderConjugate p q)
    {ι : Type*} {f : ι → E → ℝ}
    (hf_mem : ∀ i, MemLp (f i) (.ofReal p) volume)
    {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ i, eLpNorm (f i) (.ofReal p) volume ≤ ENNReal.ofReal M)
    {R : ℝ} (hR_pos : 0 < R)
    {ε : ℝ} (hε_pos : 0 < ε) :
    ∃ T : Set ι, T.Finite ∧ ∀ i, ∃ j ∈ T, ∀ x ∈ Metric.closedBall (0 : E) R,
      |(η.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure E)] f i) x -
       (η.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure E)] f j) x| ≤ ε := by
  classical
  set φN : E → ℝ := η.normed volume with hφN_def
  have hφN_cont : Continuous φN := η.continuous_normed
  have hφN_meas : Measurable φN := hφN_cont.measurable
  have hφN_cs : HasCompactSupport φN := η.hasCompactSupport_normed
  -- φN is in MemLp_q since it is continuous with compact support.
  have hφN_memLp_q : MemLp φN (ENNReal.ofReal q) volume :=
    hφN_cont.memLp_of_hasCompactSupport hφN_cs
  set Mη : ℝ := (eLpNorm φN (ENNReal.ofReal q) volume).toReal * M with hMη_def
  have hMη_nn : 0 ≤ Mη := mul_nonneg ENNReal.toReal_nonneg hM_pos.le
  -- Sup-bound: for every i, every x, |g_i(x)| ≤ Mη.
  -- This is from Lemma 2 (sup_norm_convolution_le).
  set g : ι → E → ℝ := fun i x =>
    (φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f i) x with hg_def
  have h_sup_bd : ∀ i, ∀ x, |g i x| ≤ Mη := by
    intro i x
    -- We need a measurable representative.
    set fi : E → ℝ := f i
    have hfi_memLp : MemLp fi (ENNReal.ofReal p) volume := hf_mem i
    set f' : E → ℝ := hfi_memLp.1.mk fi with hf'_def
    have hf'_meas : Measurable f' := hfi_memLp.1.stronglyMeasurable_mk.measurable
    have hf'_ae : f' =ᵐ[volume] fi := (hfi_memLp.1.ae_eq_mk).symm
    have hf'_memLp : MemLp f' (ENNReal.ofReal p) volume := hfi_memLp.ae_eq hf'_ae.symm
    have hf'_eLp_eq : eLpNorm f' (ENNReal.ofReal p) volume =
        eLpNorm fi (ENNReal.ofReal p) volume := eLpNorm_congr_ae hf'_ae
    -- Convolution agrees a.e., but here we're evaluating pointwise. They actually
    -- agree pointwise everywhere because integral_congr_ae gives equality of integrals.
    have h_conv_eq : g i x =
        (φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') x := by
      show (φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f i) x =
        (φN ⋆[lsmul ℝ ℝ, (volume : Measure E)] f') x
      simp only [convolution_def]
      refine integral_congr_ae ?_
      have hmp : MeasurePreserving (fun t : E => x - t) volume volume :=
        measurePreserving_const_sub (d := d) x
      have h_shift : (fun t => fi (x - t)) =ᵐ[volume] (fun t => f' (x - t)) :=
        hmp.quasiMeasurePreserving.ae_eq_comp hf'_ae.symm
      filter_upwards [h_shift] with t ht
      simp only [lsmul_apply, smul_eq_mul]
      show φN t * f i (x - t) = φN t * f' (x - t)
      rw [show f i (x - t) = fi (x - t) from rfl, ht]
    rw [h_conv_eq]
    have hf'_finite : eLpNorm f' (ENNReal.ofReal p) volume ≠ ⊤ :=
      hf'_memLp.eLpNorm_lt_top.ne
    have hφN_finite : eLpNorm φN (ENNReal.ofReal q) volume ≠ ⊤ :=
      hφN_memLp_q.eLpNorm_lt_top.ne
    have h := sup_norm_convolution_le (d := d) hpq hφN_meas hf'_meas hφN_finite hf'_finite x
    refine h.trans ?_
    have hf'_le : (eLpNorm f' (ENNReal.ofReal p) volume).toReal ≤ M := by
      rw [hf'_eLp_eq]
      have hfi_le : eLpNorm fi (ENNReal.ofReal p) volume ≤ ENNReal.ofReal M := hM i
      have hfi_finite : eLpNorm fi (ENNReal.ofReal p) volume ≠ ⊤ :=
        (hfi_memLp.eLpNorm_lt_top).ne
      have h1 := ENNReal.toReal_mono (b := ENNReal.ofReal M) ENNReal.ofReal_ne_top hfi_le
      rw [ENNReal.toReal_ofReal hM_pos.le] at h1
      exact h1
    refine mul_le_mul le_rfl hf'_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  -- Equicontinuity: from Lemma 3.
  have hε4_pos : 0 < ε / 4 := by positivity
  obtain ⟨δ, hδ_pos, hδ_bd⟩ :=
    convolution_uniformContinuous_on_ball (d := d) η hp hq hpq hf_mem M hM (ε / 4) hε4_pos
  -- Cover the closed ball by finitely many δ-balls.
  have hB_compact : IsCompact (Metric.closedBall (0 : E) R) :=
    isCompact_closedBall (0 : E) R
  have hB_tb : TotallyBounded (Metric.closedBall (0 : E) R) := hB_compact.totallyBounded
  obtain ⟨X, hX_finite, hX_cover⟩ :=
    Metric.totallyBounded_iff.1 hB_tb δ hδ_pos
  -- Convert X to a finset.
  obtain ⟨Xfin, hXfin_eq⟩ := hX_finite.exists_finset_coe
  -- Discretize values: round to multiples of ε/4. If two values round to the same
  -- multiple, they differ by at most ε/4 - 0 + ε/4 = ε/2.
  -- We use the "floor at scale ε/4" function ⌊y / (ε/4)⌋ : ℤ.
  set τ : ℝ := ε / 4 with hτ_def
  have hτ_pos : 0 < τ := by simp [hτ_def]; positivity
  set bin : ℝ → ℤ := fun y => ⌊y / τ⌋ with hbin_def
  -- Same-bin ⟹ values within τ.
  have h_bin_close : ∀ y₁ y₂ : ℝ, bin y₁ = bin y₂ → |y₁ - y₂| ≤ τ := by
    intro y₁ y₂ heq
    -- ⌊y_k / τ⌋ ≤ y_k / τ < ⌊y_k / τ⌋ + 1.
    have h1 := Int.floor_le (y₁ / τ)
    have h2 := Int.lt_floor_add_one (y₁ / τ)
    have h3 := Int.floor_le (y₂ / τ)
    have h4 := Int.lt_floor_add_one (y₂ / τ)
    rw [hbin_def] at heq
    have hcast : ((⌊y₁ / τ⌋ : ℤ) : ℝ) = ((⌊y₂ / τ⌋ : ℤ) : ℝ) := by exact_mod_cast heq
    -- |y_1/τ - y_2/τ| < 1.
    have hsub : |y₁ / τ - y₂ / τ| < 1 := by
      rw [abs_sub_lt_iff]
      refine ⟨?_, ?_⟩
      · linarith
      · linarith
    have h_div_eq : y₁ / τ - y₂ / τ = (y₁ - y₂) / τ := by ring
    rw [h_div_eq] at hsub
    rw [abs_div, abs_of_pos hτ_pos] at hsub
    have := (div_lt_iff₀ hτ_pos).mp hsub
    linarith
  -- Now define discretization of i: a function Xfin → ℤ.
  set discr : ι → Xfin → ℤ := fun i v => bin (g i v.1) with hdiscr_def
  -- All bin values lie in [⌊-Mη/τ⌋, ⌊Mη/τ⌋] (a finite range).
  -- So the image of `discr i` lies in a finite set; pigeon-hole gives finitely many functions.
  -- We avoid the explicit finite range — just use `Set.range (discr ·)` is the image of ι, but
  -- it's actually finite because each component is bounded. We use the simpler observation:
  -- the codomain ℤ is infinite, but only finitely many functions ι → ℤ arise from discr.
  -- We package this via a Finset of bin values (since Mη is fixed).
  -- For a cleaner proof: the value of `discr i v` lies in the finite set
  -- S = Set.Icc ⌊-Mη/τ⌋ ⌊Mη/τ⌋. So `discr i ∈ Xfin → S` (finite).
  -- We collect representatives.
  set discrSet : Set (Xfin → ℤ) := Set.range (discr ·) with hdiscrSet_def
  -- Bound the range: each `discr i v` is in a fixed interval.
  have h_discr_bd : ∀ i v, discr i v ∈ Set.Icc (⌊-Mη/τ⌋) (⌊Mη/τ⌋) := by
    intro i v
    have hbd : |g i v.1| ≤ Mη := h_sup_bd i v.1
    have h_giv_le : g i v.1 ≤ Mη := abs_le.1 hbd |>.2
    have h_giv_ge : -Mη ≤ g i v.1 := abs_le.1 hbd |>.1
    refine ⟨?_, ?_⟩
    · simp only [hdiscr_def, hbin_def]
      apply Int.floor_mono
      exact div_le_div_of_nonneg_right h_giv_ge hτ_pos.le
    · simp only [hdiscr_def, hbin_def]
      apply Int.floor_mono
      exact div_le_div_of_nonneg_right h_giv_le hτ_pos.le
  -- Now: `discr i` is determined by its restriction to `Xfin`. For finiteness, use
  -- `Set.Finite.pi` with each component bounded to the finite set Set.Icc ...
  have hPiFinite : (Set.pi Set.univ
      (fun (_ : Xfin) => (Set.Icc (⌊-Mη/τ⌋) (⌊Mη/τ⌋)))).Finite :=
    Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  have hdiscrSet_finite : discrSet.Finite := by
    refine hPiFinite.subset ?_
    intro φ hφ
    obtain ⟨i, hi⟩ := hφ
    intro v _
    rw [← hi]
    exact h_discr_bd i v
  -- For each φ ∈ discrSet, pick a representative i with discr i = φ.
  have h_repr : ∀ φ ∈ discrSet, ∃ i, discr i = φ := fun _ hφ => hφ
  choose repr h_repr_eq using h_repr
  set T : Set ι := (fun (p : {φ // φ ∈ discrSet}) => repr p.1 p.2) '' Set.univ with hT_def
  have hT_finite : T.Finite := by
    have hSubFin : (Set.univ : Set {φ // φ ∈ discrSet}).Finite := by
      have : Finite {φ // φ ∈ discrSet} := hdiscrSet_finite.to_subtype
      exact Set.toFinite _
    exact hSubFin.image _
  refine ⟨T, hT_finite, fun i => ?_⟩
  -- Find j = repr (discr i) (discr i ∈ discrSet).
  have hi_in : discr i ∈ discrSet := ⟨i, rfl⟩
  set j := repr (discr i) hi_in with hj_def
  have hj_in_T : j ∈ T := ⟨⟨discr i, hi_in⟩, Set.mem_univ _, rfl⟩
  refine ⟨j, hj_in_T, fun x hx => ?_⟩
  have h_discr_eq : discr j = discr i := h_repr_eq (discr i) hi_in
  -- Find v ∈ Xfin near x (within δ).
  have hx_in_cover : x ∈ ⋃ y ∈ X, Metric.ball y δ := hX_cover hx
  obtain ⟨v, hv_X, hv_close⟩ := Set.mem_iUnion₂.1 hx_in_cover
  have hv_X_fin : v ∈ Xfin := by
    have : v ∈ (Xfin : Set _) := hXfin_eq.symm ▸ hv_X
    exact this
  have h_dist : ‖x - v‖ < δ := by
    rw [show ‖x - v‖ = dist x v from (dist_eq_norm x v).symm]
    exact mem_ball.mp hv_close
  have h_dist_v : ‖v - x‖ < δ := by rw [norm_sub_rev]; exact h_dist
  -- Bound: |g_i(x) - g_j(x)|
  --   ≤ |g_i(x) - g_i(v)| + |g_i(v) - g_j(v)| + |g_j(v) - g_j(x)|.
  -- Each side piece < ε/4 by equicontinuity. Middle piece ≤ ε/4 by same-bin.
  have h_eq_iv_jv : |g i v - g j v| ≤ τ := by
    -- discr i ⟨v, hv_X_fin⟩ = discr j ⟨v, hv_X_fin⟩.
    have h1 : discr j ⟨v, hv_X_fin⟩ = discr i ⟨v, hv_X_fin⟩ := by
      rw [h_discr_eq]
    have h2 : bin (g i v) = bin (g j v) := by
      have := h1
      simp only [hdiscr_def] at this
      exact this.symm
    exact h_bin_close _ _ h2
  have h_equiconti : ∀ k : ι, |g k x - g k v| < ε / 4 := fun k =>
    hδ_bd k x v h_dist
  have h_equiconti_v : ∀ k : ι, |g k v - g k x| < ε / 4 := fun k => by
    have h := h_equiconti k
    rwa [show |g k x - g k v| = |g k v - g k x| from abs_sub_comm _ _] at h
  -- Triangle.
  have h_triangle :
      |g i x - g j x| ≤
        |g i x - g i v| + |g i v - g j v| + |g j v - g j x| := by
    have h_eq : g i x - g j x = (g i x - g i v) + (g i v - g j v) + (g j v - g j x) := by
      ring
    rw [h_eq]
    have h1 : |(g i x - g i v) + (g i v - g j v) + (g j v - g j x)| ≤
        |(g i x - g i v) + (g i v - g j v)| + |g j v - g j x| := abs_add_le _ _
    have h2 : |(g i x - g i v) + (g i v - g j v)| ≤
        |g i x - g i v| + |g i v - g j v| := abs_add_le _ _
    linarith
  have h_sum : |g i x - g i v| + |g i v - g j v| + |g j v - g j x| ≤ ε := by
    have h1 : |g i x - g i v| < ε / 4 := h_equiconti i
    have h2 : |g i v - g j v| ≤ ε / 4 := by rw [hτ_def] at h_eq_iv_jv; exact h_eq_iv_jv
    have h3 : |g j v - g j x| < ε / 4 := h_equiconti_v j
    -- Total ≤ ε/4 + ε/4 + ε/4 < ε. We need ≤ ε. So 3ε/4 < ε.
    linarith
  show |g i x - g j x| ≤ ε
  exact h_triangle.trans h_sum

/-! ### Sub-piece B — Lp(B) finite ε-net of the mollified family

Convert the sup-norm net (Sub-piece A) to an Lp-norm net on the ball
using the elementary `eLpNorm_le_of_ae_bound`. -/

/-- **Sub-piece B (finite Lp(B) net on a ball).** Same hypotheses as
Sub-piece A, but the conclusion is an Lp(closedBall 0 R)-net rather than
a sup-norm net. The bound is via `eLpNorm_le_of_ae_bound`: a sup-norm
control of `ε'` on a measurable set `B` of finite measure yields an
Lp(B) bound of `ε' · (volume B)^{1/p}`. -/
private lemma Lp_ball_net_of_mollified
    [FiniteDimensional ℝ E]
    (η : ContDiffBump (0 : E)) {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hpq : Real.HolderConjugate p q)
    {ι : Type*} {f : ι → E → ℝ}
    (hf_mem : ∀ i, MemLp (f i) (.ofReal p) volume)
    {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ i, eLpNorm (f i) (.ofReal p) volume ≤ ENNReal.ofReal M)
    {R : ℝ} (hR_pos : 0 < R)
    {ε : ℝ≥0∞} (hε_pos : 0 < ε) (hε_top : ε ≠ ⊤) :
    ∃ T : Set ι, T.Finite ∧ ∀ i, ∃ j ∈ T,
      eLpNorm ((Metric.closedBall (0 : E) R).indicator
        (fun x => (η.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure E)] f i) x -
                  (η.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure E)] f j) x))
        (ENNReal.ofReal p) volume ≤ ε := by
  classical
  set B : Set E := Metric.closedBall (0 : E) R
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_compact : IsCompact B := isCompact_closedBall (0 : E) R
  have hB_finite_meas : (volume : Measure E) B < ⊤ := hB_compact.measure_lt_top
  -- Compute (volume B)^{1/p} as a positive real factor.
  set V : ℝ := ((volume : Measure E) B).toReal with hV_def
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  set Vp : ℝ := V ^ (1 / p) with hVp_def
  have hp_pos : 0 < p := by linarith
  have hVp_nn : 0 ≤ Vp := Real.rpow_nonneg hV_nn _
  -- Choose ε' = (ε.toReal) / (Vp + 1) so that ε' * Vp < ε.toReal.
  set εR : ℝ := ε.toReal with hεR_def
  have hεR_pos : 0 < εR := ENNReal.toReal_pos hε_pos.ne' hε_top
  set ε' : ℝ := εR / (Vp + 1) with hε'_def
  have hε'_pos : 0 < ε' := div_pos hεR_pos (by linarith)
  -- Apply Sub-piece A with ε := ε'.
  obtain ⟨T, hT_finite, hT_bd⟩ :=
    sup_norm_net_on_ball (d := d) η hp hq hpq hf_mem hM_pos hM hR_pos hε'_pos
  refine ⟨T, hT_finite, fun i => ?_⟩
  obtain ⟨j, hj_T, hj_sup⟩ := hT_bd i
  refine ⟨j, hj_T, ?_⟩
  -- Need: eLpNorm (B.indicator (gi - gj)) (.ofReal p) ≤ ε.
  -- The indicator has |·| ≤ ε' on B (else 0). Use eLpNorm_le_of_ae_bound.
  set diff : E → ℝ := fun x =>
    (η.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure E)] f i) x -
    (η.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure E)] f j) x with hdiff_def
  set diffInd : E → ℝ := B.indicator diff with hdiffInd_def
  have h_bound_ae : ∀ᵐ x ∂(volume : Measure E), ‖diffInd x‖ ≤ ε' := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    by_cases hxB : x ∈ B
    · simp only [hdiffInd_def, Set.indicator_of_mem hxB, hdiff_def]
      rw [Real.norm_eq_abs]
      exact hj_sup x hxB
    · simp only [hdiffInd_def, Set.indicator_of_notMem hxB, norm_zero]
      exact hε'_pos.le
  -- eLpNorm_le_of_ae_bound: eLpNorm diffInd ≤ (volume univ) ^ p⁻¹ * ofReal ε'.
  -- BUT we want this restricted to B (since outside B the indicator is 0,
  -- the integration on the entire space picks up only contributions from B).
  -- Apply directly:
  have h_eLpNorm_le := eLpNorm_le_of_ae_bound (μ := (volume : Measure E))
    (p := ENNReal.ofReal p) (C := ε') h_bound_ae
  -- The bound has volume univ; we need to refine.
  -- Better: since the indicator vanishes outside B, the integration localizes to B.
  -- Use:  eLpNorm diffInd p volume = eLpNorm diff p (volume.restrict B) (since indicator).
  have hdiffInd_indicator :
      ∀ x, ‖diffInd x‖ = B.indicator (fun y => ‖diff y‖) x := by
    intro x
    by_cases hxB : x ∈ B
    · simp [hdiffInd_def, Set.indicator_of_mem hxB]
    · simp [hdiffInd_def, Set.indicator_of_notMem hxB]
  -- Use eLpNorm_indicator_eq_eLpNorm_restrict.
  have h_eLpNorm_eq :
      eLpNorm diffInd (ENNReal.ofReal p) volume =
      eLpNorm diff (ENNReal.ofReal p) (volume.restrict B) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hB_meas]
  rw [h_eLpNorm_eq]
  -- Now bound: eLpNorm diff p (volume.restrict B) ≤ (volume B)^{1/p} * ofReal ε'.
  have h_bound_ae_restrict :
      ∀ᵐ x ∂((volume : Measure E).restrict B), ‖diff x‖ ≤ ε' := by
    rw [ae_restrict_iff' hB_meas]
    refine Filter.Eventually.of_forall (fun x hxB => ?_)
    rw [Real.norm_eq_abs]
    exact hj_sup x hxB
  have h_restrict_bd := eLpNorm_le_of_ae_bound (μ := (volume : Measure E).restrict B)
    (p := ENNReal.ofReal p) (C := ε') h_bound_ae_restrict
  rw [Measure.restrict_apply_univ] at h_restrict_bd
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  rw [hp_toReal] at h_restrict_bd
  -- h_restrict_bd : eLpNorm diff p (volume.restrict B) ≤ (volume B) ^ p⁻¹ * ofReal ε'.
  refine h_restrict_bd.trans ?_
  -- Final: (volume B) ^ p⁻¹ * ofReal ε' ≤ ε.
  -- (volume B) ^ p⁻¹ = ofReal Vp (since Vp = V^{1/p}).
  have h_volB_finite : (volume : Measure E) B ≠ ⊤ := hB_finite_meas.ne
  have h_volB_pow_eq : ((volume : Measure E) B) ^ (1 / p) =
      ENNReal.ofReal (V ^ (1 / p)) := by
    rw [← ENNReal.ofReal_toReal h_volB_finite, ← hV_def,
        ENNReal.ofReal_rpow_of_nonneg hV_nn (by positivity : (0:ℝ) ≤ 1/p)]
  -- p⁻¹ = 1/p in ℝ.
  have hp_inv_eq : (p⁻¹ : ℝ) = 1 / p := by ring
  rw [hp_inv_eq, h_volB_pow_eq]
  -- Now: ofReal Vp * ofReal ε' ≤ ε.
  -- ε' = εR / (Vp + 1), so Vp * ε' = Vp * εR / (Vp + 1) ≤ εR (since Vp/(Vp+1) ≤ 1).
  have h_prod_ofReal : ENNReal.ofReal Vp * ENNReal.ofReal ε' =
      ENNReal.ofReal (Vp * ε') :=
    (ENNReal.ofReal_mul hVp_nn).symm
  rw [← hVp_def, h_prod_ofReal]
  -- Vp * ε' ≤ εR.
  have h_real_bd : Vp * ε' ≤ εR := by
    rw [hε'_def]
    rw [show Vp * (εR / (Vp + 1)) = εR * (Vp / (Vp + 1)) from by ring]
    have hfrac_le : Vp / (Vp + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    nlinarith
  -- ε = ofReal εR (since ε ≠ ⊤ and ε > 0).
  have hε_eq : ε = ENNReal.ofReal εR := (ENNReal.ofReal_toReal hε_top).symm
  rw [hε_eq]
  exact ENNReal.ofReal_le_ofReal h_real_bd

/-! ### Sub-piece C — Main backward direction theorem

Combine Lemmas 4 (closed-ball reduction of UnifTight), 5 (uniform Lp
convergence of mollification), Sub-piece A (sup-norm net of mollified
family on a ball), and Sub-piece B (Lp(B) net) into the main backward
direction. -/

/-- **Main backward direction (Kolmogorov–Riesz–Fréchet).** A uniformly
tight, uniformly integrable, uniformly translation-equicontinuous,
uniformly `L^p`-bounded family in `L^p(ℝ^d)` (with `1 < p < ∞`) is
totally bounded.

Restricted to `1 < p < ∞` because Lemma 1's Hölder argument requires the
conjugate exponent `q := p/(p-1)` to be in `(1, ∞)`. The family is
encoded as bare functions `f : ι → E → ℝ` with each `f i ∈ L^p`; the
output is the total-boundedness of the image `(toLp ∘ f) '' Set.univ`.

Proof: The standard ε/5 decomposition. For ε > 0, set ε' := ε/5.
1. Lemma 5 gives δ_M > 0 such that for any normalized bump `η` with
   `η.rOut < δ_M`, the mollifier error `‖η.normed ⋆ f i − f i‖_p ≤ ε'`
   uniformly in `i`. Pick a specific `η` (any with `rOut < δ_M`).
2. Lemma 4 gives R > 0 such that `‖f i · 𝟙_{(closedBall 0 R)ᶜ}‖_p ≤ ε'`
   uniformly in `i`.
3. Sub-piece B gives a finite Lp(closedBall 0 R)-net of size ε' for the
   mollified family `(η.normed ⋆ f i)`.
4. For any `i`, find `j` in the net via Sub-piece B and use the triangle
   ‖f i − f j‖_p ≤ ‖(f i − f j)·𝟙_B‖_p + 2ε' ≤ 3ε' + 2ε' = 5ε' = ε.
   The middle ‖(f i − f j)·𝟙_B‖_p ≤ 3ε' uses the mollifier+net+mollifier
   triangle. -/
theorem totallyBounded_of_unifTight_of_uniformTranslationEquicontinuous
    [FiniteDimensional ℝ E]
    {p : ℝ} (hp : 1 < p)
    [hpFact : Fact ((1 : ℝ≥0∞) ≤ .ofReal p)]
    {ι : Type*} {f : ι → E → ℝ}
    (hf_mem : ∀ i, MemLp (f i) (.ofReal p) volume)
    (hF_bdd : ∃ M : ℝ, 0 < M ∧ ∀ i, eLpNorm (f i) (.ofReal p) volume ≤ ENNReal.ofReal M)
    (h_tight : MeasureTheory.UnifTight f (.ofReal p) volume)
    (h_uintg : MeasureTheory.UnifIntegrable f (.ofReal p) volume)
    (h_uec : UniformTranslationEquicontinuous (.ofReal p) f) :
    TotallyBounded ((fun i => (hf_mem i).toLp (f i)) '' (Set.univ : Set ι)) := by
  classical
  have hp_pos : 0 < p := by linarith
  have hp1_le : (1 : ℝ) ≤ p := hp.le
  have hp_ofReal_top : (ENNReal.ofReal p : ℝ≥0∞) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_ofReal_one_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp1_le
  have hp_ofReal_pos : 0 < (ENNReal.ofReal p : ℝ≥0∞) := by
    rw [ENNReal.ofReal_pos]; linarith
  haveI : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨hp_ofReal_one_le⟩
  -- Set up the conjugate exponent q := p/(p-1).
  set q : ℝ := p / (p - 1) with hq_def
  have hp_minus_one_pos : 0 < p - 1 := by linarith
  have hq_pos : 0 < q := by rw [hq_def]; positivity
  -- Hölder conjugate.
  have hpq : Real.HolderConjugate p q := by
    refine ⟨?_, hp_pos, hq_pos⟩
    -- p⁻¹ + q⁻¹ = 1⁻¹ = 1.
    rw [hq_def, inv_one]
    field_simp
    linarith
  have hq_gt : 1 < q := by
    rw [hq_def]
    rw [lt_div_iff₀ hp_minus_one_pos]
    linarith
  -- Handle empty ι separately.
  by_cases hι_empty : IsEmpty ι
  · have h_image_empty : ((fun i => (hf_mem i).toLp (f i)) '' (Set.univ : Set ι)) = ∅ := by
      simp [Set.eq_empty_iff_forall_notMem]
    rw [h_image_empty]
    exact totallyBounded_empty
  -- Non-empty ι case.
  obtain ⟨Mreal, hMreal_pos, hMreal_bd⟩ := hF_bdd
  -- ε > 0 case for total-boundedness.
  rw [Metric.totallyBounded_iff]
  intro ε hε_pos
  -- Use ε' = ε/6, so total bound 5ε' < ε.
  set ε' : ℝ := ε / 6 with hε'_def
  have hε'_pos : 0 < ε' := by simp [hε'_def]; positivity
  set ε'_enn : ℝ≥0∞ := ENNReal.ofReal ε' with hε'enn_def
  have hε'enn_pos : 0 < ε'_enn := by rw [hε'enn_def, ENNReal.ofReal_pos]; exact hε'_pos
  have hε'enn_top : ε'_enn ≠ ⊤ := by rw [hε'enn_def]; exact ENNReal.ofReal_ne_top
  -- Step 1: Lemma 5 — pick δ_M, then a bump η with rOut < δ_M.
  obtain ⟨δ_M, hδ_M_pos, h_moll_bd⟩ := uniform_eLpNorm_normedConvolution_sub_le
    (d := d) hp1_le hf_mem h_uec hε'enn_pos
  -- Pick η with rOut < δ_M. Use δ_M / 2 as outer radius.
  set η : ContDiffBump (0 : E) :=
    ⟨δ_M / 4, δ_M / 2, by positivity, by linarith⟩ with hη_def
  have hη_rOut_lt : η.rOut < δ_M := by
    show δ_M / 2 < δ_M
    linarith
  -- Step 2: Lemma 4 — get R such that tail ≤ ε'.
  obtain ⟨R, hR_pos, h_tight_bd⟩ := unifBallTight_of_unifTight (d := d)
    hp_ofReal_top hf_mem h_tight h_uintg ε'_enn hε'enn_pos
  -- Step 3: Sub-piece B — get Lp(B) net.
  obtain ⟨T, hT_finite, hT_bd⟩ := Lp_ball_net_of_mollified (d := d)
    η hp hq_gt hpq hf_mem hMreal_pos hMreal_bd hR_pos hε'enn_pos hε'enn_top
  -- Step 4: build the finite Lp ε-net of toLp '' univ.
  set toLpFn : ι → Lp ℝ (.ofReal p) (volume : Measure E) :=
    fun i => (hf_mem i).toLp (f i) with htoLpFn_def
  set Tball : Set (Lp ℝ (.ofReal p) (volume : Measure E)) := toLpFn '' T with hTball_def
  have hTball_finite : Tball.Finite := hT_finite.image _
  refine ⟨Tball, hTball_finite, ?_⟩
  intro Fi hFi_in_image
  -- Fi = toLpFn i for some i ∈ ι.
  obtain ⟨i, _, hFi_eq⟩ := hFi_in_image
  -- Find j ∈ T such that the Lp(B) bound holds.
  obtain ⟨j, hj_T, hj_bd⟩ := hT_bd i
  refine Set.mem_iUnion₂.2 ⟨toLpFn j, ⟨j, hj_T, rfl⟩, ?_⟩
  -- Show dist Fi (toLpFn j) < ε.
  rw [Metric.mem_ball, ← hFi_eq]
  -- We have dist (toLpFn i) (toLpFn j) = (eLpNorm (f i - f j) (.ofReal p)).toReal.
  rw [dist_eq_norm, Lp.norm_def]
  -- Goal: (eLpNorm ((toLpFn i) - (toLpFn j)) (.ofReal p) volume).toReal < ε.
  -- Convert: ⇑((toLpFn i) - (toLpFn j)) =ᵐ f i - f j.
  have h_subLp_ae : ⇑((toLpFn i) - (toLpFn j)) =ᵐ[volume]
      (fun x => f i x - f j x) := by
    have h1 : ⇑((toLpFn i) - (toLpFn j)) =ᵐ[volume] fun x => (toLpFn i) x - (toLpFn j) x :=
      Lp.coeFn_sub _ _
    have h2 : ⇑(toLpFn i) =ᵐ[volume] f i := MemLp.coeFn_toLp (hf_mem i)
    have h3 : ⇑(toLpFn j) =ᵐ[volume] f j := MemLp.coeFn_toLp (hf_mem j)
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  have h_eLpNorm_eq : eLpNorm (⇑((toLpFn i) - (toLpFn j))) (.ofReal p) volume =
      eLpNorm (fun x => f i x - f j x) (.ofReal p) volume :=
    eLpNorm_congr_ae h_subLp_ae
  rw [h_eLpNorm_eq]
  -- Now we need eLpNorm (f i - f j) (.ofReal p) volume).toReal < ε.
  -- Convolution shorthand.
  set conv : ι → E → ℝ := fun k =>
    (η.normed volume) ⋆[lsmul ℝ ℝ, (volume : Measure E)] f k with hconv_def
  -- Tail bound for f i and f j.
  set Bc : Set E := (Metric.closedBall (0 : E) R)ᶜ with hBc_def
  set B : Set E := Metric.closedBall (0 : E) R with hB_def
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hBc_meas : MeasurableSet Bc := hB_meas.compl
  -- f i = f i · 𝟙_B + f i · 𝟙_Bᶜ (a.e.)
  -- Decomposition of (f i - f j):
  -- (f i - f j) = (f i - f j) · 𝟙_B + (f i - f j) · 𝟙_Bᶜ (everywhere).
  have h_decomp : ∀ x, f i x - f j x =
      B.indicator (fun y => f i y - f j y) x + Bc.indicator (fun y => f i y - f j y) x := by
    intro x
    by_cases hxB : x ∈ B
    · have hxBc : x ∉ Bc := fun h => h hxB
      simp [Set.indicator_of_mem hxB, Set.indicator_of_notMem hxBc]
    · have hxBc : x ∈ Bc := hxB
      simp [Set.indicator_of_notMem hxB, Set.indicator_of_mem hxBc]
  -- Strong measurability facts.
  have h_strong_fi : AEStronglyMeasurable (f i) volume := (hf_mem i).aestronglyMeasurable
  have h_strong_fj : AEStronglyMeasurable (f j) volume := (hf_mem j).aestronglyMeasurable
  have h_strong_diff : AEStronglyMeasurable (fun x => f i x - f j x) volume :=
    h_strong_fi.sub h_strong_fj
  have h_strong_B_diff : AEStronglyMeasurable
      (B.indicator (fun y => f i y - f j y)) volume :=
    h_strong_diff.indicator hB_meas
  have h_strong_Bc_diff : AEStronglyMeasurable
      (Bc.indicator (fun y => f i y - f j y)) volume :=
    h_strong_diff.indicator hBc_meas
  -- Triangle 1: ‖f i − f j‖_p ≤ ‖(f i − f j)·𝟙_B‖_p + ‖(f i − f j)·𝟙_Bᶜ‖_p.
  have h_triangle1 :
      eLpNorm (fun x => f i x - f j x) (.ofReal p) volume ≤
      eLpNorm (B.indicator (fun y => f i y - f j y)) (.ofReal p) volume +
      eLpNorm (Bc.indicator (fun y => f i y - f j y)) (.ofReal p) volume := by
    have h_eq_ae : (fun x => f i x - f j x) =ᵐ[(volume : Measure E)]
        B.indicator (fun y => f i y - f j y) + Bc.indicator (fun y => f i y - f j y) :=
      Filter.Eventually.of_forall (fun x => h_decomp x)
    rw [eLpNorm_congr_ae h_eq_ae]
    exact eLpNorm_add_le h_strong_B_diff h_strong_Bc_diff hp_ofReal_one_le
  -- Bound the tail piece: ‖(f i - f j)·𝟙_Bᶜ‖_p ≤ ε' + ε' = 2ε'.
  have h_tail_split : ∀ x, Bc.indicator (fun y => f i y - f j y) x =
      Bc.indicator (f i) x - Bc.indicator (f j) x := by
    intro x
    by_cases hxBc : x ∈ Bc
    · simp [Set.indicator_of_mem hxBc]
    · simp [Set.indicator_of_notMem hxBc]
  have h_strong_indfi : AEStronglyMeasurable (Bc.indicator (f i)) volume :=
    h_strong_fi.indicator hBc_meas
  have h_strong_indfj : AEStronglyMeasurable (Bc.indicator (f j)) volume :=
    h_strong_fj.indicator hBc_meas
  have h_tail_bd_diff :
      eLpNorm (Bc.indicator (fun y => f i y - f j y)) (.ofReal p) volume ≤
      ε'_enn + ε'_enn := by
    have h_eq_ae : Bc.indicator (fun y => f i y - f j y) =ᵐ[(volume : Measure E)]
        Bc.indicator (f i) + (-(Bc.indicator (f j))) := by
      refine Filter.Eventually.of_forall (fun x => ?_)
      have h := h_tail_split x
      simp only [Pi.add_apply, Pi.neg_apply]
      rw [h]; ring
    rw [eLpNorm_congr_ae h_eq_ae]
    have h_strong_neg : AEStronglyMeasurable (-(Bc.indicator (f j))) volume :=
      h_strong_indfj.neg
    have h_add_le := eLpNorm_add_le h_strong_indfi h_strong_neg hp_ofReal_one_le
    refine h_add_le.trans ?_
    rw [eLpNorm_neg]
    exact add_le_add (h_tight_bd i) (h_tight_bd j)
  -- Mollifier bound.
  have h_moll_i : eLpNorm (fun x => conv i x - f i x) (.ofReal p) volume ≤ ε'_enn :=
    h_moll_bd η hη_rOut_lt i
  have h_moll_j : eLpNorm (fun x => conv j x - f j x) (.ofReal p) volume ≤ ε'_enn :=
    h_moll_bd η hη_rOut_lt j
  -- Convolution measurability.
  have h_locInt_i : LocallyIntegrable (f i) (volume : Measure E) :=
    (hf_mem i).locallyIntegrable hp_ofReal_one_le
  have h_locInt_j : LocallyIntegrable (f j) (volume : Measure E) :=
    (hf_mem j).locallyIntegrable hp_ofReal_one_le
  have hη_cont : Continuous (η.normed volume) := η.continuous_normed
  have hη_cs : HasCompactSupport (η.normed volume) := η.hasCompactSupport_normed
  have h_conv_i_cont : Continuous (conv i) :=
    hη_cs.continuous_convolution_left _ hη_cont h_locInt_i
  have h_conv_j_cont : Continuous (conv j) :=
    hη_cs.continuous_convolution_left _ hη_cont h_locInt_j
  have h_conv_i_strong : AEStronglyMeasurable (conv i) volume :=
    h_conv_i_cont.aestronglyMeasurable
  have h_conv_j_strong : AEStronglyMeasurable (conv j) volume :=
    h_conv_j_cont.aestronglyMeasurable
  -- Bound the B piece: ‖(f i - f j)·𝟙_B‖_p ≤ ε' (mollifier i) + ε' (net) + ε' (mollifier j).
  -- Decomposition: (f i - f j) · 𝟙_B = ((f i - conv i) + (conv i - conv j) + (conv j - f j)) · 𝟙_B.
  have h_B_decomp : ∀ x, B.indicator (fun y => f i y - f j y) x =
      B.indicator (fun y => f i y - conv i y) x +
      B.indicator (fun y => conv i y - conv j y) x +
      B.indicator (fun y => conv j y - f j y) x := by
    intro x
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB,
          Set.indicator_of_mem hxB, Set.indicator_of_mem hxB]
      ring
    · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB,
          Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB]
      ring
  have h_strong_diff_imc : AEStronglyMeasurable (fun y => f i y - conv i y) volume :=
    h_strong_fi.sub h_conv_i_strong
  have h_strong_diff_cmj : AEStronglyMeasurable (fun y => conv j y - f j y) volume :=
    h_conv_j_strong.sub h_strong_fj
  have h_strong_diff_cc : AEStronglyMeasurable (fun y => conv i y - conv j y) volume :=
    h_conv_i_strong.sub h_conv_j_strong
  have h_strong_ind_imc : AEStronglyMeasurable
      (B.indicator (fun y => f i y - conv i y)) volume :=
    h_strong_diff_imc.indicator hB_meas
  have h_strong_ind_cmj : AEStronglyMeasurable
      (B.indicator (fun y => conv j y - f j y)) volume :=
    h_strong_diff_cmj.indicator hB_meas
  have h_strong_ind_cc : AEStronglyMeasurable
      (B.indicator (fun y => conv i y - conv j y)) volume :=
    h_strong_diff_cc.indicator hB_meas
  -- Triangle on B-piece.
  have h_B_triangle :
      eLpNorm (B.indicator (fun y => f i y - f j y)) (.ofReal p) volume ≤
      eLpNorm (B.indicator (fun y => f i y - conv i y)) (.ofReal p) volume +
      eLpNorm (B.indicator (fun y => conv i y - conv j y)) (.ofReal p) volume +
      eLpNorm (B.indicator (fun y => conv j y - f j y)) (.ofReal p) volume := by
    have h_eq_ae : B.indicator (fun y => f i y - f j y) =ᵐ[(volume : Measure E)]
        (B.indicator (fun y => f i y - conv i y) +
         B.indicator (fun y => conv i y - conv j y)) +
        B.indicator (fun y => conv j y - f j y) := by
      refine Filter.Eventually.of_forall (fun x => ?_)
      have h := h_B_decomp x
      simp only [Pi.add_apply]
      exact h
    rw [eLpNorm_congr_ae h_eq_ae]
    have h1 := eLpNorm_add_le (h_strong_ind_imc.add h_strong_ind_cc) h_strong_ind_cmj
      hp_ofReal_one_le
    have h2 := eLpNorm_add_le h_strong_ind_imc h_strong_ind_cc hp_ofReal_one_le
    have h3 := add_le_add h2 (le_refl
      (eLpNorm (B.indicator (fun y => conv j y - f j y)) (.ofReal p) volume))
    exact h1.trans h3
  -- Bound piece 1: ‖(f i - conv i)·𝟙_B‖_p ≤ ε'.
  have h_piece_imc : eLpNorm (B.indicator (fun y => f i y - conv i y))
      (.ofReal p) volume ≤ ε'_enn := by
    refine (eLpNorm_indicator_le _).trans ?_
    -- ‖(f i - conv i)‖_p ≤ ε'.  We have ‖conv i - f i‖ ≤ ε'; same as `f i - conv i` via neg.
    have h_neg : (fun y => f i y - conv i y) = -(fun y => conv i y - f i y) := by
      funext y; show _ = -(_ - _); ring
    rw [h_neg, eLpNorm_neg]
    exact h_moll_i
  -- Bound piece 3: ‖(conv j - f j)·𝟙_B‖_p ≤ ε'.
  have h_piece_cmj : eLpNorm (B.indicator (fun y => conv j y - f j y))
      (.ofReal p) volume ≤ ε'_enn := by
    refine (eLpNorm_indicator_le _).trans ?_
    exact h_moll_j
  -- Bound piece 2 (Sub-piece B): ‖(conv i - conv j)·𝟙_B‖_p ≤ ε'.
  have h_piece_cc : eLpNorm (B.indicator (fun y => conv i y - conv j y))
      (.ofReal p) volume ≤ ε'_enn := hj_bd
  -- Combine.
  have h_B_bd :
      eLpNorm (B.indicator (fun y => f i y - f j y)) (.ofReal p) volume ≤
      ε'_enn + ε'_enn + ε'_enn := by
    refine h_B_triangle.trans ?_
    exact add_le_add (add_le_add h_piece_imc h_piece_cc) h_piece_cmj
  have h_total_bd :
      eLpNorm (fun x => f i x - f j x) (.ofReal p) volume ≤
      (ε'_enn + ε'_enn + ε'_enn) + (ε'_enn + ε'_enn) := by
    refine h_triangle1.trans ?_
    exact add_le_add h_B_bd h_tail_bd_diff
  -- 5 * ε' = 5ε/6 < ε, so the total bound is strictly less than ε.
  have h_5eps_pos : 0 ≤ 5 * ε' := by positivity
  have h_five_eq : (ε'_enn + ε'_enn + ε'_enn) + (ε'_enn + ε'_enn) = ENNReal.ofReal (5 * ε') := by
    rw [hε'enn_def]
    have hε'_nn := hε'_pos.le
    rw [← ENNReal.ofReal_add hε'_nn hε'_nn]
    rw [← ENNReal.ofReal_add (by positivity : (0:ℝ) ≤ ε' + ε') hε'_nn]
    rw [← ENNReal.ofReal_add (by positivity : (0:ℝ) ≤ ε' + ε' + ε') (by positivity : (0:ℝ) ≤ ε' + ε')]
    congr 1
    ring
  rw [h_five_eq] at h_total_bd
  -- The total bound is 5ε' = 5ε/6 ≤ ε.
  -- We need < ε. Since 5ε/6 < ε.
  have h_5eps_lt : 5 * ε' < ε := by rw [hε'_def]; linarith
  have h_total_top : eLpNorm (fun x => f i x - f j x) (.ofReal p) volume ≠ ⊤ := by
    have h_memLp : MemLp (fun x => f i x - f j x) (ENNReal.ofReal p) volume :=
      (hf_mem i).sub (hf_mem j)
    exact h_memLp.eLpNorm_lt_top.ne
  have h_real_le : (eLpNorm (fun x => f i x - f j x) (.ofReal p) volume).toReal ≤ 5 * ε' := by
    have h_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_total_bd
    rw [ENNReal.toReal_ofReal h_5eps_pos] at h_le
    exact h_le
  linarith

end LpSpaces
