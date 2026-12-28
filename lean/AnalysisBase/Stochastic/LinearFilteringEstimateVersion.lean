/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.LinearFilteringInnovation
import AnalysisBase.Stochastic.ElementaryApprox
import AnalysisBase.Stochastic.LinearFilteringGaussian
import AnalysisBase.Stochastic.LinearFilteringStateContinuity

/-! # A jointly measurable version of the filtering estimate

Groundwork for Øksendal, *Stochastic Differential Equations*, Lemma 6.2.5. In the one-dimensional
linear filtering problem, the estimate `X̂_s = P_{L(Z, s)}(X_s)` is, for each time `s`, a class in
`L²(P)`. This file shows that `s ↦ X̂_s` has a jointly measurable version `X̂(s, ω)`
(`IsFilteringEstimate`), so that the innovation process `N_t = Z_t - ∫_0^t G X̂ ds` is defined.

The proof has three steps.

* The state `s ↦ X_s` is continuous in `L²(P)`
  (`IsLinearFilteringProblem.continuous_toLp_state`, in
  `AnalysisBase.Stochastic.LinearFilteringStateContinuity`).
* The spaces `L(Z, s)` increase with `s`, so for `s ≤ u` and every `y`,
  `‖P_u y - P_s y‖² = ‖P_u y‖² - ‖P_s y‖²`, and `u ↦ ‖P_u y‖²` is monotone. Hence `u ↦ P_u y` is
  continuous outside a countable set. Taking `y = X_q` for `q` in a countable dense set of times,
  and using that `‖P_u‖ ≤ 1` and that `X` is continuous in `L²(P)`, the estimate `s ↦ P_s X_s` is
  continuous outside a countable set, and so strongly measurable
  (`stronglyMeasurable_starProjection_of_continuous`).
* A strongly measurable `Φ : α → L²(P)` has separable range: it is approximated, to within `2⁻ᵏ`
  in `L²(P)`, by elements `d_{J_k(a)}` of a countable dense set, with `J_k` measurable. The
  representatives of the `d_{J_k(a)}` are jointly measurable in `(a, ω)`, and since the squares of
  the errors are summable, they converge for `P`-almost every `ω` to `Φ a`. Their `limsup` is a
  jointly measurable version of `Φ` (`exists_measurable_uncurry_ae_eq_of_stronglyMeasurable`).

## Main results

* `AnalysisBase.Stochastic.stronglyMeasurable_starProjection_of_continuous`: the projection of a
  continuous path onto an increasing family of closed subspaces is strongly measurable.
* `AnalysisBase.Stochastic.exists_measurable_uncurry_ae_eq_of_stronglyMeasurable`: a strongly
  measurable family of classes in `L²(P)` has a jointly measurable version.
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.exists_isFilteringEstimate`. -/

open MeasureTheory ProbabilityTheory Set Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### Projections onto an increasing family of closed subspaces -/

/-- **Pythagoras for nested projections**: for closed subspaces `K ≤ L`,
`‖P_L y‖² = ‖P_K y‖² + ‖P_L y - P_K y‖²`. -/
theorem norm_starProjection_sq_eq_add_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K L : Submodule ℝ E} [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : K ≤ L) (y : E) :
    ‖L.starProjection y‖ ^ 2 =
      ‖K.starProjection y‖ ^ 2 + ‖L.starProjection y - K.starProjection y‖ ^ 2 := by
  have h1 : K.starProjection (L.starProjection y) = K.starProjection y := by
    have h := congrArg (fun f : E →L[ℝ] E ↦ f y)
      (Submodule.starProjection_comp_starProjection_of_le hKL)
    simpa only [ContinuousLinearMap.comp_apply] using h
  have h2 := Submodule.norm_sq_eq_add_norm_sq_starProjection (L.starProjection y) K
  rwa [Submodule.starProjection_orthogonal_val, h1] at h2

/-- Along an increasing family of closed subspaces `L u`, the projection `u ↦ P_{L u} y` is
continuous wherever `u ↦ ‖P_{L u} y‖²` is. -/
theorem continuousAt_starProjection_of_monotone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ≥0 → Submodule ℝ E} [∀ t, (L t).HasOrthogonalProjection]
    (hL : Monotone L) (y : E) {s : ℝ≥0}
    (hs : ContinuousAt (fun u ↦ ‖(L u).starProjection y‖ ^ 2) s) :
    ContinuousAt (fun u ↦ (L u).starProjection y) s := by
  have key : ∀ u, ‖(L u).starProjection y - (L s).starProjection y‖ =
      Real.sqrt |‖(L u).starProjection y‖ ^ 2 - ‖(L s).starProjection y‖ ^ 2| := by
    intro u
    rw [← Real.sqrt_sq (norm_nonneg ((L u).starProjection y - (L s).starProjection y))]
    congr 1
    have hsq := sq_nonneg ‖(L u).starProjection y - (L s).starProjection y‖
    rcases le_total u s with hus | hsu
    · have h := norm_starProjection_sq_eq_add_of_le (hL hus) y
      rw [norm_sub_rev] at h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h := norm_starProjection_sq_eq_add_of_le (hL hsu) y
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun u ↦ Real.sqrt |‖(L u).starProjection y‖ ^ 2 -
      ‖(L s).starProjection y‖ ^ 2|) (𝓝 s) (𝓝 (Real.sqrt |‖(L s).starProjection y‖ ^ 2 -
      ‖(L s).starProjection y‖ ^ 2|)) :=
    ((hs.sub tendsto_const_nhds).abs).sqrt
  simp only [sub_self, abs_zero, Real.sqrt_zero] at h2
  exact Tendsto.congr (fun u ↦ (key u).symm) h2

/-- Along an increasing family of closed subspaces `L u`, the projection `u ↦ P_{L u} y` has at
most countably many discontinuities. -/
theorem countable_not_continuousAt_starProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ≥0 → Submodule ℝ E} [∀ t, (L t).HasOrthogonalProjection]
    (hL : Monotone L) (y : E) :
    {u | ¬ContinuousAt (fun u ↦ (L u).starProjection y) u}.Countable := by
  have hmono : Monotone fun u ↦ ‖(L u).starProjection y‖ ^ 2 := by
    intro s u hsu
    have h := norm_starProjection_sq_eq_add_of_le (hL hsu) y
    have := sq_nonneg ‖(L u).starProjection y - (L s).starProjection y‖
    simp only
    linarith
  refine Set.Countable.mono ?_ hmono.countable_not_continuousAt
  intro u hu hc
  exact hu (continuousAt_starProjection_of_monotone hL y hc)

/-- **The projection of a continuous path onto an increasing family of closed subspaces is
strongly measurable**: if `x` is continuous and `L` is monotone, then `s ↦ P_{L s}(x s)` is
continuous outside a countable set, and so strongly measurable. -/
theorem stronglyMeasurable_starProjection_of_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ≥0 → Submodule ℝ E} [∀ t, (L t).HasOrthogonalProjection]
    (hL : Monotone L) {x : ℝ≥0 → E} (hx : Continuous x) :
    StronglyMeasurable fun s ↦ (L s).starProjection (x s) := by
  have hq := TopologicalSpace.denseRange_denseSeq ℝ≥0
  have hbad : (⋃ n, {u | ¬ContinuousAt (fun u ↦ (L u).starProjection
      (x (TopologicalSpace.denseSeq ℝ≥0 n))) u}).Countable :=
    Set.countable_iUnion fun n ↦ countable_not_continuousAt_starProjection hL _
  refine StronglyMeasurable.of_countable_not_continuousAt (hbad.mono fun s hs ↦ ?_)
  by_contra hcon
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hcon
  refine hs (Metric.continuousAt_iff.2 fun ε hε ↦ ?_)
  obtain ⟨δ₁, hδ₁, hx₁⟩ := Metric.continuousAt_iff.1 hx.continuousAt (ε / 4) (by positivity)
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.1 hq s δ₁ hδ₁
  obtain ⟨δ₂, hδ₂, hP⟩ := Metric.continuousAt_iff.1 (hcon n) (ε / 4) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {u} hu ↦ ?_⟩
  set q := TopologicalSpace.denseSeq ℝ≥0 n
  have h1 : ‖x u - x s‖ < ε / 4 := by
    rw [← dist_eq_norm]
    exact hx₁ (hu.trans_le (min_le_left _ _))
  have h2 : ‖x q - x s‖ < ε / 4 := by
    rw [← dist_eq_norm]
    exact hx₁ (by rw [dist_comm]; exact hn)
  have h3 : ‖(L u).starProjection (x q) - (L s).starProjection (x q)‖ < ε / 4 := by
    rw [← dist_eq_norm]
    exact hP (hu.trans_le (min_le_right _ _))
  have e1 := (L u).norm_starProjection_apply_le (x u - x s)
  have e2 := (L u).norm_starProjection_apply_le (x s - x q)
  have e3 := (L s).norm_starProjection_apply_le (x q - x s)
  rw [map_sub] at e1 e2 e3
  have e4 : ‖x s - x q‖ = ‖x q - x s‖ := norm_sub_rev _ _
  rw [dist_eq_norm]
  change ‖(L u).starProjection (x u) - (L s).starProjection (x s)‖ < ε
  have heq : (L u).starProjection (x u) - (L s).starProjection (x s) =
      ((L u).starProjection (x u) - (L u).starProjection (x s)) +
      ((L u).starProjection (x s) - (L u).starProjection (x q)) +
      ((L u).starProjection (x q) - (L s).starProjection (x q)) +
      ((L s).starProjection (x q) - (L s).starProjection (x s)) := by abel
  rw [heq]
  refine (norm_add_le _ _).trans_lt ?_
  have f1 := norm_add_le (((L u).starProjection (x u) - (L u).starProjection (x s)) +
      ((L u).starProjection (x s) - (L u).starProjection (x q)))
    ((L u).starProjection (x q) - (L s).starProjection (x q))
  have f2 := norm_add_le ((L u).starProjection (x u) - (L u).starProjection (x s))
      ((L u).starProjection (x s) - (L u).starProjection (x q))
  linarith

/-! ### A jointly measurable version of a strongly measurable family of classes -/

/-- **A jointly measurable version of a strongly measurable family of classes in `L²`**: if
`Φ : α → L²(P)` is strongly measurable, there is a jointly measurable `Y : α → Ω → ℝ` such that
`Y a` is a representative of `Φ a` for every `a`. -/
theorem exists_measurable_uncurry_ae_eq_of_stronglyMeasurable {α Ω : Type*}
    {mα : MeasurableSpace α} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Φ : α → Lp ℝ 2 P}
    (hΦ : StronglyMeasurable Φ) :
    ∃ Y : α → Ω → ℝ, Measurable (Function.uncurry Y) ∧ ∀ a, Y a =ᵐ[P] Φ a := by
  classical
  -- a countable dense subset `{d j}` of the range of `Φ`
  obtain ⟨c, hc, hsub⟩ := hΦ.isSeparable_range
  obtain ⟨d, hd⟩ : ∃ d : ℕ → Lp ℝ 2 P, insert 0 c = Set.range d :=
    (hc.insert 0).exists_eq_range (Set.insert_nonempty 0 c)
  have hmem : ∀ a, Φ a ∈ closure (Set.range d) := fun a ↦
    closure_mono (hd ▸ Set.subset_insert 0 c) (hsub (Set.mem_range_self a))
  have hex : ∀ (k : ℕ) (a : α), ∃ j, dist (Φ a) (d j) < (1 / 2 : ℝ) ^ k := fun k a ↦
    Metric.mem_closure_range_iff.1 (hmem a) _ (by positivity)
  -- the index `J_k(a)` of the first `d j` within `2⁻ᵏ` of `Φ a` is measurable in `a`
  have hJm : ∀ k, Measurable fun a ↦ Nat.find (hex k a) := fun k ↦
    measurable_find (hex k) fun j ↦
      measurableSet_lt (hΦ.dist stronglyMeasurable_const).measurable measurable_const
  have hdm : Measurable fun q : ℕ × Ω ↦ (d q.1 : Ω → ℝ) q.2 :=
    measurable_from_prod_countable_right fun n ↦ (Lp.stronglyMeasurable (d n)).measurable
  have hψ : ∀ k, Measurable fun p : α × Ω ↦ (d (Nat.find (hex k p.1)) : Ω → ℝ) p.2 := fun k ↦
    hdm.comp (((hJm k).comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun a ω ↦ limsup (fun k ↦ (d (Nat.find (hex k a)) : Ω → ℝ) ω) atTop,
    Measurable.limsup hψ, fun a ↦ ?_⟩
  -- the squares of the errors are summable in `L¹(P)`
  have hem : ∀ k, Measurable fun ω ↦ ENNReal.ofReal
      (((d (Nat.find (hex k a)) : Ω → ℝ) ω - (Φ a : Ω → ℝ) ω) ^ 2) := fun k ↦
    (((Lp.stronglyMeasurable _).measurable.sub (Lp.stronglyMeasurable _).measurable).pow_const
      2).ennreal_ofReal
  have hle : ∀ k, ∫⁻ ω, ENNReal.ofReal
      (((d (Nat.find (hex k a)) : Ω → ℝ) ω - (Φ a : Ω → ℝ) ω) ^ 2) ∂P ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    intro k
    have h1 : edist (d (Nat.find (hex k a))) (Φ a) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      rw [edist_dist, dist_comm]
      exact ENNReal.ofReal_le_ofReal (Nat.find_spec (hex k a)).le
    have h2 : ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ≤ 1 :=
      ENNReal.ofReal_le_one.2 (pow_le_one₀ (by norm_num) (by norm_num))
    rw [Lp.edist_def] at h1
    have h3 : ∫⁻ ω, ENNReal.ofReal
        (((d (Nat.find (hex k a)) : Ω → ℝ) ω - (Φ a : Ω → ℝ) ω) ^ 2) ∂P =
          eLpNorm (⇑(d (Nat.find (hex k a))) - ⇑(Φ a)) 2 P ^ 2 :=
      (eLpNorm_two_sq_eq_lintegral
        ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))).symm
    rw [h3]
    calc eLpNorm (⇑(d (Nat.find (hex k a))) - ⇑(Φ a)) 2 P ^ 2
        ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ^ 2 := by gcongr
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := pow_le_of_le_one zero_le h2 two_ne_zero
  have hfin : ∫⁻ ω, ∑' k, ENNReal.ofReal
      (((d (Nat.find (hex k a)) : Ω → ℝ) ω - (Φ a : Ω → ℝ) ω) ^ 2) ∂P ≠ ∞ := by
    rw [lintegral_tsum fun k ↦ (hem k).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  -- so the errors tend to `0` almost everywhere
  filter_upwards [ae_lt_top (Measurable.tsum hem) hfin] with ω hω
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h1 : Tendsto (fun k ↦ ((d (Nat.find (hex k a)) : Ω → ℝ) ω - (Φ a : Ω → ℝ) ω) ^ 2)
      atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
    simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using this
  have h2 : Tendsto (fun k ↦ (d (Nat.find (hex k a)) : Ω → ℝ) ω) atTop
      (𝓝 ((Φ a : Ω → ℝ) ω)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have := h1.sqrt
    simpa [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using this
  exact h2.limsup_eq

/-! ### The estimate of the linear filtering problem -/

/-- `L(Y, s) ⊆ L(Y, t)` for `s ≤ t`. (The same as `linearClosedSpan_mono` of
`AnalysisBase.Stochastic.LinearFilteringInnovationGronwall`.) -/
private lemma linearClosedSpan_monotone_version {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (Y : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Monotone (linearClosedSpan Y P) := by
  intro s t hst
  unfold linearClosedSpan
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro W (hW | ⟨r, hr, hW⟩)
  · exact Or.inl hW
  · exact Or.inr ⟨r, hr.trans hst, hW⟩

/-- **A version of the estimate exists**: in the one-dimensional linear filtering problem there is
a jointly measurable `X̂(s, ω)` that represents the orthogonal projection `P_{L(Z, s)}(X_s)` of
`X_s` onto `L(Z, s)` for almost every time `s`, so the innovation process (6.2.12) is defined. -/
theorem IsLinearFilteringProblem.exists_isFilteringEstimate {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) :
    ∃ Xhat : ℝ≥0 → Ω → ℝ, IsFilteringEstimate X Z Xhat P := by
  have hΦ := stronglyMeasurable_starProjection_of_continuous
    (linearClosedSpan_monotone_version Z P) h.continuous_toLp_state
  obtain ⟨Xhat, hm, hae⟩ := exists_measurable_uncurry_ae_eq_of_stronglyMeasurable hΦ
  exact ⟨Xhat, ⟨hm, fun T ↦ ae_of_all _ fun s ↦
    ⟨(h.memLp_state s).toLp (X s), (h.memLp_state s).coeFn_toLp, (hae s).symm⟩⟩⟩

end AnalysisBase.Stochastic
