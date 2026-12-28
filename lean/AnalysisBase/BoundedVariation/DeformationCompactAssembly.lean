/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationCutoff
import AnalysisBase.BoundedVariation.DeformationTranslationMain
import AnalysisBase.Lp.KolmogorovRieszCorollaries

/-! # Assembly lemmas for the compact embedding `BD(Ω) ↪ L¹(Ω)`

Step 5 of the direct proof, the lemmas the final assembly uses.

* `exists_cutoff_one_on`: a cutoff of `Ω` equal to `1` on a compact subset of `Ω`.
* `totallyBounded_range_of_nets`, `nets_of_totallyBounded`: total boundedness of the range of a
  sequence in `L¹` is the same as the existence of finite `ε`-nets of functions.
* `vector_nets_of_component_nets`: nets for the components give nets for a vector field.
* `cut_components_nets`: the components of `χ uₖ` have finite `ε`-nets in `L¹(ℝ^d)`, by the
  Kolmogorov–Riesz theorem and the translation estimate.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- A cutoff of the open set `Ω` equal to `1` on a compact subset of `Ω`. -/
theorem exists_cutoff_one_on {Ω K : Set (E d)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ χ : E d → ℝ, IsCutoff Ω χ ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨V, hVo, hKV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hK hΩ hKΩ
  obtain ⟨f, hf, hr, hs, ht⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hVo hK.isClosed hKV
  refine ⟨f, ⟨hf, ?_, ?_, fun x => (hr ⟨x, rfl⟩).1, fun x => (hr ⟨x, rfl⟩).2⟩,
    fun x hx => (ht x).1 hx⟩
  · exact HasCompactSupport.of_support_subset_isCompact hVc (by rw [hs]; exact subset_closure)
  · rw [tsupport, hs]; exact hVΩ

/-- A sequence in `L¹` with finite `ε`-nets of functions for every `ε` has a totally bounded
range. -/
theorem totallyBounded_range_of_nets {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {ι : Type*} {w : ι → α → F} (hw : ∀ k, MemLp (w k) 1 μ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ T : Set (α → F), T.Finite ∧ (∀ g ∈ T, MemLp g 1 μ) ∧
      ∀ k, ∃ g ∈ T, eLpNorm (w k - g) 1 μ < ENNReal.ofReal ε) :
    TotallyBounded (Set.range fun k => (hw k).toLp (w k)) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨T, hT, hTm, hk⟩ := h ε hε
  have := hT.to_subtype
  refine ⟨Set.range fun g : T => (hTm g g.2).toLp g, Set.finite_range _, ?_⟩
  rintro _ ⟨k, rfl⟩
  obtain ⟨g, hg, hlt⟩ := hk k
  refine Set.mem_iUnion₂.2 ⟨(hTm g hg).toLp g, ⟨⟨g, hg⟩, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  exact ENNReal.toReal_lt_of_lt_ofReal hlt

/-- Conversely, a totally bounded range gives finite `ε`-nets of functions. -/
theorem nets_of_totallyBounded {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {ι : Type*} {w : ι → α → F} (hw : ∀ k, MemLp (w k) 1 μ)
    (hT : TotallyBounded (Set.range fun k => (hw k).toLp (w k))) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Set (α → F), T.Finite ∧ (∀ g ∈ T, MemLp g 1 μ) ∧
      ∀ k, ∃ g ∈ T, eLpNorm (w k - g) 1 μ < ENNReal.ofReal ε := by
  obtain ⟨t, ht, hsub⟩ := Metric.totallyBounded_iff.1 hT ε hε
  refine ⟨(fun y : Lp F 1 μ => (y : α → F)) '' t, ht.image _, ?_, fun k => ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact Lp.memLp y
  · obtain ⟨y, hy, hmem⟩ := Set.mem_iUnion₂.1 (hsub ⟨k, rfl⟩)
    refine ⟨y, ⟨y, hy, rfl⟩, ?_⟩
    rw [Metric.mem_ball, Lp.dist_def] at hmem
    have hae : (⇑((hw k).toLp (w k)) - ⇑y) =ᵐ[μ] (w k - ⇑y) :=
      (MemLp.coeFn_toLp (hw k)).sub (Filter.EventuallyEq.refl _ _)
    rw [eLpNorm_congr_ae hae] at hmem
    have hfin : eLpNorm (w k - ⇑y) 1 μ ≠ ⊤ := ((hw k).sub (Lp.memLp y)).eLpNorm_ne_top
    exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).2 hmem

/-- Every vector of `ℝ^d` is the sum of its components along the standard basis. -/
theorem euclidean_eq_sum_single (w : E d) : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Nets for the components of a sequence of fields give nets for the fields in any `L¹(μ)`,
`μ ≤ volume`. -/
theorem vector_nets_of_component_nets {μ : Measure (E d)} (hμ : μ ≤ volume) {F : ℕ → E d → E d}
    (hF : ∀ k, Integrable (F k))
    (hcomp : ∀ ε : ℝ, 0 < ε → ∃ T : Set (E d → ℝ), T.Finite ∧ (∀ g ∈ T, MemLp g 1 volume) ∧
      ∀ k i, ∃ g ∈ T, eLpNorm (fun x => F k x i - g x) 1 volume < ENNReal.ofReal ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T' : Set (E d → E d), T'.Finite ∧ (∀ g ∈ T', MemLp g 1 μ) ∧
      ∀ k, ∃ g ∈ T', eLpNorm (F k - g) 1 μ < ENNReal.ofReal ε := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  obtain ⟨T, hT, hTm, hk⟩ := hcomp (ε / (d + 1)) (by positivity)
  let G : (Fin d → E d → ℝ) → E d → E d := fun σ x => ∑ i, σ i x • EuclideanSpace.single i 1
  refine ⟨G '' Set.pi Set.univ fun _ => T, (Set.Finite.pi fun _ => hT).image _, ?_, fun k => ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    have hG : G σ = ∑ i : Fin d, fun x => σ i x • EuclideanSpace.single i (1 : ℝ) := by
      ext x; simp [G, Finset.sum_apply]
    rw [hG]
    refine memLp_finsetSum' (Finset.univ : Finset (Fin d)) fun i _ => ?_
    have := ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (EuclideanSpace.single i (1 : ℝ) : E d)).comp_memLp' (hTm _ (hσ i (Set.mem_univ i))))
    convert this.mono_measure hμ using 1
    ext x; simp
  · choose g hgT hg using fun i : Fin d => (fun i => hk k i) i
    refine ⟨G g, ⟨g, fun i _ => hgT i, rfl⟩, ?_⟩
    have hdiff : F k - G g = ∑ i, fun x => (F k x i - g i x) • EuclideanSpace.single i (1 : ℝ) := by
      ext x j
      have := congrFun (congrArg (fun w : E d => w.ofLp) (euclidean_eq_sum_single (F k x))) j
      simp only [G, Pi.sub_apply, Finset.sum_apply, sub_smul, Finset.sum_sub_distrib,
        PiLp.sub_apply, WithLp.ofLp_sum, WithLp.ofLp_smul]
      conv_lhs => rw [euclidean_eq_sum_single (F k x)]
      simp
    have hcm : ∀ i, AEStronglyMeasurable (fun x => F k x i - g i x) volume := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
        (hF k).aestronglyMeasurable).sub (hTm _ (hgT i)).aestronglyMeasurable
    have hterm : ∀ i, eLpNorm (fun x => (F k x i - g i x) • EuclideanSpace.single i (1 : ℝ)) 1
        volume = eLpNorm (fun x => F k x i - g i x) 1 volume := fun i =>
      eLpNorm_congr_norm_ae ((hcm i).smul aestronglyMeasurable_const) (hcm i)
        (ae_of_all _ fun x => by simp [norm_smul])
    calc eLpNorm (F k - G g) 1 μ ≤ eLpNorm (F k - G g) 1 volume := eLpNorm_mono_measure _ hμ
      _ ≤ ∑ i, eLpNorm (fun x => (F k x i - g i x) • EuclideanSpace.single i (1 : ℝ)) 1
          volume := by
        rw [hdiff]; exact eLpNorm_sum_le le_rfl
      _ = ∑ i, eLpNorm (fun x => F k x i - g i x) 1 volume :=
          Finset.sum_congr rfl fun i _ => hterm i
      _ ≤ ∑ _i : Fin d, ENNReal.ofReal (ε / (d + 1)) := Finset.sum_le_sum fun i _ => (hg i).le
      _ = ENNReal.ofReal (d * (ε / (d + 1))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity)]; simp
      _ < ENNReal.ofReal ε := by
        refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
        rw [← mul_div_assoc, div_lt_iff₀ hd]; nlinarith

/-- A cutoff product of a field integrable on `Ω` is integrable on `E d`. -/
theorem integrable_cutoff_smul {Ω : Set (E d)} {χ : E d → ℝ} (hχ : IsCutoff Ω χ) {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) : Integrable (fun x => χ x • u x) volume := by
  have hsupp : Function.support (fun x => χ x • u x) ⊆ Ω := fun x hx =>
    hχ.inside (subset_tsupport _ fun h => hx (by simp [h]))
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  refine hu.norm.mono' (hχ.smooth.continuous.aestronglyMeasurable.smul hu.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ.nonneg x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (hχ.le_one x)

/-- The cutoff product vanishes off `Ω`. -/
theorem cutoff_smul_eq_zero {Ω : Set (E d)} {χ : E d → ℝ} (hχ : IsCutoff Ω χ) (u : E d → E d)
    {x : E d} (hx : x ∉ Ω) : χ x • u x = 0 := by
  have : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (hχ.inside hm)
  simp [this]

/-- **Nets for the interior part.** If `u k` are integrable on the bounded set `Ω` with
`∫_Ω |u k| ≤ m₀` and `|ε(u k)|(Ω) ≤ V₀ < ∞`, then for a cutoff `χ` the components of the fields
`χ u k` have finite `ε`-nets in `L¹(ℝ^{n+1})`: this is the Kolmogorov–Riesz theorem, with the
translation estimate for fields of bounded deformation. -/
theorem cut_components_nets {n : ℕ} {Ω : Set (E (n + 1))} (hb : Bornology.IsBounded Ω)
    {χ : E (n + 1) → ℝ} (hχ : IsCutoff Ω χ) {u : ℕ → E (n + 1) → E (n + 1)}
    (hu : ∀ k, Integrable (u k) (volume.restrict Ω)) {m₀ : ℝ} (hm₀ : 0 ≤ m₀)
    (hm : ∀ k, ∫ x in Ω, ‖u k x‖ ≤ m₀) {V₀ : ℝ≥0∞} (hV₀ : V₀ < ⊤)
    (hV : ∀ k, deformationVariation Ω (u k) ≤ V₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Set (E (n + 1) → ℝ), T.Finite ∧ (∀ g ∈ T, MemLp g 1 volume) ∧
      ∀ k i, ∃ g ∈ T, eLpNorm (fun x => (χ x • u k x) i - g x) 1 volume < ENNReal.ofReal ε := by
  obtain ⟨R₀, hR₀⟩ := hb.subset_closedBall (0 : E (n + 1))
  set R : ℝ := max R₀ 0 with hR
  have hR0 : 0 ≤ R := le_max_right _ _
  have hΩR : Ω ⊆ closedBall (0 : E (n + 1)) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨c, hc0, hc⟩ := deformationVariation_cutoff_le hχ
  set M : ℝ := V₀.toReal + c * m₀ with hM
  have hM0 : 0 ≤ M := by positivity
  set F : ℕ → E (n + 1) → E (n + 1) := fun k x => χ x • u k x with hFdef
  have hFint : ∀ k, Integrable (F k) volume := fun k => integrable_cutoff_smul hχ (hu k)
  have hFR : ∀ k x, R < ‖x‖ → F k x = 0 := fun k x hx =>
    cutoff_smul_eq_zero hχ (u k) fun hxΩ => by
      have := hΩR hxΩ; rw [mem_closedBall, dist_zero_right] at this; linarith
  have hFV : ∀ k, deformationVariation (univ : Set (E (n + 1))) (F k) ≤ ENNReal.ofReal M := by
    intro k
    refine (hc (u k) (hu k)).trans ?_
    rw [hM, ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hc0 hm₀),
      ENNReal.ofReal_toReal hV₀.ne]
    exact add_le_add (hV k) (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hm k) hc0))
  -- the family of components
  let f : ℕ × Fin (n + 1) → E (n + 1) → ℝ := fun p x => F p.1 x p.2
  have hfint : ∀ p, Integrable (f p) volume := fun p =>
    (EuclideanSpace.proj (𝕜 := ℝ) p.2).integrable_comp (hFint p.1)
  have hf : ∀ p, MemLp (f p) 1 volume := fun p => memLp_one_iff_integrable.2 (hfint p)
  have hcompact := Lp.kolmogorov_riesz_tight (p := 1) (f := f) hf ?_ ?_ ?_
  · have htb := hcompact.totallyBounded.subset (subset_closure)
    obtain ⟨T, hT, hTm, hk⟩ := nets_of_totallyBounded hf htb hε
    refine ⟨T, hT, hTm, fun k i => ?_⟩
    obtain ⟨g, hg, hlt⟩ := hk (k, i)
    exact ⟨g, hg, hlt⟩
  · refine isBounded_iff_forall_norm_le.2 ⟨m₀, ?_⟩
    rintro _ ⟨p, rfl⟩
    rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_enorm (hfint p).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hfint p),
      ENNReal.toReal_ofReal (integral_nonneg fun x => norm_nonneg _)]
    have hz : ∀ x ∉ Ω, ‖F p.1 x‖ = 0 := fun x hx => by
      change ‖χ x • u p.1 x‖ = 0
      rw [cutoff_smul_eq_zero hχ (u p.1) hx, norm_zero]
    calc ∫ x, ‖f p x‖ ≤ ∫ x, ‖F p.1 x‖ :=
          integral_mono (hfint p).norm (hFint p.1).norm fun x => by
            simpa using PiLp.norm_apply_le (F p.1 x) p.2
      _ = ∫ x in Ω, ‖F p.1 x‖ := (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
      _ ≤ ∫ x in Ω, ‖u p.1 x‖ := by
          refine integral_mono (hFint p.1).norm.restrict (hu p.1).norm fun x => ?_
          simp only [hFdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ.nonneg x)]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχ.le_one x)
      _ ≤ m₀ := hm p.1
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := bd_translation_uniform (Nat.succ_pos n) hR0 hM0 hFint hFR hFV hε
    exact ⟨δ, hδ, fun h' hh' p => h h' hh' p.1 p.2⟩
  · intro ε hε
    refine ⟨closedBall 0 R, isBounded_closedBall, measurableSet_closedBall, fun p => ?_⟩
    have hae : f p =ᵐ[volume.restrict (closedBall 0 R)ᶜ] 0 :=
      (ae_restrict_iff' measurableSet_closedBall.compl).2 (ae_of_all _ fun x hx => by
        have : R < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hx
        simp [f, hFR p.1 x this])
    rw [eLpNorm_congr_ae hae, eLpNorm_zero]
    exact ENNReal.ofReal_pos.2 hε

end AnalysisBase.BoundedVariation
