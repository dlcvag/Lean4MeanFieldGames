/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.LipschitzTraceBoundaryLE
import AnalysisBase.Sobolev.LipschitzMorrey

/-!
# Traces on bounded Lipschitz domains at `p = ∞`

At `p = ∞` the density argument of `AnalysisBase.Sobolev.LipschitzTrace` is not available, since
smooth functions are not dense in `W^{1,∞}(Ω)`. Instead, Morrey's inequality at `p = ∞`
(`exists_holder_ae_eq_value_of_hasLipschitzBoundary`, with exponent `1`) gives every
`u ∈ W^{1,∞}(Ω)` a Lipschitz representative `f` on `ℝ^(n+1)`, bounded by `C ‖u‖`, and the trace
is `f` restricted to `∂Ω`.

* `forall_mem_closure_of_ae_mem`: a function continuous on `closure Ω` whose values lie almost
  everywhere in `Ω` in a closed set lies there on all of `closure Ω`.
* `exists_continuous_ae_eq_value_top`: the Lipschitz representative.
* `exists_isBoundaryTrace_of_top`: a trace operator `W^{1,∞}(Ω) → L^∞(∂Ω)`.
* `exists_posPart_sub_of_le_top`: `(u - k)⁺ ∈ W^{1,p}(Ω)` for every `1 ≤ p ≤ ∞`, from the case
  `p = 1` of the truncation lemma and the bounds `|(u - k)⁺| ≤ |u| + |k|`, `|1_{u>k} ∇u| ≤ |∇u|`.
-/

noncomputable section

open MeasureTheory TopologicalSpace Set Filter
open scoped ENNReal NNReal

namespace AnalysisBase.Sobolev

open AnalysisBase.Domains

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

/-- A function continuous on `closure Ω`, whose values lie almost everywhere in `Ω` in a closed
set `S`, takes values in `S` at every point of `closure Ω`: an open set meeting `Ω` meets it in a
set of positive measure. -/
theorem forall_mem_closure_of_ae_mem {Y : Type*} [TopologicalSpace Y]
    {F : Ambient (n + 1) → Y} (hF : ContinuousOn F (closure (Ω : Set (Ambient (n + 1)))))
    {S : Set Y} (hS : IsClosed S)
    (h : ∀ᵐ z ∂volume.restrict (Ω : Set (Ambient (n + 1))), F z ∈ S) :
    ∀ z ∈ closure (Ω : Set (Ambient (n + 1))), F z ∈ S := by
  obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.1 hF Sᶜ hS.isOpen_compl
  rw [ae_restrict_iff' Ω.isOpen.measurableSet] at h
  have hnull : volume {z | ¬(z ∈ (Ω : Set (Ambient (n + 1))) → F z ∈ S)} = 0 := ae_iff.1 h
  intro z hz
  by_contra hzS
  have hzV : z ∈ V := by
    have hz' : z ∈ F ⁻¹' Sᶜ ∩ closure (Ω : Set (Ambient (n + 1))) := ⟨hzS, hz⟩
    rw [hVeq] at hz'
    exact hz'.1
  have hne : (V ∩ (Ω : Set (Ambient (n + 1)))).Nonempty := mem_closure_iff.1 hz V hV hzV
  have hpos := (hV.inter Ω.isOpen).measure_pos volume hne
  refine hpos.ne' (measure_mono_null (fun y hy => ?_) hnull)
  have hy' : y ∈ F ⁻¹' Sᶜ ∩ closure (Ω : Set (Ambient (n + 1))) := by
    rw [hVeq]
    exact ⟨hy.1, subset_closure hy.2⟩
  exact fun himp => hy'.1 (himp hy.2)

/-- A property holding at every point of `closure Ω` holds `σ`-almost everywhere. -/
theorem ae_boundaryMeasure_of_forall_mem_closure {P : Ambient (n + 1) → Prop}
    (h : ∀ z ∈ closure (Ω : Set (Ambient (n + 1))), P z) :
    ∀ᵐ z ∂boundaryMeasure (Ω : Set (Ambient (n + 1))), P z := by
  show ∀ᵐ z ∂(surfaceHausdorff n).restrict (frontier (Ω : Set (Ambient (n + 1)))), P z
  exact (ae_restrict_iff' isClosed_frontier.measurableSet).2
    (Eventually.of_forall fun z hz => h z (frontier_subset_closure hz))

/-- **Lipschitz representatives at `p = ∞`**: on a bounded Lipschitz domain every
`u ∈ W^{1,∞}(Ω)` agrees almost everywhere in `Ω` with a continuous (indeed Lipschitz) function on
`ℝ^(n+1)` bounded by `C ‖u‖` (Morrey's inequality with exponent `1`). -/
theorem exists_continuous_ae_eq_value_top
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω ⊤, ∃ f : Ambient (n + 1) → ℝ, Continuous f ∧
      (TauCeti.W1p.value u : Ambient (n + 1) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] f ∧
      ∀ x, |f x| ≤ C * ‖u‖ := by
  obtain ⟨C, hC⟩ := exists_holder_ae_eq_value_of_hasLipschitzBoundary hb hΩ (p := ⊤)
    (ENNReal.natCast_lt_top _)
  refine ⟨C, fun u => ?_⟩
  obtain ⟨f, hae, hbd, hhol⟩ := hC u
  refine ⟨f, ?_, hae, hbd⟩
  have hexp : ((((1 : ℝ≥0∞) - ((n + 1 : ℕ) : ℝ≥0∞) / ⊤).toNNReal : ℝ)) = 1 := by simp
  have hK : 0 ≤ (C : ℝ) * ‖u‖ := by positivity
  refine (LipschitzWith.of_dist_le_mul (K := ⟨(C : ℝ) * ‖u‖, hK⟩) fun x y => ?_).continuous
  have h := hhol x y
  rw [hexp, Real.rpow_one] at h
  rw [Real.dist_eq]
  exact h

/-- **A trace operator at `p = ∞`**: `T u` is the Lipschitz representative of `u` restricted to
`∂Ω`, and `‖T u‖_{L^∞(∂Ω)} ≤ C ‖u‖_{W^{1,∞}(Ω)}`. -/
theorem exists_isBoundaryTrace_of_top (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) :
    ∃ T : W1p volume Ω ⊤ →L[ℝ] Lp ℝ ⊤ (boundaryMeasure (Ω : Set (Ambient (n + 1)))),
      IsBoundaryTrace Ω ⊤ T := by
  obtain ⟨C, hC⟩ := exists_continuous_ae_eq_value_top hb hΩ
  choose f hfc hfae hfb using hC
  have hmem : ∀ u, MemLp (f u) ⊤ (boundaryMeasure (Ω : Set (Ambient (n + 1)))) := fun u =>
    memLp_top_of_bound (hfc u).aestronglyMeasurable ((C : ℝ) * ‖u‖)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hfb u z)
  -- the representative is determined on `closure Ω`
  have hclos : ∀ (u : W1p volume Ω ⊤) (g : Ambient (n + 1) → ℝ),
      ContinuousOn g (closure (Ω : Set (Ambient (n + 1)))) →
      (TauCeti.W1p.value u : Ambient (n + 1) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] g →
      f u =ᵐ[boundaryMeasure (Ω : Set (Ambient (n + 1)))] g := by
    intro u g hg hug
    refine ae_boundaryMeasure_of_forall_mem_closure fun z hz => ?_
    have hF : ContinuousOn (fun z => (f u z, g z)) (closure (Ω : Set (Ambient (n + 1)))) :=
      (hfc u).continuousOn.prodMk hg
    have hmain := forall_mem_closure_of_ae_mem hF (isClosed_eq continuous_fst continuous_snd)
      (by filter_upwards [hfae u, hug] with y h1 h2; exact h1.symm.trans h2)
    exact hmain z hz
  let L : W1p volume Ω ⊤ →ₗ[ℝ] Lp ℝ ⊤ (boundaryMeasure (Ω : Set (Ambient (n + 1)))) :=
    { toFun := fun u => (hmem u).toLp (f u)
      map_add' := fun u v => by
        have h : f (u + v) =ᵐ[boundaryMeasure (Ω : Set (Ambient (n + 1)))] f u + f v := by
          refine hclos (u + v) (f u + f v) ((hfc u).add (hfc v)).continuousOn ?_
          filter_upwards [hfae u, hfae v, TauCeti.W1p.value_add_ae u v] with z h1 h2 h3
          rw [h3, Pi.add_apply, Pi.add_apply, h1, h2]
        exact (MemLp.toLp_congr (hmem (u + v)) ((hmem u).add (hmem v)) h).trans
          (MemLp.toLp_add (hmem u) (hmem v))
      map_smul' := fun c u => by
        have h : f (c • u) =ᵐ[boundaryMeasure (Ω : Set (Ambient (n + 1)))] c • f u := by
          refine hclos (c • u) (c • f u) ((hfc u).const_smul c).continuousOn ?_
          filter_upwards [hfae u, TauCeti.W1p.value_smul_ae c u] with z h1 h2
          rw [h2, Pi.smul_apply, Pi.smul_apply, h1]
        exact (MemLp.toLp_congr (hmem (c • u)) ((hmem u).const_smul c) h).trans
          (MemLp.toLp_const_smul c (hmem u)) }
  haveI := isFiniteMeasure_boundaryMeasure Ω.isOpen hb hΩ
  refine ⟨L.mkContinuous (C : ℝ) fun u => ?_, fun u g hg hug => ?_⟩
  · show ‖(hmem u).toLp (f u)‖ ≤ (C : ℝ) * ‖u‖
    have h := Lp.norm_le_of_ae_bound (f := (hmem u).toLp (f u))
      (by positivity : (0 : ℝ) ≤ (C : ℝ) * ‖u‖)
      (by
        filter_upwards [MemLp.coeFn_toLp (hmem u)] with z hz
        rw [hz, Real.norm_eq_abs]
        exact hfb u z)
    simpa using h
  · show ((hmem u).toLp (f u) : Ambient (n + 1) → ℝ)
      =ᵐ[boundaryMeasure (Ω : Set (Ambient (n + 1)))] g
    filter_upwards [MemLp.coeFn_toLp (hmem u), hclos u g hg hug] with z h1 h2
    rw [h1, h2]

/-- `(u - k)⁺ ∈ W^{1,p}(Ω)` for every `1 ≤ p ≤ ∞` on a bounded open set: its weak gradient
`1_{u > k} ∇u` comes from the truncation lemma at `p = 1`, and value and gradient are bounded by
`|u| + |k|` and `|∇u|`. -/
theorem exists_posPart_sub_of_le_top (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p volume Ω p) (k : ℝ) :
    ∃ v : W1p volume Ω p, (TauCeti.W1p.value v : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
        fun z => max (TauCeti.W1p.value u z - k) 0 := by
  haveI : IsFiniteMeasure (volume.restrict (Ω : Set (Ambient (n + 1)))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hw := TauCeti.W1p.hasWeakFDerivOn_posPartAbove (p := 1) ENNReal.one_ne_top k
    (TauCeti.W1p.ofExponentLE hp1 u)
  have hmem : MemLp (fun z => max (TauCeti.W1p.value u z - k) 0) p
      (volume.restrict (Ω : Set (Ambient (n + 1)))) := by
    have h1 : MemLp (fun z => TauCeti.W1p.value u z - k) p
        (volume.restrict (Ω : Set (Ambient (n + 1)))) :=
      (Lp.memLp _).sub (memLp_const k)
    refine h1.mono (h1.aestronglyMeasurable.sup aestronglyMeasurable_const)
      (Eventually.of_forall fun z => ?_)
    simp only [Real.norm_eq_abs]
    simpa using abs_max_sub_max_le_abs (TauCeti.W1p.value u z - k) 0 0
  have hset : MeasurableSet {z | k < TauCeti.W1p.value u z} :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable
  have hgmem : MemLp ({z | k < TauCeti.W1p.value u z}.indicator ⇑(TauCeti.W1p.gradient u)) p
      (volume.restrict (Ω : Set (Ambient (n + 1)))) :=
    (Lp.memLp _).indicator hset.nullMeasurableSet
  refine ⟨TauCeti.W1p.mk (hmem.toLp _) (hgmem.toLp _) ?_, ?_⟩
  · refine (hw.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [TauCeti.W1p.value_ofExponentLE_ae hp1 u, hmem.coeFn_toLp] with z h1 h2
      rw [h2, h1]
    · filter_upwards [TauCeti.W1p.value_ofExponentLE_ae hp1 u,
        TauCeti.W1p.gradient_ofExponentLE_ae hp1 u, hgmem.coeFn_toLp] with z h1 h2 h3
      rw [h3]
      simp only [Set.indicator, Set.mem_setOf_eq, h1, h2]
  · rw [TauCeti.W1p.value_mk]
    exact hmem.coeFn_toLp

end AnalysisBase.Sobolev
