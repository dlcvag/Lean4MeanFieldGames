/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import AnalysisBase.Spec.FunctionalAnalysis.AlmostPeriodic

/-!
# Almost Periodic Functions (Bochner Characterization)

This file formalizes Definition 5.1 (`chapter-almostperiodic.tex`, lines 58–65) and Example 5.2
(`chapter-almostperiodic.tex`, lines 69–91) from Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*.

## Main definitions

Both are in `AnalysisBase.Spec.FunctionalAnalysis.AlmostPeriodic`.

* `AnalysisBase.FunctionalAnalysis.translate`: the translate `x ↦ f (x + z)` of a bounded
  continuous function `f : EuclideanSpace ℝ (Fin n) →ᵇ ℝ`.
* `AnalysisBase.FunctionalAnalysis.IsAlmostPeriodic`: `f` is uniformly continuous and the closure
  of `{translate f z | z ∈ ℝⁿ}` is compact in the uniform norm.

## Main results

* `isAlmostPeriodic_iff_totallyBounded`: equivalence with total boundedness of the translates.
* `isAlmostPeriodic_iff_seq`: Bochner's sequential characterization.
* `isAlmostPeriodic_zero`, `IsAlmostPeriodic.add`, `isAlmostPeriodic_sum`: closure under finite
  sums.
* `isAlmostPeriodic_of_periodic_scale`, `isAlmostPeriodic_of_isPeriodic`: Example 5.2(1),
  bounded uniformly continuous `(sℤ)ⁿ`-periodic (and `ℤⁿ`-periodic) functions are almost periodic.
* `isAlmostPeriodic_sum_of_periodic_scale`: Example 5.2(2), finite sums of bounded uniformly
  continuous `(sᵢℤ)ⁿ`-periodic functions are almost periodic.
-/

open BoundedContinuousFunction Filter Metric Set Topology

namespace AnalysisBase.FunctionalAnalysis

/-! `translate` and `IsAlmostPeriodic` (Definition 5.1) are in
`AnalysisBase.Spec.FunctionalAnalysis.AlmostPeriodic`. -/

@[simp]
private lemma translate_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    (z x : EuclideanSpace ℝ (Fin n)) :
    translate f z x = f (x + z) := rfl

private lemma translate_add {n : ℕ} (f g : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    translate (f + g) z = translate f z + translate g z := by
  ext x
  rfl

private lemma continuous_translate_of_uniformContinuous {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) →ᵇ ℝ} (huc : UniformContinuous f) :
    Continuous (translate f) := by
  rw [Metric.continuous_iff]
  intro z₀ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun z hz => ?_⟩
  have hle : dist (translate f z) (translate f z₀) ≤ ε / 2 := by
    refine (BoundedContinuousFunction.dist_le (by positivity : (0 : ℝ) ≤ ε / 2)).mpr fun x => ?_
    have hdist : dist (x + z) (x + z₀) < δ := by
      simpa [dist_eq_norm] using hz
    exact le_of_lt (hδ hdist)
  linarith

/-- Since `EuclideanSpace ℝ (Fin n) →ᵇ ℝ` is complete, `IsAlmostPeriodic f` is equivalent to
uniform continuity together with total boundedness of the set of translates. -/
theorem isAlmostPeriodic_iff_totallyBounded {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    IsAlmostPeriodic f ↔ UniformContinuous f ∧ TotallyBounded (Set.range (translate f)) := by
  unfold IsAlmostPeriodic
  constructor
  · rintro ⟨huc, hcomp⟩
    exact ⟨huc, hcomp.totallyBounded.subset subset_closure⟩
  · rintro ⟨huc, htb⟩
    exact ⟨huc, isCompact_iff_totallyBounded_isComplete.mpr
      ⟨htb.closure, isClosed_closure.isComplete⟩⟩

/-- Bochner's sequential characterization of almost periodic functions: `f` is almost periodic iff
`f` is uniformly continuous and every sequence of translates `translate f (z k)` has a uniformly
convergent subsequence. -/
theorem isAlmostPeriodic_iff_seq {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    IsAlmostPeriodic f ↔
      UniformContinuous f ∧
        ∀ z : ℕ → EuclideanSpace ℝ (Fin n),
          ∃ (φ : ℕ → ℕ) (g : EuclideanSpace ℝ (Fin n) →ᵇ ℝ),
            StrictMono φ ∧ Filter.Tendsto (fun k => translate f (z (φ k))) Filter.atTop (𝓝 g) := by
  unfold IsAlmostPeriodic
  constructor
  · rintro ⟨huc, hcomp⟩
    refine ⟨huc, fun z => ?_⟩
    obtain ⟨g, _, φ, hφ_mono, hφ_lim⟩ :=
      hcomp.tendsto_subseq (fun k => subset_closure ⟨z k, rfl⟩)
    exact ⟨φ, g, hφ_mono, hφ_lim⟩
  · rintro ⟨huc, hseq⟩
    refine ⟨huc, isCompact_iff_isSeqCompact.mpr fun u hu => ?_⟩
    have hex : ∀ k : ℕ, ∃ z : EuclideanSpace ℝ (Fin n),
        dist (translate f z) (u k) < 1 / ((k : ℝ) + 1) := by
      intro k
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨v, ⟨z, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hu k) (1 / ((k : ℝ) + 1)) hpos
      exact ⟨z, by rwa [dist_comm]⟩
    choose z hz using hex
    obtain ⟨φ, g, hφ_mono, hφ_lim⟩ := hseq z
    have hg_mem : g ∈ closure (Set.range (translate f)) :=
      isClosed_closure.mem_of_tendsto hφ_lim
        (Filter.Eventually.of_forall fun k => subset_closure ⟨z (φ k), rfl⟩)
    refine ⟨g, hg_mem, φ, hφ_mono, ?_⟩
    rw [Metric.tendsto_atTop] at hφ_lim ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hφ_lim (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    have hk₁ : N₁ ≤ k := le_trans (le_max_left _ _) hk
    have hk₂ : N₂ ≤ k := le_trans (le_max_right _ _) hk
    have h1 : dist (translate f (z (φ k))) g < ε / 2 := hN₁ k hk₁
    have h2 : dist (u (φ k)) (translate f (z (φ k))) < ε / 2 := by
      rw [dist_comm]
      have hlt : dist (translate f (z (φ k))) (u (φ k)) < 1 / ((φ k : ℝ) + 1) := hz (φ k)
      have hφ_ge : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
      have hN₂_le : (N₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk₂
      have hden : 2 / ε < (φ k : ℝ) + 1 := by linarith
      have hinv : 1 / ((φ k : ℝ) + 1) < ε / 2 := by
        rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (φ k : ℝ) + 1) (by norm_num : (0 : ℝ) < 2)]
        have := (div_lt_iff₀ hε).mp hden
        linarith
      linarith
    calc dist (u (φ k)) g
        ≤ dist (u (φ k)) (translate f (z (φ k))) + dist (translate f (z (φ k))) g :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h2 h1
      _ = ε := add_halves ε

/-- The zero function is almost periodic. -/
theorem isAlmostPeriodic_zero (n : ℕ) :
    IsAlmostPeriodic (0 : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) := by
  rw [isAlmostPeriodic_iff_seq]
  refine ⟨uniformContinuous_const, fun _ => ⟨id, 0, strictMono_id, ?_⟩⟩
  have h0 : ∀ z : EuclideanSpace ℝ (Fin n),
      translate (0 : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) z = 0 := fun _ => by ext x; rfl
  simp only [h0]
  exact tendsto_const_nhds

/-- The sum of two almost periodic functions is almost periodic. -/
theorem IsAlmostPeriodic.add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) →ᵇ ℝ}
    (hf : IsAlmostPeriodic f) (hg : IsAlmostPeriodic g) :
    IsAlmostPeriodic (f + g) := by
  rw [isAlmostPeriodic_iff_seq] at hf hg ⊢
  refine ⟨hf.1.add hg.1, fun z => ?_⟩
  obtain ⟨φ, f₀, hφ_mono, hφ_lim⟩ := hf.2 z
  obtain ⟨ψ, g₀, hψ_mono, hψ_lim⟩ := hg.2 (z ∘ φ)
  refine ⟨φ ∘ ψ, f₀ + g₀, hφ_mono.comp hψ_mono, ?_⟩
  have hfun : (fun k => translate (f + g) (z ((φ ∘ ψ) k))) =
      fun k => translate f (z (φ (ψ k))) + translate g (z (φ (ψ k))) := by
    ext k x
    rfl
  rw [hfun]
  exact (hφ_lim.comp hψ_mono.tendsto_atTop).add hψ_lim

/-- Any finite sum of almost periodic functions is almost periodic. -/
theorem isAlmostPeriodic_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {V : ι → EuclideanSpace ℝ (Fin n) →ᵇ ℝ}
    (hV : ∀ i ∈ s, IsAlmostPeriodic (V i)) :
    IsAlmostPeriodic (∑ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isAlmostPeriodic_zero n
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hV a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hV i (Finset.mem_insert_of_mem hi))

/-- **Example 5.2(1) for `(sℤ)ⁿ`-periodic functions** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-almostperiodic.tex`, lines 72–82):
Every bounded uniformly continuous `(sℤ)ⁿ`-periodic function (`s > 0`) is almost periodic. -/
theorem isAlmostPeriodic_of_periodic_scale {n : ℕ} {s : ℝ} (hs : 0 < s)
    {V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ} (huc : UniformContinuous V)
    (hper : ∀ (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)),
      V (x + WithLp.toLp 2 (fun i => s * (k i : ℝ))) = V x) :
    IsAlmostPeriodic V := by
  rw [isAlmostPeriodic_iff_seq]
  refine ⟨huc, fun z => ?_⟩
  -- Decompose z k = r k + t k with r k ∈ (sℤ)ⁿ and t k ∈ [0, s]ⁿ
  let r : ℕ → Fin n → ℤ := fun k i => ⌊z k i / s⌋
  let t : ℕ → EuclideanSpace ℝ (Fin n) := fun k =>
    WithLp.toLp 2 (fun i => z k i - s * (r k i : ℝ))
  have htr_eq : ∀ k : ℕ, translate V (z k) = translate V (t k) := by
    intro k
    ext x
    simp only [translate_apply]
    have hsplit : x + z k = (x + t k) + WithLp.toLp 2 (fun i => s * (r k i : ℝ)) := by
      ext i
      simp [t]
      ring
    rw [hsplit, hper (r k) (x + t k)]
  -- The closed box K = [0, s]ⁿ in EuclideanSpace ℝ (Fin n) is compact
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm '' Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) s)
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image
      (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
  have ht_mem : ∀ k : ℕ, t k ∈ K := by
    intro k
    refine ⟨fun i => z k i - s * (r k i : ℝ), ?_, rfl⟩
    intro i _
    have h1 : (r k i : ℝ) ≤ z k i / s := Int.floor_le (z k i / s)
    have h2 : z k i / s < (r k i : ℝ) + 1 := Int.lt_floor_add_one (z k i / s)
    have h1' : s * (r k i : ℝ) ≤ z k i := by
      have := (le_div_iff₀ hs).mp h1
      linarith
    have h2' : z k i < s * ((r k i : ℝ) + 1) := by
      have := (div_lt_iff₀ hs).mp h2
      linarith
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t₀, _, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq ht_mem
  refine ⟨φ, translate V t₀, hφ_mono, ?_⟩
  have hcont : Continuous (translate V) := continuous_translate_of_uniformContinuous huc
  have hlim : Filter.Tendsto (fun j => translate V (t (φ j))) Filter.atTop (𝓝 (translate V t₀)) :=
    (hcont.tendsto t₀).comp hφ_lim
  simpa only [htr_eq] using hlim

/-- **Example 5.2(1)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-almostperiodic.tex`, lines 72–82):
Every bounded uniformly continuous `ℤⁿ`-periodic function (`AnalysisBase.Domains.IsPeriodic`) is
almost periodic. -/
theorem isAlmostPeriodic_of_isPeriodic {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ} (huc : UniformContinuous V)
    (hper : AnalysisBase.Domains.IsPeriodic (V : EuclideanSpace ℝ (Fin n) → ℝ)) :
    IsAlmostPeriodic V := by
  refine isAlmostPeriodic_of_periodic_scale zero_lt_one huc fun k x => ?_
  simpa using hper k x

/-- **Example 5.2(2)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-almostperiodic.tex`, lines 84–90):
A finite sum of bounded uniformly continuous functions, where the `i`-th summand is
`(sᵢℤ)ⁿ`-periodic for some `sᵢ > 0`, is almost periodic. -/
theorem isAlmostPeriodic_sum_of_periodic_scale {n : ℕ} {ι : Type*} (s : Finset ι)
    {V : ι → EuclideanSpace ℝ (Fin n) →ᵇ ℝ} {scale : ι → ℝ}
    (hpos : ∀ i ∈ s, 0 < scale i)
    (huc : ∀ i ∈ s, UniformContinuous (V i))
    (hper : ∀ i ∈ s, ∀ (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)),
      V i (x + WithLp.toLp 2 (fun j => scale i * (k j : ℝ))) = V i x) :
    IsAlmostPeriodic (∑ i ∈ s, V i) :=
  isAlmostPeriodic_sum s fun i hi =>
    isAlmostPeriodic_of_periodic_scale (hpos i hi) (huc i hi) (hper i hi)

end AnalysisBase.FunctionalAnalysis
