/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Bulk, face and surface measures on a box

The box `Ω = ∏ᵢ (aᵢ, bᵢ)` in coordinate space `Fin N → ℝ`, its Lebesgue measure, the measure of
each of its `2N` faces and the surface measure of its boundary, as the sum of the face measures.

* `boxOpen a b` is `Set.pi univ fun i => Ioo (a i) (b i)`; its closure is `Set.Icc a b`
  (`Set.pi_univ_Icc`), which is the closed box of `BoxGreen`, `BoxIntegrationByParts` and the
  other `Box*` files, so no separate definition of the closed box is introduced.
* `boxMeasure a b` is Lebesgue measure restricted to `boxOpen a b`.
* `faceMeasure a b i c` is the product measure with a Dirac mass `δ_c` in coordinate `i` and
  Lebesgue measure on the open interval `(aⱼ, bⱼ)` in every other coordinate `j`: the
  `(N - 1)`-dimensional Lebesgue measure on the open face `{xᵢ = c}`, placed inside `ℝ^N`.
  It is finite, also for `N = 1` where it is a Dirac mass.
* `surfaceMeasure a b` is the sum, over `i`, of the face measures at `aᵢ` and `bᵢ`.
* `boxNormal a b x` is the outward unit normal at `x`, defined coordinatewise and so correct off
  the edges, which are null for the surface measure.

The identification of a face integral with the integral over Mathlib's
`Box.face`-style slice `Icc (a ∘ i.succAbove) (b ∘ i.succAbove)` used by the divergence theorem is
`integral_faceMeasure`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace AnalysisBase.Domains

noncomputable section

variable {N : ℕ} (a b : Fin N → ℝ)

/-- The open box `Ω = ∏ᵢ (aᵢ, bᵢ)` in `Fin N → ℝ`. -/
def boxOpen : Set (Fin N → ℝ) := Set.pi univ fun i => Ioo (a i) (b i)

/-- Lebesgue measure on the open box, the measure of `∫_Ω … dx`. -/
abbrev boxMeasure : Measure (Fin N → ℝ) := volume.restrict (boxOpen a b)

/-- The measure of the face `{xᵢ = c}`: a Dirac mass `δ_c` in coordinate `i` and Lebesgue measure
on `(aⱼ, bⱼ)` in each coordinate `j ≠ i`. -/
def faceMeasure (i : Fin N) (c : ℝ) : Measure (Fin N → ℝ) :=
  Measure.pi fun j => if j = i then Measure.dirac c else volume.restrict (Ioo (a j) (b j))

/-- The surface measure of `∂Ω`: the sum of the `2N` face measures. Two faces meet only in a
set of surface measure zero. -/
def surfaceMeasure : Measure (Fin N → ℝ) :=
  ∑ i, (faceMeasure a b i (a i) + faceMeasure a b i (b i))

/-- The outward unit normal, coordinatewise: `+1` where `xᵢ = bᵢ`, `-1` where `xᵢ = aᵢ`, else
`0`. For `a < b` it is `±eᵢ` at every point of the open face `{xᵢ = bᵢ}` or `{xᵢ = aᵢ}` (the
other coordinates strictly inside), that is, surface-almost everywhere. -/
def boxNormal (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i => (if x i = b i then 1 else 0) - (if x i = a i then 1 else 0)

/-! ### The open box and its bulk measure -/

theorem mem_boxOpen {x : Fin N → ℝ} : x ∈ boxOpen a b ↔ ∀ i, x i ∈ Ioo (a i) (b i) := by
  simp [boxOpen]

theorem isOpen_boxOpen : IsOpen (boxOpen a b) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem measurableSet_boxOpen : MeasurableSet (boxOpen a b) :=
  (isOpen_boxOpen a b).measurableSet

theorem boxOpen_subset_Icc : boxOpen a b ⊆ Icc a b := fun _ hx =>
  ⟨fun i => ((mem_boxOpen a b).1 hx i).1.le, fun i => ((mem_boxOpen a b).1 hx i).2.le⟩

/-- The boundary of the box is Lebesgue-null: the open and the closed box agree a.e. -/
theorem boxOpen_ae_eq_Icc : boxOpen a b =ᵐ[volume] Icc a b := by
  rw [← pi_univ_Icc]
  exact Measure.pi_Ioo_ae_eq_pi_Icc (μ := fun _ : Fin N => (volume : Measure ℝ))
    (s := univ) (f := a) (g := b)

theorem boxMeasure_eq_restrict_Icc : boxMeasure a b = volume.restrict (Icc a b) :=
  Measure.restrict_congr_set (boxOpen_ae_eq_Icc a b)

/-- Integrals over the open and the closed box agree. -/
theorem integral_boxMeasure_eq_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin N → ℝ) → E) : ∫ x, f x ∂boxMeasure a b = ∫ x in Icc a b, f x := by
  rw [boxMeasure_eq_restrict_Icc]

theorem volume_boxOpen : volume (boxOpen a b) = ∏ i, ENNReal.ofReal (b i - a i) := by
  rw [boxOpen, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ioo]

theorem boxMeasure_univ : boxMeasure a b univ = ∏ i, ENNReal.ofReal (b i - a i) := by
  rw [Measure.restrict_apply_univ, volume_boxOpen]

instance isFiniteMeasure_boxMeasure : IsFiniteMeasure (boxMeasure a b) :=
  ⟨by rw [boxMeasure_univ]; exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top⟩

/-- A function continuous on the closed box is integrable on the open box. -/
theorem integrable_boxMeasure_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin N → ℝ) → E} (hf : ContinuousOn f (Icc a b)) :
    Integrable f (boxMeasure a b) := by
  rw [boxMeasure_eq_restrict_Icc]
  exact hf.integrableOn_Icc

/-- A function continuous on the closed box is essentially bounded on the open box. -/
theorem memLp_top_boxMeasure_of_continuousOn {f : (Fin N → ℝ) → ℝ}
    (hf : ContinuousOn f (Icc a b)) : MemLp f ⊤ (boxMeasure a b) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf
  rw [boxMeasure_eq_restrict_Icc]
  exact memLp_top_of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
    (ae_restrict_of_forall_mem measurableSet_Icc hC)

/-- A function continuous on a compact set `s` is integrable for a finite measure carried by `s`.
-/
theorem integrable_of_continuousOn_of_ae_mem {X E : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopologyEither X E]
    {μ : Measure X} [IsFiniteMeasure μ] {s : Set X} (hs : IsCompact s) {f : X → E}
    (hμ : ∀ᵐ x ∂μ, x ∈ s) (hf : ContinuousOn f s) : Integrable f μ := by
  have : IntegrableOn f s μ := by
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hf
    refine Integrable.mono' (g := fun _ => C) (integrable_const C) ?_ ?_
    · exact hf.aestronglyMeasurable hs.measurableSet
    · exact ae_restrict_of_forall_mem hs.measurableSet hC
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at this

/-! ### Face and surface measures -/

/-- The factors of the face measure are finite measures, so the product is well behaved. -/
theorem faceFactor_isFiniteMeasure (i : Fin N) (c : ℝ) (j : Fin N) :
    IsFiniteMeasure
      (if j = i then Measure.dirac c else volume.restrict (Ioo (a j) (b j)) : Measure ℝ) := by
  split_ifs
  · infer_instance
  · infer_instance

instance isFiniteMeasure_faceMeasure (i : Fin N) (c : ℝ) : IsFiniteMeasure (faceMeasure a b i c) :=
  by
  have := faceFactor_isFiniteMeasure a b i c
  unfold faceMeasure
  infer_instance

/-- The total mass of a face is the product of the side lengths in the other directions. -/
theorem faceMeasure_univ (i : Fin N) (c : ℝ) :
    faceMeasure a b i c univ = ∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (b j - a j) := by
  have := faceFactor_isFiniteMeasure a b i c
  rw [faceMeasure, Measure.pi_univ, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, measure_univ, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp [Finset.ne_of_mem_erase hj, Real.volume_Ioo]

/-- The face measure is carried by the open face: `xᵢ = c` and `xⱼ ∈ (aⱼ, bⱼ)` for `j ≠ i`. -/
theorem faceMeasure_ae_mem (i : Fin N) (c : ℝ) :
    ∀ᵐ x ∂faceMeasure a b i c, x i = c ∧ ∀ j, j ≠ i → x j ∈ Ioo (a j) (b j) := by
  have := faceFactor_isFiniteMeasure a b i c
  have hj : ∀ j : Fin N, ∀ᵐ x ∂faceMeasure a b i c,
      (j = i → x j = c) ∧ (j ≠ i → x j ∈ Ioo (a j) (b j)) := by
    intro j
    have hj' : ∀ᵐ y ∂(if j = i then Measure.dirac c else volume.restrict (Ioo (a j) (b j)) :
        Measure ℝ), (j = i → y = c) ∧ (j ≠ i → y ∈ Ioo (a j) (b j)) := by
      by_cases h : j = i
      · subst h
        rw [if_pos (rfl : j = j)]
        have h0 : ∀ᵐ y ∂(Measure.dirac c : Measure ℝ), y = c :=
          ae_eq_dirac' (measurable_id : Measurable (id : ℝ → ℝ))
        filter_upwards [h0] with y hy
        exact ⟨fun _ => hy, fun h => (h rfl).elim⟩
      · simp only [h, ↓reduceIte, false_implies, true_and]
        exact (ae_restrict_mem measurableSet_Ioo).mono fun y hy _ => hy
    exact (Measure.tendsto_eval_ae_ae (μ := fun j => (if j = i then Measure.dirac c
      else volume.restrict (Ioo (a j) (b j)) : Measure ℝ)) (i := j)).eventually hj'
  have hall := ae_all_iff.2 hj
  filter_upwards [hall] with x hx
  exact ⟨(hx i).1 rfl, fun j hne => (hx j).2 hne⟩

/-- The face measure is carried by the closed box. -/
theorem faceMeasure_ae_mem_Icc (i : Fin N) {c : ℝ} (hc : c ∈ Icc (a i) (b i)) :
    ∀ᵐ x ∂faceMeasure a b i c, x ∈ Icc a b := by
  filter_upwards [faceMeasure_ae_mem a b i c] with x hx
  refine ⟨fun j => ?_, fun j => ?_⟩
  · by_cases h : j = i
    · subst h; rw [hx.1]; exact hc.1
    · exact (hx.2 j h).1.le
  · by_cases h : j = i
    · subst h; rw [hx.1]; exact hc.2
    · exact (hx.2 j h).2.le

/-- The surface measure is a finite measure. -/
instance isFiniteMeasure_surfaceMeasure : IsFiniteMeasure (surfaceMeasure a b) := by
  refine ⟨?_⟩
  simp only [surfaceMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_add,
    Pi.add_apply]
  exact ENNReal.sum_lt_top.2 fun i _ => ENNReal.add_lt_top.2
    ⟨measure_lt_top _ _, measure_lt_top _ _⟩

/-- The total mass of the surface measure: `2 Σᵢ ∏_{j ≠ i} (bⱼ - aⱼ)`. -/
theorem surfaceMeasure_univ :
    surfaceMeasure a b univ =
      ∑ i, (2 : ℝ≥0∞) * ∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (b j - a j) := by
  simp only [surfaceMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_add,
    Pi.add_apply, faceMeasure_univ]
  exact Finset.sum_congr rfl fun i _ => by rw [two_mul]

/-- The total surface area, as a real number, for a nondegenerate box. -/
theorem surfaceMeasure_univ_toReal (hab : a ≤ b) :
    (surfaceMeasure a b univ).toReal =
      2 * ∑ i, ∏ j ∈ Finset.univ.erase i, (b j - a j) := by
  rw [surfaceMeasure_univ, ENNReal.toReal_sum fun i _ =>
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_prod]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  exact Finset.prod_congr rfl fun j _ => ENNReal.toReal_ofReal (sub_nonneg.2 (hab j))

/-- The surface measure is carried by the closed box. -/
theorem surfaceMeasure_ae_mem_Icc (hab : a ≤ b) : ∀ᵐ x ∂surfaceMeasure a b, x ∈ Icc a b := by
  rw [ae_iff]
  simp only [surfaceMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_add,
    Pi.add_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 := faceMeasure_ae_mem_Icc a b i (c := a i) ⟨le_rfl, hab i⟩
  have h2 := faceMeasure_ae_mem_Icc a b i (c := b i) ⟨hab i, le_rfl⟩
  rw [ae_iff] at h1 h2
  rw [h1, h2, add_zero]

/-! ### The normal -/

theorem boxNormal_ae_upper (hab : ∀ i, a i < b i) (i : Fin N) :
    ∀ᵐ x ∂faceMeasure a b i (b i), ∀ k, boxNormal a b x k = if k = i then 1 else 0 := by
  filter_upwards [faceMeasure_ae_mem a b i (b i)] with x hx k
  by_cases h : k = i
  · subst h
    simp [boxNormal, hx.1, (hab k).ne']
  · have := hx.2 k h
    simp [boxNormal, h, this.1.ne', this.2.ne]

theorem boxNormal_ae_lower (hab : ∀ i, a i < b i) (i : Fin N) :
    ∀ᵐ x ∂faceMeasure a b i (a i), ∀ k, boxNormal a b x k = if k = i then -1 else 0 := by
  filter_upwards [faceMeasure_ae_mem a b i (a i)] with x hx k
  by_cases h : k = i
  · subst h
    simp [boxNormal, hx.1, (hab k).ne]
  · have := hx.2 k h
    simp [boxNormal, h, this.1.ne', this.2.ne]

/-- **The surface integral of a normal component is a signed sum of face integrals.** For a
nondegenerate box and a field `F` whose components are continuous on the closed box,
`∫_{∂Ω} F · ν dσ = Σᵢ (∫_{xᵢ = bᵢ} Fᵢ - ∫_{xᵢ = aᵢ} Fᵢ)`. -/
theorem integral_surfaceMeasure_normal (hab : ∀ i, a i < b i) {F : (Fin N → ℝ) → (Fin N → ℝ)}
    (hF : ∀ i, ContinuousOn (fun x => F x i) (Icc a b)) :
    ∫ x, ∑ k, F x k * boxNormal a b x k ∂surfaceMeasure a b =
      ∑ i, ((∫ x, F x i ∂faceMeasure a b i (b i)) - ∫ x, F x i ∂faceMeasure a b i (a i)) := by
  have hle : a ≤ b := fun i => (hab i).le
  have hint : ∀ i c, c ∈ Icc (a i) (b i) → Integrable (fun x => F x i) (faceMeasure a b i c) :=
    fun i c hc => integrable_of_continuousOn_of_ae_mem isCompact_Icc
      (faceMeasure_ae_mem_Icc a b i hc) (hF i)
  have hup : ∀ i, ∫ x, ∑ k, F x k * boxNormal a b x k ∂faceMeasure a b i (b i) =
      ∫ x, F x i ∂faceMeasure a b i (b i) := fun i => by
    refine integral_congr_ae ?_
    filter_upwards [boxNormal_ae_upper a b hab i] with x hx
    simp [hx]
  have hlo : ∀ i, ∫ x, ∑ k, F x k * boxNormal a b x k ∂faceMeasure a b i (a i) =
      -∫ x, F x i ∂faceMeasure a b i (a i) := fun i => by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [boxNormal_ae_lower a b hab i] with x hx
    simp [hx]
  have hiup : ∀ i, Integrable (fun x => ∑ k, F x k * boxNormal a b x k)
      (faceMeasure a b i (b i)) := fun i => by
    refine (hint i (b i) ⟨hle i, le_rfl⟩).congr ?_
    filter_upwards [boxNormal_ae_upper a b hab i] with x hx
    simp [hx]
  have hilo : ∀ i, Integrable (fun x => ∑ k, F x k * boxNormal a b x k)
      (faceMeasure a b i (a i)) := fun i => by
    refine ((hint i (a i) ⟨le_rfl, hle i⟩).neg).congr ?_
    filter_upwards [boxNormal_ae_lower a b hab i] with x hx
    simp [hx]
  rw [surfaceMeasure, integral_finsetSum_measure fun i _ => (hilo i).add_measure (hiup i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add_measure (hilo i) (hiup i), hup, hlo]
  ring

/-! ### Face integrals as slice integrals -/

/-- **A face integral is the slice integral of the divergence theorem.** For `N = n + 1`, the
integral over the face `{xᵢ = c}` is the integral over the `n`-dimensional box of the other
coordinates, with the coordinate `c` inserted: this is the form of the face terms in
`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable` and in `box_gauss_green`. -/
theorem integral_faceMeasure {n : ℕ} (a b : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (c : ℝ)
    (f : (Fin (n + 1) → ℝ) → ℝ) :
    ∫ x, f x ∂faceMeasure a b i c =
      ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f (i.insertNth c y) := by
  have := faceFactor_isFiniteMeasure a b i c
  set μ : Fin (n + 1) → Measure ℝ :=
    fun j => if j = i then Measure.dirac c else volume.restrict (Ioo (a j) (b j)) with hμ
  have hmp := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => ℝ) μ i
  have h1 : ∫ x, f x ∂faceMeasure a b i c =
      ∫ z, f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm z)
        ∂((μ i).prod (Measure.pi fun j => μ (i.succAbove j))) := by
    rw [← hmp.integral_comp' (g := fun z => f
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm z))]
    simp [faceMeasure, hμ]
  rw [h1]
  have hi : μ i = Measure.dirac c := by simp [hμ]
  have hrest : (Measure.pi fun j => μ (i.succAbove j)) =
      volume.restrict (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := by
    have : (fun j => μ (i.succAbove j)) =
        fun j => (volume : Measure ℝ).restrict (Ioo (a (i.succAbove j)) (b (i.succAbove j))) := by
      funext j; simp [hμ, Fin.succAbove_ne]
    rw [this, ← Measure.restrict_pi_pi]
    have hae := boxOpen_ae_eq_Icc (a ∘ i.succAbove) (b ∘ i.succAbove)
    rw [volume_pi]
    exact Measure.restrict_congr_set hae
  rw [hi, hrest, Measure.dirac_prod,
    (measurableEmbedding_prodMk_left c).integral_map]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

end

end AnalysisBase.Domains
