/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import NumericsBase.FiniteElements.MeshGeometry

/-!
# Nested periodic meshes and piecewise-constant functions

For periodic simplicial meshes `T : Mesh d` of the unit cube (see `Mesh.lean`):

1. `Mesh.IsRefinedBy T T'`: each cell of `T` is a union of cells of `T'` (the paper's nestedness
   condition).
2. Every cell of `T'` lies in exactly one cell of `T` (`Mesh.IsRefinedBy.existsUnique_subset`).
3. `Mesh.IsP0 T m`: `m` is constant on each cell, up to a null set of the cube (the paper's space
   `V⁰`), `Mesh.IsP0Nonneg` and `Mesh.IsP1` (the paper's `V⁰₊` and `V¹`). These are field-by-field
   the standard periodic simplicial mesh definitions.
4. `V⁰` and `V¹` increase under refinement.
5. `V⁰` is a linear space, closed under products, its functions are a.e. bounded and in every
   `L^p`, and the classes with a `V⁰` representative form a finite-dimensional, hence closed,
   submodule `Mesh.P0Lp` of `L^p` of the cube.

The cube measure is `volume.restrict [0, 1)^d`, as in the challenge; it equals the restriction to
`[0, 1]^d` (`volume_restrict_unitCube_Ico_eq_Icc`).
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace NumericsBase.FiniteElements

noncomputable section

/-- Lebesgue measure on the half-open unit cube `[0, 1)^d`, the measure of all integrals of the
paper. -/
abbrev cubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1)

theorem cubeMeasure_eq_Icc (d : ℕ) :
    cubeMeasure d = volume.restrict (Set.Icc (0 : Fin d → ℝ) 1) :=
  volume_restrict_unitCube_Ico_eq_Icc d

theorem cubeMeasure_univ (d : ℕ) : cubeMeasure d Set.univ = 1 := by
  rw [cubeMeasure_eq_Icc, Measure.restrict_apply_univ, Real.volume_Icc_pi]
  simp

instance (d : ℕ) : IsProbabilityMeasure (cubeMeasure d) := ⟨cubeMeasure_univ d⟩

/-- `T'` refines `T`: each cell of `T` is a union of cells of `T'`. This is the `nested` field of
the challenge's `MeshSequenceHypothesis`, for `T = T k` and `T' = T (k + 1)`. -/
def Mesh.IsRefinedBy {d : ℕ} (T T' : Mesh d) : Prop :=
  ∀ i : Fin T.card, ∃ S : Set (Fin T'.card), T.cell i = ⋃ j ∈ S, T'.cell j

/-- `m ∈ V⁰`: constant on each cell, up to a null set. No value is prescribed on the faces of the
cells. Same as the challenge's `Mesh.IsP0`. -/
def Mesh.IsP0 {d : ℕ} (T : Mesh d) (m : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ i, ∃ c : ℝ, ∀ᵐ x ∂cubeMeasure d, x ∈ T.cell i → m x = c

/-- `m ∈ V⁰₊`: in `V⁰` and nonnegative almost everywhere. Same as the challenge's
`Mesh.IsP0Nonneg`. -/
def Mesh.IsP0Nonneg {d : ℕ} (T : Mesh d) (m : (Fin d → ℝ) → ℝ) : Prop :=
  T.IsP0 m ∧ ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x

/-- `u ∈ V¹` with gradient `Du`: `u` is periodic and continuous on `ℝ^d` and affine on each cell,
and `Du` is the slope on each cell, almost everywhere. Same as the challenge's `Mesh.IsP1`. -/
structure Mesh.IsP1 {d : ℕ} (T : Mesh d) (u : (Fin d → ℝ) → ℝ)
    (Du : (Fin d → ℝ) → (Fin d → ℝ)) : Prop where
  periodic : ∀ k : Fin d → ℤ, ∀ x, u (x + fun i => (k i : ℝ)) = u x
  continuous : Continuous u
  affine : ∀ i, ∃ (a : Fin d → ℝ) (b : ℝ), (∀ x ∈ T.cell i, u x = dotProduct a x + b) ∧
    ∀ᵐ x ∂cubeMeasure d, x ∈ T.cell i → Du x = a

/-! ### Cells and interiors -/

theorem Mesh.cell_subset_Icc {d : ℕ} (T : Mesh d) (i : Fin T.card) :
    T.cell i ⊆ Set.Icc (0 : Fin d → ℝ) 1 := by
  rw [← T.cover]
  exact Set.subset_iUnion (fun j => simplexHull (T.vertex j)) i

/-- A point of a cell that is an interior point of a cell lies in the same cell. -/
theorem Mesh.eq_of_mem_cell_of_mem_interior {d : ℕ} (T : Mesh d) {i j : Fin T.card}
    {x : Fin d → ℝ} (hi : x ∈ T.cell i) (hj : x ∈ interior (T.cell j)) : i = j := by
  by_contra h
  have hx : x ∈ closure (interior (T.cell i)) := by
    rw [(T.convex_cell i).closure_interior_eq_closure_of_nonempty_interior
      (T.interior_cell_nonempty i), (T.isCompact_cell i).isClosed.closure_eq]
    exact hi
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hx _ isOpen_interior hj
  exact Set.disjoint_left.mp (T.interior_disjoint i j h) hy2 hy1

/-- Almost every point of the cube lies in the interior of a cell, and in no other cell. -/
theorem Mesh.ae_cube_exists_cell {d : ℕ} (T : Mesh d) :
    ∀ᵐ x ∂cubeMeasure d, ∃ i, x ∈ interior (T.cell i) ∧ ∀ j, x ∈ T.cell j → j = i := by
  rw [cubeMeasure_eq_Icc]
  filter_upwards [T.ae_existsUnique_mem_interior_cell] with x ⟨i, hi, _⟩
  exact ⟨i, hi, fun j hj => T.eq_of_mem_cell_of_mem_interior hj hi⟩

/-! ### Nestedness -/

theorem Mesh.IsRefinedBy.refl {d : ℕ} (T : Mesh d) : T.IsRefinedBy T :=
  fun i => ⟨{i}, by simp⟩

theorem Mesh.IsRefinedBy.trans {d : ℕ} {T₁ T₂ T₃ : Mesh d} (h₁ : T₁.IsRefinedBy T₂)
    (h₂ : T₂.IsRefinedBy T₃) : T₁.IsRefinedBy T₃ := by
  intro i
  obtain ⟨S, hS⟩ := h₁ i
  choose S' hS' using h₂
  refine ⟨⋃ j ∈ S, S' j, ?_⟩
  rw [hS]
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨j, hj, hx⟩
    rw [hS' j] at hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨l, hl, hxl⟩ := hx
    exact ⟨l, ⟨j, hj, hl⟩, hxl⟩
  · rintro ⟨l, ⟨j, hj, hl⟩, hxl⟩
    refine ⟨j, hj, ?_⟩
    rw [hS' j]
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨l, hl, hxl⟩

/-- Each cell of the finer mesh lies in exactly one cell of the coarser mesh. -/
theorem Mesh.IsRefinedBy.existsUnique_subset {d : ℕ} {T T' : Mesh d} (h : T.IsRefinedBy T')
    (j : Fin T'.card) : ∃! i : Fin T.card, T'.cell j ⊆ T.cell i := by
  obtain ⟨x, hx⟩ := T'.interior_cell_nonempty j
  have hxcube : x ∈ Set.Icc (0 : Fin d → ℝ) 1 := T'.cell_subset_Icc j (interior_subset hx)
  have hxU : x ∈ ⋃ i : Fin T.card, T.cell i := by
    simpa only [Mesh.cell, T.cover] using hxcube
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxU
  obtain ⟨S, hS⟩ := h i
  have hxi' := hxi
  rw [hS] at hxi'
  simp only [Set.mem_iUnion, exists_prop] at hxi'
  obtain ⟨l, hl, hxl⟩ := hxi'
  have hlj : l = j := T'.eq_of_mem_cell_of_mem_interior hxl hx
  subst hlj
  refine ⟨i, ?_, ?_⟩
  · show T'.cell l ⊆ T.cell i
    rw [hS]
    exact Set.subset_biUnion_of_mem (u := fun j => T'.cell j) hl
  · intro i' hi'
    exact (T.eq_of_mem_cell_of_mem_interior hxi (interior_mono hi' hx)).symm

/-- Each cell of `T` is the union of the cells of `T'` contained in it. -/
theorem Mesh.IsRefinedBy.cell_eq_iUnion {d : ℕ} {T T' : Mesh d} (h : T.IsRefinedBy T')
    (i : Fin T.card) : T.cell i = ⋃ j ∈ {j | T'.cell j ⊆ T.cell i}, T'.cell j := by
  obtain ⟨S, hS⟩ := h i
  apply Set.Subset.antisymm
  · intro x hx
    have hx' := hx
    rw [hS] at hx'
    simp only [Set.mem_iUnion, exists_prop] at hx' ⊢
    obtain ⟨j, hj, hxj⟩ := hx'
    refine ⟨j, ?_, hxj⟩
    rw [hS]
    exact Set.subset_biUnion_of_mem (u := fun j => T'.cell j) hj
  · exact Set.iUnion₂_subset fun j hj => hj

/-! ### Piecewise constants -/

theorem Mesh.IsP0.congr {d : ℕ} {T : Mesh d} {m m' : (Fin d → ℝ) → ℝ} (hm : T.IsP0 m)
    (h : m =ᵐ[cubeMeasure d] m') : T.IsP0 m' := by
  intro i
  obtain ⟨c, hc⟩ := hm i
  exact ⟨c, by filter_upwards [hc, h] with x hx hxm hxc using by rw [← hxm, hx hxc]⟩

theorem Mesh.isP0_const {d : ℕ} (T : Mesh d) (c : ℝ) : T.IsP0 fun _ => c :=
  fun _ => ⟨c, Filter.Eventually.of_forall fun _ _ => rfl⟩

theorem Mesh.IsP0.add {d : ℕ} {T : Mesh d} {m m' : (Fin d → ℝ) → ℝ} (hm : T.IsP0 m)
    (hm' : T.IsP0 m') : T.IsP0 (m + m') := by
  intro i
  obtain ⟨c, hc⟩ := hm i
  obtain ⟨c', hc'⟩ := hm' i
  exact ⟨c + c', by filter_upwards [hc, hc'] with x h1 h2 hx using by simp [h1 hx, h2 hx]⟩

theorem Mesh.IsP0.smul {d : ℕ} {T : Mesh d} {m : (Fin d → ℝ) → ℝ} (hm : T.IsP0 m) (a : ℝ) :
    T.IsP0 (a • m) := by
  intro i
  obtain ⟨c, hc⟩ := hm i
  exact ⟨a • c, by filter_upwards [hc] with x h1 hx using by simp [h1 hx]⟩

theorem Mesh.IsP0.neg {d : ℕ} {T : Mesh d} {m : (Fin d → ℝ) → ℝ} (hm : T.IsP0 m) :
    T.IsP0 (-m) := by
  simpa using hm.smul (-1)

theorem Mesh.IsP0.sub {d : ℕ} {T : Mesh d} {m m' : (Fin d → ℝ) → ℝ} (hm : T.IsP0 m)
    (hm' : T.IsP0 m') : T.IsP0 (m - m') := by
  simpa [sub_eq_add_neg] using hm.add hm'.neg

/-- Products of piecewise constants are piecewise constant. -/
theorem Mesh.IsP0.mul {d : ℕ} {T : Mesh d} {m m' : (Fin d → ℝ) → ℝ} (hm : T.IsP0 m)
    (hm' : T.IsP0 m') : T.IsP0 (m * m') := by
  intro i
  obtain ⟨c, hc⟩ := hm i
  obtain ⟨c', hc'⟩ := hm' i
  exact ⟨c * c', by filter_upwards [hc, hc'] with x h1 h2 hx using by simp [h1 hx, h2 hx]⟩

/-- A `V⁰` function agrees almost everywhere with the sum `∑ cᵢ 1_{Kᵢ}`, and conversely. -/
theorem Mesh.isP0_iff {d : ℕ} (T : Mesh d) (m : (Fin d → ℝ) → ℝ) :
    T.IsP0 m ↔ ∃ c : Fin T.card → ℝ, ∀ᵐ x ∂cubeMeasure d,
      m x = ∑ i, (T.cell i).indicator (fun _ => c i) x := by
  constructor
  · intro hm
    choose c hc using hm
    refine ⟨c, ?_⟩
    filter_upwards [T.ae_cube_exists_cell, ae_all_iff.2 hc] with x ⟨i, hi, hu⟩ hx
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem (interior_subset hi), hx i (interior_subset hi)]
    · intro j _ hj
      exact Set.indicator_of_notMem (fun hjx => hj (hu j hjx)) _
    · simp
  · rintro ⟨c, hc⟩ i
    refine ⟨c i, ?_⟩
    filter_upwards [T.ae_cube_exists_cell, hc] with x ⟨k, hk, hu⟩ hx hxi
    have hik : i = k := hu i hxi
    subst hik
    rw [hx, Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hxi]
    · intro j _ hj
      exact Set.indicator_of_notMem (fun hjx => hj (hu j hjx)) _
    · simp

theorem Mesh.IsP0.aestronglyMeasurable {d : ℕ} {T : Mesh d} {m : (Fin d → ℝ) → ℝ}
    (hm : T.IsP0 m) : AEStronglyMeasurable m (cubeMeasure d) := by
  obtain ⟨c, hc⟩ := (T.isP0_iff m).1 hm
  have hs : AEStronglyMeasurable (fun x => ∑ i, (T.cell i).indicator (fun _ => c i) x)
      (cubeMeasure d) := by
    exact (Finset.measurable_sum _ fun i _ =>
      measurable_const.indicator (T.measurableSet_cell i)).aestronglyMeasurable
  exact hs.congr (show m =ᵐ[cubeMeasure d] _ from hc).symm

/-- A `V⁰` function is bounded almost everywhere. -/
theorem Mesh.IsP0.ae_bound {d : ℕ} {T : Mesh d} {m : (Fin d → ℝ) → ℝ} (hm : T.IsP0 m) :
    ∃ C : ℝ, ∀ᵐ x ∂cubeMeasure d, ‖m x‖ ≤ C := by
  choose c hc using hm
  refine ⟨∑ i, |c i|, ?_⟩
  filter_upwards [T.ae_cube_exists_cell, ae_all_iff.2 hc] with x ⟨i, hi, _⟩ hx
  rw [hx i (interior_subset hi), Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- A `V⁰` function is in `L^p` of the cube for every `p`. -/
theorem Mesh.IsP0.memLp {d : ℕ} {T : Mesh d} {m : (Fin d → ℝ) → ℝ} (hm : T.IsP0 m)
    (p : ℝ≥0∞) : MemLp m p (cubeMeasure d) := by
  obtain ⟨C, hC⟩ := hm.ae_bound
  exact (MemLp.of_bound hm.aestronglyMeasurable C hC).mono_exponent le_top

theorem Mesh.IsP0.mono {d : ℕ} {T T' : Mesh d} (h : T.IsRefinedBy T') {m : (Fin d → ℝ) → ℝ}
    (hm : T.IsP0 m) : T'.IsP0 m := by
  intro j
  obtain ⟨i, hi, _⟩ := (h.existsUnique_subset j)
  obtain ⟨c, hc⟩ := hm i
  exact ⟨c, by filter_upwards [hc] with x hx hxj using hx (hi hxj)⟩

theorem Mesh.IsP0Nonneg.mono {d : ℕ} {T T' : Mesh d} (h : T.IsRefinedBy T')
    {m : (Fin d → ℝ) → ℝ} (hm : T.IsP0Nonneg m) : T'.IsP0Nonneg m :=
  ⟨hm.1.mono h, hm.2⟩

theorem Mesh.IsP1.mono {d : ℕ} {T T' : Mesh d} (h : T.IsRefinedBy T') {u : (Fin d → ℝ) → ℝ}
    {Du : (Fin d → ℝ) → (Fin d → ℝ)} (hu : T.IsP1 u Du) : T'.IsP1 u Du := by
  refine ⟨hu.periodic, hu.continuous, fun j => ?_⟩
  obtain ⟨i, hi, _⟩ := (h.existsUnique_subset j)
  obtain ⟨a, b, hab, hDu⟩ := hu.affine i
  exact ⟨a, b, fun x hx => hab x (hi hx), by
    filter_upwards [hDu] with x hx hxj using hx (hi hxj)⟩

/-! ### `V⁰` inside `L^p` -/

section Lp

variable {d : ℕ} (T : Mesh d) (p : ℝ≥0∞)

/-- The classes in `L^p` of the cube that have a `V⁰` representative (equivalently, all of whose
representatives are in `V⁰`). -/
def Mesh.P0Lp : Submodule ℝ (Lp ℝ p (cubeMeasure d)) where
  carrier := {f | T.IsP0 f}
  add_mem' := fun {f g} hf hg => (hf.add hg).congr (Lp.coeFn_add f g).symm
  zero_mem' := (T.isP0_const 0).congr (Lp.coeFn_zero ℝ p (cubeMeasure d)).symm
  smul_mem' := fun a f hf => (hf.smul a).congr (Lp.coeFn_smul a f).symm

theorem Mesh.mem_P0Lp {f : Lp ℝ p (cubeMeasure d)} : f ∈ T.P0Lp p ↔ T.IsP0 f := Iff.rfl

theorem Mesh.P0Lp_mono {T T' : Mesh d} (h : T.IsRefinedBy T') : T.P0Lp p ≤ T'.P0Lp p :=
  fun _ hf => Mesh.IsP0.mono h hf

private theorem coeFn_finset_sum_ae {ι : Type*} (s : Finset ι) (g : ι → Lp ℝ p (cubeMeasure d)) :
    ⇑(∑ i ∈ s, g i) =ᵐ[cubeMeasure d] fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ p (cubeMeasure d)] with x hx
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- The indicator class of the `i`-th cell. -/
private def cellIndicatorLp (i : Fin T.card) : Lp ℝ p (cubeMeasure d) :=
  indicatorConstLp p (T.measurableSet_cell i)
    (ne_top_of_le_ne_top (T.volume_cell_lt_top i).ne (Measure.restrict_apply_le _ _))
    (1 : ℝ)

private theorem P0Lp_eq_span :
    T.P0Lp p = Submodule.span ℝ (Set.range (cellIndicatorLp T p)) := by
  apply le_antisymm
  · intro f hf
    obtain ⟨c, hc⟩ := (T.isP0_iff f).1 hf
    have : f = ∑ i, c i • cellIndicatorLp T p i := by
      apply Lp.ext
      have h1 := coeFn_finset_sum_ae p Finset.univ (fun i => c i • cellIndicatorLp T p i)
      have h2 : ∀ i, ⇑(c i • cellIndicatorLp T p i) =ᵐ[cubeMeasure d]
          fun x => (T.cell i).indicator (fun _ => c i) x := by
        intro i
        filter_upwards [Lp.coeFn_smul (c i) (cellIndicatorLp T p i),
          indicatorConstLp_coeFn (p := p) (hs := T.measurableSet_cell i)
            (hμs := ne_top_of_le_ne_top (T.volume_cell_lt_top i).ne
              (Measure.restrict_apply_le _ _)) (c := (1 : ℝ))] with x hx1 hx2
        rw [hx1, Pi.smul_apply, show cellIndicatorLp T p i x = _ from hx2]
        by_cases hxi : x ∈ T.cell i <;> simp [hxi]
      filter_upwards [hc, h1, ae_all_iff.2 h2] with x hx hy hz
      rw [hx, hy]
      exact Finset.sum_congr rfl fun i _ => (hz i).symm
    rw [this]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine (T.isP0_iff _).2 ⟨fun j => if j = i then 1 else 0, ?_⟩
    filter_upwards [indicatorConstLp_coeFn (p := p) (hs := T.measurableSet_cell i)
            (hμs := ne_top_of_le_ne_top (T.volume_cell_lt_top i).ne
              (Measure.restrict_apply_le _ _)) (c := (1 : ℝ))] with x hx
    rw [show cellIndicatorLp T p i x = _ from hx, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

variable [Fact (1 ≤ p)]

instance : FiniteDimensional ℝ (T.P0Lp p) := by
  rw [P0Lp_eq_span]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- The space of piecewise constants is a closed subspace of `L^p` of the cube, `1 ≤ p ≤ ∞`. -/
theorem Mesh.isClosed_P0Lp : IsClosed (T.P0Lp p : Set (Lp ℝ p (cubeMeasure d))) :=
  Submodule.closed_of_finiteDimensional _

end Lp

end

end NumericsBase.FiniteElements
