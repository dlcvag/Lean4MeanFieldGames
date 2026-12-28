/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import NumericsBase.FiniteElements.P1Subspace

/-!
# The nodal interpolant on a periodic simplicial mesh

For a periodic simplicial mesh `T : Mesh d` (see `Mesh.lean`) and a function `φ` on `ℝ^d`:

* `Mesh.affineBasis T i`: the vertices of cell `i`, as an affine basis of `ℝ^d` (affine
  independence plus `d + 1` points);
* `Mesh.cellInterp T i φ`: the affine function with the values `φ (vertex i a)` at the vertices
  (barycentric coordinates), `Mesh.cellInterp_vertex`;
* `Mesh.cellInterp_eq_of_mem_inter`: **the gluing lemma**. If `φ` is integer-periodic and `y` lies
  in cell `i` and in the integer translate `shift m '' cell j`, the two affine interpolants agree
  at `y`. This is the paper's "well defined on overlaps", and its proof uses
  `Mesh.cell_inter_shift_cell_eq_convexHull`, i.e. the literal `conforming` field applied to both
  orders of the pair (`MeshGeometry.lean`);
* `Mesh.nodalInterp T φ`: the nodal interpolant, equal on each translated cell `tcell i k` to the
  interpolant of cell `i` composed with the translation (`Mesh.nodalInterp_eq_of_mem_tcell`);
* it is continuous (`Mesh.continuous_nodalInterp`; the translated cells are a locally finite
  closed cover), periodic, and belongs to `V¹`: `Mesh.isP1_nodalInterp`, with gradient the cellwise
  slope `Mesh.nodalGrad`;
* it takes the values `φ` at the (translated) vertices, is linear in `φ`, is bounded by `‖φ‖_∞`,
  and reproduces every `V¹` function.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open AnalysisBase.Domains
open AnalysisBase.Sobolev.Torus (W1p value)
open scoped ENNReal NNReal

namespace NumericsBase.FiniteElements

noncomputable section

variable {d : ℕ}

/-- The vertices of cell `i` form an affine basis of `ℝ^d` (affine independence of `d + 1`
points). -/
def Mesh.affineBasis (T : Mesh d) (i : Fin T.card) : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ) :=
  ⟨T.vertex i, T.affineIndependent i, by
    rw [(T.affineIndependent i).affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp⟩

@[simp] theorem Mesh.coe_affineBasis (T : Mesh d) (i : Fin T.card) :
    ⇑(T.affineBasis i) = T.vertex i := rfl

/-- The affine function with the prescribed values `φ (vertex i a)` at the vertices of cell `i`:
`x ↦ ∑ a, λ_a(x) φ (vertex i a)`, with `λ_a` the barycentric coordinates. -/
def Mesh.cellInterp (T : Mesh d) (i : Fin T.card) (φ : (Fin d → ℝ) → ℝ) :
    (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
  ∑ a, φ (T.vertex i a) • (T.affineBasis i).coord a

theorem affineMap_sum_apply {ι : Type*} (s : Finset ι) (f : ι → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (x : Fin d → ℝ) : (∑ a ∈ s, f a) x = ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
      show (f a + ∑ b ∈ s, f b) x = f a x + (∑ b ∈ s, f b) x from rfl, ih]

theorem Mesh.cellInterp_apply (T : Mesh d) (i : Fin T.card) (φ : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    T.cellInterp i φ x = ∑ a, (T.affineBasis i).coord a x * φ (T.vertex i a) := by
  simp [Mesh.cellInterp, affineMap_sum_apply, mul_comm]

/-- The interpolant of cell `i` takes the value `φ` at each vertex of cell `i`. -/
theorem Mesh.cellInterp_vertex (T : Mesh d) (i : Fin T.card) (φ : (Fin d → ℝ) → ℝ)
    (a : Fin (d + 1)) : T.cellInterp i φ (T.vertex i a) = φ (T.vertex i a) := by
  rw [Mesh.cellInterp_apply]
  simp only [← T.coe_affineBasis, AffineBasis.coord_apply]
  simp

/-- The barycentric coordinates are nonnegative on the cell. -/
theorem Mesh.coord_nonneg_of_mem_cell (T : Mesh d) {i : Fin T.card} {y : Fin d → ℝ}
    (hy : y ∈ T.cell i) (a : Fin (d + 1)) : 0 ≤ (T.affineBasis i).coord a y := by
  have h : y ∈ convexHull ℝ (Set.range (T.affineBasis i)) := hy
  rw [(T.affineBasis i).convexHull_eq_nonneg_coord] at h
  exact h a

theorem Mesh.sum_coord (T : Mesh d) (i : Fin T.card) (y : Fin d → ℝ) :
    ∑ a, (T.affineBasis i).coord a y = 1 :=
  (T.affineBasis i).sum_coord_apply_eq_one y

/-- On the cell, the interpolant is bounded by the largest nodal value. -/
theorem Mesh.abs_cellInterp_le (T : Mesh d) {i : Fin T.card} {φ : (Fin d → ℝ) → ℝ} {M : ℝ}
    (hφ : ∀ a, |φ (T.vertex i a)| ≤ M) {y : Fin d → ℝ} (hy : y ∈ T.cell i) :
    |T.cellInterp i φ y| ≤ M := by
  rw [Mesh.cellInterp_apply]
  calc |∑ a, (T.affineBasis i).coord a y * φ (T.vertex i a)|
      ≤ ∑ a, |(T.affineBasis i).coord a y * φ (T.vertex i a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, (T.affineBasis i).coord a y * M := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (T.coord_nonneg_of_mem_cell hy a)]
        exact mul_le_mul_of_nonneg_left (hφ a) (T.coord_nonneg_of_mem_cell hy a)
    _ = M := by rw [← Finset.sum_mul, T.sum_coord, one_mul]

/-! ### The gluing lemma -/

/-- **Well defined on overlaps.** Let `φ` be integer-periodic, `y` a point of the cell `i` that lies
in the integer translate `shift m '' T.cell j` of the cell `j`. Then the affine interpolant of cell
`i` at `y` equals the affine interpolant of cell `j` at `y - m`. The proof is the conformity of the
mesh: by `Mesh.cell_inter_shift_cell_eq_convexHull`, `y` is a convex combination of vertices
common to the two cells, where both interpolants take the value of `φ`. -/
theorem Mesh.cellInterp_eq_of_mem_inter (T : Mesh d) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun l => (k l : ℝ)) = φ x)
    (i j : Fin T.card) (m : Fin d → ℤ) {y : Fin d → ℝ} (hyi : y ∈ T.cell i)
    (hyj : y ∈ shift m '' T.cell j) :
    T.cellInterp i φ y = T.cellInterp j φ (y - fun l => (m l : ℝ)) := by
  have hy : y ∈ convexHull ℝ (Set.range (T.vertex i) ∩ shift m '' Set.range (T.vertex j)) := by
    rw [← T.cell_inter_shift_cell_eq_convexHull]
    exact ⟨hyi, hyj⟩
  let τ : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
    AffineMap.id ℝ _ + AffineMap.const ℝ _ (-(fun l => (m l : ℝ)))
  have hτ : ∀ z, τ z = z - fun l => (m l : ℝ) := fun z => by
    show z + -(fun l => (m l : ℝ)) = _
    rw [sub_eq_add_neg]
  let h : (Fin d → ℝ) →ᵃ[ℝ] ℝ := T.cellInterp i φ - (T.cellInterp j φ).comp τ
  have hh : ∀ z, h z = T.cellInterp i φ z - T.cellInterp j φ (z - fun l => (m l : ℝ)) :=
    fun z => by
      show T.cellInterp i φ z - T.cellInterp j φ (τ z) = _
      rw [hτ]
  have hconv : Convex ℝ (h ⁻¹' {0}) := (convex_singleton (0 : ℝ)).affine_preimage h
  have hW : Set.range (T.vertex i) ∩ shift m '' Set.range (T.vertex j) ⊆ h ⁻¹' {0} := by
    rintro w ⟨⟨a, rfl⟩, ⟨_, ⟨b, rfl⟩, hb⟩⟩
    have hb' : T.vertex j b + (fun l => (m l : ℝ)) = T.vertex i a := hb
    have h1 : T.vertex i a - (fun l => (m l : ℝ)) = T.vertex j b := by
      rw [← hb']; abel
    have h2 : φ (T.vertex i a) = φ (T.vertex j b) := by
      rw [← hb', hφ m]
    show h (T.vertex i a) = 0
    rw [hh, h1, Mesh.cellInterp_vertex, Mesh.cellInterp_vertex, h2, sub_self]
  have := convexHull_min hW hconv hy
  have hz : h y = 0 := this
  rw [hh] at hz
  exact sub_eq_zero.mp hz

/-! ### The nodal interpolant -/

theorem lattice_zero : (fun l : Fin d => (((0 : Fin d → ℤ) l : ℤ) : ℝ)) = 0 := by
  funext l
  simp

open Classical in
/-- A chart of the point `x`: a cell `i` and a lattice vector `k` with `x - k ∈ cell i`. It is
`(i, 0)` whenever `x` lies in a cell `i` itself, so that the gradient of the interpolant
(`Mesh.nodalGrad`) is the slope of the cell almost everywhere. -/
def Mesh.chart (T : Mesh d) (x : Fin d → ℝ) : Fin T.card × (Fin d → ℤ) :=
  if h : ∃ i, x ∈ T.cell i then (h.choose, 0)
  else ((T.exists_mem_tcell x).choose, (T.exists_mem_tcell x).choose_spec.choose)

theorem Mesh.mem_tcell_chart (T : Mesh d) (x : Fin d → ℝ) :
    x ∈ T.tcell (T.chart x).1 (T.chart x).2 := by
  unfold Mesh.chart
  split_ifs with h
  · show x - (fun l : Fin d => (((0 : Fin d → ℤ) l : ℤ) : ℝ)) ∈ T.cell _
    rw [lattice_zero, sub_zero]
    exact h.choose_spec
  · exact (T.exists_mem_tcell x).choose_spec.choose_spec

theorem Mesh.chart_of_mem_cell (T : Mesh d) {x : Fin d → ℝ} {i : Fin T.card} (hx : x ∈ T.cell i) :
    x ∈ T.cell (T.chart x).1 ∧ (T.chart x).2 = 0 := by
  have h : ∃ i, x ∈ T.cell i := ⟨i, hx⟩
  unfold Mesh.chart
  rw [dif_pos h]
  exact ⟨h.choose_spec, rfl⟩

/-- **The nodal interpolant** of `φ` on the mesh `T`: on the translated cell `tcell i k` it is
`x ↦ ∑ a, λ_a(x - k) φ (vertex i a)`, the affine function with the values of `φ` at the vertices,
composed with the translation. The choice of `(i, k)` is immaterial for periodic `φ`
(`Mesh.nodalInterp_eq_of_mem_tcell`). -/
def Mesh.nodalInterp (T : Mesh d) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  T.cellInterp (T.chart x).1 φ (x - fun l => ((T.chart x).2 l : ℝ))

/-- **Well defined.** For periodic `φ`, the nodal interpolant on any translated cell `tcell i k`
containing `x` is the interpolant of cell `i` at `x - k`. -/
theorem Mesh.nodalInterp_eq_of_mem_tcell (T : Mesh d) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun l => (k l : ℝ)) = φ x)
    {i : Fin T.card} {k : Fin d → ℤ} {x : Fin d → ℝ} (hx : x ∈ T.tcell i k) :
    T.nodalInterp φ x = T.cellInterp i φ (x - fun l => (k l : ℝ)) := by
  have hc := T.mem_tcell_chart x
  set i' := (T.chart x).1
  set k' := (T.chart x).2
  have hy : x - (fun l => (k' l : ℝ)) ∈ T.cell i' := hc
  have hx' : x - (fun l => (k l : ℝ)) ∈ T.cell i := hx
  have hyj : x - (fun l => (k' l : ℝ)) ∈ shift (k - k') '' T.cell i := by
    refine ⟨x - fun l => (k l : ℝ), hx', ?_⟩
    funext l
    simp [shift]
  have := T.cellInterp_eq_of_mem_inter hφ i' i (k - k') hy hyj
  unfold Mesh.nodalInterp
  rw [this]
  congr 1
  funext l
  simp

/-- On a cell, the nodal interpolant is the interpolant of that cell. -/
theorem Mesh.nodalInterp_eq_of_mem_cell (T : Mesh d) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun l => (k l : ℝ)) = φ x)
    {i : Fin T.card} {x : Fin d → ℝ} (hx : x ∈ T.cell i) :
    T.nodalInterp φ x = T.cellInterp i φ x := by
  have : x ∈ T.tcell i 0 := by
    show x - (fun l : Fin d => (((0 : Fin d → ℤ) l : ℤ) : ℝ)) ∈ T.cell i
    rw [lattice_zero, sub_zero]
    exact hx
  rw [T.nodalInterp_eq_of_mem_tcell hφ this, lattice_zero, sub_zero]

/-- The nodal interpolant takes the value `φ` at every vertex. -/
theorem Mesh.nodalInterp_vertex (T : Mesh d) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun l => (k l : ℝ)) = φ x)
    (i : Fin T.card) (a : Fin (d + 1)) :
    T.nodalInterp φ (T.vertex i a) = φ (T.vertex i a) := by
  have hmem : T.vertex i a ∈ T.cell i := subset_convexHull ℝ _ ⟨a, rfl⟩
  rw [T.nodalInterp_eq_of_mem_cell hφ hmem, Mesh.cellInterp_vertex]

/-- The nodal interpolant is periodic. -/
theorem Mesh.nodalInterp_periodic (T : Mesh d) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun l => (k l : ℝ)) = φ x)
    (k : Fin d → ℤ) (x : Fin d → ℝ) :
    T.nodalInterp φ (x + fun l => (k l : ℝ)) = T.nodalInterp φ x := by
  have hc := T.mem_tcell_chart x
  set i' := (T.chart x).1
  set k' := (T.chart x).2
  have h1 : x + (fun l => (k l : ℝ)) ∈ T.tcell i' (k' + k) := by
    have : x - (fun l => (k' l : ℝ)) ∈ T.cell i' := hc
    show x + (fun l => (k l : ℝ)) - (fun l => ((k' + k) l : ℝ)) ∈ T.cell i'
    convert this using 1
    funext l
    simp
  rw [T.nodalInterp_eq_of_mem_tcell hφ h1, T.nodalInterp_eq_of_mem_tcell hφ hc]
  congr 1
  funext l
  simp

/-- The nodal interpolant is continuous: it is continuous on each of the translated cells, which
form a locally finite closed cover of `ℝ^d`. -/
theorem Mesh.continuous_nodalInterp (T : Mesh d) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun l => (k l : ℝ)) = φ x) :
    Continuous (T.nodalInterp φ) := by
  have hlf : LocallyFinite (fun p : Fin T.card × (Fin d → ℤ) => T.tcell p.1 p.2) := by
    intro x₀
    exact ⟨Metric.ball x₀ 1, Metric.ball_mem_nhds _ one_pos, T.finite_tcell_meets x₀⟩
  refine hlf.continuous ?_ (fun p => T.isClosed_tcell p.1 p.2) (fun p => ?_)
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨i, k, hx⟩ := T.exists_mem_tcell x
    exact Set.mem_iUnion.2 ⟨(i, k), hx⟩
  · have hc : Continuous fun x : Fin d → ℝ =>
        T.cellInterp p.1 φ (x - fun l => ((p.2 l : ℤ) : ℝ)) :=
      (T.cellInterp p.1 φ).continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const)
    exact hc.continuousOn.congr fun x hx => T.nodalInterp_eq_of_mem_tcell hφ hx

/-! ### Slopes and membership in `V¹` -/

/-- The slope (gradient) of the affine interpolant of cell `i`. -/
def Mesh.cellSlope (T : Mesh d) (i : Fin T.card) (φ : (Fin d → ℝ) → ℝ) : Fin d → ℝ :=
  fun j => (T.cellInterp i φ).linear fun l => if j = l then 1 else 0

theorem Mesh.cellInterp_eq_dotProduct (T : Mesh d) (i : Fin T.card) (φ : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    T.cellInterp i φ x = dotProduct (T.cellSlope i φ) x + T.cellInterp i φ 0 := by
  have h := congrFun (T.cellInterp i φ).decomp x
  simp only [Pi.add_apply] at h
  rw [h, LinearMap.pi_apply_eq_sum_univ]
  simp [Mesh.cellSlope, dotProduct, mul_comm]

/-- The gradient of the nodal interpolant: the slope of the cell of the chart of `x`. It equals the
slope of cell `i` for almost every `x` of the cell `i` (`Mesh.isP1_nodalInterp`). -/
def Mesh.nodalGrad (T : Mesh d) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  T.cellSlope (T.chart x).1 φ

/-- **The nodal interpolant of a continuous periodic function is in `V¹`**: it is periodic,
continuous and affine on each cell, with slope the gradient `Mesh.nodalGrad`. (Only periodicity of
`φ` is used.) -/
theorem Mesh.isP1_nodalInterp (T : Mesh d) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun l => (k l : ℝ)) = φ x) :
    T.IsP1 (T.nodalInterp φ) (T.nodalGrad φ) where
  periodic := T.nodalInterp_periodic hφ
  continuous := T.continuous_nodalInterp hφ
  affine i := by
    refine ⟨T.cellSlope i φ, T.cellInterp i φ 0, fun x hx => ?_, ?_⟩
    · rw [T.nodalInterp_eq_of_mem_cell hφ hx, T.cellInterp_eq_dotProduct]
    · filter_upwards [T.ae_cube_exists_cell] with x hxc hx
      obtain ⟨i₀, -, hu⟩ := hxc
      have h1 := (T.chart_of_mem_cell hx).1
      have h2 : (T.chart x).1 = i := (hu _ h1).trans (hu _ hx).symm
      simp only [Mesh.nodalGrad, h2]

/-- The nodal interpolant is differentiable in the interior of each cell, with derivative the
slope. -/
theorem Mesh.hasFDerivAt_nodalInterp (T : Mesh d) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun l => (k l : ℝ)) = φ x)
    (i : Fin T.card) {x : Fin d → ℝ} (hx : x ∈ interior (T.cell i)) :
    HasFDerivAt (T.nodalInterp φ) (gradCLM (T.cellSlope i φ)) x := by
  have h : HasFDerivAt (fun y => dotProduct (T.cellSlope i φ) y + T.cellInterp i φ 0)
      (gradCLM (T.cellSlope i φ)) x := by
    have := (gradCLM (T.cellSlope i φ)).hasFDerivAt (x := x)
    simpa [gradCLM_apply] using this.add_const (T.cellInterp i φ 0)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy
  rw [T.nodalInterp_eq_of_mem_cell hφ hy, T.cellInterp_eq_dotProduct]

/-- The nodal interpolant is Lipschitz and is the value of an element of the torus Sobolev space
(these follow from `Mesh.isP1_nodalInterp` and `Mesh.IsP1.lipschitzWith`,
`Mesh.IsP1.exists_w1p`); the Lipschitz part is stated here. -/
theorem Mesh.nodalInterp_lipschitz (T : Mesh d) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun l => (k l : ℝ)) = φ x) :
    ∃ L : ℝ≥0, LipschitzWith L (T.nodalInterp φ) :=
  (T.isP1_nodalInterp hφ).lipschitzWith

/-! ### Linearity, bounds, reproduction -/

theorem Mesh.cellInterp_add (T : Mesh d) (i : Fin T.card) (φ ψ : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    T.cellInterp i (φ + ψ) x = T.cellInterp i φ x + T.cellInterp i ψ x := by
  simp only [Mesh.cellInterp_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem Mesh.cellInterp_smul (T : Mesh d) (i : Fin T.card) (c : ℝ) (φ : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : T.cellInterp i (c • φ) x = c * T.cellInterp i φ x := by
  simp only [Mesh.cellInterp_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The nodal interpolation operator is additive. -/
theorem Mesh.nodalInterp_add (T : Mesh d) (φ ψ : (Fin d → ℝ) → ℝ) :
    T.nodalInterp (φ + ψ) = T.nodalInterp φ + T.nodalInterp ψ := by
  funext x
  exact T.cellInterp_add _ _ _ _

/-- The nodal interpolation operator is homogeneous. -/
theorem Mesh.nodalInterp_smul (T : Mesh d) (c : ℝ) (φ : (Fin d → ℝ) → ℝ) :
    T.nodalInterp (c • φ) = c • T.nodalInterp φ := by
  funext x
  exact T.cellInterp_smul _ _ _ _

/-- The nodal interpolant of a periodic function bounded by `M` is bounded by `M`. -/
theorem Mesh.abs_nodalInterp_le (T : Mesh d) {φ : (Fin d → ℝ) → ℝ} {M : ℝ}
    (hφ : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun l => (k l : ℝ)) = φ x)
    (hM : ∀ x, |φ x| ≤ M) (x : Fin d → ℝ) : |T.nodalInterp φ x| ≤ M := by
  obtain ⟨i, k, hx⟩ := T.exists_mem_tcell x
  rw [T.nodalInterp_eq_of_mem_tcell hφ hx]
  exact T.abs_cellInterp_le (fun a => hM _) hx

/-- The affine interpolant reproduces a function that is affine on the cell: if `u y = a · y + b`
for `y` in cell `i`, then `cellInterp i u y = a · y + b` for every `y`. -/
theorem Mesh.cellInterp_eq_of_affine (T : Mesh d) (i : Fin T.card) {u : (Fin d → ℝ) → ℝ}
    {a : Fin d → ℝ} {b : ℝ} (hu : ∀ x ∈ T.cell i, u x = dotProduct a x + b) (y : Fin d → ℝ) :
    T.cellInterp i u y = dotProduct a y + b := by
  have hv : ∀ c, T.vertex i c ∈ T.cell i := fun c => subset_convexHull ℝ _ ⟨c, rfl⟩
  rw [Mesh.cellInterp_apply]
  simp only [hu _ (hv _), mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, T.sum_coord,
    one_mul]
  congr 1
  have hlin := (T.affineBasis i).linear_combination_coord_eq_self y
  conv_rhs => rw [← hlin]
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    T.coe_affineBasis]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The nodal interpolant reproduces `V¹`**: `I u = u` for every `u ∈ V¹`. In particular `I` is
idempotent on the range of `I`. -/
theorem Mesh.nodalInterp_eq_of_isP1 (T : Mesh d) {u : (Fin d → ℝ) → ℝ}
    {Du : (Fin d → ℝ) → (Fin d → ℝ)} (hu : T.IsP1 u Du) : T.nodalInterp u = u := by
  funext x
  obtain ⟨i, k, hx⟩ := T.exists_mem_tcell x
  rw [T.nodalInterp_eq_of_mem_tcell hu.periodic hx]
  obtain ⟨a, b, hab, -⟩ := hu.affine i
  rw [T.cellInterp_eq_of_affine i hab, ← hab _ hx]
  have := hu.periodic k (x - fun l => (k l : ℝ))
  simpa using this.symm

theorem Mesh.nodalInterp_idem (T : Mesh d) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun l => (k l : ℝ)) = φ x) :
    T.nodalInterp (T.nodalInterp φ) = T.nodalInterp φ :=
  T.nodalInterp_eq_of_isP1 (T.isP1_nodalInterp hφ)

/-- The nodal interpolant of a continuous periodic function is the value of an element of
`P1W1p`, the paper's `V¹` inside `W^{1,p}`. -/
theorem Mesh.nodalInterp_exists_mem_P1W1p (T : Mesh d) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun l => (k l : ℝ)) = φ x) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    ∃ U ∈ T.P1W1p p, value U =ᵐ[torusMeasure d] cubeToTorus (T.nodalInterp φ) ∧
      ∀ i, AnalysisBase.Sobolev.Torus.gradient i U =ᵐ[torusMeasure d]
        cubeToTorus (fun x => T.nodalGrad φ x i) :=
  (T.isP1_nodalInterp hφ).exists_mem_P1W1p (p := p)

end

end NumericsBase.FiniteElements
