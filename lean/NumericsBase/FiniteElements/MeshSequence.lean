/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import NumericsBase.FiniteElements.KuhnFace
import NumericsBase.FiniteElements.MeshNestedP0

/-!
# A mesh sequence on the unit cube in every dimension

The Kuhn-Freudenthal triangulation of the dyadic grids of `[0, 1]^d` (plan item I13). For `k : ℕ`
and `N = 2 ^ k`, `kuhnMesh d k : Mesh d` has the simplices `N⁻¹ • kuhnSimplex c σ`, indexed by a
grid cell `c : Fin d → Fin N` and a permutation `σ` of the coordinates; the vertices are
`v₀ = c / N`, `v_{j+1} = v_j + N⁻¹ e_{σ j}`.

Main results:

* `kuhnMesh`: the mesh, with every field of `Mesh` proved (in particular the literal `conforming`
  field including integer translates);
* `kuhnMesh_isRefinedBy`: nestedness (`(kuhnMesh d (k + 1)).IsRefinedBy`);
* `kuhnMesh_isShapeRegular`: uniform shape regularity with the constant `2 (d + 1) ^ 2`;
* `kuhnMesh_size_le`, `kuhnMesh_size_tendsto`: the mesh size is at most `d / 2 ^ k`;
* `exists_meshSequence`: the three hypotheses of the paper's `MeshSequenceHypothesis`.
-/

set_option autoImplicit false

open Filter Topology
open scoped Pointwise

namespace NumericsBase.FiniteElements

noncomputable section

variable {d : ℕ}

/-! ### Scaled simplices -/

/-- The index of a Kuhn simplex of the grid with `N` cells per direction: a grid cell and a
permutation of the coordinates. -/
abbrev KuhnIndex (d N : ℕ) := (Fin d → Fin N) × Equiv.Perm (Fin d)

/-- The lattice point of a grid cell. -/
def kuhnLatt {N : ℕ} (c : Fin d → Fin N) : Fin d → ℤ := fun i => ((c i : ℕ) : ℤ)

/-- The vertices of the simplex of `a` in the grid of spacing `1 / N`. -/
def kuhnMeshVertex (N : ℕ) (a : KuhnIndex d N) (j : Fin (d + 1)) : Fin d → ℝ :=
  ((N : ℝ)⁻¹) • kuhnVertex (kuhnLatt a.1) a.2 j

/-- The simplex of `a` in the grid of spacing `1 / N`. -/
def kuhnCell (N : ℕ) (a : KuhnIndex d N) : Set (Fin d → ℝ) :=
  ((N : ℝ)⁻¹) • kuhnSimplex (kuhnLatt a.1) a.2

theorem simplexHull_kuhnMeshVertex (N : ℕ) (a : KuhnIndex d N) :
    simplexHull (kuhnMeshVertex N a) = kuhnCell N a := by
  have h : Set.range (kuhnMeshVertex N a) =
      ((N : ℝ)⁻¹) • Set.range (kuhnVertex (kuhnLatt a.1) a.2) := by
    rw [← Set.image_smul, ← Set.range_comp]
    rfl
  rw [simplexHull, h, convexHull_smul]
  rfl

theorem mem_kuhnCell {N : ℕ} (hN : 0 < N) {a : KuhnIndex d N} {x : Fin d → ℝ} :
    x ∈ kuhnCell N a ↔ (N : ℝ) • x ∈ kuhnChamber (kuhnLatt a.1) a.2 := by
  have hne : ((N : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
  rw [kuhnCell, Set.mem_smul_set_iff_inv_smul_mem₀ hne, inv_inv, kuhnSimplex_eq_chamber]

theorem frontier_smul_set {r : ℝ} (hr : r ≠ 0) (A : Set (Fin d → ℝ)) :
    frontier (r • A) = r • frontier A := by
  have h := (Homeomorph.smulOfNeZero r hr).image_frontier A
  rw [← Set.image_smul, ← Set.image_smul]
  exact h.symm

theorem kuhnLatt_lt {N : ℕ} (c : Fin d → Fin N) (i : Fin d) :
    0 ≤ kuhnLatt c i ∧ kuhnLatt c i + 1 ≤ N := by
  have := (c i).2
  simp only [kuhnLatt]
  constructor <;> omega

theorem kuhnLatt_injective {N : ℕ} : Function.Injective (kuhnLatt (d := d) (N := N)) := by
  intro c c' h
  funext i
  have := congrFun h i
  simp only [kuhnLatt] at this
  exact Fin.ext (by exact_mod_cast this)

/-- Translating a Kuhn simplex by an integer vector. -/
theorem kuhnChamber_add_int (c n : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) (z : Fin d → ℝ) :
    z ∈ kuhnChamber (c + n) σ ↔ z - (fun i => (n i : ℝ)) ∈ kuhnChamber c σ := by
  have e : ∀ i, z i - ((c + n) i : ℝ) = (z - fun i => (n i : ℝ)) i - c i := by
    intro i; simp only [Pi.add_apply, Pi.sub_apply, Int.cast_add]; ring
  simp only [kuhnChamber, Set.mem_setOf_eq, e]

theorem shift_image_kuhnCell {N : ℕ} (hN : 0 < N) (a : KuhnIndex d N) (m : Fin d → ℤ) :
    shift m '' kuhnCell N a =
      ((N : ℝ)⁻¹) • kuhnSimplex (kuhnLatt a.1 + fun l => (N : ℤ) * m l) a.2 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  ext x
  rw [Set.mem_image, kuhnSimplex_eq_chamber,
    Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hNr.ne'), inv_inv, kuhnChamber_add_int]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_kuhnCell hN] at hy
    convert hy using 1
    funext i
    simp [shift]
  · intro hx
    refine ⟨x - fun i => (m i : ℝ), ?_, by simp [shift]⟩
    rw [mem_kuhnCell hN]
    convert hx using 1
    funext i
    simp
    ring

/-! ### The mesh -/

/-- The index equivalence: the cells of `kuhnMesh d k` are numbered by `Fin (card)`. -/
def kuhnEquiv (d k : ℕ) : Fin (Fintype.card (KuhnIndex d (2 ^ k))) ≃ KuhnIndex d (2 ^ k) :=
  (Fintype.equivFin _).symm

theorem kuhnCell_subset_Icc {N : ℕ} (hN : 0 < N) (a : KuhnIndex d N) :
    kuhnCell N a ⊆ Set.Icc (0 : Fin d → ℝ) 1 := by
  intro x hx
  rw [mem_kuhnCell hN] at hx
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h1 := (hx.1 i).1
    obtain ⟨h2, h3⟩ := kuhnLatt_lt a.1 i
    have h2' : (0 : ℝ) ≤ (kuhnLatt a.1 i : ℝ) := by exact_mod_cast h2
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    show 0 ≤ x i
    by_contra hneg
    push Not at hneg
    nlinarith
  · have h1 := (hx.1 i).2
    obtain ⟨h2, h3⟩ := kuhnLatt_lt a.1 i
    have h3' : (kuhnLatt a.1 i : ℝ) + 1 ≤ N := by exact_mod_cast h3
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    show x i ≤ 1
    by_contra hneg
    push Not at hneg
    nlinarith

theorem exists_int_cell {N : ℕ} (hN : 0 < N) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ N) :
    ∃ c : Fin N, 0 ≤ x - c ∧ x - c ≤ 1 := by
  by_cases hx : x < N
  · refine ⟨⟨⌊x⌋₊, by rw [Nat.floor_lt h0]; exact hx⟩, ?_, ?_⟩
    · simpa using Nat.floor_le h0
    · have := Nat.lt_floor_add_one x
      simp only
      linarith
  · have hxN : x = N := le_antisymm h1 (not_lt.1 hx)
    refine ⟨⟨N - 1, by omega⟩, ?_, ?_⟩
    · simp only
      rw [Nat.cast_sub hN]; push_cast; linarith
    · simp only
      rw [Nat.cast_sub hN]; push_cast; linarith

theorem Icc_subset_iUnion_kuhnCell {N : ℕ} (hN : 0 < N) :
    Set.Icc (0 : Fin d → ℝ) 1 ⊆ ⋃ a : KuhnIndex d N, kuhnCell N a := by
  intro x hx
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : ∀ i, ∃ c : Fin N, 0 ≤ (N : ℝ) * x i - c ∧ (N : ℝ) * x i - c ≤ 1 := fun i =>
    exists_int_cell hN
      (by have h1 : (0 : ℝ) ≤ x i := hx.1 i; positivity)
      (by have h2 : x i ≤ 1 := hx.2 i; nlinarith)
  choose c hc using hc
  set σ : Equiv.Perm (Fin d) := Tuple.sort (fun i => -((N : ℝ) * x i - (kuhnLatt c i : ℝ)))
    with hσ
  refine Set.mem_iUnion.2 ⟨(c, σ), ?_⟩
  rw [mem_kuhnCell hN]
  refine ⟨fun i => by simpa [kuhnLatt] using hc i, fun i i' h => ?_⟩
  have := Tuple.monotone_sort (fun i => -((N : ℝ) * x i - (kuhnLatt c i : ℝ))) h
  simp only [Function.comp, Equiv.apply_symm_apply] at this
  simp only [Pi.smul_apply, smul_eq_mul]
  have hσ' : (σ (σ.symm i)) = i := by simp
  have hσ'' : (σ (σ.symm i')) = i' := by simp
  rw [← hσ] at this
  simp only [hσ', hσ''] at this
  linarith

theorem kuhnLatt_eq_add {N : ℕ} (hN : 0 < N) (c c' : Fin d → Fin N) (m : Fin d → ℤ)
    (h : kuhnLatt c = kuhnLatt c' + fun l => (N : ℤ) * m l) : m = 0 ∧ c = c' := by
  have hm : m = 0 := by
    funext l
    have h1 := congrFun h l
    obtain ⟨h2, h3⟩ := kuhnLatt_lt c l
    obtain ⟨h4, h5⟩ := kuhnLatt_lt c' l
    simp only [Pi.add_apply] at h1
    have hN' : (0 : ℤ) < N := by exact_mod_cast hN
    rcases lt_trichotomy (m l) 0 with h0 | h0 | h0
    · nlinarith
    · exact h0
    · nlinarith
  refine ⟨hm, kuhnLatt_injective ?_⟩
  rw [h, hm]
  funext l
  simp

/-- **The `k`-th Kuhn-Freudenthal mesh** of the unit cube `[0, 1]^d`: the simplices
`N⁻¹ • kuhnSimplex c σ`, `N = 2 ^ k`, for `c ∈ [0, N)^d` and a permutation `σ` of the
coordinates. -/
def kuhnMesh (d k : ℕ) : Mesh d where
  card := Fintype.card (KuhnIndex d (2 ^ k))
  vertex := fun i => kuhnMeshVertex (2 ^ k) (kuhnEquiv d k i)
  affineIndependent := by
    intro i
    have h := (kuhnVertex_affineIndependent (kuhnLatt (kuhnEquiv d k i).1)
      (kuhnEquiv d k i).2).map'
      ((((2 ^ k : ℕ) : ℝ)⁻¹ • LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)).toAffineMap)
      (by
        intro x y hxy
        have hr : (((2 ^ k : ℕ) : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
        exact smul_right_injective (Fin d → ℝ) hr (show _ • x = _ • y from hxy))
    exact h
  cover := by
    have hN : 0 < 2 ^ k := by positivity
    have : (⋃ i, simplexHull (kuhnMeshVertex (2 ^ k) (kuhnEquiv d k i))) =
        ⋃ a : KuhnIndex d (2 ^ k), simplexHull (kuhnMeshVertex (2 ^ k) a) :=
      (kuhnEquiv d k).surjective.iUnion_comp (fun a => simplexHull (kuhnMeshVertex (2 ^ k) a))
    refine this.trans ?_
    simp only [simplexHull_kuhnMeshVertex]
    exact Set.Subset.antisymm (Set.iUnion_subset fun a => kuhnCell_subset_Icc hN a)
      (Icc_subset_iUnion_kuhnCell hN)
  interior_disjoint := by
    intro i j hij
    have hN : 0 < 2 ^ k := by positivity
    have hne : (((2 ^ k : ℕ) : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
    rw [Set.disjoint_left]
    intro x hx hy
    change x ∈ interior (simplexHull (kuhnMeshVertex (2 ^ k) (kuhnEquiv d k i))) at hx
    change x ∈ interior (simplexHull (kuhnMeshVertex (2 ^ k) (kuhnEquiv d k j))) at hy
    rw [simplexHull_kuhnMeshVertex, kuhnCell, interior_smul₀ hne,
      Set.mem_smul_set_iff_inv_smul_mem₀ hne] at hx hy
    obtain ⟨h1, h2⟩ := eq_of_mem_kuhnSimplex_of_mem_interior (interior_subset hx) hy
    apply hij
    apply (kuhnEquiv d k).injective
    exact Prod.ext (kuhnLatt_injective h1) h2
  conforming := by
    intro i j m him
    have hN : 0 < 2 ^ k := by positivity
    have hne : (((2 ^ k : ℕ) : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
    change ∃ S : Set (Fin (d + 1)),
      frontier (simplexHull (kuhnMeshVertex (2 ^ k) (kuhnEquiv d k i))) ∩
        frontier (shift m '' simplexHull (kuhnMeshVertex (2 ^ k) (kuhnEquiv d k j))) =
        convexHull ℝ (kuhnMeshVertex (2 ^ k) (kuhnEquiv d k i) '' S)
    have hneq : ¬ (kuhnLatt (kuhnEquiv d k i).1 =
          kuhnLatt (kuhnEquiv d k j).1 + (fun l => ((2 ^ k : ℕ) : ℤ) * m l) ∧
        (kuhnEquiv d k i).2 = (kuhnEquiv d k j).2) := by
      rintro ⟨h1, h2⟩
      obtain ⟨hm, hc⟩ := kuhnLatt_eq_add hN _ _ m h1
      rcases him with h | h
      · exact h ((kuhnEquiv d k).injective (Prod.ext hc h2))
      · exact h hm
    rw [simplexHull_kuhnMeshVertex, simplexHull_kuhnMeshVertex, shift_image_kuhnCell hN, kuhnCell,
      frontier_smul_set hne, frontier_smul_set hne, ← Set.smul_set_inter₀ hne,
      frontier_kuhnSimplex_inter_frontier hneq]
    refine ⟨{j' | kuhnVertex (kuhnLatt (kuhnEquiv d k i).1) (kuhnEquiv d k i).2 j' ∈
      Set.range (kuhnVertex (kuhnLatt (kuhnEquiv d k j).1 + fun l => ((2 ^ k : ℕ) : ℤ) * m l)
        (kuhnEquiv d k j).2)}, ?_⟩
    rw [← convexHull_smul]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨⟨j', rfl⟩, hj'⟩, rfl⟩
      exact ⟨j', hj', rfl⟩
    · rintro ⟨j', hj', rfl⟩
      exact ⟨_, ⟨⟨j', rfl⟩, hj'⟩, rfl⟩

theorem kuhnMesh_cell_eq (k : ℕ) (i : Fin (kuhnMesh d k).card) :
    (kuhnMesh d k).cell i = kuhnCell (2 ^ k) (kuhnEquiv d k i) :=
  simplexHull_kuhnMeshVertex _ _

theorem mem_kuhnMesh_cell (k : ℕ) (i : Fin (kuhnMesh d k).card) (x : Fin d → ℝ) :
    x ∈ (kuhnMesh d k).cell i ↔ ((2 ^ k : ℕ) : ℝ) • x ∈
      kuhnChamber (kuhnLatt (kuhnEquiv d k i).1) (kuhnEquiv d k i).2 := by
  rw [kuhnMesh_cell_eq]
  exact mem_kuhnCell (by positivity)

/-! ### Nestedness -/

/-- A criterion for nestedness: if every cell `j` of `T'` meeting the interior of a cell `i` of `T`
lies in it, then `T'` refines `T`. -/
theorem isRefinedBy_of_forall (T T' : Mesh d)
    (key : ∀ (i : Fin T.card) (j : Fin T'.card) (y : Fin d → ℝ),
      y ∈ interior (T.cell i) → y ∈ T'.cell j → T'.cell j ⊆ T.cell i) : T.IsRefinedBy T' := by
  intro i
  refine ⟨{j | T'.cell j ⊆ T.cell i}, ?_⟩
  apply Set.Subset.antisymm
  · have hclosed : IsClosed (⋃ j ∈ {j | T'.cell j ⊆ T.cell i}, T'.cell j) :=
      (Set.toFinite _).isClosed_biUnion fun j _ => (T'.isCompact_cell j).isClosed
    have h1 : T.cell i = closure (interior (T.cell i)) := by
      rw [(T.convex_cell i).closure_interior_eq_closure_of_nonempty_interior
        (T.interior_cell_nonempty i), (T.isCompact_cell i).isClosed.closure_eq]
    refine h1.subset.trans (closure_minimal (fun y hy => ?_) hclosed)
    have hcube : y ∈ Set.Icc (0 : Fin d → ℝ) 1 := T.cell_subset_Icc i (interior_subset hy)
    rw [← T'.cover] at hcube
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hcube
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨j, key i j y hy hj, hj⟩
  · exact Set.iUnion₂_subset fun j hj => hj

/-- **Nestedness.** `kuhnMesh d (k + 1)` refines `kuhnMesh d k`: each cell of the coarse mesh is
a union of cells of the fine one. -/
theorem kuhnMesh_isRefinedBy (k : ℕ) : (kuhnMesh d k).IsRefinedBy (kuhnMesh d (k + 1)) := by
  refine isRefinedBy_of_forall _ _ fun i j y hy hyj => ?_
  obtain ⟨σ, hσ⟩ := exists_kuhnChamber_double_subset (kuhnLatt (kuhnEquiv d (k + 1) j).1)
    (kuhnEquiv d (k + 1) j).2
  have hlt : ∀ l, ((kuhnEquiv d (k + 1) j).1 l : ℕ) / 2 < 2 ^ k := by
    intro l
    have := ((kuhnEquiv d (k + 1) j).1 l).2
    have h2 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  set c₂ : Fin d → Fin (2 ^ k) := fun l => ⟨((kuhnEquiv d (k + 1) j).1 l : ℕ) / 2, hlt l⟩
    with hc₂
  have hlat : kuhnLatt c₂ = fun l => kuhnLatt (kuhnEquiv d (k + 1) j).1 l / 2 := by
    funext l
    simp [kuhnLatt, hc₂]
  set i₂ : Fin (kuhnMesh d k).card := (kuhnEquiv d k).symm (c₂, σ) with hi₂
  have hsub : (kuhnMesh d (k + 1)).cell j ⊆ (kuhnMesh d k).cell i₂ := by
    intro x hx
    rw [mem_kuhnMesh_cell] at hx ⊢
    have he : (kuhnEquiv d k i₂) = (c₂, σ) := by simp [hi₂]
    rw [he]
    simp only
    rw [hlat]
    apply hσ
    convert hx using 1
    funext l
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hi : i₂ = i := (kuhnMesh d k).eq_of_mem_cell_of_mem_interior (hsub hyj) hy
  rw [← hi]
  exact hsub

/-! ### Diameter, mesh size and shape regularity -/

theorem abs_le_euclideanNorm (p : Fin d → ℝ) (i : Fin d) : |p i| ≤ euclideanNorm p := by
  unfold euclideanNorm
  apply Real.abs_le_sqrt
  rw [dotProduct]
  have := Finset.single_le_sum (f := fun j => p j * p j) (fun j _ => mul_self_nonneg (p j))
    (Finset.mem_univ i)
  simpa [sq] using this

theorem euclideanNorm_le_of_abs_le {p : Fin d → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |p i| ≤ r) :
    euclideanNorm p ≤ d * r := by
  unfold euclideanNorm
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [dotProduct]
  have h1 : ∀ i, p i * p i ≤ r * r := fun i => by
    have := mul_self_le_mul_self (abs_nonneg (p i)) (h i)
    simpa [abs_mul_abs_self] using this
  calc ∑ i, p i * p i ≤ ∑ _i : Fin d, r * r := Finset.sum_le_sum fun i _ => h1 i
    _ = d * (r * r) := by simp
    _ ≤ (d * r) ^ 2 := by
      have : (d : ℝ) ≤ d * d := by exact_mod_cast Nat.le_mul_self d
      nlinarith [mul_self_nonneg r]

theorem abs_mul_sub_ite_le (r L : ℝ) (hr : 0 ≤ r) (P Q : Prop) [Decidable P] [Decidable Q] :
    |r * (L + if P then 1 else 0) - r * (L + if Q then 1 else 0)| ≤ r := by
  have : r * (L + if P then 1 else 0) - r * (L + if Q then 1 else 0) =
      r * ((if P then (1 : ℝ) else 0) - if Q then 1 else 0) := by ring
  rw [this, abs_mul, abs_of_nonneg hr]
  have h : |(if P then (1 : ℝ) else 0) - if Q then 1 else 0| ≤ 1 := by
    split_ifs <;> norm_num
  calc r * _ ≤ r * 1 := mul_le_mul_of_nonneg_left h hr
    _ = r := mul_one r

theorem kuhnMesh_diam_le (k : ℕ) (i : Fin (kuhnMesh d k).card) :
    (kuhnMesh d k).diam i ≤ d / (2 : ℝ) ^ k := by
  have hNr : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  apply ciSup_le
  rintro ⟨a, b⟩
  change euclideanNorm (kuhnMeshVertex (2 ^ k) (kuhnEquiv d k i) a -
    kuhnMeshVertex (2 ^ k) (kuhnEquiv d k i) b) ≤ _
  have h := euclideanNorm_le_of_abs_le (p := kuhnMeshVertex (2 ^ k) (kuhnEquiv d k i) a -
    kuhnMeshVertex (2 ^ k) (kuhnEquiv d k i) b) (r := ((2 : ℝ) ^ k)⁻¹) (by positivity) (fun l => ?_)
  · calc _ ≤ _ := h
      _ = d / (2 : ℝ) ^ k := by ring
  · simp only [Pi.sub_apply, kuhnMeshVertex, kuhnVertex, Pi.smul_apply, smul_eq_mul]
    push_cast
    exact abs_mul_sub_ite_le _ _ (inv_nonneg.2 hNr.le) _ _

theorem kuhnMesh_diam_nonneg (k : ℕ) (i : Fin (kuhnMesh d k).card) :
    0 ≤ (kuhnMesh d k).diam i :=
  Real.iSup_nonneg fun _ => by unfold euclideanNorm; exact Real.sqrt_nonneg _

/-- The mesh size of `kuhnMesh d k` is at most `d / 2 ^ k`. -/
theorem kuhnMesh_size_le (k : ℕ) : (kuhnMesh d k).size ≤ d / (2 : ℝ) ^ k := by
  have : Nonempty (Fin (kuhnMesh d k).card) :=
    ⟨(kuhnEquiv d k).symm (fun _ => ⟨0, by positivity⟩, 1)⟩
  exact ciSup_le fun i => kuhnMesh_diam_le k i

theorem kuhnMesh_size_nonneg (k : ℕ) : 0 ≤ (kuhnMesh d k).size :=
  Real.iSup_nonneg fun i => kuhnMesh_diam_nonneg k i

/-- The mesh sizes tend to `0`. -/
theorem kuhnMesh_size_tendsto : Tendsto (fun k => (kuhnMesh d k).size) atTop (𝓝 0) :=
  squeeze_zero kuhnMesh_size_nonneg kuhnMesh_size_le
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))

/-- **Uniform shape regularity.** Every mesh `kuhnMesh d k` is shape regular with the constant
`2 (d + 1) ^ 2`, which does not depend on `k`. -/
theorem kuhnMesh_isShapeRegular (k : ℕ) :
    (kuhnMesh d k).IsShapeRegular (2 * ((d : ℝ) + 1) ^ 2) := by
  refine ⟨by positivity, fun i => ?_⟩
  have hNr : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  set N : ℝ := ((2 ^ k : ℕ) : ℝ) with hN
  set a := kuhnEquiv d k i with ha
  set D : ℝ := (d : ℝ) + 1 with hD
  have hDpos : 0 < D := by positivity
  set t : ℝ := 1 / D with ht
  have htpos : 0 < t := by positivity
  have hDt : D * t = 1 := by rw [ht]; field_simp
  have hdt : (d : ℝ) * t = 1 - t := by rw [hD] at hDt; linarith
  let q : Fin d → ℝ := fun l => ((a.2.symm l : Fin d) : ℕ)
  refine ⟨fun l => N⁻¹ * ((kuhnLatt a.1 l : ℝ) + (1 - (q l + 1) * t)), fun y hy => ?_⟩
  rw [kuhnMesh_cell_eq, mem_kuhnCell (by positivity)]
  set e : Fin d → ℝ := fun l => N * (y l - N⁻¹ * ((kuhnLatt a.1 l : ℝ) + (1 - (q l + 1) * t)))
    with he
  have hdiam := kuhnMesh_diam_le k i
  have hδ : (0 : ℝ) < 2 * ((d : ℝ) + 1) ^ 2 := by positivity
  have hbound : ∀ l, |e l| ≤ t / 2 := by
    intro l
    have h1 := abs_le_euclideanNorm (y - fun l => N⁻¹ * ((kuhnLatt a.1 l : ℝ) +
      (1 - (q l + 1) * t))) l
    have h2 : euclideanNorm (y - fun l => N⁻¹ * ((kuhnLatt a.1 l : ℝ) +
      (1 - (q l + 1) * t))) ≤ (d / (2 : ℝ) ^ k) / (2 * ((d : ℝ) + 1) ^ 2) :=
      hy.trans (div_le_div_of_nonneg_right hdiam hδ.le)
    have h3 : |e l| ≤ N * ((d / (2 : ℝ) ^ k) / (2 * ((d : ℝ) + 1) ^ 2)) := by
      have : |e l| = N * |(y - fun l => N⁻¹ * ((kuhnLatt a.1 l : ℝ) +
        (1 - (q l + 1) * t))) l| := by
        rw [he]; simp only [Pi.sub_apply]; rw [abs_mul, abs_of_pos hNr]
      rw [this]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hNr.le
    refine h3.trans ?_
    have hN2 : N = (2 : ℝ) ^ k := by rw [hN]; push_cast; rfl
    rw [hN2, ht, hD]
    have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [show (2 : ℝ) ^ k * (d / (2 : ℝ) ^ k / (2 * ((d : ℝ) + 1) ^ 2)) =
      d / (2 * ((d : ℝ) + 1) ^ 2) by field_simp]
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) / ((d : ℝ) + 1) / 2 * (2 * ((d : ℝ) + 1) ^ 2) = ((d : ℝ) + 1) := by
      field_simp
    rw [this]
    linarith
  have hy' : ∀ l, N * y l = (kuhnLatt a.1 l : ℝ) + (1 - (q l + 1) * t) + e l := by
    intro l
    rw [he]
    simp only
    field_simp
    ring
  have hq : ∀ l, q l + 1 ≤ d := fun l => by
    have := (a.2.symm l).2
    simp only [q]
    exact_mod_cast this
  have hq0 : ∀ l, 0 ≤ q l := fun l => Nat.cast_nonneg _
  refine ⟨fun l => ?_, fun l l' hll => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [hy' l]
    have h1 := mul_le_mul_of_nonneg_right (hq l) htpos.le
    have h2 := mul_nonneg (hq0 l) htpos.le
    have h3 := abs_le.1 (hbound l)
    constructor <;> nlinarith
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [hy' l, hy' l']
    have hll' : (q l : ℝ) = q l' ∨ q l + 1 ≤ q l' := by
      have : ((a.2.symm l : Fin d) : ℕ) ≤ ((a.2.symm l' : Fin d) : ℕ) := hll
      rcases this.eq_or_lt with h | h
      · left; simp only [q]; exact_mod_cast h
      · right; simp only [q]; exact_mod_cast h
    have h3 := abs_le.1 (hbound l)
    have h4 := abs_le.1 (hbound l')
    rcases hll' with h | h
    · have : l = l' := by
        apply a.2.symm.injective
        apply Fin.ext
        have h' : (((a.2.symm l : Fin d) : ℕ) : ℝ) = (((a.2.symm l' : Fin d) : ℕ) : ℝ) := h
        exact_mod_cast h'
      subst this
      linarith
    · have := mul_le_mul_of_nonneg_right h htpos.le
      nlinarith

/-- **A mesh sequence exists in every dimension.** There are meshes `T k : Mesh d` that are nested,
uniformly shape regular with a constant `δ > 1`, and whose mesh size tends to `0`: exactly the
fields `δ`, `hδ`, `shape_regular`, `nested`, `size_tendsto_zero` of the paper's
`MeshSequenceHypothesis`. -/
theorem exists_meshSequence (d : ℕ) :
    ∃ (T : ℕ → Mesh d) (δ : ℝ), 1 < δ ∧ (∀ k, (T k).IsShapeRegular δ) ∧
      (∀ (k : ℕ) (i : Fin (T k).card), ∃ S : Set (Fin (T (k + 1)).card),
        (T k).cell i = ⋃ j ∈ S, (T (k + 1)).cell j) ∧
      Tendsto (fun k => (T k).size) atTop (𝓝 0) := by
  refine ⟨kuhnMesh d, 2 * ((d : ℝ) + 1) ^ 2, ?_, kuhnMesh_isShapeRegular,
    fun k i => kuhnMesh_isRefinedBy k i, kuhnMesh_size_tendsto⟩
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
  linarith

end

end NumericsBase.FiniteElements
