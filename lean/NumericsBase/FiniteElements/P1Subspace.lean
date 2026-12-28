/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import NumericsBase.FiniteElements.P1Sobolev
import AnalysisBase.Lp.NonnegCone

/-!
# `V¹` as a closed subspace of the torus Sobolev space

For a periodic simplicial mesh `T : Mesh d` (`Mesh.IsP1 T u Du` is the paper's `V¹`):

* `V¹` is a linear space: `Mesh.IsP1.zero`, `.add`, `.smul`.
* `Mesh.P1W1p T p` is the submodule of the torus Sobolev space `W1p d p` of the elements having a
  `V¹` representative.
* `Mesh.P1W1p_mono`: `V¹_k ⊂ V¹_{k+1}` under refinement.
* `FiniteDimensional ℝ (T.P1W1p p)`: the value map is injective (`value_injective`) and lands in
  the span of the finitely many classes `1_K` and `x_j 1_K`, `K` a cell.
* `Mesh.isClosed_P1W1p`: hence `V¹` is closed in `W1p d p`.
* `Mesh.isClosed_P0Lp_nonneg`, `Mesh.convex_P0Lp_nonneg`: the cone `V⁰₊` of nonnegative piecewise
  constants is closed and convex in `L^p` of the cube. Together with the above this gives the
  closed convex nonempty set `K_k = V⁰₊ × V¹_k` of the paper; the ambient space `X` is the paper's,
  so only the two factors are stated here.
-/

set_option autoImplicit false

open MeasureTheory
open AnalysisBase.Domains
open AnalysisBase.Sobolev.Torus (W1p value)
open scoped ENNReal

namespace NumericsBase.FiniteElements

noncomputable section

section Linear

variable {d : ℕ} {T : Mesh d} {u v : (Fin d → ℝ) → ℝ} {Du Dv : (Fin d → ℝ) → (Fin d → ℝ)}

theorem Mesh.IsP1.zero (T : Mesh d) : T.IsP1 (0 : (Fin d → ℝ) → ℝ) (0 : (Fin d → ℝ) → Fin d → ℝ) :=
  ⟨fun _ _ => rfl, continuous_const, fun _ =>
    ⟨0, 0, fun x _ => by simp, ae_of_all _ fun _ _ => rfl⟩⟩

theorem Mesh.IsP1.add (hu : T.IsP1 u Du) (hv : T.IsP1 v Dv) : T.IsP1 (u + v) (Du + Dv) where
  periodic k x := by simp [hu.periodic k x, hv.periodic k x]
  continuous := hu.continuous.add hv.continuous
  affine i := by
    obtain ⟨a, b, hab, hD⟩ := hu.affine i
    obtain ⟨a', b', hab', hD'⟩ := hv.affine i
    refine ⟨a + a', b + b', fun x hx => ?_, ?_⟩
    · simp only [Pi.add_apply, hab x hx, hab' x hx, add_dotProduct]
      ring
    · filter_upwards [hD, hD'] with x h1 h2 hx
      simp [h1 hx, h2 hx]

theorem Mesh.IsP1.smul (c : ℝ) (hu : T.IsP1 u Du) : T.IsP1 (c • u) (c • Du) where
  periodic k x := by simp [hu.periodic k x]
  continuous := hu.continuous.const_smul c
  affine i := by
    obtain ⟨a, b, hab, hD⟩ := hu.affine i
    refine ⟨c • a, c * b, fun x hx => ?_, ?_⟩
    · simp only [Pi.smul_apply, hab x hx, smul_dotProduct, smul_eq_mul]
      ring
    · filter_upwards [hD] with x h1 hx
      simp [h1 hx]

end Linear

section Subspace

variable {d : ℕ} (T : Mesh d) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The elements of the torus Sobolev space `W1p d p` that have a `V¹` representative on the mesh
`T`: the paper's `V¹`, seen inside `W^{1,p}`. -/
def Mesh.P1W1p : Submodule ℝ (W1p d p) where
  carrier := {U | ∃ (u : (Fin d → ℝ) → ℝ) (Du : (Fin d → ℝ) → (Fin d → ℝ)),
    T.IsP1 u Du ∧ value U =ᵐ[torusMeasure d] cubeToTorus u}
  add_mem' := by
    rintro U V ⟨u, Du, hu, hU⟩ ⟨v, Dv, hv, hV⟩
    refine ⟨u + v, Du + Dv, hu.add hv, ?_⟩
    rw [map_add]
    filter_upwards [Lp.coeFn_add (value U) (value V), hU, hV] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    rfl
  zero_mem' := by
    refine ⟨0, 0, Mesh.IsP1.zero T, ?_⟩
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℝ p (torusMeasure d)] with x hx
    rw [hx]
    rfl
  smul_mem' := by
    rintro c U ⟨u, Du, hu, hU⟩
    refine ⟨c • u, c • Du, hu.smul c, ?_⟩
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (value U), hU] with x h1 h2
    rw [h1, Pi.smul_apply, h2]
    rfl

theorem Mesh.mem_P1W1p {U : W1p d p} :
    U ∈ T.P1W1p p ↔ ∃ (u : (Fin d → ℝ) → ℝ) (Du : (Fin d → ℝ) → (Fin d → ℝ)),
      T.IsP1 u Du ∧ value U =ᵐ[torusMeasure d] cubeToTorus u := Iff.rfl

/-- Every `V¹` function defines an element of `P1W1p`. -/
theorem Mesh.IsP1.mem_P1W1p {u : (Fin d → ℝ) → ℝ} {Du : (Fin d → ℝ) → (Fin d → ℝ)}
    (h : T.IsP1 u Du) {U : W1p d p} (hU : value U =ᵐ[torusMeasure d] cubeToTorus u) :
    U ∈ T.P1W1p p := ⟨u, Du, h, hU⟩

/-- Under refinement, `V¹_k ⊂ V¹_{k+1}`, inside `W^{1,p}`. -/
theorem Mesh.P1W1p_mono {T T' : Mesh d} (h : T.IsRefinedBy T') : T.P1W1p p ≤ T'.P1W1p p := by
  rintro U ⟨u, Du, hu, hU⟩
  exact ⟨u, Du, hu.mono h, hU⟩

/-- Every `V¹` function is in `W^{1,p}` (restated for `P1W1p`): for each `V¹` function there is an
element of `P1W1p` with that value. -/
theorem Mesh.IsP1.exists_mem_P1W1p {u : (Fin d → ℝ) → ℝ} {Du : (Fin d → ℝ) → (Fin d → ℝ)}
    (h : T.IsP1 u Du) :
    ∃ U ∈ T.P1W1p p, value U =ᵐ[torusMeasure d] cubeToTorus u ∧
      ∀ i, AnalysisBase.Sobolev.Torus.gradient i U =ᵐ[torusMeasure d]
        cubeToTorus (fun x => Du x i) := by
  obtain ⟨U, hU, hg⟩ := h.exists_w1p (p := p)
  exact ⟨U, ⟨u, Du, h, hU⟩, hU, hg⟩

/-! ### Finite dimension -/

/-- The coordinate functions `1` and `y ↦ y j`. -/
private def coordFn : Option (Fin d) → (Fin d → ℝ) → ℝ
  | none => fun _ => 1
  | some j => fun y => y j

/-- The functions `1_K` and `x_j 1_K`, `K` a cell. -/
private def basisFn (q : Fin T.card × Option (Fin d)) : (Fin d → ℝ) → ℝ :=
  (T.cell q.1).indicator (coordFn q.2)

private theorem measurable_coordFn (o : Option (Fin d)) : Measurable (coordFn (d := d) o) := by
  cases o with
  | none => exact measurable_const
  | some j => exact measurable_pi_apply j

omit [Fact (1 ≤ p)] in
private theorem memLp_basisFn (q : Fin T.card × Option (Fin d)) :
    MemLp (cubeToTorus (basisFn T q)) p (torusMeasure d) := by
  rw [cubeToTorus_memLp_iff]
  have hm : Measurable (basisFn T q) :=
    (measurable_coordFn q.2).indicator (T.measurableSet_cell q.1)
  refine (MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)).mono_exponent
    le_top
  by_cases hx : x ∈ T.cell q.1
  · have hx' := T.cell_subset_Icc q.1 hx
    simp only [basisFn, Set.indicator_of_mem hx]
    cases q.2 with
    | none => simp [coordFn]
    | some j =>
      have h0 : 0 ≤ x j := hx'.1 j
      have h1 : x j ≤ 1 := hx'.2 j
      simpa [coordFn, abs_of_nonneg h0] using h1
  · simp [basisFn, Set.indicator_of_notMem hx]

omit [Fact (1 ≤ p)] in
private theorem coeFn_finset_sum_ae' {ι : Type*} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (g : ι → Lp ℝ p μ) :
    ⇑(∑ i ∈ s, g i) =ᵐ[μ] fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ p μ] with x hx
    simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- The finitely many classes `1_K`, `x_j 1_K` in `L^p` of the torus. -/
private def basisLp (q : Fin T.card × Option (Fin d)) : Lp ℝ p (torusMeasure d) :=
  (memLp_basisFn T p q).toLp _

private theorem value_mem_span {U : W1p d p} (hU : U ∈ T.P1W1p p) :
    value U ∈ Submodule.span ℝ (Set.range (basisLp T p)) := by
  obtain ⟨u, Du, hu, hUu⟩ := hU
  obtain ⟨a, b, ha, -⟩ := hu.exists_slopes
  let c : Fin T.card × Option (Fin d) → ℝ := fun q =>
    match q.2 with
    | none => b q.1
    | some j => a q.1 j
  have hsum : value U = ∑ q, c q • basisLp T p q := by
    apply Lp.ext
    have h1 := coeFn_finset_sum_ae' p Finset.univ (fun q => c q • basisLp T p q)
    have h2 : ∀ q, ⇑(c q • basisLp T p q) =ᵐ[torusMeasure d]
        fun x => c q * cubeToTorus (basisFn T q) x := by
      intro q
      filter_upwards [Lp.coeFn_smul (c q) (basisLp T p q),
        MemLp.coeFn_toLp (memLp_basisFn T p q)] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul]
      rw [show basisLp T p q x = _ from hx2]
    have h3 : cubeToTorus u =ᵐ[torusMeasure d]
        fun x => ∑ q, c q * cubeToTorus (basisFn T q) x := by
      have : cubeToTorus u =ᵐ[torusMeasure d]
          cubeToTorus (fun x => ∑ q, c q * basisFn T q x) := by
        rw [cubeToTorus_ae_eq_iff]
        filter_upwards [T.ae_cube_exists_cell] with x hx
        obtain ⟨i, hi, huniq⟩ := hx
        rw [ha i x (interior_subset hi), Fintype.sum_prod_type,
          Finset.sum_eq_single i]
        · rw [Fintype.sum_option]
          have hmem : x ∈ T.cell i := interior_subset hi
          simp only [c, basisFn, coordFn, Set.indicator_of_mem hmem, mul_one]
          rw [dotProduct, add_comm]
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun o _ => ?_
          have : x ∉ T.cell i' := fun hx' => hi' (huniq i' hx')
          simp [basisFn, Set.indicator_of_notMem this]
        · simp
      exact this
    filter_upwards [hUu, h3, h1, ae_all_iff.2 h2] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, hx3]
    exact Finset.sum_congr rfl fun q _ => (hx4 q).symm
  rw [hsum]
  exact Submodule.sum_mem _ fun q _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)

/-- **`V¹` is finite dimensional**: the value map `W1p d p → L^p` is injective, and on `V¹` it
lands in the span of the finitely many classes `1_K` and `x_j 1_K`. -/
instance Mesh.finiteDimensional_P1W1p : FiniteDimensional ℝ (T.P1W1p p) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (basisLp T p))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let f : T.P1W1p p →ₗ[ℝ] Submodule.span ℝ (Set.range (basisLp T p)) :=
    LinearMap.codRestrict _ ((value (d := d) (p := p)).toLinearMap.comp (T.P1W1p p).subtype)
      (fun U => value_mem_span T p U.2)
  refine Module.Finite.of_injective f fun U V h => ?_
  have h' : value (U : W1p d p) = value (V : W1p d p) := congrArg Subtype.val h
  exact Subtype.ext (AnalysisBase.Sobolev.Torus.value_injective h')

/-- `V¹` is a closed subspace of `W^{1,p}` of the torus: a finite-dimensional subspace of a normed
space is closed. -/
theorem Mesh.isClosed_P1W1p : IsClosed (T.P1W1p p : Set (W1p d p)) :=
  Submodule.closed_of_finiteDimensional _

end Subspace

section Cone

variable {d : ℕ} (T : Mesh d) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The cone `V⁰₊` of nonnegative piecewise constants is closed in `L^p` of the cube. -/
theorem Mesh.isClosed_P0Lp_nonneg :
    IsClosed ((T.P0Lp p : Set (Lp ℝ p (cubeMeasure d))) ∩
      {f : Lp ℝ p (cubeMeasure d) | 0 ≤ᵐ[cubeMeasure d] (f : (Fin d → ℝ) → ℝ)}) :=
  (T.isClosed_P0Lp p).inter AnalysisBase.Lp.isClosed_nonnegCone

omit [Fact (1 ≤ p)] in
/-- The cone `V⁰₊` is convex. -/
theorem Mesh.convex_P0Lp_nonneg :
    Convex ℝ ((T.P0Lp p : Set (Lp ℝ p (cubeMeasure d))) ∩
      {f : Lp ℝ p (cubeMeasure d) | 0 ≤ᵐ[cubeMeasure d] (f : (Fin d → ℝ) → ℝ)}) :=
  (Submodule.convex _).inter AnalysisBase.Lp.convex_nonnegCone

omit [Fact (1 ≤ p)] in
/-- The cone `V⁰₊` is nonempty. -/
theorem Mesh.zero_mem_P0Lp_nonneg :
    (0 : Lp ℝ p (cubeMeasure d)) ∈ (T.P0Lp p : Set (Lp ℝ p (cubeMeasure d))) ∩
      {f : Lp ℝ p (cubeMeasure d) | 0 ≤ᵐ[cubeMeasure d] (f : (Fin d → ℝ) → ℝ)} :=
  ⟨Submodule.zero_mem _, (Lp.coeFn_zero ℝ p _).symm.le⟩

end Cone

end

end NumericsBase.FiniteElements
