/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.BoxBVDefs
import AnalysisBase.BoundedVariation.BoxBVUnique
import AnalysisBase.BoundedVariation.BoxCompactness

/-!
# Anisotropic bounded variation on the box cylinder implies `MemBV`

The cylinder `Q_T = (0,T) × Ω ⊆ ℝ × (Fin N → ℝ)` is identified with the open box
`(0,T) × ∏ (aᵢ, bᵢ)` of the Euclidean space `E (N + 1)` of the library's isotropic bounded
variation (`boxBVSplit` is the coordinate change, a measure-preserving map).

* `boxBVSplit`, `boxBVJoin`, `boxBVCell`: the coordinate change and the cell `Q_T` in `E (N + 1)`.
* `HasBoxBV.memBV`: if `u` satisfies `HasBoxBV` with gradient `g` and time measure `τ`, then
  `u ∘ boxBVSplit` is `MemBV` on the cell, and its isotropic variation is at most
  `|τ|(Q_T) + ∫∫ |g|` (Euclidean norm of the gradient).
* `HasBoxBV.memBV_box`: the same on the coordinate box `∏ (a'ᵢ, b'ᵢ)` of `bv_box_compactness`.
* `hasBoxBV_compactness`: a sequence with bounded `L¹` norm, total variation of the time measure
  and `L¹` norm of the gradient has a subsequence converging in `L¹(Q_T)`, with a `MemBV` limit
  (`bv_box_compactness`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Bridge

variable {N : ℕ}

/-- The space-time coordinates `(t, x)` of a point `(z₀, …, z_N)` of `E (N + 1)`. -/
def boxBVSplit (z : E (N + 1)) : ℝ × (Fin N → ℝ) := (z 0, fun i => z i.succ)

/-- The linear embedding `(t, x) ↦ (t, x₁, …, x_N)` of `ℝ × ℝᴺ` into `E (N + 1)`. -/
def boxBVJoin (N : ℕ) : ℝ × (Fin N → ℝ) →L[ℝ] E (N + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 (Fin.cons p.1 p.2 : Fin (N + 1) → ℝ)
      map_add' := by
        intro p q
        ext j
        refine Fin.cases ?_ (fun i => ?_) j <;> simp
      map_smul' := by
        intro c p
        ext j
        refine Fin.cases ?_ (fun i => ?_) j <;> simp }

@[simp] theorem boxBVJoin_zero (p : ℝ × (Fin N → ℝ)) : boxBVJoin N p 0 = p.1 := by
  simp [boxBVJoin]

@[simp] theorem boxBVJoin_succ (p : ℝ × (Fin N → ℝ)) (i : Fin N) :
    boxBVJoin N p i.succ = p.2 i := by simp [boxBVJoin]

theorem boxBVSplit_join (p : ℝ × (Fin N → ℝ)) : boxBVSplit (boxBVJoin N p) = p := by
  refine Prod.ext (by simp [boxBVSplit]) ?_
  ext i
  simp [boxBVSplit]

theorem boxBVJoin_split (z : E (N + 1)) : boxBVJoin N (boxBVSplit z) = z := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [boxBVSplit]

theorem boxBVJoin_time :
    boxBVJoin N ((1 : ℝ), (0 : Fin N → ℝ)) = EuclideanSpace.single 0 1 := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

theorem boxBVJoin_space (i : Fin N) :
    boxBVJoin N ((0 : ℝ), (Pi.single i 1 : Fin N → ℝ)) = EuclideanSpace.single i.succ 1 := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [Pi.single_apply]

theorem boxBVSplit_measurePreserving (N : ℕ) :
    MeasurePreserving (boxBVSplit (N := N)) volume volume := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (N + 1))
  have h2 := MeasureTheory.volume_preserving_piFinSuccAbove
    (fun _ : Fin (N + 1) => ℝ) 0
  have h4 := h2.comp h1
  convert h4 using 1
  funext z
  refine Prod.ext rfl ?_
  ext i
  simp [boxBVSplit, MeasurableEquiv.piFinSuccAbove, Fin.tail]

/-- The cylinder `Q_T`, as a subset of `E (N + 1)` (time first). -/
def boxBVCell (a b : Fin N → ℝ) (T : ℝ) : Set (E (N + 1)) := boxBVSplit ⁻¹' boxCylinder a b T

theorem measurableSet_boxBVCell (a b : Fin N → ℝ) (T : ℝ) : MeasurableSet (boxBVCell a b T) :=
  (boxBVSplit_measurePreserving N).measurable (measurableSet_boxCylinder a b T)

theorem boxBVCell_subset_proj {a b : Fin N → ℝ} {T : ℝ} {z : E (N + 1)}
    (hz : z ∈ boxBVCell a b T) : z 0 ∈ Ioo 0 T ∧ ∀ i, z i.succ ∈ Ioo (a i) (b i) :=
  ⟨hz.1, (mem_boxOpen a b).mp hz.2⟩

theorem boxBVSplit_mem_cylinder_iff {a b : Fin N → ℝ} {T : ℝ} {z : E (N + 1)} :
    boxBVSplit z ∈ boxCylinder a b T ↔ z ∈ boxBVCell a b T := Iff.rfl

theorem boxBVCellMeasure_measurePreserving (a b : Fin N → ℝ) (T : ℝ) :
    MeasurePreserving (boxBVSplit (N := N)) (volume.restrict (boxBVCell a b T))
      (boxCylinderMeasure a b T) :=
  (boxBVSplit_measurePreserving N).restrict_preimage (measurableSet_boxCylinder a b T)

/-- Integrals over the cell are integrals over the cylinder. -/
theorem integral_boxBVCell_comp (a b : Fin N → ℝ) (T : ℝ) {H : ℝ × (Fin N → ℝ) → ℝ}
    (hH : AEStronglyMeasurable H (boxCylinderMeasure a b T)) :
    ∫ z in boxBVCell a b T, H (boxBVSplit z) = ∫ w, H w ∂boxCylinderMeasure a b T := by
  have hm := boxBVCellMeasure_measurePreserving a b T
  rw [← hm.map_eq] at hH ⊢
  exact (integral_map hm.measurable.aemeasurable hH).symm

theorem fderiv_comp_boxBVJoin (f : E (N + 1) → ℝ) (hf : Differentiable ℝ f)
    (p v : ℝ × (Fin N → ℝ)) :
    fderiv ℝ (fun q => f (boxBVJoin N q)) p v = fderiv ℝ f (boxBVJoin N p) (boxBVJoin N v) := by
  have := (hf (boxBVJoin N p)).hasFDerivAt.comp p (boxBVJoin N).hasFDerivAt
  rw [show (fun q => f (boxBVJoin N q)) = f ∘ boxBVJoin N from rfl, this.fderiv]
  rfl

theorem boxBV_norm_tail_le (w : E (N + 1)) :
    ‖(WithLp.toLp 2 (fun i : Fin N => w i.succ) : E N)‖ ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_succ]
  have : 0 ≤ ‖w 0‖ ^ 2 := by positivity
  linarith

end Bridge

section Main

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ} {u : ℝ × (Fin N → ℝ) → ℝ}
  {g : ℝ × (Fin N → ℝ) → Fin N → ℝ} {τ : SignedMeasure (ℝ × (Fin N → ℝ))}
  {u0 uEnd : (Fin N → ℝ) → ℝ} {uLat : ℝ × (Fin N → ℝ) → ℝ}

/-- The `j`-th component of a `C¹` vector field of `E (N + 1)`, seen on `ℝ × ℝᴺ`. -/
private theorem contDiff_component (φ : UnitField (N + 1) (boxBVCell a b T)) (j : Fin (N + 1)) :
    ContDiff ℝ 1 (fun w : ℝ × (Fin N → ℝ) => φ.val (boxBVJoin N w) j) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp φ.regular).comp (boxBVJoin N).contDiff

private theorem tsupport_component (φ : UnitField (N + 1) (boxBVCell a b T)) (j : Fin (N + 1)) :
    tsupport (fun w : ℝ × (Fin N → ℝ) => φ.val (boxBVJoin N w) j) ⊆ boxCylinder a b T := by
  have h1 : tsupport (fun y : E (N + 1) => φ.val y j) ⊆ boxBVCell a b T :=
    (tsupport_comp_subset (g := fun y : E (N + 1) => y j) rfl φ.val).trans φ.inside
  have h2 : tsupport (fun w : ℝ × (Fin N → ℝ) => φ.val (boxBVJoin N w) j) ⊆
      boxBVJoin N ⁻¹' tsupport (fun y : E (N + 1) => φ.val y j) :=
    closure_minimal (fun w hw => subset_tsupport _ hw)
      ((isClosed_tsupport _).preimage (boxBVJoin N).continuous)
  intro w hw
  have := h1 (h2 hw)
  rwa [← boxBVSplit_mem_cylinder_iff, boxBVSplit_join] at this

private theorem norm_component_le (φ : UnitField (N + 1) (boxBVCell a b T)) (j : Fin (N + 1))
    (w : ℝ × (Fin N → ℝ)) : ‖φ.val (boxBVJoin N w) j‖ ≤ 1 :=
  (PiLp.norm_apply_le _ j).trans (φ.bound _)

/-- The bound on the pairing of `u` with the divergence of a unit field. -/
theorem HasBoxBV.integral_mul_div_le (h : HasBoxBV a b T u g τ u0 uEnd uLat)
    (φ : UnitField (N + 1) (boxBVCell a b T)) :
    (∫ x in boxBVCell a b T, u (boxBVSplit x) * div φ.val x) ≤
      (τ.variation univ).toReal + ∑ i, ∫ z, |g z i| ∂boxCylinderMeasure a b T := by
  have hmeas := measurableSet_boxBVCell a b T
  have hcomp : ∀ j, ContDiff ℝ 1 (fun y : E (N + 1) => φ.val y j) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp φ.regular
  have hcs : ∀ j, HasCompactSupport (fun y : E (N + 1) => φ.val y j) := fun j =>
    φ.compact.comp_left (g := fun y : E (N + 1) => y j) rfl
  have hDcont : ∀ j k, Continuous (coordDeriv (fun y : E (N + 1) => φ.val y j) k) := fun j k =>
    ((hcomp j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hDbdd : ∀ j k, ∃ C, ∀ x, ‖coordDeriv (fun y : E (N + 1) => φ.val y j) k x‖ ≤ C :=
    fun j k => by
      have h1 : HasCompactSupport (coordDeriv (fun y : E (N + 1) => φ.val y j) k) :=
        ((hcs j).fderiv ℝ).comp_left (g := fun L : E (N + 1) →L[ℝ] ℝ =>
          L (EuclideanSpace.single k 1)) (by simp)
      exact h1.exists_bound_of_continuous (hDcont j k)
  have hint : Integrable (fun x => u (boxBVSplit x)) (volume.restrict (boxBVCell a b T)) :=
    ((boxBVCellMeasure_measurePreserving a b T).integrable_comp
      h.integrable_u.aestronglyMeasurable).mpr h.integrable_u
  have hterm : ∀ j k, Integrable (fun x => u (boxBVSplit x) *
      coordDeriv (fun y : E (N + 1) => φ.val y j) k x) (volume.restrict (boxBVCell a b T)) :=
    fun j k => by
      obtain ⟨C, hC⟩ := hDbdd j k
      exact hint.mul_bdd (hDcont j k).aestronglyMeasurable (Eventually.of_forall hC)
  have hsplit : (∫ x in boxBVCell a b T, u (boxBVSplit x) * div φ.val x) =
      ∑ j : Fin (N + 1), ∫ x in boxBVCell a b T,
        u (boxBVSplit x) * coordDeriv (fun y : E (N + 1) => φ.val y j) j x := by
    have : ∀ x, u (boxBVSplit x) * div φ.val x =
        ∑ j : Fin (N + 1), u (boxBVSplit x) * coordDeriv (fun y : E (N + 1) => φ.val y j) j x :=
      fun x => by rw [← Finset.mul_sum]; rfl
    simp_rw [this]
    exact integral_finsetSum _ fun j _ => hterm j j
  rw [hsplit, Fin.sum_univ_succ]
  -- derivatives of the components along the join
  have hder : ∀ (j : Fin (N + 1)) (v : ℝ × (Fin N → ℝ)) (x : E (N + 1)),
      fderiv ℝ (fun w : ℝ × (Fin N → ℝ) => φ.val (boxBVJoin N w) j) (boxBVSplit x) v =
        fderiv ℝ (fun y : E (N + 1) => φ.val y j) x (boxBVJoin N v) := by
    intro j v x
    rw [fderiv_comp_boxBVJoin _ ((hcomp j).differentiable one_ne_zero), boxBVJoin_split]
  -- the time term
  set P0 : ℝ × (Fin N → ℝ) → ℝ := fun w => φ.val (boxBVJoin N w) 0 with hP0
  have hP0c : ContDiff ℝ 1 P0 := contDiff_component φ 0
  have hP0z : ∀ x, P0 (0, x) = 0 ∧ P0 (T, x) = 0 := fun x =>
    boxBV_test_time_zero (tsupport_component φ 0) x
  have hT0 : (∫ x in boxBVCell a b T, u (boxBVSplit x) *
      coordDeriv (fun y : E (N + 1) => φ.val y 0) 0 x) = -(∫ᵛ z, P0 z ∂•τ) := by
    have h1 : (∫ x in boxBVCell a b T, u (boxBVSplit x) *
        coordDeriv (fun y : E (N + 1) => φ.val y 0) 0 x) =
        ∫ x in boxBVCell a b T, (fun w => u w * fderiv ℝ P0 w (1, 0)) (boxBVSplit x) := by
      refine setIntegral_congr_fun hmeas fun x _ => ?_
      simp only [hP0]
      rw [hder 0 (1, 0) x, boxBVJoin_time]
      rfl
    have hae : AEStronglyMeasurable (fun w => u w * fderiv ℝ P0 w (1, 0))
        (boxCylinderMeasure a b T) :=
      (h.integrable_u_mul_fderiv hP0c (1, 0)).aestronglyMeasurable
    rw [h1, integral_boxBVCell_comp a b T hae]
    exact h.time_weak hP0c (fun x => (hP0z x).1) (fun x => (hP0z x).2)
  have hVal : ‖∫ᵛ z, P0 z ∂•τ‖ ≤ (τ.variation univ).toReal := by
    have := VectorMeasure.norm_integral_le_of_norm_le_const (μ := τ)
      (B := ContinuousLinearMap.lsmul ℝ ℝ) (f := P0) (C := 1)
      (Eventually.of_forall fun w => norm_component_le φ 0 w)
    simpa [Measure.real] using this
  -- the spatial terms
  set P : Fin N → ℝ × (Fin N → ℝ) → ℝ := fun i w => φ.val (boxBVJoin N w) i.succ with hP
  have hPc : ∀ i, ContDiff ℝ 1 (P i) := fun i => contDiff_component φ i.succ
  have hS : ∀ i : Fin N, (∫ x in boxBVCell a b T, u (boxBVSplit x) *
      coordDeriv (fun y : E (N + 1) => φ.val y i.succ) i.succ x) =
      -(∫ z, g z i * P i z ∂boxCylinderMeasure a b T) := by
    intro i
    have h1 : (∫ x in boxBVCell a b T, u (boxBVSplit x) *
        coordDeriv (fun y : E (N + 1) => φ.val y i.succ) i.succ x) =
        ∫ x in boxBVCell a b T, (fun w => u w * fderiv ℝ (P i) w (0, Pi.single i 1))
          (boxBVSplit x) := by
      refine setIntegral_congr_fun hmeas fun x _ => ?_
      simp only [hP]
      rw [hder i.succ (0, Pi.single i 1) x, boxBVJoin_space]
      rfl
    have hae : AEStronglyMeasurable (fun w => u w * fderiv ℝ (P i) w (0, Pi.single i 1))
        (boxCylinderMeasure a b T) :=
      (h.integrable_u_mul_fderiv (hPc i) _).aestronglyMeasurable
    rw [h1, integral_boxBVCell_comp a b T hae]
    exact h.space_weak (hPc i) i (fun z hz =>
      boxBV_test_lateral_zero (tsupport_component φ i.succ) i z hz)
  have hgP : ∀ i, Integrable (fun z => g z i * P i z) (boxCylinderMeasure a b T) := fun i =>
    boxBV_integrable_mul_continuous a b T (h.integrable_g i) (hPc i).continuous
  have hsumS : (∑ i : Fin N, ∫ x in boxBVCell a b T, u (boxBVSplit x) *
      coordDeriv (fun y : E (N + 1) => φ.val y i.succ) i.succ x) =
      -(∫ z, ∑ i : Fin N, g z i * P i z ∂boxCylinderMeasure a b T) := by
    rw [integral_finsetSum _ fun i _ => hgP i, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hS i
  have hsumI : Integrable (fun z => ∑ i : Fin N, g z i * P i z) (boxCylinderMeasure a b T) :=
    integrable_finsetSum _ fun i _ => hgP i
  have hpt : ∀ z, |∑ i : Fin N, g z i * P i z| ≤ ∑ i, |g z i| := by
    intro z
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    calc |g z i| * |P i z| ≤ |g z i| * 1 :=
          mul_le_mul_of_nonneg_left (by simpa [hP] using norm_component_le φ i.succ z)
            (abs_nonneg _)
      _ = |g z i| := mul_one _
  have hgabs : ∀ i, Integrable (fun z => |g z i|) (boxCylinderMeasure a b T) := fun i =>
    (h.integrable_g i).abs
  have hspaceBound : -(∫ z, ∑ i : Fin N, g z i * P i z ∂boxCylinderMeasure a b T) ≤
      ∑ i, ∫ z, |g z i| ∂boxCylinderMeasure a b T := by
    rw [← integral_finsetSum _ fun i _ => hgabs i, ← integral_neg]
    refine integral_mono hsumI.neg (integrable_finsetSum _ fun i _ => hgabs i) fun z => ?_
    have := hpt z
    linarith [neg_abs_le (∑ i : Fin N, g z i * P i z)]
  rw [hT0, hsumS]
  have := neg_le_abs (∫ᵛ z, P0 z ∂•τ)
  rw [Real.norm_eq_abs] at hVal
  linarith

/-- **Anisotropic bounded variation on the box cylinder implies `MemBV`** on the cell
`(0,T) × Ω ⊆ E (N + 1)`: `u` is integrable and its isotropic variation is at most the total
variation of the time measure plus the `L¹` norm of the gradient (sum of the components). -/
theorem HasBoxBV.memBV (h : HasBoxBV a b T u g τ u0 uEnd uLat) :
    MemBV (boxBVCell a b T) (fun x => u (boxBVSplit x)) ∧
      variation (boxBVCell a b T) (fun x => u (boxBVSplit x)) ≤
        τ.variation univ + ENNReal.ofReal (∑ i, ∫ z, |g z i| ∂boxCylinderMeasure a b T) := by
  have hfin : τ.variation univ ≠ ⊤ := measure_ne_top _ _
  have hG : 0 ≤ ∑ i, ∫ z, |g z i| ∂boxCylinderMeasure a b T :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun z => abs_nonneg _
  have hle : variation (boxBVCell a b T) (fun x => u (boxBVSplit x)) ≤
      τ.variation univ + ENNReal.ofReal (∑ i, ∫ z, |g z i| ∂boxCylinderMeasure a b T) := by
    refine iSup_le fun φ => ?_
    calc ENNReal.ofReal (∫ x in boxBVCell a b T, u (boxBVSplit x) * div φ.val x)
        ≤ ENNReal.ofReal ((τ.variation univ).toReal +
          ∑ i, ∫ z, |g z i| ∂boxCylinderMeasure a b T) :=
          ENNReal.ofReal_le_ofReal (h.integral_mul_div_le φ)
      _ = τ.variation univ + ENNReal.ofReal (∑ i, ∫ z, |g z i| ∂boxCylinderMeasure a b T) := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hG, ENNReal.ofReal_toReal hfin]
  refine ⟨⟨?_, lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hfin.lt_top, ENNReal.ofReal_lt_top⟩)⟩,
    hle⟩
  exact ((boxBVCellMeasure_measurePreserving a b T).integrable_comp
    h.integrable_u.aestronglyMeasurable).mpr h.integrable_u

end Main

section Compactness

variable {N : ℕ}

/-- The corners `(0, a)` and `(T, b)` of the cell, as points of `E (N + 1)`. -/
def boxBVLower (a : Fin N → ℝ) : E (N + 1) := WithLp.toLp 2 (Fin.cons 0 a)

/-- The upper corner `(T, b)` of the cell, as a point of `E (N + 1)`. -/
def boxBVUpper (b : Fin N → ℝ) (T : ℝ) : E (N + 1) := WithLp.toLp 2 (Fin.cons T b)

/-- The cell is the coordinate box of `bv_box_compactness`. -/
theorem boxBVCell_eq_box (a b : Fin N → ℝ) (T : ℝ) :
    boxBVCell a b T = {x : E (N + 1) | ∀ j, x j ∈ Ioo (boxBVLower a j) (boxBVUpper b T j)} := by
  ext x
  simp only [boxBVCell, boxBVSplit, boxCylinder, mem_preimage, mem_prod, mem_boxOpen,
    Set.mem_ofPred_eq, Fin.forall_fin_succ]
  simp [boxBVLower, boxBVUpper]

variable {a b : Fin N → ℝ} {T : ℝ}

/-- `MemBV` on the coordinate box. -/
theorem HasBoxBV.memBV_box {u : ℝ × (Fin N → ℝ) → ℝ} {g : ℝ × (Fin N → ℝ) → Fin N → ℝ}
    {τ : SignedMeasure (ℝ × (Fin N → ℝ))} {u0 uEnd : (Fin N → ℝ) → ℝ}
    {uLat : ℝ × (Fin N → ℝ) → ℝ} (h : HasBoxBV a b T u g τ u0 uEnd uLat) :
    MemBV {x : E (N + 1) | ∀ j, x j ∈ Ioo (boxBVLower a j) (boxBVUpper b T j)}
      (fun x => u (boxBVSplit x)) := by
  rw [← boxBVCell_eq_box]
  exact h.memBV.1

/-- **Compactness for the class `HasBoxBV`.** A sequence bounded in `L¹(Q_T)` with bounded total
variation of the time measures and bounded `L¹` norm of the gradients has a subsequence that
converges in `L¹(Q_T)` (in the coordinates of `E (N + 1)`) to a `MemBV` limit. -/
theorem hasBoxBV_compactness {u : ℕ → ℝ × (Fin N → ℝ) → ℝ}
    {g : ℕ → ℝ × (Fin N → ℝ) → Fin N → ℝ} {τ : ℕ → SignedMeasure (ℝ × (Fin N → ℝ))}
    {u0 uEnd : ℕ → (Fin N → ℝ) → ℝ} {uLat : ℕ → ℝ × (Fin N → ℝ) → ℝ}
    (h : ∀ k, HasBoxBV a b T (u k) (g k) (τ k) (u0 k) (uEnd k) (uLat k)) {M : ℝ}
    (hM : ∀ k, (∫ z, |u k z| ∂boxCylinderMeasure a b T) + ((τ k).variation univ).toReal +
      ∑ i, ∫ z, |g k z i| ∂boxCylinderMeasure a b T ≤ M) :
    ∃ (v : E (N + 1) → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      MemBV (boxBVCell a b T) v ∧
      Tendsto (fun k => eLpNorm (fun x => u (φ k) (boxBVSplit x) - v x) 1
        (volume.restrict (boxBVCell a b T))) atTop (𝓝 0) := by
  have hbound : (⨆ k, (eLpNorm (fun x => u k (boxBVSplit x)) 1
      (volume.restrict {x : E (N + 1) | ∀ j, x j ∈ Ioo (boxBVLower a j) (boxBVUpper b T j)}) +
      variation {x : E (N + 1) | ∀ j, x j ∈ Ioo (boxBVLower a j) (boxBVUpper b T j)}
        (fun x => u k (boxBVSplit x)))) < ⊤ := by
    refine lt_of_le_of_lt (iSup_le fun k => ?_) (ENNReal.ofReal_lt_top (r := M))
    rw [← boxBVCell_eq_box]
    have hmem := (h k).memBV
    have hint := (h k).integrable_u
    have e1 : eLpNorm (fun x => u k (boxBVSplit x)) 1 (volume.restrict (boxBVCell a b T)) =
        ENNReal.ofReal (∫ z, |u k z| ∂boxCylinderMeasure a b T) := by
      have hI : Integrable (fun x => u k (boxBVSplit x)) (volume.restrict (boxBVCell a b T)) :=
        hmem.1.1
      have hc : ∫ x in boxBVCell a b T, ‖u k (boxBVSplit x)‖ =
          ∫ z, |u k z| ∂boxCylinderMeasure a b T := by
        have := integral_boxBVCell_comp a b T (H := fun w => |u k w|)
          hint.abs.aestronglyMeasurable
        simpa [Real.norm_eq_abs] using this
      rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hI, hc]
      exact hI.aestronglyMeasurable
    have hG : 0 ≤ ∑ i, ∫ z, |g k z i| ∂boxCylinderMeasure a b T :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun z => abs_nonneg _
    have hI0 : 0 ≤ ∫ z, |u k z| ∂boxCylinderMeasure a b T := integral_nonneg fun z => abs_nonneg _
    have hfin : (τ k).variation univ ≠ ⊤ := measure_ne_top _ _
    calc eLpNorm (fun x => u k (boxBVSplit x)) 1 (volume.restrict (boxBVCell a b T)) +
          variation (boxBVCell a b T) (fun x => u k (boxBVSplit x))
        ≤ ENNReal.ofReal (∫ z, |u k z| ∂boxCylinderMeasure a b T) +
          ((τ k).variation univ +
            ENNReal.ofReal (∑ i, ∫ z, |g k z i| ∂boxCylinderMeasure a b T)) := by
          rw [e1]; exact add_le_add_right hmem.2 _
      _ = ENNReal.ofReal ((∫ z, |u k z| ∂boxCylinderMeasure a b T) +
            ((τ k).variation univ).toReal +
            ∑ i, ∫ z, |g k z i| ∂boxCylinderMeasure a b T) := by
          rw [ENNReal.ofReal_add (add_nonneg hI0 ENNReal.toReal_nonneg) hG,
            ENNReal.ofReal_add hI0 ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin, add_assoc]
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (hM k)
  obtain ⟨v, φ, hφ, hv, hconv, -⟩ := bv_box_compactness (fun k => (h k).memBV_box) hbound
  refine ⟨v, φ, hφ, ?_, ?_⟩
  · rwa [boxBVCell_eq_box]
  · rw [boxBVCell_eq_box]
    exact hconv

end Compactness

end

end AnalysisBase.BoundedVariation
