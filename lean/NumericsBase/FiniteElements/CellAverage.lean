/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import NumericsBase.FiniteElements.MeshNestedP0

/-!
# The cell-average projection onto piecewise constants

For a periodic simplicial mesh `T : Mesh d`, `Mesh.cellAverage T g` is the projection `Π g` of the
paper: on the interior of each cell it is the average of `g` over the cell, and it is `0` on the
cell faces (a null set). The definition is the challenge's `Mesh.cellAverage`, verbatim.

Results (for `g` integrable on the cube unless stated otherwise; the cube measure is
`cubeMeasure d`):

* `Π g ∈ V⁰`, and `Π` is linear;
* `∫ Πg · w = ∫ g · w` for `w ∈ V⁰`, in particular `∫ Πg = ∫ g`;
* `‖Πg‖_p ≤ ‖g‖_p` for `1 ≤ p ≤ ∞` (Jensen on each cell);
* `c ≤ g` a.e. implies `c ≤ Πg` a.e., likewise for upper bounds; `Π g ∈ V⁰₊` if `g ≥ 0`;
* `Π` fixes `V⁰` almost everywhere;
* `Π_T g → g` in `L^p`, `1 ≤ p < ∞`, uniformly in the meshes of size `→ 0`
  (`Mesh.tendsto_cellAverage`): uniform continuity for `g` continuous with compact support,
  then density of such functions and the contraction.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace NumericsBase.FiniteElements

noncomputable section

variable {d : ℕ}

/-- The mean `|K_i|⁻¹ ∫_{K_i} g` of `g` over the `i`-th cell. -/
def Mesh.cellMean (T : Mesh d) (g : (Fin d → ℝ) → ℝ) (i : Fin T.card) : ℝ :=
  (volume (T.cell i)).toReal⁻¹ * ∫ y in T.cell i, g y

/-- The cell-average projection `Π g`: on the interior of each cell, the average of `g` over the
cell; `0` on the faces, a null set. It is the paper's projection only for `g` integrable on the
cube: otherwise Lean's integral is `0`. Same as the challenge's `Mesh.cellAverage`. -/
def Mesh.cellAverage (T : Mesh d) (g : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ := fun x =>
  ∑ i, (interior (T.cell i)).indicator
    (fun _ => (volume (T.cell i)).toReal⁻¹ * ∫ y in T.cell i, g y) x

/-! ### Basic properties -/

theorem Mesh.volume_toReal_cell_pos (T : Mesh d) (i : Fin T.card) :
    0 < (volume (T.cell i)).toReal :=
  ENNReal.toReal_pos (T.volume_cell_pos i).ne' (T.volume_cell_lt_top i).ne

theorem Mesh.cellAverage_of_mem_interior (T : Mesh d) (g : (Fin d → ℝ) → ℝ) {i : Fin T.card}
    {x : Fin d → ℝ} (hx : x ∈ interior (T.cell i)) : T.cellAverage g x = T.cellMean g i := by
  unfold Mesh.cellAverage
  rw [Finset.sum_eq_single i]
  · rw [Set.indicator_of_mem hx]
    rfl
  · intro j _ hj
    exact Set.indicator_of_notMem
      (fun hjx => hj (T.eq_of_mem_cell_of_mem_interior (interior_subset hx) hjx).symm) _
  · simp

/-- Almost everywhere on each cell, `Π g` is the mean of `g` over the cell. -/
theorem Mesh.ae_cellAverage_eq (T : Mesh d) (g : (Fin d → ℝ) → ℝ) :
    ∀ᵐ x ∂cubeMeasure d, ∀ i, x ∈ T.cell i → T.cellAverage g x = T.cellMean g i := by
  filter_upwards [T.ae_cube_exists_cell] with x ⟨k, hk, hu⟩ i hi
  rw [hu i hi]
  exact T.cellAverage_of_mem_interior g hk

/-- An almost-everywhere statement on the cube, for points of a cell, holds almost everywhere
on the cell. -/
theorem Mesh.ae_restrict_cell {T : Mesh d} {i : Fin T.card} {P : (Fin d → ℝ) → Prop}
    (h : ∀ᵐ x ∂cubeMeasure d, x ∈ T.cell i → P x) :
    ∀ᵐ x ∂volume.restrict (T.cell i), P x := by
  rw [cubeMeasure_eq_Icc] at h
  have h' : ∀ᵐ x ∂volume.restrict (T.cell i), x ∈ T.cell i → P x :=
    Filter.Eventually.filter_mono (ae_mono (Measure.restrict_mono (T.cell_subset_Icc i) le_rfl)) h
  filter_upwards [h', ae_restrict_mem (T.measurableSet_cell i)] with x h1 h2 using h1 h2

instance Mesh.isFiniteMeasure_restrict_cell (T : Mesh d) (i : Fin T.card) :
    IsFiniteMeasure (volume.restrict (T.cell i)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact T.volume_cell_lt_top i⟩

theorem Mesh.integrableOn_cell {T : Mesh d} {g : (Fin d → ℝ) → ℝ}
    (hg : Integrable g (cubeMeasure d)) (i : Fin T.card) : IntegrableOn g (T.cell i) := by
  rw [cubeMeasure_eq_Icc] at hg
  exact hg.mono_measure (Measure.restrict_mono (T.cell_subset_Icc i) le_rfl)

/-- **`Π g ∈ V⁰`.** -/
theorem Mesh.isP0_cellAverage (T : Mesh d) (g : (Fin d → ℝ) → ℝ) : T.IsP0 (T.cellAverage g) :=
  fun i => ⟨T.cellMean g i, by
    filter_upwards [T.ae_cellAverage_eq g] with x hx hxi using hx i hxi⟩

theorem Mesh.memLp_cellAverage (T : Mesh d) (g : (Fin d → ℝ) → ℝ) (p : ℝ≥0∞) :
    MemLp (T.cellAverage g) p (cubeMeasure d) :=
  (T.isP0_cellAverage g).memLp p

theorem Mesh.integrable_cellAverage (T : Mesh d) (g : (Fin d → ℝ) → ℝ) :
    Integrable (T.cellAverage g) (cubeMeasure d) :=
  memLp_one_iff_integrable.1 (T.memLp_cellAverage g 1)

/-! ### Linearity -/

theorem Mesh.cellAverage_add (T : Mesh d) {g h : (Fin d → ℝ) → ℝ}
    (hg : Integrable g (cubeMeasure d)) (hh : Integrable h (cubeMeasure d)) :
    T.cellAverage (g + h) = T.cellAverage g + T.cellAverage h := by
  funext x
  simp only [Mesh.cellAverage, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : x ∈ interior (T.cell i)
  · simp only [Set.indicator_of_mem hx, Pi.add_apply]
    rw [integral_add (T.integrableOn_cell hg i) (T.integrableOn_cell hh i), mul_add]
  · simp [Set.indicator_of_notMem hx]

theorem Mesh.cellAverage_smul (T : Mesh d) (a : ℝ) (g : (Fin d → ℝ) → ℝ) :
    T.cellAverage (a • g) = a • T.cellAverage g := by
  funext x
  simp only [Mesh.cellAverage, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : x ∈ interior (T.cell i)
  · simp only [Set.indicator_of_mem hx, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul]
    ring
  · simp [Set.indicator_of_notMem hx]

theorem Mesh.cellAverage_sub (T : Mesh d) {g h : (Fin d → ℝ) → ℝ}
    (hg : Integrable g (cubeMeasure d)) (hh : Integrable h (cubeMeasure d)) :
    T.cellAverage (g - h) = T.cellAverage g - T.cellAverage h := by
  have : g - h = g + (-1 : ℝ) • h := by
    funext x
    simp [sub_eq_add_neg]
  rw [this, T.cellAverage_add hg (hh.smul (-1 : ℝ)), T.cellAverage_smul]
  funext x
  simp [sub_eq_add_neg]

/-! ### Orthogonality, mass, and `V⁰` is fixed -/

theorem Mesh.setIntegral_cell_cellAverage_mul (T : Mesh d) (g w : (Fin d → ℝ) → ℝ)
    {i : Fin T.card} {c : ℝ} (hc : ∀ᵐ x ∂cubeMeasure d, x ∈ T.cell i → w x = c) :
    ∫ x in T.cell i, T.cellAverage g x * w x = ∫ x in T.cell i, g x * w x := by
  have hae : ∀ᵐ x ∂cubeMeasure d, x ∈ T.cell i →
      T.cellAverage g x = T.cellMean g i ∧ w x = c := by
    filter_upwards [T.ae_cellAverage_eq g, hc] with x h1 h2 hx using ⟨h1 i hx, h2 hx⟩
  have hae' := Mesh.ae_restrict_cell hae
  have hA := T.volume_toReal_cell_pos i
  have e1 : ∫ x in T.cell i, T.cellAverage g x * w x = ∫ x in T.cell i, T.cellMean g i * c :=
    integral_congr_ae (by filter_upwards [hae'] with x hx using by rw [hx.1, hx.2])
  have e2 : ∫ x in T.cell i, g x * w x = ∫ x in T.cell i, g x * c :=
    integral_congr_ae (by filter_upwards [hae'] with x hx using by rw [hx.2])
  rw [e1, e2, setIntegral_const, integral_mul_const, Measure.real, smul_eq_mul, Mesh.cellMean]
  field_simp

theorem Mesh.integrable_cellAverage_mul (T : Mesh d) (g : (Fin d → ℝ) → ℝ)
    {w : (Fin d → ℝ) → ℝ} (hw : T.IsP0 w) :
    Integrable (fun x => T.cellAverage g x * w x) (cubeMeasure d) :=
  memLp_one_iff_integrable.1 (((T.isP0_cellAverage g).mul hw).memLp 1)

theorem Mesh.integrable_mul_isP0 (T : Mesh d) {g w : (Fin d → ℝ) → ℝ}
    (hg : Integrable g (cubeMeasure d)) (hw : T.IsP0 w) :
    Integrable (fun x => g x * w x) (cubeMeasure d) := by
  obtain ⟨C, hC⟩ := hw.ae_bound
  exact (hg.bdd_mul hw.aestronglyMeasurable hC).congr
    (Filter.Eventually.of_forall fun x => mul_comm _ _)

/-- **`Π` is the orthogonal projection onto `V⁰`:** `∫ Πg · w = ∫ g · w` for every `w ∈ V⁰`. -/
theorem Mesh.integral_cellAverage_mul (T : Mesh d) {g w : (Fin d → ℝ) → ℝ}
    (hg : Integrable g (cubeMeasure d)) (hw : T.IsP0 w) :
    ∫ x, T.cellAverage g x * w x ∂cubeMeasure d = ∫ x, g x * w x ∂cubeMeasure d := by
  choose c hc using hw
  have hw' : T.IsP0 w := fun i => ⟨c i, hc i⟩
  have hI1 := T.integrable_cellAverage_mul g hw'
  have hI2 := T.integrable_mul_isP0 hg hw'
  rw [cubeMeasure_eq_Icc] at hI1 hI2 ⊢
  rw [T.setIntegral_Icc_eq_sum_cell hI1, T.setIntegral_Icc_eq_sum_cell hI2]
  exact Finset.sum_congr rfl fun i _ => T.setIntegral_cell_cellAverage_mul g w (hc i)

/-- `∫ Πg = ∫ g`. -/
theorem Mesh.integral_cellAverage (T : Mesh d) {g : (Fin d → ℝ) → ℝ}
    (hg : Integrable g (cubeMeasure d)) :
    ∫ x, T.cellAverage g x ∂cubeMeasure d = ∫ x, g x ∂cubeMeasure d := by
  simpa using T.integral_cellAverage_mul hg (T.isP0_const 1)

/-- `Π` fixes `V⁰` (almost everywhere). -/
theorem Mesh.cellAverage_eq_of_isP0 (T : Mesh d) {w : (Fin d → ℝ) → ℝ} (hw : T.IsP0 w) :
    T.cellAverage w =ᵐ[cubeMeasure d] w := by
  choose c hc using hw
  have hmean : ∀ i, T.cellMean w i = c i := by
    intro i
    have hA := T.volume_toReal_cell_pos i
    have : ∫ y in T.cell i, w y = ∫ y in T.cell i, c i :=
      integral_congr_ae (Mesh.ae_restrict_cell (hc i))
    rw [Mesh.cellMean, this, setIntegral_const, Measure.real, smul_eq_mul]
    field_simp
  filter_upwards [T.ae_cube_exists_cell, ae_all_iff.2 hc] with x ⟨i, hi, _⟩ hx
  rw [T.cellAverage_of_mem_interior w hi, hmean, hx i (interior_subset hi)]

/-! ### Bounds and positivity -/

private theorem cellMean_ge (T : Mesh d) {g : (Fin d → ℝ) → ℝ} (hg : Integrable g (cubeMeasure d))
    {c : ℝ} (h : ∀ᵐ x ∂cubeMeasure d, c ≤ g x) (i : Fin T.card) : c ≤ T.cellMean g i := by
  have hA := T.volume_toReal_cell_pos i
  have h' := Mesh.ae_restrict_cell (T := T) (i := i) (by filter_upwards [h] with x hx _ using hx)
  have : ∫ y in T.cell i, c ≤ ∫ y in T.cell i, g y :=
    integral_mono_ae (integrable_const c) (T.integrableOn_cell hg i) (by
      filter_upwards [h'] with x hx using hx)
  rw [setIntegral_const, Measure.real, smul_eq_mul] at this
  rw [Mesh.cellMean, ← div_eq_inv_mul, le_div_iff₀ hA]
  linarith

private theorem cellMean_le (T : Mesh d) {g : (Fin d → ℝ) → ℝ} (hg : Integrable g (cubeMeasure d))
    {c : ℝ} (h : ∀ᵐ x ∂cubeMeasure d, g x ≤ c) (i : Fin T.card) : T.cellMean g i ≤ c := by
  have := cellMean_ge T (g := -g) hg.neg (c := -c)
    (by filter_upwards [h] with x hx using by simpa using hx) i
  simp only [Mesh.cellMean] at this ⊢
  simp only [Pi.neg_apply, integral_neg, mul_neg] at this
  linarith

/-- **Lower bound.** If `c ≤ g` almost everywhere then `c ≤ Πg` almost everywhere. In particular
`Π` is positive. -/
theorem Mesh.le_cellAverage (T : Mesh d) {g : (Fin d → ℝ) → ℝ} (hg : Integrable g (cubeMeasure d))
    {c : ℝ} (h : ∀ᵐ x ∂cubeMeasure d, c ≤ g x) : ∀ᵐ x ∂cubeMeasure d, c ≤ T.cellAverage g x := by
  filter_upwards [T.ae_cube_exists_cell] with x ⟨i, hi, _⟩
  rw [T.cellAverage_of_mem_interior g hi]
  exact cellMean_ge T hg h i

/-- **Upper bound.** If `g ≤ c` almost everywhere then `Πg ≤ c` almost everywhere. -/
theorem Mesh.cellAverage_le (T : Mesh d) {g : (Fin d → ℝ) → ℝ} (hg : Integrable g (cubeMeasure d))
    {c : ℝ} (h : ∀ᵐ x ∂cubeMeasure d, g x ≤ c) : ∀ᵐ x ∂cubeMeasure d, T.cellAverage g x ≤ c := by
  filter_upwards [T.ae_cube_exists_cell] with x ⟨i, hi, _⟩
  rw [T.cellAverage_of_mem_interior g hi]
  exact cellMean_le T hg h i

/-- Positivity: if `g ≥ 0` almost everywhere then `Πg ∈ V⁰₊`. (No integrability is needed: the
integral of a non-integrable function is `0`.) -/
theorem Mesh.isP0Nonneg_cellAverage (T : Mesh d) {g : (Fin d → ℝ) → ℝ}
    (h : ∀ᵐ x ∂cubeMeasure d, 0 ≤ g x) : T.IsP0Nonneg (T.cellAverage g) := by
  refine ⟨T.isP0_cellAverage g, ?_⟩
  filter_upwards [T.ae_cube_exists_cell] with x ⟨i, hi, _⟩
  rw [T.cellAverage_of_mem_interior g hi, Mesh.cellMean]
  have : 0 ≤ ∫ y in T.cell i, g y :=
    integral_nonneg_of_ae (Mesh.ae_restrict_cell (by filter_upwards [h] with x hx _ using hx))
  have := (T.volume_toReal_cell_pos i).le
  positivity

/-! ### `L^p` contraction -/

/-- Jensen's inequality on one cell: `|K| · |mean_K g|^q ≤ ∫_K |g|^q` for `q ≥ 1`. -/
private theorem cellMean_rpow_le (T : Mesh d) {g : (Fin d → ℝ) → ℝ} {q : ℝ} {i : Fin T.card}
    (hq : 1 ≤ q)
    (hg : IntegrableOn g (T.cell i)) (hgq : IntegrableOn (fun x => ‖g x‖ ^ q) (T.cell i)) :
    (volume (T.cell i)).toReal * ‖T.cellMean g i‖ ^ q ≤ ∫ x in T.cell i, ‖g x‖ ^ q := by
  have hA := T.volume_toReal_cell_pos i
  haveI : NeZero (volume.restrict (T.cell i)) :=
    ⟨fun h => (T.volume_cell_pos i).ne' (by simpa using congrArg (fun m => m Set.univ) h)⟩
  have hJ := (convexOn_rpow hq).map_average_le (μ := volume.restrict (T.cell i))
    (f := fun x => ‖g x‖) (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith))
    isClosed_Ici (Filter.Eventually.of_forall fun x => norm_nonneg _) hg.norm hgq
  simp only [Function.comp_def, average_eq, smul_eq_mul, Measure.real,
    Measure.restrict_apply_univ] at hJ
  have h1 : ‖T.cellMean g i‖ ≤ (volume (T.cell i)).toReal⁻¹ * ∫ x in T.cell i, ‖g x‖ := by
    rw [Mesh.cellMean, norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos hA]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.2 hA.le)
  have h2 := Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith : (0 : ℝ) ≤ q)
  calc (volume (T.cell i)).toReal * ‖T.cellMean g i‖ ^ q
      ≤ (volume (T.cell i)).toReal * ((volume (T.cell i)).toReal⁻¹ * ∫ x in T.cell i, ‖g x‖ ^ q) :=
        mul_le_mul_of_nonneg_left (h2.trans hJ) hA.le
    _ = _ := by field_simp

/-- **`L^p` contraction (finite `p`).** For `1 ≤ p < ∞` and `g ∈ L^p`, `‖Πg‖_p ≤ ‖g‖_p`. -/
theorem Mesh.eLpNorm_cellAverage_le_of_ne_top (T : Mesh d) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    {g : (Fin d → ℝ) → ℝ} (hg : MemLp g p (cubeMeasure d)) :
    eLpNorm (T.cellAverage g) p (cubeMeasure d) ≤ eLpNorm g p (cubeMeasure d) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hpt hp
    simpa using this
  have hCA := T.memLp_cellAverage g p
  have hint1 := hCA.integrable_norm_rpow hp0 hpt
  have hint2 := hg.integrable_norm_rpow hp0 hpt
  have hgint : Integrable g (cubeMeasure d) := hg.integrable hp
  have key : ∫ x, ‖T.cellAverage g x‖ ^ p.toReal ∂cubeMeasure d
      ≤ ∫ x, ‖g x‖ ^ p.toReal ∂cubeMeasure d := by
    rw [cubeMeasure_eq_Icc] at hint1 hint2 ⊢
    rw [T.setIntegral_Icc_eq_sum_cell hint1, T.setIntegral_Icc_eq_sum_cell hint2]
    refine Finset.sum_le_sum fun i _ => ?_
    have e : ∫ x in T.cell i, ‖T.cellAverage g x‖ ^ p.toReal
        = (volume (T.cell i)).toReal * ‖T.cellMean g i‖ ^ p.toReal := by
      have : ∫ x in T.cell i, ‖T.cellAverage g x‖ ^ p.toReal
          = ∫ x in T.cell i, ‖T.cellMean g i‖ ^ p.toReal :=
        integral_congr_ae (Mesh.ae_restrict_cell (by
          filter_upwards [T.ae_cellAverage_eq g] with x hx hxi using by rw [hx i hxi]))
      rw [this, setIntegral_const, Measure.real, smul_eq_mul]
    rw [e]
    exact cellMean_rpow_le T hq (T.integrableOn_cell hgint i)
      (hint2.mono_measure (Measure.restrict_mono (T.cell_subset_Icc i) le_rfl))
  rw [hCA.eLpNorm_eq_integral_rpow_norm hp0 hpt, hg.eLpNorm_eq_integral_rpow_norm hp0 hpt]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun x => ?_) key ?_)
  · positivity
  · exact inv_nonneg.2 (by linarith)

/-- **`L^∞` contraction.** -/
theorem Mesh.eLpNorm_cellAverage_le_top (T : Mesh d) {g : (Fin d → ℝ) → ℝ}
    (hg : MemLp g ∞ (cubeMeasure d)) :
    eLpNorm (T.cellAverage g) ∞ (cubeMeasure d) ≤ eLpNorm g ∞ (cubeMeasure d) := by
  have hfin : eLpNormEssSup g (cubeMeasure d) ≠ ∞ := by
    have := hg.eLpNorm_ne_top
    rwa [eLpNorm_exponent_top hg.aestronglyMeasurable] at this
  set M := (eLpNormEssSup g (cubeMeasure d)).toReal with hM
  have hgM : ∀ᵐ x ∂cubeMeasure d, ‖g x‖ ≤ M := by
    filter_upwards [enorm_ae_le_eLpNormEssSup g (cubeMeasure d)] with x hx
    have := ENNReal.toReal_mono hfin hx
    simpa using this
  have hbound : ∀ᵐ x ∂cubeMeasure d, ‖T.cellAverage g x‖ ≤ M := by
    filter_upwards [T.ae_cube_exists_cell] with x ⟨i, hi, _⟩
    rw [T.cellAverage_of_mem_interior g hi, Mesh.cellMean]
    have hA := T.volume_toReal_cell_pos i
    have h1 : ‖∫ y in T.cell i, g y‖ ≤ M * (volume (T.cell i)).toReal := by
      have := norm_integral_le_of_norm_le_const (μ := volume.restrict (T.cell i)) (f := g)
        (C := M) (Mesh.ae_restrict_cell (by filter_upwards [hgM] with x hx _ using hx))
      simpa [Measure.real, Measure.restrict_apply_univ] using this
    rw [norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos hA]
    calc (volume (T.cell i)).toReal⁻¹ * ‖∫ y in T.cell i, g y‖
        ≤ (volume (T.cell i)).toReal⁻¹ * (M * (volume (T.cell i)).toReal) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hA.le)
      _ = M := by field_simp
  rw [eLpNorm_exponent_top (T.memLp_cellAverage g ∞).aestronglyMeasurable,
    eLpNorm_exponent_top hg.aestronglyMeasurable]
  calc eLpNormEssSup (T.cellAverage g) (cubeMeasure d) ≤ ENNReal.ofReal M :=
        eLpNormEssSup_le_of_ae_bound hbound
    _ = eLpNormEssSup g (cubeMeasure d) := ENNReal.ofReal_toReal hfin

/-- **`L^p` contraction**, `1 ≤ p ≤ ∞`: `‖Πg‖_p ≤ ‖g‖_p` for `g ∈ L^p` of the cube. -/
theorem Mesh.eLpNorm_cellAverage_le (T : Mesh d) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : (Fin d → ℝ) → ℝ} (hg : MemLp g p (cubeMeasure d)) :
    eLpNorm (T.cellAverage g) p (cubeMeasure d) ≤ eLpNorm g p (cubeMeasure d) := by
  by_cases hpt : p = ∞
  · subst hpt
    exact T.eLpNorm_cellAverage_le_top hg
  · exact T.eLpNorm_cellAverage_le_of_ne_top hp hpt hg

/-! ### Convergence as the mesh size tends to zero -/

private theorem norm_le_euclideanNorm (p : Fin d → ℝ) : ‖p‖ ≤ euclideanNorm p := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  calc p i ^ 2 = p i * p i := sq _
    _ ≤ dotProduct p p :=
        Finset.single_le_sum (f := fun j => p j * p j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ i)

/-- For a uniformly continuous function, `Π g` is uniformly close to `g` on meshes of small
size. -/
theorem Mesh.exists_size_lt_ae_norm_cellAverage_sub_le {φ : (Fin d → ℝ) → ℝ}
    (hφ : UniformContinuousOn φ (Set.Icc (0 : Fin d → ℝ) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ T : Mesh d, T.size < δ →
      ∀ᵐ x ∂cubeMeasure d, ‖T.cellAverage φ x - φ x‖ ≤ ε := by
  obtain ⟨δ, hδ, hφδ⟩ := Metric.uniformContinuousOn_iff.1 hφ ε hε
  refine ⟨δ, hδ, fun T hT => ?_⟩
  filter_upwards [T.ae_cube_exists_cell] with x ⟨i, hi, _⟩
  rw [T.cellAverage_of_mem_interior φ hi]
  have hxI : x ∈ Set.Icc (0 : Fin d → ℝ) 1 := T.cell_subset_Icc i (interior_subset hi)
  have hA := T.volume_toReal_cell_pos i
  have hxK : x ∈ T.cell i := interior_subset hi
  have hint : IntegrableOn φ (T.cell i) :=
    (hφ.continuousOn.mono (T.cell_subset_Icc i)).integrableOn_compact (T.isCompact_cell i)
  have hbd : ∀ y ∈ T.cell i, ‖φ y - φ x‖ ≤ ε := by
    intro y hy
    have h1 : dist y x < δ := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt ((norm_le_euclideanNorm _).trans
        ((T.euclideanNorm_sub_le_diam i hy hxK).trans (T.diam_le_size i))) hT
    have := hφδ y (T.cell_subset_Icc i hy) x hxI h1
    rw [dist_eq_norm] at this
    exact this.le
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun y => φ y - φ x)
    (T.volume_cell_lt_top i) hbd
  rw [integral_sub hint (integrable_const _), setIntegral_const, Measure.real,
    smul_eq_mul] at h2
  have e : (volume (T.cell i)).toReal⁻¹ * (∫ y in T.cell i, φ y) - φ x =
      (volume (T.cell i)).toReal⁻¹ * ((∫ y in T.cell i, φ y) -
        (volume (T.cell i)).toReal * φ x) := by
    field_simp
  rw [Mesh.cellMean, e, norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos hA]
  calc (volume (T.cell i)).toReal⁻¹ * ‖(∫ y in T.cell i, φ y) - (volume (T.cell i)).toReal * φ x‖
      ≤ (volume (T.cell i)).toReal⁻¹ * (ε * (volume (T.cell i)).toReal) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hA.le)
    _ = ε := by field_simp

/-- **Convergence of `Π` in `L^p`** (`1 ≤ p < ∞`), uniformly over meshes of small size: for every
`g ∈ L^p` of the cube and `ε > 0` there is `δ > 0` such that `‖Π_T g - g‖_p ≤ ε` for every mesh
`T` of size `< δ`. -/
theorem Mesh.exists_size_lt_eLpNorm_cellAverage_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    {g : (Fin d → ℝ) → ℝ} (hg : MemLp g p (cubeMeasure d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ T : Mesh d, T.size < δ →
      eLpNorm (T.cellAverage g - g) p (cubeMeasure d) ≤ ENNReal.ofReal ε := by
  set η : ℝ := ε / 3 with hη
  have hη0 : 0 < η := by positivity
  -- extend by zero and approximate by a continuous function with compact support
  have hg' : MemLp ((Set.Icc (0 : Fin d → ℝ) 1).indicator g) p volume := by
    rw [memLp_indicator_iff_restrict isClosed_Icc.measurableSet.nullMeasurableSet]
    rw [cubeMeasure_eq_Icc] at hg
    exact hg
  obtain ⟨g₀, hg₀c, hg₀n, hg₀cont, hg₀mem⟩ :=
    hg'.exists_hasCompactSupport_eLpNorm_sub_le hpt (ε := ENNReal.ofReal η)
      (by simpa using hη0)
  have hg₀μ : MemLp g₀ p (cubeMeasure d) := hg₀mem.mono_measure Measure.restrict_le_self
  have hnorm0 : eLpNorm (g - g₀) p (cubeMeasure d) ≤ ENNReal.ofReal η := by
    have hae : g =ᵐ[cubeMeasure d] (Set.Icc (0 : Fin d → ℝ) 1).indicator g := by
      rw [cubeMeasure_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Set.indicator_of_mem hx]
    calc eLpNorm (g - g₀) p (cubeMeasure d)
        = eLpNorm ((Set.Icc (0 : Fin d → ℝ) 1).indicator g - g₀) p (cubeMeasure d) :=
          eLpNorm_congr_ae (hae.sub Filter.EventuallyEq.rfl)
      _ ≤ eLpNorm ((Set.Icc (0 : Fin d → ℝ) 1).indicator g - g₀) p volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ _ := hg₀n
  obtain ⟨δ, hδ, hδT⟩ := Mesh.exists_size_lt_ae_norm_cellAverage_sub_le
    (isCompact_Icc.uniformContinuousOn_of_continuous hg₀cont.continuousOn) hη0
  refine ⟨δ, hδ, fun T hT => ?_⟩
  have hgint : Integrable g (cubeMeasure d) := hg.integrable hp
  have hg₀int : Integrable g₀ (cubeMeasure d) := hg₀μ.integrable hp
  have hsub : MemLp (g - g₀) p (cubeMeasure d) := hg.sub hg₀μ
  have hCA : T.cellAverage (g - g₀) = T.cellAverage g - T.cellAverage g₀ :=
    T.cellAverage_sub hgint hg₀int
  have t1 : eLpNorm (T.cellAverage g - T.cellAverage g₀) p (cubeMeasure d)
      ≤ ENNReal.ofReal η := by
    rw [← hCA]
    exact (T.eLpNorm_cellAverage_le hp hsub).trans hnorm0
  have t2 : eLpNorm (T.cellAverage g₀ - g₀) p (cubeMeasure d) ≤ ENNReal.ofReal η := by
    have := eLpNorm_le_of_ae_bound (p := p) (μ := cubeMeasure d)
      ((T.isP0_cellAverage g₀).aestronglyMeasurable.sub hg₀cont.aestronglyMeasurable)
      (hδT T hT)
    simpa [cubeMeasure_univ] using this
  have t3 : eLpNorm (g₀ - g) p (cubeMeasure d) ≤ ENNReal.ofReal η := by
    rw [eLpNorm_sub_comm]
    exact hnorm0
  have hsplit : T.cellAverage g - g = (T.cellAverage g - T.cellAverage g₀) +
      (T.cellAverage g₀ - g₀) + (g₀ - g) := by
    funext x
    simp
  rw [hsplit]
  calc eLpNorm ((T.cellAverage g - T.cellAverage g₀) + (T.cellAverage g₀ - g₀) + (g₀ - g)) p
        (cubeMeasure d)
      ≤ eLpNorm ((T.cellAverage g - T.cellAverage g₀) + (T.cellAverage g₀ - g₀)) p
          (cubeMeasure d) + eLpNorm (g₀ - g) p (cubeMeasure d) :=
        eLpNorm_add_le hp
    _ ≤ (eLpNorm (T.cellAverage g - T.cellAverage g₀) p (cubeMeasure d) +
          eLpNorm (T.cellAverage g₀ - g₀) p (cubeMeasure d)) +
          eLpNorm (g₀ - g) p (cubeMeasure d) :=
        add_le_add (eLpNorm_add_le hp) le_rfl
    _ ≤ (ENNReal.ofReal η + ENNReal.ofReal η) + ENNReal.ofReal η := by gcongr
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hη0.le hη0.le, ← ENNReal.ofReal_add (by positivity) hη0.le]
        congr 1
        rw [hη]
        ring

/-- **I4.** If the mesh sizes `h_k` of a sequence of meshes tend to `0`, then `Π_k g → g` in `L^p`
of the cube, for `1 ≤ p < ∞` and `g ∈ L^p`. -/
theorem Mesh.tendsto_cellAverage {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    {g : (Fin d → ℝ) → ℝ} (hg : MemLp g p (cubeMeasure d)) {T : ℕ → Mesh d}
    (hT : Filter.Tendsto (fun k => (T k).size) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => eLpNorm ((T k).cellAverage g - g) p (cubeMeasure d))
      Filter.atTop (nhds 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hεt
  · exact Filter.Eventually.of_forall fun _ => le_top
  obtain ⟨δ, hδ, hδT⟩ := Mesh.exists_size_lt_eLpNorm_cellAverage_sub_le hp hpt hg
    (ε := ε.toReal) (ENNReal.toReal_pos hε.ne' hεt)
  filter_upwards [(Metric.tendsto_nhds.1 hT δ hδ)] with k hk
  have : (T k).size < δ := by
    have := (Real.dist_eq _ _ ▸ hk : |(T k).size - 0| < δ)
    simpa using (le_abs_self _).trans_lt this
  simpa [ENNReal.ofReal_toReal hεt] using hδT (T k) this

end

end NumericsBase.FiniteElements
