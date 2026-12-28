/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.Cylinder

/-!
# Periodic extension of a cell-supported test on the cylinder

A `C¹` function on `ℝ × ℝᵈ` whose support lies in `ℝ × (0,1)ᵈ` has a spatially periodic
extension, the locally finite lattice sum `∑ₖ ψ(t, x + k)`. The extension is a
`C1PeriodicTest`, agrees with `ψ` (together with its derivative) on the half-open unit cell
`euclideanCell d`, and vanishes at every time where `ψ` does.

* `AnalysisBase.Sobolev.CylinderPeriodicExtension.exists_periodicTest`: the extension.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ContDiff Topology

namespace AnalysisBase.Sobolev.CylinderPeriodicExtension

noncomputable section

/-- The lattice vector of an integer multi-index. -/
def lat {d : ℕ} (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

/-- The open unit cell `(0,1)ᵈ`. -/
def openUnitCell (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Ioo (0 : ℝ) 1}

/-- The lattice sum `∑ₖ ψ(t, x + k)` (a finite sum for a cell-supported `ψ`). -/
def latticeSum {d : ℕ} (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ᶠ k : Fin d → ℤ, ψ (p + (0, lat k))

theorem lat_zero {d : ℕ} : lat (0 : Fin d → ℤ) = 0 := by
  ext i
  simp [lat]

theorem lat_add {d : ℕ} (k m : Fin d → ℤ) : lat (k + m) = lat k + lat m := by
  ext i
  simp [lat]

variable {d : ℕ} {ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}

theorem mem_openUnitCell_of_ne_zero (hs : tsupport ψ ⊆ univ ×ˢ openUnitCell d)
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hq : ψ q ≠ 0) : q.2 ∈ openUnitCell d :=
  (hs (subset_tsupport _ (Function.mem_support.mpr hq))).2

/-- The finite index set of the lattice sum near the origin. -/
def indexSet (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N

theorem support_subset_indexSet (hs : tsupport ψ ⊆ univ ×ˢ openUnitCell d) {N : ℕ}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hp : ‖p.2‖ < N) :
    Function.support (fun k : Fin d → ℤ => ψ (p + (0, lat k))) ⊆ ↑(indexSet d N) := by
  intro k hk
  have hmem := mem_openUnitCell_of_ne_zero hs (Function.mem_support.mp hk)
  simp only [indexSet, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have h1 := hmem i
  have h2 : |p.2 i| ≤ ‖p.2‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.2 i
  have h3 : (p + (0, lat k)).2 i = p.2 i + (k i : ℝ) := by simp [lat]
  rw [h3] at h1
  have hN : |p.2 i| < N := lt_of_le_of_lt h2 hp
  rw [abs_lt] at hN
  constructor
  · have : (-(N : ℝ)) < (k i : ℝ) := by linarith [h1.1, hN.2]
    have : -(N : ℤ) < k i := by exact_mod_cast this
    omega
  · have : (k i : ℝ) < N + 1 := by linarith [h1.2, hN.1]
    have : k i < (N : ℤ) + 1 := by exact_mod_cast this
    omega

theorem latticeSum_eq (hs : tsupport ψ ⊆ univ ×ˢ openUnitCell d) {N : ℕ}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hp : ‖p.2‖ < N) :
    latticeSum ψ p = ∑ k ∈ indexSet d N, ψ (p + (0, lat k)) :=
  finsum_eq_sum_of_support_subset _ (support_subset_indexSet hs hp)

theorem contDiff_latticeSum (hψ : ContDiff ℝ 1 ψ) (hs : tsupport ψ ⊆ univ ×ˢ openUnitCell d) :
    ContDiff ℝ 1 (latticeSum ψ) := by
  rw [contDiff_iff_contDiffAt]
  intro p0
  set N : ℕ := ⌈‖p0.2‖⌉₊ + 1 with hN
  have hlt : ‖p0.2‖ < N := by
    have := Nat.le_ceil ‖p0.2‖
    rw [hN]; push_cast; linarith
  have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin d) | ‖p.2‖ < N} :=
    isOpen_lt (continuous_snd.norm) continuous_const
  have hev : (latticeSum ψ) =ᶠ[𝓝 p0] fun p => ∑ k ∈ indexSet d N, ψ (p + (0, lat k)) := by
    filter_upwards [hopen.mem_nhds hlt] with p hp using latticeSum_eq hs hp
  have hsm : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      ∑ k ∈ indexSet d N, ψ (p + (0, lat k)) := by
    refine ContDiff.sum fun k _ => ?_
    exact hψ.comp (contDiff_id.add contDiff_const)
  exact hsm.contDiffAt.congr_of_eventuallyEq hev

theorem latticeSum_periodic (t : ℝ) (m : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    latticeSum ψ (t, x + lat m) = latticeSum ψ (t, x) := by
  unfold latticeSum
  rw [← finsum_comp_equiv (Equiv.addRight m) (f := fun k => ψ ((t, x) + (0, lat k)))]
  refine finsum_congr fun k => ?_
  congr 1
  exact Prod.ext (by simp) (by simp only [Prod.snd_add, Equiv.coe_addRight, lat_add]; abel)

theorem not_mem_openUnitCell_of_ne {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ euclideanCell d) {k : Fin d → ℤ} (hk : k ≠ 0) : x + lat k ∉ openUnitCell d := by
  intro h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have h1 := h i
  have h2 := hx i
  have h3 : (x + lat k) i = x i + (k i : ℝ) := by simp [lat]
  rw [h3] at h1
  simp only [Pi.zero_apply] at hi
  rcases lt_or_gt_of_ne hi with hneg | hpos
  · have : (k i : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    linarith [h2.1, h2.2, h1.1]
  · have : (1 : ℝ) ≤ k i := by exact_mod_cast hpos
    linarith [h2.1, h1.2]

theorem latticeSum_eq_on_cell (hs : tsupport ψ ⊆ univ ×ˢ openUnitCell d) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ euclideanCell d) :
    latticeSum ψ (t, x) = ψ (t, x) := by
  unfold latticeSum
  rw [finsum_eq_single _ (0 : Fin d → ℤ)]
  · simp [lat_zero]
  · intro k hk
    by_contra hne
    have := mem_openUnitCell_of_ne_zero hs hne
    exact not_mem_openUnitCell_of_ne hx hk this

theorem fderiv_latticeSum_on_cell (hψ : ContDiff ℝ 1 ψ)
    (hs : tsupport ψ ⊆ univ ×ˢ openUnitCell d) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ euclideanCell d) :
    fderiv ℝ (latticeSum ψ) (t, x) = fderiv ℝ ψ (t, x) := by
  set p0 : ℝ × EuclideanSpace ℝ (Fin d) := (t, x)
  set N : ℕ := ⌈‖p0.2‖⌉₊ + 1 with hN
  have hlt : ‖p0.2‖ < N := by
    have := Nat.le_ceil ‖p0.2‖
    rw [hN]; push_cast; linarith
  have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin d) | ‖p.2‖ < N} :=
    isOpen_lt (continuous_snd.norm) continuous_const
  have hev : (latticeSum ψ) =ᶠ[𝓝 p0] fun p => ∑ k ∈ indexSet d N, ψ (p + (0, lat k)) := by
    filter_upwards [hopen.mem_nhds hlt] with p hp using latticeSum_eq hs hp
  rw [hev.fderiv_eq]
  have hterm : ∀ k ∈ indexSet d N, HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      ψ (p + (0, lat k))) (fderiv ℝ ψ (p0 + (0, lat k))) p0 := by
    intro k _
    have hd : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) => ψ (p + (0, lat k))) p0 :=
      ((hψ.differentiable one_ne_zero).comp (differentiable_id.add_const _)) p0
    have := hd.hasFDerivAt
    rwa [fderiv_comp_add_right] at this
  rw [(HasFDerivAt.fun_sum hterm).fderiv]
  rw [Finset.sum_eq_single (0 : Fin d → ℤ)]
  · simp [lat_zero, p0]
  · intro k _ hk
    refine fderiv_of_notMem_tsupport ℝ fun hmem => ?_
    exact not_mem_openUnitCell_of_ne hx hk (hs hmem).2
  · intro h0
    exact absurd (by simp [indexSet]) h0

/-- **Periodic extension of a cell-supported test.** A `C¹` function on `ℝ × ℝᵈ` with support
in `ℝ × (0,1)ᵈ` and vanishing at the time `0` and at the time `T` extends to a periodic `C¹` test
that agrees with it, with the same derivative, on the half-open cell. -/
theorem exists_periodicTest (hψ : ContDiff ℝ 1 ψ) (hs : tsupport ψ ⊆ univ ×ˢ openUnitCell d) :
    ∃ P : C1PeriodicTest d,
      (∀ t x, x ∈ euclideanCell d → P (t, x) = ψ (t, x)) ∧
      (∀ t x, x ∈ euclideanCell d → fderiv ℝ P (t, x) = fderiv ℝ ψ (t, x)) ∧
      ∀ t, (∀ x, ψ (t, x) = 0) → P.VanishesAt t := by
  refine ⟨⟨latticeSum ψ, contDiff_latticeSum hψ hs, ?_⟩, ?_, ?_, ?_⟩
  · intro t k x
    exact latticeSum_periodic t k x
  · intro t x hx
    exact latticeSum_eq_on_cell hs t hx
  · intro t x hx
    exact fderiv_latticeSum_on_cell hψ hs t hx
  · intro t ht x
    change latticeSum ψ (t, x) = 0
    unfold latticeSum
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    simpa using ht (x + lat k)

end

end AnalysisBase.Sobolev.CylinderPeriodicExtension
