/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.BoundaryInequality
import AnalysisBase.Interface.Sobolev.Boundary

/-!
# Inequalities on the boundary in the sense of `W^{1,p}(Ω)`

Domination in `W^{1,p}_0(Ω)`, the calculus of `BoundaryLEOn`, its agreement with `BoundaryLE` on
bounded sets, and restriction of a cut-off `W^{1,p}_0` function to a smaller open set.

## Main declarations

* `AnalysisBase.Sobolev.mem_w1p0Submodule_of_abs_le`: a function dominated in absolute value by a
  function of `W^{1,p}_0(Ω)` lies in `W^{1,p}_0(Ω)`, for `p < ∞`.
* `AnalysisBase.Sobolev.BoundaryLEOn.of_ae_le`, `.add`, `.smul`, `.mono`, `.restrict`: the
  calculus of `u ≤ k` on `∂Ω ∩ B`.
* `AnalysisBase.Sobolev.boundaryLEOn_of_subset`: there is no condition away from the boundary.
* `AnalysisBase.Sobolev.boundaryLEOn_univ_iff`: on a bounded set, `BoundaryLEOn` on all of `E` is
  `BoundaryLE`.
* `AnalysisBase.Sobolev.exists_mem_w1p0Submodule_inf_of_tsupport_subset`: a cut-off of a
  `W^{1,p}_0(Ω)` function restricts to `W^{1,p}_0(Ω ∩ V)`.

## Proof strategy

For `0 ≤ u ≤ v` with `v` a limit of test functions `φ_j`, the functions `u - (u - φ_j⁺)⁺` vanish
outside the compact set `tsupport φ_j`, hence lie in `W^{1,p}_0(Ω)`, and they converge to `u`.
The function `ζ (u - k)⁺` is built in `W^{1,p}(Ω)` as `ζ (χ (u - k))⁺`, where the smooth cut-off `χ`
equals one on the support of `ζ`, so that no constant (which need not lie in `Lᵖ(Ω)`) is needed.
-/

open MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal Distributions Gradient

namespace AnalysisBase.Sobolev

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Positive part and truncation by a positive part -/

/-- The positive part `u⁺ = (u - 0)⁺` of an element of `W^{1,p}(Ω)`. -/
private noncomputable abbrev pp (hp : p ≠ ⊤) (u : W1p mu Omega p) : W1p mu Omega p :=
  TauCeti.W1p.posPartAbove hp (le_refl (0 : ℝ)) u

private theorem value_pp_ae (hp : p ≠ ⊤) (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      TauCeti.W1p.value (pp hp u) x = max (TauCeti.W1p.value u x) 0 := by
  filter_upwards [TauCeti.W1p.value_posPartAbove_ae hp (le_refl (0 : ℝ)) u] with x hx
  rw [sub_zero] at hx
  exact hx

private theorem continuous_pp (hp : p ≠ ⊤) :
    Continuous (pp (mu := mu) (Omega := Omega) hp) :=
  TauCeti.W1p.continuous_posPartAbove hp (le_refl (0 : ℝ))

/-- `u - (u - w⁺)⁺`, that is `min (u, w⁺)` for the values. -/
private noncomputable def truncMin (hp : p ≠ ⊤) (u w : W1p mu Omega p) : W1p mu Omega p :=
  u - pp hp (u - pp hp w)

private theorem continuous_truncMin (hp : p ≠ ⊤) (u : W1p mu Omega p) :
    Continuous (truncMin hp u) := by
  have hP : Continuous (pp (mu := mu) (Omega := Omega) hp) := continuous_pp hp
  exact Continuous.sub continuous_const (hP.comp (Continuous.sub continuous_const hP))

private theorem value_truncMin_ae (hp : p ≠ ⊤) (u w : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega, TauCeti.W1p.value (truncMin hp u w) x =
      TauCeti.W1p.value u x -
        max (TauCeti.W1p.value u x - max (TauCeti.W1p.value w x) 0) 0 := by
  unfold truncMin
  filter_upwards [TauCeti.W1p.value_sub_ae u (pp hp (u - pp hp w)),
    value_pp_ae hp (u - pp hp w), TauCeti.W1p.value_sub_ae u (pp hp w),
    value_pp_ae hp w] with x h1 h2 h3 h4
  simp only [Pi.sub_apply] at h1 h3
  rw [h1, h2, h3, h4]

private theorem sub_mem_w1p0Submodule {a b : W1p mu Omega p}
    (ha : a ∈ w1p0Submodule mu Omega p) (hb : b ∈ w1p0Submodule mu Omega p) :
    a - b ∈ w1p0Submodule mu Omega p := by
  have h : a - b = a + (-1 : ℝ) • b := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h]
  exact add_mem ha (SMulMemClass.smul_mem _ hb)

/-- Domination for nonnegative functions: `0 ≤ u ≤ v` with `v ∈ W^{1,p}_0(Ω)`. -/
private theorem mem_w1p0Submodule_of_nonneg_le (hp : p ≠ ⊤) {u v : W1p mu Omega p}
    (hv : v ∈ w1p0Submodule mu Omega p)
    (hu0 : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ TauCeti.W1p.value u x)
    (huv : ∀ᵐ x ∂mu.restrict Omega, TauCeti.W1p.value u x ≤ TauCeti.W1p.value v x) :
    u ∈ w1p0Submodule mu Omega p := by
  have hclosed : IsClosed ((fun w => truncMin hp u w) ⁻¹'
      (w1p0Submodule mu Omega p : Set (W1p mu Omega p))) :=
    (w1p0Submodule mu Omega p).isClosed.preimage (continuous_truncMin hp u)
  have htest : ∀ phi : 𝓓(Omega, ℝ),
      truncMin hp u (TauCeti.W1p.ofTestFunctionₗ mu Omega p phi) ∈ w1p0Submodule mu Omega p := by
    intro phi
    refine TauCeti.W1p.mem_w1p0Submodule_of_isCompact hp phi.hasCompactSupport
      phi.tsupport_subset ?_
    filter_upwards [value_truncMin_ae hp u (TauCeti.W1p.ofTestFunctionₗ mu Omega p phi),
      TauCeti.testFunctionLp_apply_ae (mu := mu) p phi, hu0] with x h1 h2 h3
    intro hxK
    rw [h1, TauCeti.W1p.value_ofTestFunctionₗ, h2, image_eq_zero_of_notMem_tsupport hxK,
      max_self, sub_zero, max_eq_left h3, sub_self]
  have hGv : truncMin hp u v ∈ w1p0Submodule mu Omega p :=
    TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun phi => htest phi) hv
  have heq : truncMin hp u v = u := by
    apply TauCeti.W1p.ext_value
    apply Lp.ext
    filter_upwards [value_truncMin_ae hp u v, hu0, huv] with x h1 h2 h3
    rw [h1, max_eq_left (h2.trans h3), max_eq_right (sub_nonpos.2 h3), sub_zero]
  rw [heq] at hGv
  exact hGv

/-- A function of `W^{1,p}(Ω)` dominated in absolute value by a function of `W^{1,p}_0(Ω)` lies
in `W^{1,p}_0(Ω)`, for `p < ∞`. -/
theorem mem_w1p0Submodule_of_abs_le (hp : p ≠ ⊤) {u v : W1p mu Omega p}
    (hv : v ∈ w1p0Submodule mu Omega p)
    (huv : ∀ᵐ x ∂mu.restrict Omega, |TauCeti.W1p.value u x| ≤ TauCeti.W1p.value v x) :
    u ∈ w1p0Submodule mu Omega p := by
  have hup : pp hp u ∈ w1p0Submodule mu Omega p := by
    refine mem_w1p0Submodule_of_nonneg_le hp hv ?_ ?_
    · filter_upwards [value_pp_ae hp u] with x hx
      rw [hx]
      exact le_max_right _ _
    · filter_upwards [value_pp_ae hp u, huv] with x hx h
      rw [hx]
      exact max_le (le_trans (le_abs_self _) h) (le_trans (abs_nonneg _) h)
  have hun : pp hp (-u) ∈ w1p0Submodule mu Omega p := by
    refine mem_w1p0Submodule_of_nonneg_le hp hv ?_ ?_
    · filter_upwards [value_pp_ae hp (-u)] with x hx
      rw [hx]
      exact le_max_right _ _
    · filter_upwards [value_pp_ae hp (-u), TauCeti.W1p.value_neg_ae u, huv] with x hx hn h
      simp only [Pi.neg_apply] at hn
      rw [hx, hn]
      exact max_le (le_trans (neg_le_abs _) h) (le_trans (abs_nonneg _) h)
  have heq : pp hp u - pp hp (-u) = u := by
    apply TauCeti.W1p.ext_value
    apply Lp.ext
    filter_upwards [TauCeti.W1p.value_sub_ae (pp hp u) (pp hp (-u)), value_pp_ae hp u,
      value_pp_ae hp (-u), TauCeti.W1p.value_neg_ae u] with x h1 h2 h3 h4
    simp only [Pi.sub_apply, Pi.neg_apply] at h1 h4
    rw [h1, h2, h3, h4]
    rcases le_total 0 (TauCeti.W1p.value u x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]
      ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
      ring
  have hmem := sub_mem_w1p0Submodule hup hun
  rw [heq] at hmem
  exact hmem

/-! ### Building `ζ (u - k)⁺` in `W^{1,p}(Ω)` -/

/-- For any `u ∈ W^{1,p}(Ω)`, any level `k` and any smooth `ζ` with compact support, the function
`ζ (u - k)⁺` is the value of an element of `W^{1,p}(Ω)`.  The constant `k` need not lie in
`Lᵖ(Ω)`, so the element is built as `ζ (χ (u - k))⁺` for a cut-off `χ` equal to one on the
support of `ζ`. -/
private theorem exists_value_mul_max (hp : p ≠ ⊤) (u : W1p mu Omega p) (k : ℝ) {ζ : E → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) :
    ∃ w : W1p mu Omega p, ∀ᵐ x ∂mu.restrict Omega,
      TauCeti.W1p.value w x = ζ x * max (TauCeti.W1p.value u x - k) 0 := by
  obtain ⟨χ, N, hχ, -, hχ1, hχc, -, hN0, hχN, hχgN⟩ :=
    IsCompact.exists_contDiff_cutoff_with_bounds (K := tsupport ζ) (U := Set.univ) hζc
      isOpen_univ (Set.subset_univ _)
  have hχone : ∀ x ∈ tsupport ζ, χ x = 1 := fun x hx => interior_subset (hχ1 hx)
  obtain ⟨M, hM0, hζM, hζgM⟩ :=
    (hζ.of_le (by exact_mod_cast le_top)).exists_abs_le_and_norm_gradient_le hζc
  -- the smooth function `-k χ` is an element of `W^{1,p}(Ω)`
  have hc : ContDiff ℝ ∞ (fun x => (-k) * χ x) := contDiff_const.mul hχ
  have hcc : HasCompactSupport (fun x => (-k) * χ x) :=
    hχc.mul_left (f := fun _ => -k)
  have hgc : HasCompactSupport (∇ (fun x => (-k) * χ x)) :=
    (hcc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ E).symm) (map_zero _)
  obtain ⟨q, hqv, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (mu := mu) (Omega := Omega) (p := p)
    (hc.of_le (by exact_mod_cast le_top)).contDiffOn
    (hc.continuous.memLp_of_hasCompactSupport hcc)
    ((TauCeti.ContDiff.continuous_gradient hc).memLp_of_hasCompactSupport hgc)
  obtain ⟨a, ha⟩ : ∃ a : W1p mu Omega p, ∀ᵐ x ∂mu.restrict Omega,
      TauCeti.W1p.value a x = χ x * (TauCeti.W1p.value u x - k) := by
    refine ⟨TauCeti.W1p.contDiffSMul χ hχ hN0 (fun x _ => hχN x) (fun x _ => hχgN x) u + q, ?_⟩
    filter_upwards [TauCeti.W1p.value_add_ae
      (TauCeti.W1p.contDiffSMul χ hχ hN0 (fun x _ => hχN x) (fun x _ => hχgN x) u) q,
      TauCeti.W1p.value_contDiffSMul_ae hχ hN0 (fun x _ => hχN x) (fun x _ => hχgN x) u,
      hqv] with x h1 h2 h3
    rw [h1]
    simp only [Pi.add_apply, smul_eq_mul, h2, h3]
    ring
  refine ⟨TauCeti.W1p.contDiffSMul ζ hζ hM0 (fun x _ => hζM x) (fun x _ => hζgM x) (pp hp a),
    ?_⟩
  filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hζ hM0 (fun x _ => hζM x)
    (fun x _ => hζgM x) (pp hp a), value_pp_ae hp a, ha] with x h1 h2 h3
  rw [h1, smul_eq_mul, h2, h3]
  by_cases hx : x ∈ tsupport ζ
  · rw [hχone x hx, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simp

/-- A function `ζ F` with `ζ` compactly supported inside `Ω`, which is the value of an element of
`W^{1,p}(Ω)`, is the value of an element of `W^{1,p}_0(Ω)`. -/
private theorem mem_w1p0Submodule_of_value_eq (hp : p ≠ ⊤) {w : W1p mu Omega p} {ζ F : E → ℝ}
    (hζc : HasCompactSupport ζ) (hts : tsupport ζ ⊆ (Omega : Set E))
    (hw : ∀ᵐ x ∂mu.restrict Omega, TauCeti.W1p.value w x = ζ x * F x) :
    w ∈ w1p0Submodule mu Omega p := by
  refine TauCeti.W1p.mem_w1p0Submodule_of_isCompact hp hζc hts ?_
  filter_upwards [hw] with x hx hxK
  rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [mu.IsAddHaarMeasure] in
private theorem ae_inf_le {V : Opens E} :
    ae (mu.restrict ((Omega ⊓ V : Opens E) : Set E)) ≤ ae (mu.restrict (Omega : Set E)) :=
  ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr inf_le_left) le_rfl)

/-! ### Calculus of `BoundaryLEOn` -/

/-- Majorization: if `u ≤ v` almost everywhere and `v ≤ k` on `∂Ω ∩ B`, then `u ≤ k` on
`∂Ω ∩ B`. -/
theorem BoundaryLEOn.of_ae_le (hp : p ≠ ⊤) {u v : W1p mu Omega p} {k : ℝ} {B : Opens E}
    (huv : ∀ᵐ x ∂mu.restrict Omega, TauCeti.W1p.value u x ≤ TauCeti.W1p.value v x)
    (hv : BoundaryLEOn v k B) : BoundaryLEOn u k B := by
  intro ζ hζ hζc hts hnn
  obtain ⟨wv, hwv, hwvx⟩ := hv ζ hζ hζc hts hnn
  obtain ⟨wu, hwux⟩ := exists_value_mul_max hp u k hζ hζc
  refine ⟨wu, mem_w1p0Submodule_of_abs_le hp hwv ?_, hwux⟩
  filter_upwards [hwux, hwvx, huv] with x h1 h2 h3
  rw [h1, h2, abs_of_nonneg (mul_nonneg (hnn x) (le_max_right _ _))]
  exact mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right h3 k) le_rfl) (hnn x)

/-- Sums: if `u ≤ k` and `v ≤ l` on `∂Ω ∩ B`, then `u + v ≤ k + l` there. -/
theorem BoundaryLEOn.add (hp : p ≠ ⊤) {u v : W1p mu Omega p} {k l : ℝ} {B : Opens E}
    (hu : BoundaryLEOn u k B) (hv : BoundaryLEOn v l B) : BoundaryLEOn (u + v) (k + l) B := by
  intro ζ hζ hζc hts hnn
  obtain ⟨w1, hw1, hw1x⟩ := hu ζ hζ hζc hts hnn
  obtain ⟨w2, hw2, hw2x⟩ := hv ζ hζ hζc hts hnn
  obtain ⟨w, hwx⟩ := exists_value_mul_max hp (u + v) (k + l) hζ hζc
  refine ⟨w, mem_w1p0Submodule_of_abs_le hp (add_mem hw1 hw2) ?_, hwx⟩
  filter_upwards [hwx, hw1x, hw2x, TauCeti.W1p.value_add_ae w1 w2,
    TauCeti.W1p.value_add_ae u v] with x h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h4 h5
  rw [h1, h4, h2, h3, h5, abs_of_nonneg (mul_nonneg (hnn x) (le_max_right _ _)), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hnn x)
  have hu1 := le_max_left (TauCeti.W1p.value u x - k) 0
  have hv1 := le_max_left (TauCeti.W1p.value v x - l) 0
  exact max_le (by linarith) (add_nonneg (le_max_right _ _) (le_max_right _ _))

/-- Nonnegative multiples: if `u ≤ k` on `∂Ω ∩ B` and `0 ≤ c`, then `c u ≤ c k` there. -/
theorem BoundaryLEOn.smul {u : W1p mu Omega p} {k c : ℝ} {B : Opens E} (hc : 0 ≤ c)
    (hu : BoundaryLEOn u k B) : BoundaryLEOn (c • u) (c * k) B := by
  intro ζ hζ hζc hts hnn
  obtain ⟨w, hw, hwx⟩ := hu ζ hζ hζc hts hnn
  refine ⟨c • w, SMulMemClass.smul_mem c hw, ?_⟩
  filter_upwards [TauCeti.W1p.value_smul_ae c w, TauCeti.W1p.value_smul_ae c u, hwx]
    with x h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
  rw [h1, h2, h3]
  have h : max (c * TauCeti.W1p.value u x - c * k) 0 = c * max (TauCeti.W1p.value u x - k) 0 := by
    rw [mul_max_of_nonneg _ _ hc, mul_sub, mul_zero]
  rw [h]
  ring

/-- Raising the level and shrinking the portion: if `u ≤ k` on `∂Ω ∩ B`, `k ≤ l` and
`B' ≤ B`, then `u ≤ l` on `∂Ω ∩ B'`. -/
theorem BoundaryLEOn.mono (hp : p ≠ ⊤) {u : W1p mu Omega p} {k l : ℝ} {B B' : Opens E}
    (hu : BoundaryLEOn u k B) (hkl : k ≤ l) (hB : B' ≤ B) : BoundaryLEOn u l B' := by
  intro ζ hζ hζc hts hnn
  obtain ⟨w, hw, hwx⟩ := hu ζ hζ hζc (hts.trans hB) hnn
  obtain ⟨w', hw'x⟩ := exists_value_mul_max hp u l hζ hζc
  refine ⟨w', mem_w1p0Submodule_of_abs_le hp hw ?_, hw'x⟩
  filter_upwards [hw'x, hwx] with x h1 h2
  rw [h1, h2, abs_of_nonneg (mul_nonneg (hnn x) (le_max_right _ _))]
  exact mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_left hkl _) le_rfl) (hnn x)

/-- Away from the boundary there is no condition: if `B ≤ Ω`, then `u ≤ k` on `∂Ω ∩ B` for
every `u` and every level `k`. -/
theorem boundaryLEOn_of_subset (hp : p ≠ ⊤) (u : W1p mu Omega p) (k : ℝ) {B : Opens E}
    (hB : B ≤ Omega) : BoundaryLEOn u k B := by
  intro ζ hζ hζc hts hnn
  obtain ⟨w, hwx⟩ := exists_value_mul_max hp u k hζ hζc
  exact ⟨w, mem_w1p0Submodule_of_value_eq hp hζc (hts.trans hB) hwx, hwx⟩

/-- On a bounded open set, `u ≤ k` on all of `∂Ω` in the cut-off sense is the same as
`(u - k)⁺ ∈ W^{1,p}_0(Ω)`. -/
theorem boundaryLEOn_univ_iff (hOmega : Bornology.IsBounded (Omega : Set E))
    (u : W1p mu Omega p) (k : ℝ) : BoundaryLEOn u k ⊤ ↔ BoundaryLE u k := by
  constructor
  · intro h
    obtain ⟨ζ, hζ, hrange, hone, hc, -⟩ := IsCompact.exists_contDiff_cutoff
      hOmega.isCompact_closure isOpen_univ (Set.subset_univ _)
    obtain ⟨w, hw, hwx⟩ := h ζ hζ hc (by simp)
      (fun x => (hrange (Set.mem_range_self x)).1)
    refine ⟨w, hw, ?_⟩
    filter_upwards [hwx, ae_restrict_mem Omega.isOpen.measurableSet] with x h1 hx
    have h2 : ζ x = 1 := interior_subset (hone (subset_closure hx))
    rw [h1, h2, one_mul]
  · rintro ⟨w, hw, hwx⟩ ζ hζ hζc hts hnn
    obtain ⟨M, hM0, hζM, hζgM⟩ :=
      (hζ.of_le (by exact_mod_cast le_top)).exists_abs_le_and_norm_gradient_le hζc
    refine ⟨TauCeti.W1p.contDiffSMul ζ hζ hM0 (fun x _ => hζM x) (fun x _ => hζgM x) w,
      TauCeti.W1p.contDiffSMul_mem_w1p0Submodule hζ hM0 (fun x _ => hζM x)
        (fun x _ => hζgM x) hw, ?_⟩
    filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hζ hM0 (fun x _ => hζM x)
      (fun x _ => hζgM x) w, hwx] with x h1 h2
    rw [h1, smul_eq_mul, h2]

/-! ### Restriction -/

/-- A function of `W^{1,p}_0(Ω)` times a smooth function with compact support inside an open `V`
restricts to a function of `W^{1,p}_0(Ω ∩ V)`. -/
theorem exists_mem_w1p0Submodule_inf_of_tsupport_subset {V : Opens E}
    {w : W1p mu Omega p} (hw : w ∈ w1p0Submodule mu Omega p) {ζ : E → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (hζV : tsupport ζ ⊆ V) :
    ∃ w' ∈ w1p0Submodule mu (Omega ⊓ V) p,
      TauCeti.W1p.value w' =ᵐ[mu.restrict (Omega ⊓ V : Opens E)]
        fun x => ζ x * TauCeti.W1p.value w x := by
  obtain ⟨M, hM0, hζM, hζgM⟩ :=
    (hζ.of_le (by exact_mod_cast le_top)).exists_abs_le_and_norm_gradient_le hζc
  -- the functions with this property form a closed set containing every test function
  have hclosed : IsClosed {v : W1p mu Omega p |
      TauCeti.W1p.restrictL (inf_le_left : Omega ⊓ V ≤ Omega)
        (TauCeti.W1p.contDiffSMulL ζ hζ hM0 (fun x _ => hζM x) (fun x _ => hζgM x) v) ∈
          w1p0Submodule mu (Omega ⊓ V) p} :=
    (w1p0Submodule mu (Omega ⊓ V) p).isClosed.preimage
      ((TauCeti.W1p.restrictL (inf_le_left : Omega ⊓ V ≤ Omega)).comp
        (TauCeti.W1p.contDiffSMulL ζ hζ hM0 (fun x _ => hζM x) (fun x _ => hζgM x))).continuous
  have htest : ∀ phi : 𝓓(Omega, ℝ),
      TauCeti.W1p.restrictL (inf_le_left : Omega ⊓ V ≤ Omega)
        (TauCeti.W1p.contDiffSMulL ζ hζ hM0 (fun x _ => hζM x) (fun x _ => hζgM x)
          (TauCeti.W1p.ofTestFunctionₗ mu Omega p phi)) ∈ w1p0Submodule mu (Omega ⊓ V) p := by
    intro phi
    let Phi : 𝓓(Omega, ℝ) := ⟨ζ * (phi : E → ℝ), hζ.mul phi.contDiff,
      phi.hasCompactSupport.mul_left, tsupport_mul_subset_right.trans phi.tsupport_subset⟩
    let Psi : 𝓓(Omega ⊓ V, ℝ) := ⟨ζ * (phi : E → ℝ), hζ.mul phi.contDiff,
      phi.hasCompactSupport.mul_left, by
        intro x hx
        rw [Opens.coe_inf]
        exact ⟨phi.tsupport_subset (tsupport_mul_subset_right hx),
          hζV (tsupport_mul_subset_left hx)⟩⟩
    have hPhi : (Phi : E → ℝ) = ζ * (phi : E → ℝ) := TestFunction.coe_mk
    have hPsi : (Psi : E → ℝ) = ζ * (phi : E → ℝ) := TestFunction.coe_mk
    have hres : TauCeti.W1p.restrictL (inf_le_left : Omega ⊓ V ≤ Omega)
        (TauCeti.W1p.ofTestFunctionₗ mu Omega p Phi) =
          TauCeti.W1p.ofTestFunctionₗ mu (Omega ⊓ V) p Psi := by
      refine TauCeti.W1p.ext_value (Lp.ext ?_)
      filter_upwards [TauCeti.W1p.value_restrictL_ae (mu := mu) (p := p)
          (inf_le_left : Omega ⊓ V ≤ Omega) _,
        (TauCeti.testFunctionLp_apply_ae (mu := mu) p Phi).filter_mono ae_inf_le,
        TauCeti.testFunctionLp_apply_ae (mu := mu) p Psi] with x h1 h2 h3
      rw [h1, TauCeti.W1p.value_ofTestFunctionₗ, h2, TauCeti.W1p.value_ofTestFunctionₗ, h3,
        hPhi, hPsi]
    rw [TauCeti.W1p.contDiffSMulL_apply,
      TauCeti.W1p.contDiffSMul_ofTestFunctionₗ hζ hM0 (fun x _ => hζM x) (fun x _ => hζgM x)
        phi Phi hPhi, hres]
    exact TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule Psi
  have hmem := TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun phi => htest phi) hw
  have hmem' : TauCeti.W1p.restrictL (inf_le_left : Omega ⊓ V ≤ Omega)
      (TauCeti.W1p.contDiffSMul ζ hζ hM0 (fun x _ => hζM x) (fun x _ => hζgM x) w) ∈
        w1p0Submodule mu (Omega ⊓ V) p := hmem
  refine ⟨_, hmem', ?_⟩
  filter_upwards [TauCeti.W1p.value_restrictL_ae (mu := mu) (p := p)
      (inf_le_left : Omega ⊓ V ≤ Omega)
      (TauCeti.W1p.contDiffSMul ζ hζ hM0 (fun x _ => hζM x) (fun x _ => hζgM x) w),
    (TauCeti.W1p.value_contDiffSMul_ae hζ hM0 (fun x _ => hζM x) (fun x _ => hζgM x)
      w).filter_mono ae_inf_le] with x h1 h2
  rw [h1, h2, smul_eq_mul]

/-- Restriction: if `u ≤ k` on `∂Ω ∩ B` and `V` is open, then the restriction of `u` to `Ω ∩ V`
satisfies `u ≤ k` on `∂(Ω ∩ V) ∩ (B ∩ V)`. -/
theorem BoundaryLEOn.restrict {V : Opens E} {u : W1p mu Omega p} {k : ℝ}
    {B : Opens E} (hu : BoundaryLEOn u k B) :
    BoundaryLEOn (w1p_restrictL (inf_le_left : Omega ⊓ V ≤ Omega) u) k (B ⊓ V) := by
  intro ζ hζ hζc hts hnn
  obtain ⟨w, hw, hwx⟩ := hu ζ hζ hζc (hts.trans (by rw [Opens.coe_inf]; exact Set.inter_subset_left)) hnn
  obtain ⟨η, hη, -, hη1, hηc, hηV⟩ := IsCompact.exists_contDiff_cutoff
    (K := tsupport ζ) hζc V.isOpen (hts.trans (by rw [Opens.coe_inf]; exact Set.inter_subset_right))
  obtain ⟨w', hw', hw'x⟩ :=
    exists_mem_w1p0Submodule_inf_of_tsupport_subset hw hη hηc hηV
  refine ⟨w', hw', ?_⟩
  filter_upwards [hw'x, hwx.filter_mono ae_inf_le,
    TauCeti.W1p.value_restrictL_ae (mu := mu) (p := p) (inf_le_left : Omega ⊓ V ≤ Omega) u]
    with x h1 h2 h3
  rw [h1, h2, h3]
  by_cases hx : x ∈ tsupport ζ
  · have h4 : η x = 1 := interior_subset (hη1 hx)
    rw [← mul_assoc, h4, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simp

end AnalysisBase.Sobolev
