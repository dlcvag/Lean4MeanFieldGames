/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.Coarea
import AnalysisBase.GeometricMeasure.CoareaScalar

/-!
# Level sets of the distance function to a compact set

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 3.14 (printed p. 141), proof, Steps 1 to 3, and its final computation: for a nonempty
compact `K ⊆ ℝⁿ` the function
`d(x) = dist(x, K)` is `1`-Lipschitz, hence differentiable almost everywhere (Rademacher) with
`|Dd| ≤ 1`; at a point `x ∉ K` of differentiability, `d` grows with slope one along the segment
from a nearest point `c ∈ K` to `x`, so that `Dd(x)(x - c) = |x - c|` and `|Dd(x)| ≥ 1`.

The book then says to invoke Theorem 3.13, whose hypothesis `ess inf |Dd| > 0` fails when
`ℒⁿ(K) > 0`. What the argument needs is the coarea formula (Theorem 3.10, here in its form for a
real-valued function, `lintegral_enorm_fderiv_eq_lintegral_slice`) for the closed set
`A = {a ≤ d ≤ b} ⊆ Kᶜ`, where `|Dd| = 1` almost everywhere. This is the departure from the
book's wording, not from its idea.
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set Filter Metric
open scoped ENNReal NNReal Topology

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- Along the segment from a nearest point `c ∈ K` to `x`, `d` is linear: `d(c + s (x - c)) =
s d(x)` for `s ∈ [0, 1]` (the upper bound from `c ∈ K`, the lower one from the Lipschitz bound). -/
theorem infDist_segment_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    {x c : E} (hc : c ∈ K) (hxc : infDist x K = dist x c) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    infDist (c + s • (x - c)) K = s * infDist x K := by
  have hsn : ‖s • (x - c)‖ = s * dist x c := by
    rw [norm_smul, Real.norm_of_nonneg hs0, dist_eq_norm]
  apply le_antisymm
  · calc infDist (c + s • (x - c)) K ≤ dist (c + s • (x - c)) c := infDist_le_dist_of_mem hc
      _ = s * dist x c := by rw [dist_eq_norm]; simpa using hsn
      _ = _ := by rw [hxc]
  · have h1 : infDist x K ≤ infDist (c + s • (x - c)) K + dist x (c + s • (x - c)) :=
      infDist_le_infDist_add_dist
    have h2 : dist x (c + s • (x - c)) = (1 - s) * dist x c := by
      have : x - (c + s • (x - c)) = (1 - s) • (x - c) := by
        rw [sub_smul, one_smul]; abel
      rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
    rw [h2, hxc] at h1
    nlinarith [hxc]

/-- At a point `x ∉ K` where `d = infDist · K` is differentiable, `‖Dd(x)‖ = 1`. -/
theorem norm_fderiv_infDist_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) {x : E} (hx : x ∉ K)
    (hd : DifferentiableAt ℝ (fun y => infDist y K) x) :
    ‖fderiv ℝ (fun y => infDist y K) x‖ = 1 := by
  apply le_antisymm
  · simpa using norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) (lipschitz_infDist_pt K)
  obtain ⟨c, hc, hxc⟩ := hK.exists_infDist_eq_dist hne x
  have hpos : 0 < infDist x K := (hK.isClosed.notMem_iff_infDist_pos hne).1 hx
  set L := fderiv ℝ (fun y => infDist y K) x with hL
  set v : E := x - c with hv
  have hvn : ‖v‖ = infDist x K := by rw [hxc, dist_eq_norm]
  set D := infDist x K with hD
  -- the curve `γ s = c + s • v` and the function `h s = d (γ s) - s * D`
  have hγ : HasDerivAt (fun s : ℝ => c + s • v) v 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).smul_const v).const_add c
  have hγ1 : c + (1 : ℝ) • v = x := by simp [hv]
  have hdx : HasFDerivAt (fun y => infDist y K) L (c + (1 : ℝ) • v) := by
    rw [hγ1]; exact hd.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => infDist (c + s • v) K) (L v) 1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => c + s • v) (1 : ℝ) hdx hγ
  have hh : HasDerivAt (fun s : ℝ => infDist (c + s • v) K - s * D) (L v - D) 1 := by
    exact hcomp.sub (hasDerivAt_mul_const D)
  have hzero : ∀ s ∈ Icc (0 : ℝ) 1, infDist (c + s • v) K - s * D = 0 := by
    intro s hs
    rw [infDist_segment_eq hc hxc hs.1 hs.2]; ring
  have h1 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (L v - D) (Icc (0 : ℝ) 1) 1 :=
    hh.hasDerivWithinAt.congr (fun s hs => (hzero s hs).symm) (hzero 1 ⟨zero_le_one, le_rfl⟩).symm
  have h2 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Icc (0 : ℝ) 1) 1 :=
    hasDerivWithinAt_const _ _ _
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 1 :=
    (uniqueDiffOn_Icc zero_lt_one) 1 ⟨zero_le_one, le_rfl⟩
  have h3 : L v - D = 0 := hu.eq_deriv _ h1 h2
  have h4 : ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
  rw [show L v = D by linarith, Real.norm_of_nonneg hpos.le, ← hvn] at h4
  nlinarith [norm_pos_iff.2 (show v ≠ 0 from fun h => by rw [h] at hvn; simp at hvn; linarith)]

/-- **`|Dd| = 1` almost everywhere off `K`** (Evans–Gariepy, Theorem 3.14, proof, Steps 1 to 3,
pp. 141 to 142): for a nonempty compact `K ⊆ ℝ^n` and `d(x) = dist(x, K)`, the function `d` is
differentiable at `ℒⁿ`-a.e. `x ∉ K` with `|Dd(x)| = 1`. Differentiability is part of the conclusion,
since `fderiv` is `0` where a function is not differentiable. The hypothesis `K` nonempty is
needed: `infDist x ∅ = 0`. -/
theorem ae_differentiableAt_and_norm_fderiv_infDist_eq_one {n : ℕ}
    {K : Set (𝔼 n)} (hK : IsCompact K) (hne : K.Nonempty) :
    ∀ᵐ x ∂(volume : Measure (𝔼 n)).restrict Kᶜ,
      DifferentiableAt ℝ (fun y => Metric.infDist y K) x ∧
        ‖fderiv ℝ (fun y => Metric.infDist y K) x‖ = 1 := by
  rw [ae_restrict_iff' hK.isClosed.measurableSet.compl]
  filter_upwards [(lipschitz_infDist_pt K).ae_differentiableAt (μ := (volume : Measure (𝔼 n)))]
    with x hd hx
  exact ⟨hd, norm_fderiv_infDist_eq_one hK hne hx hd⟩

/-- **Level sets of distance functions** (Evans–Gariepy, Theorem 3.14, p. 141): for a nonempty
compact `K ⊆ ℝ^n`, `d(x) = dist(x, K)` and `0 < a < b`,
`∫_a^b H^{n-1}({d = t}) dt = ℒⁿ({a ≤ d ≤ b})`. The integral over `[a, b]` is that over `(a, b)`,
the endpoints being `ℒ¹`-null. -/
theorem lintegral_euclideanHausdorffMeasure_levelSet_infDist {n : ℕ}
    {K : Set (𝔼 n)} (hK : IsCompact K) (hne : K.Nonempty) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∫⁻ t in Icc a b, (μHE[n - 1] : Measure (𝔼 n)) {x | Metric.infDist x K = t} ∂volume =
      volume {x : 𝔼 n | a ≤ Metric.infDist x K ∧ Metric.infDist x K ≤ b} := by
  -- `a < b` is the book's hypothesis; the proof doesn't need it
  have _ := hab
  set d : 𝔼 n → ℝ := fun y => Metric.infDist y K with hd
  set A : Set (𝔼 n) := {x | a ≤ d x ∧ d x ≤ b} with hA
  have hdc : Continuous d := (lipschitz_infDist_pt K).continuous
  have hAm : MeasurableSet A :=
    (isClosed_le continuous_const hdc).measurableSet.inter
        (isClosed_le hdc continuous_const).measurableSet
  have hAK : A ⊆ Kᶜ := fun x hx hxK => by
    have : d x = 0 := infDist_zero_of_mem hxK
    linarith [hx.1]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : A = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨c, hc⟩ := hne
      have : x = c := Subsingleton.elim _ _
      subst this
      exact hAK hx hc
    have h0 : ∀ t ∈ Icc a b, {x : 𝔼 0 | d x = t} = ∅ := fun t ht => by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have hx' : d x = t := hx
      have hxA : x ∈ A := ⟨by rw [hx']; exact ht.1, by rw [hx']; exact ht.2⟩
      rw [this] at hxA
      exact hxA
    rw [setLIntegral_congr_fun measurableSet_Icc (fun t ht => by rw [h0 t ht])]
    simp [this]
  have hscal :=
      lintegral_enorm_fderiv_eq_lintegral_slice hn (lipschitz_infDist_pt K) hAm.nullMeasurableSet
  have hone : ∫⁻ x in A, ‖fderiv ℝ d x‖ₑ ∂volume = volume A := by
    have hae := ae_differentiableAt_and_norm_fderiv_infDist_eq_one hK hne
    have hae' : ∀ᵐ x ∂(volume : Measure (𝔼 n)).restrict A, ‖fderiv ℝ d x‖ₑ = 1 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hAK hae] with x hx
      rw [← ofReal_norm, hx.2]; simp
    rw [lintegral_congr_ae hae']
    simp
  rw [hone] at hscal
  rw [hscal, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Icc a b
  · rw [indicator_of_mem ht]
    congr 1
    ext x
    exact ⟨fun h => ⟨⟨by rw [show d x = t from h]; exact ht.1,
      by rw [show d x = t from h]; exact ht.2⟩, h⟩, fun h => h.2⟩
  · rw [indicator_of_notMem ht]
    have : A ∩ d ⁻¹' {t} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have h1 : d x = t := hx.2
      exact ht ⟨h1 ▸ hx.1.1, h1 ▸ hx.1.2⟩
    rw [this]; simp

end AnalysisBase.GeometricMeasure
