/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.Duality

/-!
# Interior subgradients and local Lipschitz bounds

Local upper bounds give Lipschitz bounds for proper convex extended-real functions.
In Banach spaces lower semicontinuity supplies these bounds at every interior-domain point.
The resulting supporting functionals and directional derivatives use the real representative
only where the function is finite.
-/

open Filter Topology Set
open scoped NNReal

namespace AnalysisBase.Convex

/-- A local upper bound makes a proper convex function finite and locally Lipschitz. -/
theorem local_lipschitz_of_upper_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (x : E) (r M : ℝ) (hr : 0 < r)
    (hb : ∀ y ∈ Metric.ball x r, f y ≤ (M : EReal)) :
    (∀ y ∈ Metric.ball x r, f y ≠ ⊤) ∧
      ∃ L : ℝ≥0, LipschitzOnWith L (fun y => (f y).toReal) (Metric.ball x (r / 4)) := by
  have hfin : ∀ y ∈ Metric.ball x r, f y ≠ ⊤ :=
    fun y hy => ne_top_of_le_ne_top (EReal.coe_ne_top M) (hb y hy)
  have hdom : Metric.ball x r ⊆ {y | f y < ⊤} :=
    fun y hy => lt_top_iff_ne_top.mpr (hfin y hy)
  have hreal : ∀ y ∈ Metric.ball x r, (f y).toReal ≤ M := by
    intro y hy
    have h := hb y hy
    rw [← EReal.coe_toReal (hfin y hy) (hf.1 y), EReal.coe_le_coe_iff] at h
    exact h
  have hconv := hc.subset hdom (convex_ball x r)
  refine ⟨hfin, hconv.exists_lipschitzOnWith_of_isBounded (by linarith) ?_⟩
  refine (isBounded_iff_forall_norm_le).2 ⟨|M| + 2 * |(f x).toReal|, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have href : 2 • x - y ∈ Metric.ball x r := by
    simpa [Metric.mem_ball, dist_eq_norm, two_smul, norm_sub_rev,
      show x + x - y - x = x - y by abel] using hy
  have hmid := hconv.2 hy href (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hid : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (2 • x - y) = x := by module
  rw [hid, smul_eq_mul, smul_eq_mul] at hmid
  rw [Real.norm_eq_abs, abs_le]
  have hyM := hreal y hy
  have hrefM := hreal _ href
  have hxabs := neg_abs_le (f x).toReal
  have hMabs := le_abs_self M
  have hxnonneg := abs_nonneg (f x).toReal
  constructor <;> linarith

/-- A proper lower semicontinuous convex function on a Banach space is locally Lipschitz
on the interior of its finite domain. -/
theorem interior_locally_lipschitz {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) (x : E) (hx : x ∈ interior {y | f y < ⊤}) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ {y | f y < ⊤} ∧
      ∃ L : ℝ≥0, LipschitzOnWith L (fun y => (f y).toReal) (Metric.ball x r) := by
  let C := interior {y | f y < ⊤}
  have hC : IsOpen C := isOpen_interior
  let : Nonempty C := ⟨⟨x, hx⟩⟩
  let : BaireSpace C := hC.baireSpace
  let S : ℕ → Set C := fun n => {y | f y ≤ ((n : ℝ) : EReal)}
  have hS : ∀ n, IsClosed (S n) := fun n =>
    (hl.comp continuous_subtype_val).isClosed_preimage _
  have hcover : ⋃ n, S n = univ := by
    apply eq_univ_of_forall
    intro y
    have hy : f y < ⊤ := (interior_subset (s := {y | f y < ⊤})) y.property
    obtain ⟨n, hn⟩ := exists_nat_ge (f y).toReal
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change f y ≤ ((n : ℝ) : EReal)
    rw [← EReal.coe_toReal hy.ne (hf.1 y)]
    exact EReal.coe_le_coe hn
  obtain ⟨n, z, hz⟩ := nonempty_interior_of_iUnion_of_closed hS hcover
  let V : Set E := Subtype.val '' interior (S n)
  have hV : IsOpen V := hC.isOpenMap_subtype_val _ isOpen_interior
  have hzV : (z : E) ∈ V := mem_image_of_mem _ hz
  have hbound : (𝓝 (z : E)).IsBoundedUnder (· ≤ ·) (fun y => (f y).toReal) := by
    refine ⟨n, ?_⟩
    change ∀ᶠ y in 𝓝 (z : E), (f y).toReal ≤ (n : ℝ)
    filter_upwards [hV.mem_nhds hzV] with y hy
    obtain ⟨w, hw, rfl⟩ := hy
    have hw' : f w ≤ ((n : ℝ) : EReal) := (interior_subset (s := S n)) hw
    have hR := EReal.toReal_le_toReal hw' (hf.1 w) (EReal.coe_ne_top (n : ℝ))
    rw [EReal.toReal_coe] at hR
    exact hR
  have hconv : ConvexOn ℝ C (fun y => (f y).toReal) :=
    hc.subset interior_subset hc.1.interior
  have hinit : ∃ z ∈ C, (𝓝 z).IsBoundedUnder (· ≤ ·) (fun y => (f y).toReal) :=
    ⟨z, z.property, hbound⟩
  have hloc : LocallyLipschitzOn C (fun y => (f y).toReal) :=
    ((hconv.continuousOn_tfae hC ⟨x, hx⟩).out 4 1).mp hinit
  obtain ⟨L, U, hU, hLU⟩ := hloc hx
  rw [hC.nhdsWithin_eq hx] at hU
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (hC.mem_nhds hx))
  exact ⟨r, hr, fun y hy => interior_subset (hrU hy).2,
    L, hLU.mono (fun y hy => (hrU hy).1)⟩


private theorem dir_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {S : Set E} (hc : ConvexOn ℝ S g) (x v : E) :
    ConvexOn ℝ {t : ℝ | x + t • v ∈ S} (fun t : ℝ => g (x + t • v)) := by
  have heq (a b s t : ℝ) (hab : a + b = 1) :
      x + (a * s + b * t) • v = a • (x + s • v) + b • (x + t • v) := by
    calc
      _ = (a + b) • x + (a * s + b * t) • v := by rw [hab, one_smul]
      _ = _ := by module
  constructor
  · intro s hs t ht a b ha hb hab
    change x + (a * s + b * t) • v ∈ S
    rw [heq a b s t hab]
    exact hc.1 hs ht ha hb hab
  · intro s hs t ht a b ha hb hab
    change g (x + (a * s + b * t) • v) ≤ a * g (x + s • v) + b * g (x + t • v)
    rw [heq a b s t hab]
    exact hc.2 hs ht ha hb hab

private theorem dir_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x : E} {r : ℝ} (hr : 0 < r) (hfin : Metric.ball x r ⊆ S) (v : E) :
    (0 : ℝ) ∈ interior {t : ℝ | x + t • v ∈ S} := by
  rw [mem_interior_iff_mem_nhds]
  have ht : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
  have hb : Metric.ball x r ∈ 𝓝 (x + (0 : ℝ) • v) := by
    simpa using Metric.ball_mem_nhds x hr
  exact Filter.mem_of_superset (ht.preimage_mem_nhds hb) (fun _ h => hfin h)

private theorem dir_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {S : Set E} (hc : ConvexOn ℝ S g) (x v : E) {r : ℝ}
    (hr : 0 < r) (hfin : Metric.ball x r ⊆ S) :
    Tendsto (fun t : ℝ => (g (x + t • v) - g x) / t) (𝓝[>] 0)
      (𝓝 (derivWithin (fun t : ℝ => g (x + t • v)) (Ioi 0) 0)) := by
  have hd := (dir_convex hc x v).hasDerivWithinAt_rightDeriv_of_mem_interior
    (dir_interior hr hfin v)
  simpa only [slope_fun_def_field, sub_zero, zero_smul, add_zero] using
    (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp hd

private theorem dir_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {S : Set E} (hc : ConvexOn ℝ S g) (x : E) {r : ℝ}
    (hr : 0 < r) (hfin : Metric.ball x r ⊆ S)
    (L : ℝ≥0) (hL : LipschitzOnWith L g (Metric.ball x r)) :
    ∃ p : E → ℝ, Continuous p ∧
      (∀ v w, p (v + w) ≤ p v + p w) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ v, p (t • v) = t * p v) ∧
      (∀ v, |p v| ≤ (L : ℝ) * ‖v‖) ∧
      (∀ v, Tendsto (fun t : ℝ => (g (x + t • v) - g x) / t)
        (𝓝[>] 0) (𝓝 (p v))) ∧
      (∀ y ∈ S, p (y - x) ≤ g y - g x) := by
  let p : E → ℝ := fun v => derivWithin (fun t : ℝ => g (x + t • v)) (Ioi 0) 0
  have htend (v : E) : Tendsto (fun t : ℝ => (g (x + t • v) - g x) / t)
      (𝓝[>] 0) (𝓝 (p v)) := dir_tendsto hc x v hr hfin
  have hmem (v : E) : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ Metric.ball x r := by
    have ht : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    apply ht.eventually_mem
    simpa using Metric.ball_mem_nhds x hr
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hlip : LipschitzWith L p := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    apply le_of_tendsto ((htend v).dist (htend w))
    filter_upwards [hmem v, hmem w, hpos] with t hv hw ht
    have h := hL.dist_le_mul _ hv _ hw
    rw [Real.dist_eq] at h ⊢
    have heq : (g (x + t • v) - g x) / t - (g (x + t • w) - g x) / t =
        (g (x + t • v) - g (x + t • w)) / t := by ring
    rw [heq, abs_div, abs_of_pos ht]
    apply (div_le_iff₀ ht).2
    have heq' : x + t • v - (x + t • w) = t • (v - w) := by module
    rw [dist_eq_norm, heq', norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h
    simpa only [dist_eq_norm] using (show
      |g (x + t • v) - g (x + t • w)| ≤ (L : ℝ) * ‖v - w‖ * t by nlinarith)
  have hzero : p 0 = 0 := by
    apply tendsto_nhds_unique (htend 0)
    simp
  have hbound (v : E) : |p v| ≤ (L : ℝ) * ‖v‖ := by
    simpa [Real.dist_eq, hzero, dist_eq_norm] using hlip.dist_le_mul v 0
  have hmul (a : ℝ) (ha : 0 < a) :
      Tendsto (fun t : ℝ => a * t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · simpa using (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun t : ℝ => a * t) (𝓝[>] 0) (𝓝 (a * 0)))
    · filter_upwards [hpos] with t ht using mul_pos ha ht
  have hhom (a : ℝ) (ha : 0 ≤ a) (v : E) : p (a • v) = a * p v := by
    rcases eq_or_lt_of_le ha with rfl | ha
    · simp [hzero]
    apply tendsto_nhds_unique (htend (a • v))
    have h := ((htend v).comp (hmul a ha)).const_mul a
    apply h.congr'
    filter_upwards [hpos] with t ht
    dsimp only [Function.comp_apply]
    rw [smul_smul]
    rw [mul_comm t a]
    field_simp [ha.ne', ht.ne']
  have hadd (v w : E) : p (v + w) ≤ p v + p w := by
    apply le_of_tendsto_of_tendsto (htend (v + w))
      (((htend v).comp (hmul 2 (by norm_num))).add
        ((htend w).comp (hmul 2 (by norm_num))))
    filter_upwards [(hmul 2 (by norm_num)).eventually (hmem v),
      (hmul 2 (by norm_num)).eventually (hmem w), hpos] with t hv hw ht
    have h := hc.2 (hfin hv) (hfin hw) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have heq : (1 / 2 : ℝ) • (x + (2 * t) • v) +
        (1 / 2 : ℝ) • (x + (2 * t) • w) = x + t • (v + w) := by module
    rw [heq] at h
    change (g (x + t • (v + w)) - g x) / t ≤
      (g (x + (2 * t) • v) - g x) / (2 * t) +
      (g (x + (2 * t) • w) - g x) / (2 * t)
    apply (div_le_iff₀ ht).2
    convert (show g (x + t • (v + w)) - g x ≤
      (g (x + (2 * t) • v) + g (x + (2 * t) • w)) / 2 - g x by
        dsimp at h; linarith) using 1
    field_simp
    ring
  refine ⟨p, hlip.continuous, hadd, hhom, hbound, htend, ?_⟩
  intro y hy
  have h := (dir_convex hc x (y - x)).rightDeriv_le_slope_of_mem_interior
    (dir_interior hr hfin (y - x)) (y := 1) (by simpa using hy) (by norm_num)
  simpa [p, slope_def_field] using h

/-- Right directional derivatives of a locally Lipschitz convex function are continuous and
sublinear, with the same norm bound and a global secant bound. -/
theorem directional_derivative_exists {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (x : E) (r : ℝ) (hr : 0 < r) (hfin : Metric.ball x r ⊆ {y | f y < ⊤})
    (L : ℝ≥0) (hL : LipschitzOnWith L (fun y => (f y).toReal) (Metric.ball x r)) :
    ∃ p : E → ℝ, Continuous p ∧
      (∀ v w, p (v + w) ≤ p v + p w) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ v, p (t • v) = t * p v) ∧
      (∀ v, |p v| ≤ (L : ℝ) * ‖v‖) ∧
      (∀ v, Filter.Tendsto
        (fun t : ℝ => ((f (x + t • v)).toReal - (f x).toReal) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (p v))) ∧
      (∀ y, f y < ⊤ → p (y - x) ≤ (f y).toReal - (f x).toReal) := by
  exact dir_real hc x hr hfin L hL

private theorem subgradients_of_continuousAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (x : E) (hx : x ∈ interior {y | f y < ⊤})
    (hcont : ContinuousAt (fun y => (f y).toReal) x) :
    (subdifferential f x).Nonempty := by
  obtain ⟨p, hp⟩ := exists_subgradient_of_continuousAt isOpen_interior
    (hc.subset interior_subset hc.1.interior) hx hcont
  have hxfin : f x ≠ ⊤ := (interior_subset hx).ne
  refine ⟨p, hf.1 x, hxfin, ?_⟩
  intro y
  by_cases hy : f y = ⊤
  · simp [hy]
  have hyfin : y ∈ {y | f y < ⊤} := lt_top_iff_ne_top.mpr hy
  have hz := hc.1.combo_interior_self_mem_interior hx hyfin
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hs := hp _ hz
  have hc' := hc.2 (interior_subset hx) hyfin
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - x =
      (1 / 2 : ℝ) • (y - x) := by module
  rw [hid, map_smul, smul_eq_mul] at hs
  simp only [smul_eq_mul] at hc'
  rw [← EReal.coe_toReal hxfin (hf.1 x), ← EReal.coe_toReal hy (hf.1 y),
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- A proper convex function bounded above near a point has a continuous subgradient there. -/
theorem subdifferential_nonempty_of_upper_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (x : E) (r M : ℝ) (hr : 0 < r)
    (hb : ∀ y ∈ Metric.ball x r, f y ≤ (M : EReal)) :
    (subdifferential f x).Nonempty := by
  obtain ⟨hfin, L, hL⟩ := local_lipschitz_of_upper_bound f hf hc x r M hr hb
  have hx : x ∈ interior {y | f y < ⊤} := mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (Metric.ball_mem_nhds x hr)
      (fun y hy => lt_top_iff_ne_top.mpr (hfin y hy)))
  exact subgradients_of_continuousAt f hf hc x hx
    (hL.continuousOn.continuousAt (Metric.ball_mem_nhds x (by positivity)))

/-- A lower semicontinuous proper convex function has subgradients throughout its
interior domain. -/
theorem subdifferential_nonempty_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) (x : E) (hx : x ∈ interior {y | f y < ⊤}) :
    (subdifferential f x).Nonempty := by
  obtain ⟨r, hr, _, L, hL⟩ := interior_locally_lipschitz f hf hc hl x hx
  exact subgradients_of_continuousAt f hf hc x hx
    (hL.continuousOn.continuousAt (Metric.ball_mem_nhds x hr))

/-- At an interior differentiability point the derivative is the unique subgradient. -/
theorem subdifferential_eq_singleton_of_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (x : E) (hx : x ∈ interior {y | f y < ⊤}) (p : StrongDual ℝ E)
    (hd : HasFDerivAt (fun y => (f y).toReal) p x) :
    subdifferential f x = {p} := by
  have hfin : ∀ᶠ y in 𝓝 x, f y < ⊤ := mem_interior_iff_mem_nhds.mp hx
  have hxfin : f x ≠ ⊤ := (interior_subset hx).ne
  have hupper : ∀ᶠ y in 𝓝 x, f y ≤ (((f x).toReal + 1 : ℝ) : EReal) := by
    have hreal : ∀ᶠ y in 𝓝 x, (f y).toReal ≤ (f x).toReal + 1 :=
      hd.continuousAt.eventually (eventually_le_nhds (by linarith))
    filter_upwards [hfin, hreal] with y hy hbound
    rw [← EReal.coe_toReal hy.ne (hf.1 y)]
    exact EReal.coe_le_coe_iff.mpr hbound
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hupper
  have hne := subdifferential_nonempty_of_upper_bound f hf hc x r ((f x).toReal + 1) hr
    (fun y hy => hb hy)
  have huniq : ∀ q ∈ subdifferential f x, q = p := by
    intro q hq
    have hmin : IsLocalMin (fun y => (f y).toReal - q y) x := by
      filter_upwards [hfin] with y hy
      have hs := hq.2.2 y
      rw [← EReal.coe_toReal hxfin (hf.1 x),
        ← EReal.coe_toReal hy.ne (hf.1 y), ← EReal.coe_add] at hs
      have hreal := EReal.coe_le_coe_iff.mp hs
      simp only [map_sub] at hreal
      linarith
    have hzero : p - q = 0 := hmin.hasFDerivAt_eq_zero (hd.sub q.hasFDerivAt)
    exact (sub_eq_zero.mp hzero).symm
  apply Set.eq_singleton_iff_nonempty_unique_mem.mpr
  exact ⟨hne, huniq⟩

end AnalysisBase.Convex
