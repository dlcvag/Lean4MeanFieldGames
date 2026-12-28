/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.OpenWeakSobolev
import AnalysisBase.Sobolev.OpenWeakLipschitz
import AnalysisBase.Sobolev.DiffeoPullbackSobolev
import AnalysisBase.Domains.CollarReflectionDiffeo

/-!
# Gluing across the boundary of a convex `C²` domain: smooth functions

Let `Ω` be a `C²` domain with collar `h : C2Collar Ω δ U` and let `R = collarReflection Ω` and
`d = signedDist Ω`. For `0 < ε ≤ δ` write `Ω_ε = {x | -ε < d x}` (an open set: `Ω`, its frontier,
and the outer strip `{-ε < d < 0}`). The *glued function* of `u : E → β` is

`extBar Ω u x = u x` for `x ∈ Ω` and `u (R x)` otherwise,

and the *glued derivative* of `g : E → E →L[ℝ] ℝ` is `extBarG Ω g x = g x` for `x ∈ Ω` and
`(g (R x)) ∘ DR(x)` otherwise. Since `R` fixes the frontier, the two cases agree there for `u`.

This file proves the weak-derivative identity across the frontier for a `C¹` function `φ` with
compact support on `E`:

* `lipschitzOn_piecewise`: a function equal to `f` where `d > 0` and to `g` where `d ≤ 0`, with
  `f = g` on `{d = 0}`, is as Lipschitz as `f` and `g` on a convex set;
* `locallyLipschitzOn_extBar`: `extBar Ω φ` is locally Lipschitz on `Ω_ε`;
* `hasWeakDerivOn_extBar_of_contDiff`: for convex `Ω`,
  `HasWeakDerivOn μ Ω_ε (extBar Ω φ) (extBarG Ω (D φ))`.

The general case, by density, is in `ConvexExtensionBound`.
-/

open MeasureTheory Filter Set Topology Metric
open scoped ENNReal NNReal ContDiff

namespace AnalysisBase.Sobolev.OpenWeak

open AnalysisBase.Domains

noncomputable section

set_option linter.unusedSectionVars false

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
/-- **The glued function.** `extBar Ω u x = u x` on `Ω` and `u (R x)` off `Ω`, where
`R = collarReflection Ω`. -/
def extBar {β : Type*} (Ω : Set E) (u : E → β) (x : E) : β :=
  if x ∈ Ω then u x else u (collarReflection Ω x)

open Classical in
/-- **The glued derivative.** `extBarG Ω g x = g x` on `Ω` and `(g (R x)) ∘ DR(x)` off `Ω`. -/
def extBarG (Ω : Set E) (g : E → E →L[ℝ] ℝ) (x : E) : E →L[ℝ] ℝ :=
  if x ∈ Ω then g x else (g (collarReflection Ω x)).comp (fderiv ℝ (collarReflection Ω) x)

theorem extBar_of_mem {β : Type*} {Ω : Set E} {u : E → β} {x : E} (hx : x ∈ Ω) :
    extBar Ω u x = u x := by
  simp [extBar, hx]

theorem extBar_of_notMem {β : Type*} {Ω : Set E} {u : E → β} {x : E} (hx : x ∉ Ω) :
    extBar Ω u x = u (collarReflection Ω x) := by
  simp [extBar, hx]

theorem extBarG_of_mem {Ω : Set E} {g : E → E →L[ℝ] ℝ} {x : E} (hx : x ∈ Ω) :
    extBarG Ω g x = g x := by
  simp [extBarG, hx]

theorem extBarG_of_notMem {Ω : Set E} {g : E → E →L[ℝ] ℝ} {x : E} (hx : x ∉ Ω) :
    extBarG Ω g x = (g (collarReflection Ω x)).comp (fderiv ℝ (collarReflection Ω) x) := by
  simp [extBarG, hx]

theorem extBar_add {Ω : Set E} (u w : E → ℝ) : extBar Ω (u + w) = extBar Ω u + extBar Ω w := by
  funext x
  by_cases hx : x ∈ Ω <;> simp [extBar, hx]

theorem extBar_smul {Ω : Set E} (c : ℝ) (u : E → ℝ) : extBar Ω (c • u) = c • extBar Ω u := by
  funext x
  by_cases hx : x ∈ Ω <;> simp [extBar, hx]

theorem extBarG_add {Ω : Set E} (g h : E → E →L[ℝ] ℝ) :
    extBarG Ω (g + h) = extBarG Ω g + extBarG Ω h := by
  funext x
  by_cases hx : x ∈ Ω <;> simp [extBarG, hx]

theorem extBarG_smul {Ω : Set E} (c : ℝ) (g : E → E →L[ℝ] ℝ) :
    extBarG Ω (c • g) = c • extBarG Ω g := by
  funext x
  by_cases hx : x ∈ Ω <;> simp [extBarG, hx]

end Defs

/-! ### Lipschitz continuity of a function glued along a level set -/

section Piecewise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mixed case: if `d y > 0 ≥ d z`, the segment from `z` to `y` crosses `{d = 0}`. -/
theorem abs_sub_le_of_crossing {s : Set E} (hs : Convex ℝ s) {d f g : E → ℝ} (hd : Continuous d)
    {L : ℝ} (hf : ∀ y ∈ s, ∀ z ∈ s, |f y - f z| ≤ L * ‖y - z‖)
    (hg : ∀ y ∈ s, ∀ z ∈ s, |g y - g z| ≤ L * ‖y - z‖)
    (hfg : ∀ x ∈ s, d x = 0 → f x = g x) {y z : E} (hy : y ∈ s) (hz : z ∈ s)
    (hdy : 0 < d y) (hdz : d z ≤ 0) : |f y - g z| ≤ L * ‖y - z‖ := by
  have hc : ContinuousOn (fun t : ℝ => d (z + t • (y - z))) (Icc 0 1) :=
    (hd.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  have hmem : (0 : ℝ) ∈ Icc (d (z + (0 : ℝ) • (y - z))) (d (z + (1 : ℝ) • (y - z))) := by
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel, mem_Icc]
    exact ⟨hdz, hdy.le⟩
  obtain ⟨t, ht, hdt⟩ := intermediate_value_Icc zero_le_one hc hmem
  set w := z + t • (y - z) with hw
  have hws : w ∈ s := hs.add_smul_sub_mem hz hy ht
  have hfw : f w = g w := hfg w hws hdt
  have h1 := hf y hy w hws
  have h2 := hg w hws z hz
  have e1 : y - w = (1 - t) • (y - z) := by
    rw [hw, sub_smul, one_smul]; abel
  have e2 : w - z = t • (y - z) := by rw [hw]; abel
  have n1 : ‖y - w‖ = (1 - t) * ‖y - z‖ := by
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
  have n2 : ‖w - z‖ = t * ‖y - z‖ := by
    rw [e2, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  calc |f y - g z| = |(f y - f w) + (g w - g z)| := by rw [hfw]; ring_nf
    _ ≤ |f y - f w| + |g w - g z| := abs_add_le _ _
    _ ≤ L * ‖y - w‖ + L * ‖w - z‖ := add_le_add h1 h2
    _ = L * ‖y - z‖ := by rw [n1, n2]; ring

open Classical in
/-- **A function glued along a level set.** Let `s` be convex and `f`, `g` be `L`-Lipschitz on `s`
with `f = g` on `{d = 0} ∩ s`. Then `x ↦ if 0 < d x then f x else g x` is `L`-Lipschitz on `s`. -/
theorem lipschitzOn_piecewise {s : Set E} (hs : Convex ℝ s) {d f g : E → ℝ} (hd : Continuous d)
    {L : ℝ} (hf : ∀ y ∈ s, ∀ z ∈ s, |f y - f z| ≤ L * ‖y - z‖)
    (hg : ∀ y ∈ s, ∀ z ∈ s, |g y - g z| ≤ L * ‖y - z‖)
    (hfg : ∀ x ∈ s, d x = 0 → f x = g x) {y z : E} (hy : y ∈ s) (hz : z ∈ s) :
    |(if 0 < d y then f y else g y) - (if 0 < d z then f z else g z)| ≤ L * ‖y - z‖ := by
  by_cases h1 : 0 < d y <;> by_cases h2 : 0 < d z
  · simpa [h1, h2] using hf y hy z hz
  · simp only [h1, h2, ite_true, ite_false]
    exact abs_sub_le_of_crossing hs hd hf hg hfg hy hz h1 (not_lt.1 h2)
  · simp only [h1, h2, ite_true, ite_false]
    rw [abs_sub_comm, norm_sub_rev]
    exact abs_sub_le_of_crossing hs hd hf hg hfg hz hy h2 (not_lt.1 h1)
  · simpa [h1, h2] using hg y hy z hz

end Piecewise

/-! ### The glued function of a smooth function is locally Lipschitz -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Set E} {δ : ℝ} {U : Set E}

/-- The Hessian bound `M` of a collar is nonnegative. -/
theorem hessian_bound_nonneg (h : C2Collar Ω δ U) {M : ℝ}
    (hM : ∀ x, |signedDist Ω x| ≤ δ → ‖fderiv ℝ (gradient (signedDist Ω)) x‖ ≤ M) : 0 ≤ M := by
  obtain ⟨x, hx⟩ := h.frontier_nonempty
  have h0 := (signedDist_eq_zero_iff h.isOpen_domain h.frontier_nonempty).2 hx
  exact (norm_nonneg _).trans (hM x (by rw [h0]; simpa using h.delta_pos.le))

theorem collar_mem_iff_pos (h : C2Collar Ω δ U) {x : E} : x ∈ Ω ↔ 0 < signedDist Ω x :=
  (signedDist_pos_iff h.isOpen_domain h.frontier_nonempty).symm

/-- `extBar Ω φ` is locally Lipschitz on `Ω_ε = {-ε < d}` for a globally Lipschitz `φ`. -/
theorem locallyLipschitzOn_extBar (h : C2Collar Ω δ U) {ε M : ℝ} (hε0 : 0 < ε) (hε : ε ≤ δ)
    (hM : ∀ x, |signedDist Ω x| ≤ δ → ‖fderiv ℝ (gradient (signedDist Ω)) x‖ ≤ M)
    {φ : E → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ) :
    LocallyLipschitzOn {x | -ε < signedDist Ω x} (extBar Ω φ) := by
  intro x hx
  have hM0 := hessian_bound_nonneg h hM
  have hdl : ∀ y z : E, |signedDist Ω y - signedDist Ω z| ≤ dist y z := fun y z => by
    have := (signedDist_lipschitz Ω).dist_le_mul y z
    simpa [Real.dist_eq] using this
  have hx' : -ε < signedDist Ω x := hx
  by_cases hxΩ : 0 < signedDist Ω x
  · refine ⟨L, ball x (signedDist Ω x), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hxΩ), ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    have hpos : ∀ w ∈ ball x (signedDist Ω x), 0 < signedDist Ω w := fun w hw => by
      have := hdl x w
      rw [mem_ball] at hw
      have h2 := (abs_le.1 this).2
      rw [dist_comm] at hw
      linarith
    rw [extBar_of_mem ((collar_mem_iff_pos h).2 (hpos y hy)),
      extBar_of_mem ((collar_mem_iff_pos h).2 (hpos z hz))]
    exact hφ.dist_le_mul y z
  · push_neg at hxΩ
    set r := ε + signedDist Ω x with hr
    have hr0 : 0 < r := by rw [hr]; linarith
    set K : ℝ := 1 + 2 * ε * M with hK
    have hK1 : 1 ≤ K := by rw [hK]; nlinarith [mul_nonneg hε0.le hM0]
    have hK0 : 0 ≤ K := by linarith
    have hstrip : ∀ w ∈ ball x r, |signedDist Ω w| < ε := fun w hw => by
      have := abs_le.1 (hdl w x)
      rw [mem_ball] at hw
      rw [abs_lt]
      constructor <;> linarith [this.1, this.2]
    refine ⟨L * Real.toNNReal K, ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr0), ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    have hLip := lipschitzOn_piecewise (s := ball x r) (convex_ball x r) (d := signedDist Ω)
      (f := φ) (g := fun w => φ (collarReflection Ω w)) (L := (L : ℝ) * K)
      (signedDist_lipschitz Ω).continuous
      (fun y _ z _ => by
        have := hφ.dist_le_mul y z
        rw [Real.dist_eq, dist_eq_norm] at this
        calc |φ y - φ z| ≤ L * ‖y - z‖ := this
          _ ≤ L * K * ‖y - z‖ := by
            have : (0 : ℝ) ≤ L := L.2
            nlinarith [mul_nonneg (mul_nonneg this (sub_nonneg.2 hK1)) (norm_nonneg (y - z))])
      (fun y hy z hz => by
        have h1 := hφ.dist_le_mul (collarReflection Ω y) (collarReflection Ω z)
        rw [Real.dist_eq, dist_eq_norm] at h1
        have h2 := h.norm_collarReflection_sub_le hM hε (convex_ball x r) hstrip hz hy
        calc |φ (collarReflection Ω y) - φ (collarReflection Ω z)|
            ≤ L * ‖collarReflection Ω y - collarReflection Ω z‖ := h1
          _ ≤ L * (K * ‖y - z‖) := by
            have : (0 : ℝ) ≤ L := L.2
            exact mul_le_mul_of_nonneg_left h2 this
          _ = L * K * ‖y - z‖ := by ring)
      (fun w hw hw0 => by
        have hwδ : |signedDist Ω w| ≤ δ := (hstrip w hw).le.trans hε
        rw [(h.collarReflection_eq_self_iff hwδ).2 hw0])
      hy hz
    have e : ∀ w, extBar Ω φ w =
        if 0 < signedDist Ω w then φ w else φ (collarReflection Ω w) := fun w => by
      by_cases hw : w ∈ Ω
      · rw [extBar_of_mem hw, if_pos ((collar_mem_iff_pos h).1 hw)]
      · rw [extBar_of_notMem hw, if_neg (fun hh => hw ((collar_mem_iff_pos h).2 hh))]
    rw [e y, e z, Real.dist_eq, dist_eq_norm]
    have hc : ((L * Real.toNNReal K : ℝ≥0) : ℝ) = L * K := by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hK0]
    rw [hc]
    exact hLip

/-- The zero set of `d` is the frontier of `Ω`, a null set when `Ω` is convex. -/
theorem measure_signedDist_eq_zero (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω) :
    μ {x | signedDist Ω x = 0} = 0 := by
  have : {x | signedDist Ω x = 0} = frontier Ω := by
    ext x
    exact signedDist_eq_zero_iff h.isOpen_domain h.frontier_nonempty
  rw [this]
  exact hconv.addHaar_frontier μ

/-- **The weak derivative of the glued function of a `C¹` function with compact support.**
Let `Ω` be a convex `C²` domain with collar `h : C2Collar Ω δ U`, `0 < ε ≤ δ`, and `φ` of class
`C¹` with compact support on `E`. Then `extBar Ω φ` has weak derivative `extBarG Ω (Dφ)` on
`Ω_ε = {-ε < d}`: `Dφ` inside `Ω` and `(Dφ ∘ R) · DR` in the outer strip. -/
theorem hasWeakDerivOn_extBar_of_contDiff (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    {ε M : ℝ} (hε0 : 0 < ε) (hε : ε ≤ δ)
    (hM : ∀ x, |signedDist Ω x| ≤ δ → ‖fderiv ℝ (gradient (signedDist Ω)) x‖ ≤ M)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    HasWeakDerivOn μ {x | -ε < signedDist Ω x} (extBar Ω φ)
      (extBarG Ω fun x => fderiv ℝ φ x) := by
  have hdc : Continuous (signedDist Ω) := (signedDist_lipschitz Ω).continuous
  have hopen : IsOpen {x | -ε < signedDist Ω x} := isOpen_lt continuous_const hdc
  obtain ⟨L, hL⟩ := hφ.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  have hw := hasWeakDerivOn_of_locallyLipschitzOn (μ := μ) hopen
    (locallyLipschitzOn_extBar h hε0 hε hM hL)
  refine hw.congr EventuallyEq.rfl ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' hopen.measurableSet]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_signedDist_eq_zero (μ := μ) h hconv)]
    with x hx0 hxε
  change fderiv ℝ (extBar Ω φ) x = extBarG Ω (fun x => fderiv ℝ φ x) x
  by_cases hxΩ : x ∈ Ω
  · rw [extBarG_of_mem hxΩ]
    have : extBar Ω φ =ᶠ[𝓝 x] φ := by
      filter_upwards [h.isOpen_domain.mem_nhds hxΩ] with y hy
      exact extBar_of_mem hy
    rw [this.fderiv_eq]
  · have hneg : signedDist Ω x < 0 :=
      lt_of_le_of_ne (not_lt.1 fun hh => hxΩ ((collar_mem_iff_pos h).2 hh)) hx0
    rw [extBarG_of_notMem hxΩ]
    have hev : extBar Ω φ =ᶠ[𝓝 x] φ ∘ collarReflection Ω := by
      filter_upwards [(isOpen_lt hdc continuous_const).mem_nhds hneg] with y hy
      exact extBar_of_notMem fun hyΩ => absurd ((collar_mem_iff_pos h).1 hyΩ) (not_lt.2 hy.le)
    have hxδ : |signedDist Ω x| ≤ δ := by
      rw [abs_of_neg hneg]
      have : -ε < signedDist Ω x := hxε
      linarith
    have hRd := h.differentiableAt_collarReflection (h.collar_subset hxδ)
    rw [hev.fderiv_eq, fderiv_comp x (hφ.differentiable one_ne_zero _) hRd]

end Smooth

end

end AnalysisBase.Sobolev.OpenWeak
