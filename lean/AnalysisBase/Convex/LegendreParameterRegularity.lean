/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.LegendreParameter

/-!
# One-variable Legendre transform with a parameter: joint `C¹` regularity

Joint `C¹` regularity in `(x, v)` on `Set.Icc a b ×ˢ Set.univ` (`a < b`) for the parameterized
one-variable Legendre transform `paramLegendre H x v = ⨆ p : ℝ, (-(v * p) - H x p)` and its
velocity derivative `deriv (paramLegendre H x) v`, formalizing the joint regularity assertions of
Remark 2.1 (`rem:Lagrangian`, lines 424–446) under Assumption 1 (`assump:H`, lines 412–421) of
Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games* (`main.tex`):

5. `contDiffOn_paramLegendre_deriv`: `(x, v) ↦ deriv (paramLegendre H x) v` is `ContDiffOn ℝ 1`
   on `Set.Icc a b ×ˢ Set.univ` when `a < b`.
6. `contDiffOn_paramLegendre`: `(x, v) ↦ paramLegendre H x v` is `ContDiffOn ℝ 1` on
   `Set.Icc a b ×ˢ Set.univ` when `a < b`, with partial derivatives `∂ᵥL = DvL` and
   `∂ₓL(x, v) = -∂ₓH(x, -DvL(x, v))` within `Set.Icc a b` (and the corresponding joint
   `HasFDerivWithinAt` on `Set.Icc a b ×ˢ Set.univ`).

## Proof method

Because `Set.Icc a b ×ˢ Set.univ` has boundary points at `x = a` and `x = b` and Assumption 1
assumes superlinearity pointwise in `x` rather than uniformly, we neither invoke Mathlib's
open-set implicit function theorem (`ImplicitFunctionData`) nor rely on uniform coercive ball
bounds:
1. Joint continuity of the optimizer `P(x, v) = -deriv (paramLegendre H x) v` on
   `Set.Icc a b ×ˢ Set.univ` is proved directly by order sandwiching from joint continuity of
   `DpH` and strict monotonicity of `DpH x`.
2. Joint differentiability (`HasFDerivWithinAt`) of `P` within `Set.Icc a b ×ˢ Set.univ` is proved
   directly by linearizing `DpH x (P(x, v)) + v = 0` within `Set.Icc a b ×ˢ Set.univ` and dividing
   by `∂ₚ(DpH)(x, P(x, v)) = deriv (DpH x) (P(x, v)) > 0`; continuity of that derivative map on
   `Set.Icc a b ×ˢ Set.univ` yields `ContDiffOn ℝ 1` via
   `contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn`.
3. Substituting `paramLegendre H x v = -(v * P(x, v)) - H x (P(x, v))` yields `ContDiffOn ℝ 1` of
   `Function.uncurry (paramLegendre H)` by composition, and the envelope cancellation
   `-(v + DpH x (P(x, v))) = 0` gives the joint Fréchet and partial derivatives within
   `Set.Icc a b`.

Requiring `a < b` is essential for non-vacuity: for `a > b` the domain `Set.Icc a b` is empty, and
for `a = b` the singleton `Set.Icc a a = {a}` lacks `UniqueDiffOn ℝ`, making `HasDerivWithinAt · c
{a} a` hold vacuously for every `c : ℝ` and `derivWithin · {a} a` vanish identically.
-/

set_option autoImplicit false

open Filter Topology Set
open scoped ContDiff

namespace AnalysisBase.Convex

private theorem continuousOn_neg_deriv_paramLegendre {a b : ℝ} {H DpH : ℝ → ℝ → ℝ}
    (hDpH : ∀ x ∈ Icc a b, ∀ p : ℝ, HasDerivAt (H x) (DpH x p) p)
    (hDpH_cont : ContinuousOn (Function.uncurry DpH) (Icc a b ×ˢ univ))
    (hsuper : ∀ x ∈ Icc a b, Tendsto (fun p : ℝ => H x p / |p|) (cocompact ℝ) atTop)
    (hDppH : ∀ x ∈ Icc a b, ∀ p : ℝ, 0 < deriv (DpH x) p) :
    ContinuousOn (fun xv : ℝ × ℝ => -deriv (paramLegendre H xv.1) xv.2) (Icc a b ×ˢ univ) := by
  let P : ℝ × ℝ → ℝ := fun xv => -deriv (paramLegendre H xv.1) xv.2
  have hmono : ∀ x ∈ Icc a b, StrictMono (DpH x) := fun x hx =>
    (strictMono_continuous_bijective_of_superlinear (hDpH x hx) (hsuper x hx) (hDppH x hx)).1
  have hcomp : ∀ x ∈ Icc a b, ∀ v : ℝ, DpH x (P (x, v)) = -v := fun x hx v =>
    (paramLegendre_hasDerivAt_and_duality (hDpH x hx) (hsuper x hx) (hDppH x hx)).2.2.1 v
  intro w₀ hw₀
  rcases hw₀ with ⟨hx₀, _⟩
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro l hl
    have hlt₀ : DpH w₀.1 l + w₀.2 < 0 := by
      have h1 : DpH w₀.1 l < DpH w₀.1 (P w₀) := hmono w₀.1 hx₀ hl
      have h2 : DpH w₀.1 (P w₀) = -w₀.2 := hcomp w₀.1 hx₀ w₀.2
      linarith
    have hslice_cont : ContinuousWithinAt (fun w : ℝ × ℝ => DpH w.1 l + w.2)
        (Icc a b ×ˢ univ) w₀ := by
      have hmap : MapsTo (fun w : ℝ × ℝ => (w.1, l)) (Icc a b ×ˢ univ) (Icc a b ×ˢ univ) :=
        fun w hw => ⟨hw.1, mem_univ l⟩
      have hcomp_l : ContinuousOn (fun w : ℝ × ℝ => DpH w.1 l) (Icc a b ×ˢ univ) :=
        hDpH_cont.comp (continuousOn_fst.prodMk continuousOn_const) hmap
      exact (hcomp_l w₀ ⟨hx₀, mem_univ w₀.2⟩).add continuousWithinAt_snd
    filter_upwards [self_mem_nhdsWithin,
      hslice_cont.eventually (eventually_lt_nhds hlt₀)] with w hw hlt
    have hDpH_lt : DpH w.1 l < DpH w.1 (P w) := by
      have heq : DpH w.1 (P w) = -w.2 := hcomp w.1 hw.1 w.2
      linarith
    exact (hmono w.1 hw.1).lt_iff_lt.mp hDpH_lt
  · intro u hu
    have hgt₀ : 0 < DpH w₀.1 u + w₀.2 := by
      have h1 : DpH w₀.1 (P w₀) < DpH w₀.1 u := hmono w₀.1 hx₀ hu
      have h2 : DpH w₀.1 (P w₀) = -w₀.2 := hcomp w₀.1 hx₀ w₀.2
      linarith
    have hslice_cont : ContinuousWithinAt (fun w : ℝ × ℝ => DpH w.1 u + w.2)
        (Icc a b ×ˢ univ) w₀ := by
      have hmap : MapsTo (fun w : ℝ × ℝ => (w.1, u)) (Icc a b ×ˢ univ) (Icc a b ×ˢ univ) :=
        fun w hw => ⟨hw.1, mem_univ u⟩
      have hcomp_u : ContinuousOn (fun w : ℝ × ℝ => DpH w.1 u) (Icc a b ×ˢ univ) :=
        hDpH_cont.comp (continuousOn_fst.prodMk continuousOn_const) hmap
      exact (hcomp_u w₀ ⟨hx₀, mem_univ w₀.2⟩).add continuousWithinAt_snd
    filter_upwards [self_mem_nhdsWithin,
      hslice_cont.eventually (eventually_gt_nhds hgt₀)] with w hw hgt
    have hDpH_gt : DpH w.1 (P w) < DpH w.1 u := by
      have heq : DpH w.1 (P w) = -w.2 := hcomp w.1 hw.1 w.2
      linarith
    exact (hmono w.1 hw.1).lt_iff_lt.mp hDpH_gt

private theorem clm_prod_apply (A : ℝ × ℝ →L[ℝ] ℝ) (z : ℝ × ℝ) :
    A z = z.1 * A (1, 0) + z.2 * A (0, 1) := by
  have hz : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hz]
  simp only [map_add, map_smul, smul_eq_mul]

private theorem hasDerivAt_snd_of_hasFDerivWithinAt_prod {a b : ℝ} {F : ℝ × ℝ → ℝ}
    {A : ℝ × ℝ →L[ℝ] ℝ} {x₀ p₀ : ℝ} (hx₀ : x₀ ∈ Icc a b)
    (hF : HasFDerivWithinAt F A (Icc a b ×ˢ univ) (x₀, p₀)) :
    HasDerivAt (fun q : ℝ => F (x₀, q)) (A (0, 1)) p₀ := by
  have hemb : HasDerivWithinAt (fun q : ℝ => (x₀, q)) ((0 : ℝ), (1 : ℝ)) univ p₀ :=
    ((hasDerivAt_const p₀ x₀).prodMk (hasDerivAt_id p₀)).hasDerivWithinAt
  have hmaps : MapsTo (fun q : ℝ => (x₀, q)) univ (Icc a b ×ˢ univ) :=
    fun _ _ => ⟨hx₀, mem_univ _⟩
  exact hasDerivWithinAt_univ.mp (hF.comp_hasDerivWithinAt p₀ hemb hmaps)

private theorem hasDerivWithinAt_fst_of_hasFDerivWithinAt_prod {a b : ℝ} {F : ℝ × ℝ → ℝ}
    {A : ℝ × ℝ →L[ℝ] ℝ} {x₀ p₀ : ℝ}
    (hF : HasFDerivWithinAt F A (Icc a b ×ˢ univ) (x₀, p₀)) :
    HasDerivWithinAt (fun y : ℝ => F (y, p₀)) (A (1, 0)) (Icc a b) x₀ := by
  have hemb : HasDerivWithinAt (fun y : ℝ => (y, p₀)) ((1 : ℝ), (0 : ℝ)) (Icc a b) x₀ :=
    ((hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ p₀)).hasDerivWithinAt
  have hmaps : MapsTo (fun y : ℝ => (y, p₀)) (Icc a b) (Icc a b ×ˢ univ) :=
    fun y hy => ⟨hy, mem_univ _⟩
  exact hF.comp_hasDerivWithinAt x₀ hemb hmaps

private theorem hasFDerivWithinAt_neg_deriv_paramLegendre {a b : ℝ} {H DpH : ℝ → ℝ → ℝ}
    (hDpH : ∀ x ∈ Icc a b, ∀ p : ℝ, HasDerivAt (H x) (DpH x p) p)
    (hDpH_reg : ContDiffOn ℝ 1 (Function.uncurry DpH) (Icc a b ×ˢ univ))
    (hsuper : ∀ x ∈ Icc a b, Tendsto (fun p : ℝ => H x p / |p|) (cocompact ℝ) atTop)
    (hDppH : ∀ x ∈ Icc a b, ∀ p : ℝ, 0 < deriv (DpH x) p)
    {w₀ : ℝ × ℝ} (hw₀ : w₀ ∈ Icc a b ×ˢ univ) :
    let P : ℝ × ℝ → ℝ := fun xv => -deriv (paramLegendre H xv.1) xv.2
    let A : ℝ × ℝ →L[ℝ] ℝ :=
      fderivWithin ℝ (Function.uncurry DpH) (Icc a b ×ˢ univ) (w₀.1, P w₀)
    HasFDerivWithinAt P
      ((-A (1, 0) / A (0, 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-1 / A (0, 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Icc a b ×ˢ univ) w₀ := by
  intro P A
  have hP_cont : ContinuousOn P (Icc a b ×ˢ univ) :=
    continuousOn_neg_deriv_paramLegendre hDpH hDpH_reg.continuousOn hsuper hDppH
  have hcomp : ∀ x ∈ Icc a b, ∀ v : ℝ, DpH x (P (x, v)) = -v := fun x hx v =>
    (paramLegendre_hasDerivAt_and_duality (hDpH x hx) (hsuper x hx) (hDppH x hx)).2.2.1 v
  have hx₀ : w₀.1 ∈ Icc a b := hw₀.1
  set p₀ : ℝ := P w₀
  have hA : HasFDerivWithinAt (Function.uncurry DpH) A (Icc a b ×ˢ univ) (w₀.1, p₀) :=
    (hDpH_reg.differentiableOn one_ne_zero (w₀.1, p₀) ⟨hx₀, mem_univ p₀⟩).hasFDerivWithinAt
  have hap_deriv : HasDerivAt (DpH w₀.1) (A (0, 1)) p₀ :=
    hasDerivAt_snd_of_hasFDerivWithinAt_prod hx₀ hA
  have hap_pos : 0 < A (0, 1) := by
    rw [← hap_deriv.deriv]
    exact hDppH w₀.1 hx₀ p₀
  have hap_ne : A (0, 1) ≠ 0 := hap_pos.ne'
  set ax : ℝ := A (1, 0)
  set ap : ℝ := A (0, 1)
  set B : ℝ × ℝ →L[ℝ] ℝ :=
    (-ax / ap) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-1 / ap) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let z : ℝ × ℝ → ℝ × ℝ := fun w => (w.1, P w)
  have hz_cont : ContinuousWithinAt z (Icc a b ×ˢ univ) w₀ :=
    continuousWithinAt_fst.prodMk (hP_cont w₀ hw₀)
  have hz_maps : MapsTo z (Icc a b ×ˢ univ) (Icc a b ×ˢ univ) :=
    fun w hw => ⟨hw.1, mem_univ _⟩
  have hz_tendsto : Tendsto z (𝓝[Icc a b ×ˢ univ] w₀) (𝓝[Icc a b ×ˢ univ] (w₀.1, p₀)) :=
    hz_cont.tendsto_nhdsWithin hz_maps
  have hrem_bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ w in 𝓝[Icc a b ×ˢ univ] w₀,
      |(w.1 - w₀.1) * ax + (P w - p₀) * ap + (w.2 - w₀.2)| ≤
        ε * (|w.1 - w₀.1| + |P w - p₀|) := by
    intro ε hε
    have ho := Asymptotics.isLittleO_iff.mp (hasFDerivWithinAt_iff_isLittleO.mp hA) hε
    filter_upwards [self_mem_nhdsWithin, hz_tendsto.eventually ho] with w hw hbound
    have hFw : Function.uncurry DpH (z w) = -w.2 := hcomp w.1 hw.1 w.2
    have hFw₀ : Function.uncurry DpH (w₀.1, p₀) = -w₀.2 := hcomp w₀.1 hx₀ w₀.2
    have hAz : A (z w - (w₀.1, p₀)) = (w.1 - w₀.1) * ax + (P w - p₀) * ap :=
      clm_prod_apply A (z w - (w₀.1, p₀))
    rw [hFw, hFw₀, hAz, Real.norm_eq_abs] at hbound
    have heq : -((w.1 - w₀.1) * ax + (P w - p₀) * ap + (w.2 - w₀.2)) =
        -w.2 - -w₀.2 - ((w.1 - w₀.1) * ax + (P w - p₀) * ap) := by ring
    have habs : |(w.1 - w₀.1) * ax + (P w - p₀) * ap + (w.2 - w₀.2)| =
        |-w.2 - -w₀.2 - ((w.1 - w₀.1) * ax + (P w - p₀) * ap)| := by
      rw [← abs_neg, heq]
    have hznorm : ‖z w - (w₀.1, p₀)‖ ≤ |w.1 - w₀.1| + |P w - p₀| := by
      have h1 : ‖z w - (w₀.1, p₀)‖ = max |w.1 - w₀.1| |P w - p₀| := rfl
      rw [h1]
      exact max_le_iff.mpr ⟨by linarith [abs_nonneg (P w - p₀)],
        by linarith [abs_nonneg (w.1 - w₀.1)]⟩
    exact (habs ▸ hbound).trans (mul_le_mul_of_nonneg_left hznorm hε.le)
  set K : ℝ := (|ax| + ap / 2 + 1) / (ap / 2)
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    exact div_nonneg (by positivity) (by linarith)
  have hlip : ∀ᶠ w in 𝓝[Icc a b ×ˢ univ] w₀, |P w - p₀| ≤ K * ‖w - w₀‖ := by
    filter_upwards [hrem_bound (ap / 2) (by linarith)] with w hw
    have hfst_le : |w.1 - w₀.1| ≤ ‖w - w₀‖ := norm_fst_le (w - w₀)
    have hsnd_le : |w.2 - w₀.2| ≤ ‖w - w₀‖ := norm_snd_le (w - w₀)
    have htri : |(P w - p₀) * ap| ≤
        |(w.1 - w₀.1) * ax + (P w - p₀) * ap + (w.2 - w₀.2)| +
          |(w.1 - w₀.1) * ax + (w.2 - w₀.2)| := by
      calc
        |(P w - p₀) * ap|
          = |((w.1 - w₀.1) * ax + (P w - p₀) * ap + (w.2 - w₀.2)) +
              -((w.1 - w₀.1) * ax + (w.2 - w₀.2))| := by congr 1; ring
        _ ≤ |(w.1 - w₀.1) * ax + (P w - p₀) * ap + (w.2 - w₀.2)| +
              |-((w.1 - w₀.1) * ax + (w.2 - w₀.2))| := abs_add_le _ _
        _ = |(w.1 - w₀.1) * ax + (P w - p₀) * ap + (w.2 - w₀.2)| +
              |(w.1 - w₀.1) * ax + (w.2 - w₀.2)| := by rw [abs_neg]
    have hap_mul : |(P w - p₀) * ap| = |P w - p₀| * ap := by
      rw [abs_mul, abs_of_pos hap_pos]
    have hsum_le : |(w.1 - w₀.1) * ax + (w.2 - w₀.2)| ≤ |w.1 - w₀.1| * |ax| + |w.2 - w₀.2| :=
      (abs_add_le _ _).trans (by rw [abs_mul])
    have half_bound : |P w - p₀| * (ap / 2) ≤ (|ax| + ap / 2 + 1) * ‖w - w₀‖ := by
      have hax_le : |w.1 - w₀.1| * |ax| ≤ ‖w - w₀‖ * |ax| :=
        mul_le_mul_of_nonneg_right hfst_le (abs_nonneg ax)
      nlinarith
    exact (le_div_iff₀ (by linarith : 0 < ap / 2)).mpr half_bound |>.trans_eq (by
      dsimp [K]; ring)
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have h1K_pos : 0 < 1 + K := by linarith
  set ε : ℝ := c * ap / (1 + K)
  have hε_pos : 0 < ε := div_pos (mul_pos hc hap_pos) h1K_pos
  filter_upwards [hlip, hrem_bound ε hε_pos] with w hK_w hε_w
  have hfst_le : |w.1 - w₀.1| ≤ ‖w - w₀‖ := norm_fst_le (w - w₀)
  have hB_eval : B (w - w₀) = -((w.1 - w₀.1) * ax + (w.2 - w₀.2)) / ap := by
    simp only [B, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    field_simp [hap_ne]
    ring
  have hdiff_eq : P w - p₀ - B (w - w₀) =
      ((w.1 - w₀.1) * ax + (P w - p₀) * ap + (w.2 - w₀.2)) / ap := by
    rw [hB_eval]
    field_simp [hap_ne]
    ring
  rw [Real.norm_eq_abs, hdiff_eq, abs_div, abs_of_pos hap_pos]
  calc
    |(w.1 - w₀.1) * ax + (P w - p₀) * ap + (w.2 - w₀.2)| / ap
      ≤ (ε * (|w.1 - w₀.1| + |P w - p₀|)) / ap :=
        div_le_div_of_nonneg_right hε_w hap_pos.le
    _ ≤ (ε * ((1 + K) * ‖w - w₀‖)) / ap := by
        apply div_le_div_of_nonneg_right _ hap_pos.le
        exact mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
    _ = c * ‖w - w₀‖ := by
        dsimp [ε]
        field_simp [hap_ne, h1K_pos.ne']

private theorem contDiffOn_neg_deriv_paramLegendre {a b : ℝ} (hab : a < b) {H DpH : ℝ → ℝ → ℝ}
    (hDpH : ∀ x ∈ Icc a b, ∀ p : ℝ, HasDerivAt (H x) (DpH x p) p)
    (hDpH_reg : ContDiffOn ℝ 1 (Function.uncurry DpH) (Icc a b ×ˢ univ))
    (hsuper : ∀ x ∈ Icc a b, Tendsto (fun p : ℝ => H x p / |p|) (cocompact ℝ) atTop)
    (hDppH : ∀ x ∈ Icc a b, ∀ p : ℝ, 0 < deriv (DpH x) p) :
    ContDiffOn ℝ 1 (fun xv : ℝ × ℝ => -deriv (paramLegendre H xv.1) xv.2) (Icc a b ×ˢ univ) := by
  have hU : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  let P : ℝ × ℝ → ℝ := fun xv => -deriv (paramLegendre H xv.1) xv.2
  have hP_cont : ContinuousOn P (Icc a b ×ˢ univ) :=
    continuousOn_neg_deriv_paramLegendre hDpH hDpH_reg.continuousOn hsuper hDppH
  let A_of : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun w =>
    fderivWithin ℝ (Function.uncurry DpH) (Icc a b ×ˢ univ) (w.1, P w)
  let B_of : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun w =>
    (-(A_of w (1, 0)) / (A_of w (0, 1))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-1 / (A_of w (0, 1))) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hA_cont : ContinuousOn A_of (Icc a b ×ˢ univ) :=
    (hDpH_reg.continuousOn_fderivWithin hU le_rfl).comp
      (continuousOn_fst.prodMk hP_cont) (fun w hw => ⟨hw.1, mem_univ _⟩)
  have hax_cont : ContinuousOn (fun w => A_of w (1, 0)) (Icc a b ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hA_cont
  have hap_cont : ContinuousOn (fun w => A_of w (0, 1)) (Icc a b ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn hA_cont
  have hap_ne : ∀ w ∈ Icc a b ×ˢ (univ : Set ℝ), A_of w (0, 1) ≠ 0 := by
    intro w hw
    have hA_w : HasFDerivWithinAt (Function.uncurry DpH) (A_of w) (Icc a b ×ˢ univ) (w.1, P w) :=
      (hDpH_reg.differentiableOn one_ne_zero (w.1, P w) ⟨hw.1, mem_univ _⟩).hasFDerivWithinAt
    have hap_deriv : HasDerivAt (DpH w.1) (A_of w (0, 1)) (P w) :=
      hasDerivAt_snd_of_hasFDerivWithinAt_prod hw.1 hA_w
    rw [← hap_deriv.deriv]
    exact (hDppH w.1 hw.1 (P w)).ne'
  have hB_cont : ContinuousOn B_of (Icc a b ×ˢ univ) :=
    ((hax_cont.neg.div hap_cont hap_ne).smul continuousOn_const).add
      ((continuousOn_const.div hap_cont hap_ne).smul continuousOn_const)
  change ContDiffOn ℝ ((0 : ℕ∞ω) + 1) P (Icc a b ×ˢ univ)
  rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU]
  refine ⟨by simp, B_of, contDiffOn_zero.mpr hB_cont, fun w hw => ?_⟩
  exact hasFDerivWithinAt_neg_deriv_paramLegendre hDpH hDpH_reg hsuper hDppH hw

/-- Joint `C¹` regularity of `(x, v) ↦ deriv (paramLegendre H x) v` on `Set.Icc a b ×ˢ Set.univ`
for `a < b` (Remark 2.1, `rem:Lagrangian`, line 427, under Assumption 1, `assump:H`,
lines 412–421).

Proof method and differences from the source: the paper states `D_v L ∈ C¹([0, 1] × ℝ)` as standard
convex analysis. Because `Set.Icc a b ×ˢ Set.univ` has boundary points at `x = a` and `x = b` and
superlinearity is assumed pointwise in `x`, we prove joint continuity of the optimizer `p*(x, v)`
by order sandwiching and then differentiate `DpH x (p*(x, v)) + v = 0` directly within
`Set.Icc a b ×ˢ Set.univ` (`HasFDerivWithinAt`) rather than invoking an open-set implicit function
theorem. The hypothesis `a < b` ensures `Set.Icc a b` is nonempty and satisfies `UniqueDiffOn ℝ`. -/
theorem contDiffOn_paramLegendre_deriv {a b : ℝ} (hab : a < b) {H DpH : ℝ → ℝ → ℝ}
    (hDpH : ∀ x ∈ Set.Icc a b, ∀ p : ℝ, HasDerivAt (H x) (DpH x p) p)
    (hDpH_reg : ContDiffOn ℝ 1 (Function.uncurry DpH) (Set.Icc a b ×ˢ Set.univ))
    (hsuper : ∀ x ∈ Set.Icc a b, Tendsto (fun p : ℝ => H x p / |p|) (cocompact ℝ) atTop)
    (hDppH : ∀ x ∈ Set.Icc a b, ∀ p : ℝ, 0 < deriv (DpH x) p) :
    ContDiffOn ℝ 1 (Function.uncurry (fun x v => deriv (paramLegendre H x) v))
      (Set.Icc a b ×ˢ Set.univ) := by
  have h := contDiffOn_neg_deriv_paramLegendre hab hDpH hDpH_reg hsuper hDppH
  exact h.neg.congr fun w _ => (neg_neg (deriv (paramLegendre H w.1) w.2)).symm

/-- Joint `C¹` regularity of `(x, v) ↦ paramLegendre H x v` on `Set.Icc a b ×ˢ Set.univ` for
`a < b`, together with its partial derivatives `∂ᵥL = DvL`, `∂ₓL(x, v) = -∂ₓH(x, -DvL(x, v))`
within `Set.Icc a b`, and its joint Fréchet derivative within `Set.Icc a b ×ˢ Set.univ`
(Remark 2.1, `rem:Lagrangian`, line 427, under Assumption 1, `assump:H`, lines 412–421).

Differences from the source: Remark 2.1 states `L ∈ C¹([0, 1] × ℝ)` without writing out the
parameter-envelope formula `∂ₓL(x, v) = -∂ₓH(x, p*)`; we include `HasDerivAt` in `v`,
`HasDerivWithinAt` of both `H(·, p*)` and `L(·, v)` on `Set.Icc a b` (so `derivWithin` is never
vacuously `0`), and `HasFDerivWithinAt` on `Set.Icc a b ×ˢ Set.univ`. Requiring `a < b` rules out
both the empty interval (`a > b`) and the singleton `Set.Icc a a = {a}` where `HasDerivWithinAt` in
`x` holds vacuously for every real number. -/
theorem contDiffOn_paramLegendre {a b : ℝ} (hab : a < b) {H DpH : ℝ → ℝ → ℝ}
    (hH_reg : ContDiffOn ℝ 1 (Function.uncurry H) (Set.Icc a b ×ˢ Set.univ))
    (hDpH : ∀ x ∈ Set.Icc a b, ∀ p : ℝ, HasDerivAt (H x) (DpH x p) p)
    (hDpH_reg : ContDiffOn ℝ 1 (Function.uncurry DpH) (Set.Icc a b ×ˢ Set.univ))
    (hsuper : ∀ x ∈ Set.Icc a b, Tendsto (fun p : ℝ => H x p / |p|) (cocompact ℝ) atTop)
    (hDppH : ∀ x ∈ Set.Icc a b, ∀ p : ℝ, 0 < deriv (DpH x) p) :
    ContDiffOn ℝ 1 (Function.uncurry (paramLegendre H)) (Set.Icc a b ×ˢ Set.univ) ∧
      ∀ x ∈ Set.Icc a b, ∀ v : ℝ,
        HasDerivAt (paramLegendre H x) (deriv (paramLegendre H x) v) v ∧
          HasDerivWithinAt (fun y => H y (-deriv (paramLegendre H x) v))
            (derivWithin (fun y => H y (-deriv (paramLegendre H x) v)) (Set.Icc a b) x)
            (Set.Icc a b) x ∧
          HasDerivWithinAt (fun y => paramLegendre H y v)
            (-derivWithin (fun y => H y (-deriv (paramLegendre H x) v)) (Set.Icc a b) x)
            (Set.Icc a b) x ∧
          HasFDerivWithinAt (Function.uncurry (paramLegendre H))
            ((-derivWithin (fun y => H y (-deriv (paramLegendre H x) v)) (Set.Icc a b) x) •
                ContinuousLinearMap.fst ℝ ℝ ℝ +
              deriv (paramLegendre H x) v • ContinuousLinearMap.snd ℝ ℝ ℝ)
            (Set.Icc a b ×ˢ Set.univ) (x, v) := by
  obtain ⟨P, hP_def⟩ : ∃ P : ℝ × ℝ → ℝ,
      P = fun xv => -deriv (paramLegendre H xv.1) xv.2 := ⟨_, rfl⟩
  have hP_apply : ∀ w : ℝ × ℝ, P w = -deriv (paramLegendre H w.1) w.2 :=
    congrFun hP_def
  have hP_c1 : ContDiffOn ℝ 1 P (Icc a b ×ˢ univ) := by
    rw [hP_def]
    exact contDiffOn_neg_deriv_paramLegendre hab hDpH hDpH_reg hsuper hDppH
  have hz_maps : MapsTo (fun w : ℝ × ℝ => (w.1, P w)) (Icc a b ×ˢ univ) (Icc a b ×ˢ univ) :=
    fun w hw => ⟨hw.1, mem_univ _⟩
  let Φ : ℝ × ℝ → ℝ := fun w => -(w.2 * P w) - Function.uncurry H (w.1, P w)
  have hL_eq_Φ : ∀ w ∈ Icc a b ×ˢ (univ : Set ℝ),
      Function.uncurry (paramLegendre H) w = Φ w := by
    intro w hw
    have hduality :=
      paramLegendre_hasDerivAt_and_duality (hDpH w.1 hw.1) (hsuper w.1 hw.1) (hDppH w.1 hw.1)
    have hHval := hduality.2.2.2.1 w.2
    simp only [Function.uncurry, Φ, hP_apply]
    linarith
  have hΦ_c1 : ContDiffOn ℝ 1 Φ (Icc a b ×ˢ univ) :=
    ((contDiffOn_snd.mul hP_c1).neg).sub (hH_reg.comp (contDiffOn_fst.prodMk hP_c1) hz_maps)
  have hL_c1 : ContDiffOn ℝ 1 (Function.uncurry (paramLegendre H)) (Icc a b ×ˢ univ) :=
    hΦ_c1.congr hL_eq_Φ
  refine ⟨hL_c1, ?_⟩
  intro x hx v
  have hduality := paramLegendre_hasDerivAt_and_duality (hDpH x hx) (hsuper x hx) (hDppH x hx)
  have hderiv_v : HasDerivAt (paramLegendre H x) (deriv (paramLegendre H x) v) v :=
    (hduality.1.differentiable one_ne_zero v).hasDerivAt
  let p₀ : ℝ := -deriv (paramLegendre H x) v
  have hp₀_eq : P (x, v) = p₀ := hP_apply (x, v)
  let AH : ℝ × ℝ →L[ℝ] ℝ := fderivWithin ℝ (Function.uncurry H) (Icc a b ×ˢ univ) (x, p₀)
  have hAH : HasFDerivWithinAt (Function.uncurry H) AH (Icc a b ×ˢ univ) (x, p₀) :=
    (hH_reg.differentiableOn one_ne_zero (x, p₀) ⟨hx, mem_univ p₀⟩).hasFDerivWithinAt
  have hHx_slice : HasDerivWithinAt (fun y => H y p₀) (AH (1, 0)) (Icc a b) x :=
    hasDerivWithinAt_fst_of_hasFDerivWithinAt_prod hAH
  have hHx_derivWithin : derivWithin (fun y => H y p₀) (Icc a b) x = AH (1, 0) :=
    hHx_slice.derivWithin (uniqueDiffOn_Icc hab x hx)
  have hHx_self : HasDerivWithinAt (fun y => H y p₀)
      (derivWithin (fun y => H y p₀) (Icc a b) x) (Icc a b) x := by
    rw [hHx_derivWithin]
    exact hHx_slice
  have hHp_slice : HasDerivAt (H x) (AH (0, 1)) p₀ :=
    hasDerivAt_snd_of_hasFDerivWithinAt_prod hx hAH
  have hAH_p : AH (0, 1) = -v :=
    (hHp_slice.unique (hDpH x hx p₀)).trans (hduality.2.2.1 v)
  obtain ⟨B, hP_fderiv⟩ : ∃ B : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivWithinAt P B (Icc a b ×ˢ univ) (x, v) := by
    rw [hP_def]
    exact ⟨_, hasFDerivWithinAt_neg_deriv_paramLegendre hDpH hDpH_reg hsuper hDppH
      ⟨hx, mem_univ v⟩⟩
  have hz_fderiv : HasFDerivWithinAt (fun w : ℝ × ℝ => (w.1, P w))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod B) (Icc a b ×ˢ univ) (x, v) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivWithinAt.prodMk hP_fderiv
  have hH_comp : HasFDerivWithinAt (fun w : ℝ × ℝ => Function.uncurry H (w.1, P w))
      (AH.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod B)) (Icc a b ×ˢ univ) (x, v) := by
    have hAH' : HasFDerivWithinAt (Function.uncurry H) AH (Icc a b ×ˢ univ) (x, P (x, v)) := by
      rw [hp₀_eq]
      exact hAH
    exact hAH'.comp (x, v) hz_fderiv hz_maps
  have hmul_fderiv : HasFDerivWithinAt (fun w : ℝ × ℝ => -(w.2 * P w))
      (-((v • B) + (P (x, v) • ContinuousLinearMap.snd ℝ ℝ ℝ))) (Icc a b ×ˢ univ) (x, v) := by
    have hsnd : HasFDerivWithinAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (Icc a b ×ˢ univ) (x, v) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivWithinAt
    have hraw := (hsnd.mul hP_fderiv).neg
    exact hraw.congr (fun _ _ => rfl) rfl
  have hΦ_fderiv : HasFDerivWithinAt Φ
      ((-((v • B) + (P (x, v) • ContinuousLinearMap.snd ℝ ℝ ℝ))) -
        AH.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod B)) (Icc a b ×ˢ univ) (x, v) :=
    (hmul_fderiv.sub hH_comp).congr (fun _ _ => rfl) rfl
  set L' : ℝ × ℝ →L[ℝ] ℝ :=
    (-derivWithin (fun y => H y p₀) (Icc a b) x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      deriv (paramLegendre H x) v • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hclm_eq :
      (-((v • B) + (P (x, v) • ContinuousLinearMap.snd ℝ ℝ ℝ))) -
        AH.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod B) = L' := by
    apply ContinuousLinearMap.ext
    rintro ⟨dx, dv⟩
    have hAH_eval : AH (dx, B (dx, dv)) = dx * AH (1, 0) + B (dx, dv) * AH (0, 1) :=
      clm_prod_apply AH (dx, B (dx, dv))
    simp only [L', sub_apply, neg_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [hAH_eval, hAH_p, hHx_derivWithin, hp₀_eq]
    dsimp [p₀]
    ring
  rw [hclm_eq] at hΦ_fderiv
  have hL_fderiv : HasFDerivWithinAt (Function.uncurry (paramLegendre H)) L'
      (Icc a b ×ˢ univ) (x, v) :=
    hΦ_fderiv.congr hL_eq_Φ (hL_eq_Φ (x, v) ⟨hx, mem_univ v⟩)
  have hLx_slice : HasDerivWithinAt (fun y => paramLegendre H y v)
      (-derivWithin (fun y => H y p₀) (Icc a b) x) (Icc a b) x := by
    have h := hasDerivWithinAt_fst_of_hasFDerivWithinAt_prod hL_fderiv
    have h10 : L' (1, 0) = -derivWithin (fun y => H y p₀) (Icc a b) x := by
      simp [L']
    rw [← h10]
    exact h
  exact ⟨hderiv_v, hHx_self, hLx_slice, hL_fderiv⟩

end AnalysisBase.Convex
