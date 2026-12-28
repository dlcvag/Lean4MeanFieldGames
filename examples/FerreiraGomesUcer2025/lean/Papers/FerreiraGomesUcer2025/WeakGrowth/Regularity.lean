/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.WeakGrowth.Minimizer

/-!
# Standing regularity of the regularized Hamiltonian

This file proves `lem:inf-conv-props` (ii) and (iii) of Ferreira, Gomes and Üçer (paper,
lines 1662–1693): the regularized Hamiltonian `H^ε` is Borel measurable and periodic, its
momentum derivative is `D_pH^ε(x,p,m) = D_pH(x, p − q^ε(x,p,m), m)`
(eq:DpH-epsilon-formula), and `(H^ε, D_pH^ε)` satisfies the standing regularity (H1),
`RegularityH`.

* **Measurability (deviation in one sub-step, owner's decision of 10 December 2026).** The
  paper derives measurability of `q^ε` and `H^ε` from the semi-explicit formula
  (eq:q-star-semi-explicit) (lines 1668–1686). Here `H^ε` is defined for every `x` as the
  infimum over rational `q` (`regHamiltonian`, in `Minimizer.lean`), so it is Borel as a
  countable infimum of Borel functions (`measurable_regHamiltonian`), and periodic because
  each term is (`periodic_regHamiltonian`). On almost every slice it is the true minimum
  (`ae_regHamiltonian_eq`). The flux `regFlux` is `D_pH(x, p − q^ε, m)` with the chosen
  minimizer; `RegularityH` asks no measurability of the flux.
* **The two inclusions (eq:inf-conv.diff-relation1).** The paper states them as consequences
  of the minimization, without a proof. The first, `ε D_pH(x,p−q*,m) ∈ ∂K(q*)`, is
  `isSubgradient_kernel_of_isMinimizer`: along `q_t = q* + t(q' − q*)` the minimality and the
  convexity of `K` give `h(p−q*) − h(p−q_t) ≤ t(K(q') − K(q*))/ε`, and dividing by `t → 0⁺`
  gives the subgradient inequality. The second, `D_pH(x,p−q*,m) ∈ ∂_pH^ε(x,p,m)`, is
  `isSubgradient_ratInfConv`: the supporting hyperplane of `H(x,·,m)` at `p − q*` plus the
  first inclusion at `q^ε(p')`.
* **The derivative formula (iii).** The paper argues that the second inclusion is an equality
  because its left side is continuous. Here, as in the roadmap (item 4), the proof is the
  standard touching argument: `H^ε(x,·,m)` lies above the affine function given by the second
  inclusion and below `p' ↦ H(x,p'−q*,m) + K(q*)/ε`, which is differentiable at `p` with the
  same gradient and agrees with `H^ε` there, so `H^ε(x,·,m)` is differentiable at `p` with
  gradient `D_pH(x,p−q*,m)` (`hasFDerivAt_ratInfConv`).
* **Continuity (end of (ii) and (iii)).** `H^ε = H(x,p−q^ε,m) + K(q^ε)/ε` and
  `D_pH^ε = D_pH(x,p−q^ε,m)` are continuous on `m > 0` because `q^ε` is
  (`lem:inf-conv-props` (i), `continuousOn_minimizer`).

## Main declarations

* `regFlux`: `D_pH^ε(x,p,m) = D_pH(x, p − q^ε(x,p,m), m)`.
* `measurable_regHamiltonian`, `periodic_regHamiltonian`: for every `x`.
* `ae_regHamiltonian_le`: `H^ε(x,p,m) ≤ H(x,p−q,m) + K(q)/ε` for every `q`, a.e. `x`.
* `ae_isSubgradient_kernel_regFlux`, `ae_isSubgradient_regHamiltonian`: the two inclusions.
* `ae_hasFDerivAt_regHamiltonian`: (eq:DpH-epsilon-formula).
* `ae_continuousOn_regHamiltonian`, `ae_continuousOn_regFlux`.
* `regularityH_regHamiltonian`: `RegularityH (H^ε) (D_pH^ε)`.
-/

open Filter Set Topology Asymptotics
open StationaryMFGChallenge StationaryMFGChallenge.Periodic StationaryMFGChallenge.Hamiltonian

namespace Papers.FerreiraGomesUcer2025.WeakGrowth

variable {d : ℕ}

/-- The challenge's `dotFunctional q` is `w ↦ q ⬝ w`. -/
theorem dotFunctional_apply' (q w : Point d) : dotFunctional q w = q ⬝ᵥ w := by
  simp [dotFunctional, dotProduct]

/-! ## One slice -/

section Slice

variable {h : Point d → ℝ → ℝ} {C α β ε : ℝ}

/-- On a good slice the rational infimum is the value at the minimizer
(eq:H-epsilon-formula). -/
theorem ratInfConv_eq_objective (hh : SliceHyp h C α β) (hε : 0 < ε) {m : ℝ} (hm : 0 < m)
    (p : Point d) : ratInfConv h α ε p m = objective h α ε p m (minimizer h α ε p m) :=
  (ratInfConv_eq hh hε hm p).1

/-- On a good slice the rational infimum lies below the infimand at every `q`. -/
theorem ratInfConv_le_objective (hh : SliceHyp h C α β) (hε : 0 < ε) {m : ℝ} (hm : 0 < m)
    (p q : Point d) : ratInfConv h α ε p m ≤ objective h α ε p m q := by
  rw [ratInfConv_eq_objective hh hε hm p]
  exact minimizer_spec hh hε hm p q

/-- The first inclusion of (eq:inf-conv.diff-relation1): at a minimizer `q`, if `h(·,m)` has
gradient `g` at `p − q`, then `ε g ∈ ∂K(q)`. The paper states it without a proof. Along
`q_t = q + t(q' − q)`, minimality and the convexity of `K` give
`h(p−q) − h(p−q_t) ≤ t(K(q') − K(q))/ε` for `0 < t < 1`; dividing by `t` and letting
`t → 0⁺` gives `g · (q' − q) ≤ (K(q') − K(q))/ε`. -/
theorem isSubgradient_kernel_of_isMinimizer (hα : 1 < α) (hε : 0 < ε) {p q g : Point d}
    {m : ℝ} (hq : IsMinimizer h α ε p m q)
    (hD : HasFDerivAt (fun a => h a m) (dotFunctional g) (p - q)) :
    IsSubgradient (kernel α) (ε • g) q := by
  intro q'
  set v := q' - q
  set A := (kernel α q' - kernel α q) / ε
  -- The derivative of `t ↦ h(p − q − t v, m)` at `0` is `−g · v`.
  have hpath : HasDerivAt (fun t : ℝ => (p - q) + t • (-v)) ((1 : ℝ) • (-v)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const (-v)).const_add (p - q)
  have hφ : HasDerivAt (fun t : ℝ => h ((p - q) + t • (-v)) m)
      (dotFunctional g ((1 : ℝ) • (-v))) 0 :=
    hD.comp_hasDerivAt_of_eq 0 hpath (by simp)
  have hT := (hasDerivAt_iff_tendsto_slope_left_right.1 hφ).2
  -- The slopes are at least `−A` for `0 < t < 1`.
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      -A ≤ slope (fun t : ℝ => h ((p - q) + t • (-v)) m) 0 t := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    have hmin := hq (q + t • v)
    have hconv := (convexOn_kernel (d := d) hα).2 (mem_univ q) (mem_univ q')
      (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
    have e1 : (1 - t) • q + t • q' = q + t • v := by simp only [v]; module
    have e2 : p - (q + t • v) = (p - q) + t • (-v) := by module
    rw [e1] at hconv
    simp only [objective, e2] at hmin
    simp only [smul_eq_mul] at hconv
    rw [slope_def_field, sub_zero, zero_smul, add_zero]
    have hK : kernel α (q + t • v) / ε ≤ kernel α q / ε + t * A := by
      simp only [A]
      rw [mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right hε]
      linarith
    rw [le_div_iff₀ ht0]
    linarith
  have hle := ge_of_tendsto hT hev
  rw [one_smul, dotFunctional_apply', dotProduct_neg] at hle
  rw [smul_dotProduct, smul_eq_mul]
  have : g ⬝ᵥ v ≤ A := by linarith
  have hεA : ε * A = kernel α q' - kernel α q := by
    simp only [A]
    field_simp
  nlinarith

/-- The second inclusion of (eq:inf-conv.diff-relation1): `D_pH(x,p−q*,m) ∈ ∂_pH^ε(x,p,m)`.
The paper states it without a proof. At `p'`, with `q' = q^ε(p')`, add the supporting
hyperplane of `h(·,m)` at `p − q*` evaluated at `p' − q'` to the first inclusion at `q*`
evaluated at `q'`. -/
theorem isSubgradient_ratInfConv (hh : SliceHyp h C α β) (hε : 0 < ε) {m : ℝ} (hm : 0 < m)
    {Dh : Point d → Point d} (hsupp : ∀ a b, h a m + Dh a ⬝ᵥ (b - a) ≤ h b m) {p : Point d}
    (hD : HasFDerivAt (fun a => h a m) (dotFunctional (Dh (p - minimizer h α ε p m)))
      (p - minimizer h α ε p m)) :
    IsSubgradient (fun p => ratInfConv h α ε p m) (Dh (p - minimizer h α ε p m)) p := by
  intro p'
  set q := minimizer h α ε p m
  set q' := minimizer h α ε p' m
  set g := Dh (p - q)
  have h1 := isSubgradient_kernel_of_isMinimizer hh.hα hε (minimizer_spec hh hε hm p) hD q'
  have h2 := hsupp (p - q) (p' - q')
  simp only
  rw [ratInfConv_eq_objective hh hε hm p, ratInfConv_eq_objective hh hε hm p']
  simp only [objective]
  rw [smul_dotProduct, smul_eq_mul] at h1
  have h3 : kernel α q / ε + g ⬝ᵥ (q' - q) ≤ kernel α q' / ε := by
    rw [div_add' _ _ _ hε.ne', div_le_div_iff_of_pos_right hε]
    linarith
  have e : g ⬝ᵥ (p' - p) = g ⬝ᵥ (p' - q' - (p - q)) + g ⬝ᵥ (q' - q) := by
    rw [← dotProduct_add]
    congr 1
    abel
  linarith

/-- The derivative formula (eq:DpH-epsilon-formula) on one slice: `H^ε(·,m)` is
differentiable at `p` with gradient `D_pH(p − q*, m)`. The paper says the second inclusion
collapses to an equality because its left side is continuous; here the proof is the standard
touching argument of the roadmap: `H^ε(·,m)` lies above the affine function given by the
second inclusion and below `p' ↦ h(p' − q*, m) + K(q*)/ε`, which is differentiable at `p`
with the same gradient and agrees with `H^ε` at `p`. -/
theorem hasFDerivAt_ratInfConv (hh : SliceHyp h C α β) (hε : 0 < ε) {m : ℝ} (hm : 0 < m)
    {Dh : Point d → Point d} (hsupp : ∀ a b, h a m + Dh a ⬝ᵥ (b - a) ≤ h b m) {p : Point d}
    (hD : HasFDerivAt (fun a => h a m) (dotFunctional (Dh (p - minimizer h α ε p m)))
      (p - minimizer h α ε p m)) :
    HasFDerivAt (fun p => ratInfConv h α ε p m)
      (dotFunctional (Dh (p - minimizer h α ε p m))) p := by
  set q := minimizer h α ε p m
  set L := dotFunctional (Dh (p - q))
  set φ : Point d → ℝ := fun p' => h (p' - q) m + kernel α q / ε
  have hφ : HasFDerivAt φ L p := by
    have := (hD.comp p ((hasFDerivAt_id p).sub_const q)).add_const (kernel α q / ε)
    simpa [φ, L] using this
  have hsub := isSubgradient_ratInfConv hh hε hm hsupp hD
  have hφp : φ p = ratInfConv h α ε p m := (ratInfConv_eq_objective hh hε hm p).symm
  have hle : ∀ p', ratInfConv h α ε p' m ≤ φ p' := fun p' =>
    ratInfConv_le_objective hh hε hm p' q
  rw [hasFDerivAt_iff_isLittleO] at hφ ⊢
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun p' => ?_)) hφ
  have h0 := hsub p'
  simp only [L, dotFunctional_apply'] at h0 ⊢
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith [hle p'])]
  linarith [hle p']

/-- On a good slice `H^ε` is continuous on `m > 0` (end of `lem:inf-conv-props` (ii)):
`H^ε = h(p − q^ε, m) + K(q^ε)/ε` with `q^ε` continuous. -/
theorem continuousOn_ratInfConv (hh : SliceHyp h C α β) (hε : 0 < ε) :
    ContinuousOn (fun pm : Point d × ℝ => ratInfConv h α ε pm.1 pm.2) {pm | 0 < pm.2} := by
  have hq := continuousOn_minimizer hh hε
  have hin : ContinuousOn (fun pm : Point d × ℝ => (pm.1 - minimizer h α ε pm.1 pm.2, pm.2))
      {pm | 0 < pm.2} := (continuousOn_fst.sub hq).prodMk continuousOn_snd
  have h1 := hh.continuousOn.comp hin fun pm hpm => hpm
  have h2 := ((continuous_kernel (d := d) (α := α) (by linarith [hh.hα])).comp_continuousOn
    hq).div_const ε
  refine (h1.add h2).congr fun pm hpm => ?_
  exact ratInfConv_eq_objective hh hε hpm pm.1

/-- On a good slice the flux `Dh(p − q^ε, m)` is continuous on `m > 0`
(end of `lem:inf-conv-props` (iii)). -/
theorem continuousOn_flux (hh : SliceHyp h C α β) (hε : 0 < ε) {Dh : Point d → ℝ → Point d}
    (hDc : ContinuousOn (fun pm : Point d × ℝ => Dh pm.1 pm.2) {pm | 0 < pm.2}) :
    ContinuousOn (fun pm : Point d × ℝ => Dh (pm.1 - minimizer h α ε pm.1 pm.2) pm.2)
      {pm | 0 < pm.2} := by
  have hin : ContinuousOn (fun pm : Point d × ℝ => (pm.1 - minimizer h α ε pm.1 pm.2, pm.2))
      {pm | 0 < pm.2} := (continuousOn_fst.sub (continuousOn_minimizer hh hε)).prodMk
        continuousOn_snd
  exact hDc.comp hin fun pm hpm => hpm

end Slice

/-! ## The regularized Hamiltonian and its flux -/

/-- The momentum derivative of the regularized Hamiltonian,
`D_pH^ε(x,p,m) = D_pH(x, p − q^ε(x,p,m), m)` (paper, (eq:DpH-epsilon-formula)), defined for
every `x` with the chosen minimizer. -/
noncomputable def regFlux (H : Point d → Point d → ℝ → ℝ)
    (DpH : Point d → Point d → ℝ → Point d) (α ε : ℝ) (x p : Point d) (m : ℝ) : Point d :=
  DpH x (p - regMinimizer H α ε x p m) m

variable {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}

/-- `H^ε` is jointly Borel measurable on `Point d × Point d × {m // 0 < m}`, for every `x`: a
countable infimum over rational `q` of Borel functions (owner's decision of 10 December 2026,
in place of the paper's semi-explicit formula, lines 1668–1686). -/
theorem measurable_regHamiltonian (hreg : RegularityH H DpH) (α ε : ℝ) :
    Measurable fun xpm : Point d × Point d × {m : ℝ // 0 < m} =>
      regHamiltonian H α ε xpm.1 xpm.2.1 xpm.2.2 := by
  unfold regHamiltonian ratInfConv objective
  refine Measurable.iInf fun q => Measurable.add ?_ measurable_const
  have hmap : Measurable fun xpm : Point d × Point d × {m : ℝ // 0 < m} =>
      (xpm.1, xpm.2.1 - ratPoint q, xpm.2.2) :=
    measurable_fst.prodMk
      (((continuous_sub_right (ratPoint q)).measurable.comp measurable_snd.fst).prodMk
        measurable_snd.snd)
  exact hreg.measurable_H.comp hmap

/-- `H^ε` is periodic in `x` at every positive density, because each term of the rational
infimum is. -/
theorem periodic_regHamiltonian (hreg : RegularityH H DpH) (α ε : ℝ) :
    ∀ p m, 0 < m → IsPeriodic fun x => regHamiltonian H α ε x p m := by
  intro p m hm k x
  simp only [regHamiltonian, ratInfConv, objective]
  refine iInf_congr fun q => ?_
  have := hreg.periodic_H (p - ratPoint q) m hm k x
  simp only at this
  rw [this]

section AE

/-- The good set for the regularity: the slice hypotheses, the derivative of `H` and its
supporting hyperplanes, and the continuity of `D_pH`. -/
private theorem ae_good (hmon : HypothesisMonotone H DpH) (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, SliceHyp (H x) hweak.C hweak.α hweak.β ∧
      (∀ p m, 0 < m → HasFDerivAt (fun q => H x q m) (dotFunctional (DpH x p m)) p) ∧
      (∀ p q m, 0 < m → H x p m + DpH x p m ⬝ᵥ (q - p) ≤ H x q m) ∧
      ContinuousOn (fun pm : Point d × ℝ => DpH x pm.1 pm.2) {pm | 0 < pm.2} := by
  filter_upwards [ae_sliceHyp hmon hweak, hmon.hasFDerivAt_H_p,
    SimplePower.hamiltonian_supporting hmon, hmon.continuous_DpH_pm] with x h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- For a.e. `x`, `H^ε(x,p,m) ≤ H(x,p−q,m) + K(q)/ε` for every `q` (paper, (eq:defHdelta)). -/
theorem ae_regHamiltonian_le (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ ε, 0 < ε → ∀ p m q, 0 < m →
      regHamiltonian H hweak.α ε x p m ≤ H x (p - q) m + kernel hweak.α q / ε := by
  filter_upwards [ae_sliceHyp hmon hweak] with x hx ε hε p m q hm
  exact ratInfConv_le_objective hx hε hm p q

/-- The first inclusion of (eq:inf-conv.diff-relation1): for a.e. `x`,
`ε D_pH^ε(x,p,m) ∈ ∂K(q^ε(x,p,m))`. -/
theorem ae_isSubgradient_kernel_regFlux (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ ε, 0 < ε → ∀ p m, 0 < m →
      IsSubgradient (kernel hweak.α) (ε • regFlux H DpH hweak.α ε x p m)
        (regMinimizer H hweak.α ε x p m) := by
  filter_upwards [ae_good hmon hweak] with x hg ε hε p m hm
  obtain ⟨hx, hD, -, -⟩ := hg
  exact isSubgradient_kernel_of_isMinimizer hx.hα hε (minimizer_spec hx hε hm p) (hD _ m hm)

/-- The second inclusion of (eq:inf-conv.diff-relation1): for a.e. `x`,
`D_pH^ε(x,p,m) ∈ ∂_pH^ε(x,p,m)`. -/
theorem ae_isSubgradient_regHamiltonian (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ ε, 0 < ε → ∀ p m, 0 < m →
      IsSubgradient (fun p => regHamiltonian H hweak.α ε x p m)
        (regFlux H DpH hweak.α ε x p m) p := by
  filter_upwards [ae_good hmon hweak] with x hg ε hε p m hm
  obtain ⟨hx, hD, hs, -⟩ := hg
  exact isSubgradient_ratInfConv hx hε hm (fun a b => hs a b m hm) (hD _ m hm)

/-- (eq:DpH-epsilon-formula): for a.e. `x`, `H^ε(x,·,m)` is differentiable at every `p` with
gradient `D_pH^ε(x,p,m) = D_pH(x, p − q^ε(x,p,m), m)` (`lem:inf-conv-props` (iii)). -/
theorem ae_hasFDerivAt_regHamiltonian (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ ε, 0 < ε → ∀ p m, 0 < m →
      HasFDerivAt (fun q => regHamiltonian H hweak.α ε x q m)
        (dotFunctional (regFlux H DpH hweak.α ε x p m)) p := by
  filter_upwards [ae_good hmon hweak] with x hg ε hε p m hm
  obtain ⟨hx, hD, hs, -⟩ := hg
  exact hasFDerivAt_ratInfConv hx hε hm (fun a b => hs a b m hm) (hD _ m hm)

/-- For a.e. `x`, `(p,m) ↦ H^ε(x,p,m)` is continuous on `m > 0` (`lem:inf-conv-props`
(ii)). -/
theorem ae_continuousOn_regHamiltonian (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ ε, 0 < ε →
      ContinuousOn (fun pm : Point d × ℝ => regHamiltonian H hweak.α ε x pm.1 pm.2)
        {pm | 0 < pm.2} := by
  filter_upwards [ae_sliceHyp hmon hweak] with x hx ε hε
  exact continuousOn_ratInfConv hx hε

/-- For a.e. `x`, `(p,m) ↦ D_pH^ε(x,p,m)` is continuous on `m > 0` (`lem:inf-conv-props`
(iii)). -/
theorem ae_continuousOn_regFlux (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ ε, 0 < ε →
      ContinuousOn (fun pm : Point d × ℝ => regFlux H DpH hweak.α ε x pm.1 pm.2)
        {pm | 0 < pm.2} := by
  filter_upwards [ae_good hmon hweak] with x hg ε hε
  obtain ⟨hx, -, -, hc⟩ := hg
  exact continuousOn_flux hx hε hc

/-- `lem:inf-conv-props`: for every `ε > 0`, the regularized Hamiltonian and its flux satisfy
the standing regularity (H1). -/
theorem regularityH_regHamiltonian (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) {ε : ℝ} (hε : 0 < ε) :
    RegularityH (regHamiltonian H hweak.α ε) (regFlux H DpH hweak.α ε) where
  periodic_H := periodic_regHamiltonian hmon.toRegularityH _ _
  measurable_H := measurable_regHamiltonian hmon.toRegularityH _ _
  continuous_H_pm := by
    filter_upwards [ae_continuousOn_regHamiltonian hmon hweak] with x hx
    exact hx ε hε
  hasFDerivAt_H_p := by
    filter_upwards [ae_hasFDerivAt_regHamiltonian hmon hweak] with x hx
    exact hx ε hε
  continuous_DpH_pm := by
    filter_upwards [ae_continuousOn_regFlux hmon hweak] with x hx
    exact hx ε hε

end AE

end Papers.FerreiraGomesUcer2025.WeakGrowth
