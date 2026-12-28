/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.RectangleCalculus
import AnalysisBase.Domains.RectanglePotential
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions
import Papers.AlmadehBakaryanGomesUcer2026.Lagrangian
import Papers.AlmadehBakaryanGomesUcer2026.ReferencePotential

/-!
# The Linking Lemma, from the game to the potential (Lemma 2.4 (ii))

This module proves part (ii) of Lemma 2.4 (`Linking Lemma`, line 509) of Almadeh, Bakaryan, Gomes,
and Üçer, *Ranking Mean-Field Planning Games*, by the paper's proof (lines 572–626): a classical
solution `(u, m)` of the ranking problem with `m > 0` on `Ω̄` and `u (0, 0) = 0` comes from a
classical solution `φ` of the associated problem, with `m = φ_x` and `u` reconstructed from `φ`.

The steps, one lemma each:

1. The field `(P, Q) = (m, m D_pH(x, u_x))` is `C¹` on `Ω̄` and `P_t = Q_x` in `Ω` is the transport
   equation (`converse_contDiffOn_flux`, `converse_flux_compat`). The explicit Poincaré lemma on the
   rectangle (`rect_poincare_lemma`) gives `φ` (`converse_exists_potential`, `potential function`).
2. The Legendre identities give `F_j(x, -φ_t, φ_x) = -u_x` and `F_m(x, -φ_t, φ_x) = -H(x, u_x)`
   (`converse_FjAlong_eq`, `converse_FmAlong_eq`; `eq:ux.from.phi`,
   `eq:legendre_perspective_relations`).
3. The associated equation (`converse_potential_equation`, `persp_HJ`).
4. `u = reconstructU T H φ` (`converse_u_eq_reconstruct`; `eq:u_from_phi`, `u(t,0)_from_phi`),
   which uses the Hamilton–Jacobi equation on the whole closed rectangle
   (`converse_hamilton_jacobi_closed`).
5. The boundary conditions (`converse_potential_boundary`).

**Deviation from the paper, recorded here.** The paper writes `-φ_x ... = (F_m)_x`, i.e. it
differentiates the Hamilton–Jacobi equation in `x` through `H`, `u_x`. Here the derivative of
`y ↦ F_m(y, -φ_t, φ_x) = -H(y, u_x)` is obtained instead from the Hamilton–Jacobi equation
itself, `H(y, u_x) = u_t + ∫₀ʸ m`, whose derivative in `y` is `u_{tx} + m`; this is the same
computation (differentiating the Hamilton–Jacobi equation in `x`), but it avoids the chain rule
through `H` and so needs no regularity of `H` in `x`. The Hamilton–Jacobi equation, which the
definition `IsClassicalMFP` asks only in `Ω`, is extended to `x = 0` by continuity
(`converse_hamilton_jacobi_closed`), as the paper uses it at `x = 0` (line 616).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open AnalysisBase.Domains

namespace RankingMFPChallenge

/-! ## 1. The flux field and the potential -/

/-- `C¹` regularity of the partial derivative `f_x` of a `C²` function on `Ω̄`
(`potential function`, line 586, "by the regularity of `H`"). -/
theorem converse_contDiffOn_partialX {T : ℝ} (hT : 0 < T) {f : SpaceTime → ℝ}
    (hf : ContDiffOn ℝ 2 f (closedRect T)) :
    ContDiffOn ℝ 1 (partialX T f) (closedRect T) :=
  (rect_contDiffOn_partials (a := 0) (b := T) (c := 0) (d := 1) hT zero_lt_one hf).2

/-- `C¹` regularity of the partial derivative `f_t` of a `C²` function on `Ω̄`. -/
theorem converse_contDiffOn_partialT {T : ℝ} (hT : 0 < T) {f : SpaceTime → ℝ}
    (hf : ContDiffOn ℝ 2 f (closedRect T)) :
    ContDiffOn ℝ 1 (partialT T f) (closedRect T) :=
  (rect_contDiffOn_partials (a := 0) (b := T) (c := 0) (d := 1) hT zero_lt_one hf).1

/-- The flux `Q = m D_pH(x, u_x)` is `C¹` on `Ω̄` (Lemma 2.4 (ii), `potential function`,
lines 572–586). -/
theorem converse_contDiffOn_flux {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ}
    {u m : SpaceTime → ℝ} (hH : HypothesisH H DpH) (h : IsClassicalMFP T H DpH m₀ mT u m) :
    ContDiffOn ℝ 1 (fun z : SpaceTime => m z * DpH z.2 (partialX T u z)) (closedRect T) := by
  have hux := converse_contDiffOn_partialX hT h.contDiffOn_u
  have hmap : MapsTo (fun z : SpaceTime => (z.2, partialX T u z)) (closedRect T)
      (Icc (0 : ℝ) 1 ×ˢ univ) := fun z hz => ⟨hz.2, mem_univ _⟩
  have hD : ContDiffOn ℝ 1 (fun z : SpaceTime => DpH z.2 (partialX T u z)) (closedRect T) :=
    hH.contDiffOn_DpH.comp (contDiff_snd.contDiffOn.prodMk hux) hmap
  exact h.contDiffOn_m.mul hD

/-- The transport equation says `P_t = Q_x` in `Ω` for `(P, Q) = (m, m D_pH(x, u_x))`: the
`x`-derivative of the flux, which `IsClassicalMFP.transport` provides as a witness, is the
within-rectangle partial derivative of the `C¹` flux (`potential function`, lines 572–577). -/
theorem converse_flux_compat {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ}
    {u m : SpaceTime → ℝ} (hH : HypothesisH H DpH) (h : IsClassicalMFP T H DpH m₀ mT u m) :
    ∀ z ∈ openRect T, fderivWithin ℝ m (closedRect T) z (1, 0) =
      fderivWithin ℝ (fun w : SpaceTime => m w * DpH w.2 (partialX T u w)) (closedRect T) z
        (0, 1) := by
  rintro ⟨t, x⟩ hz
  obtain ⟨b, hb, hmb⟩ := h.transport (t, x) hz
  have hQ := converse_contDiffOn_flux hT hH h
  have hint := (rect_hasDerivAt_interior (a := 0) (b := T) (c := 0) (d := 1) hT zero_lt_one hQ
    hz.1 hz.2).2.2.2.1
  have hbeq : b = fderivWithin ℝ (fun w : SpaceTime => m w * DpH w.2 (partialX T u w))
      (closedRect T) (t, x) (0, 1) := hb.unique hint
  have h2 : fderivWithin ℝ m (closedRect T) (t, x) (1, 0) - b = 0 := hmb
  linarith

/-- The potential of Lemma 2.4 (ii) (`potential function`, lines 572–586): `φ ∈ C²(Ω̄)` with
`φ_x = m`, `φ_t = m D_pH(x, u_x)` on `Ω̄` and `φ (0, 0) = 0`, from the explicit Poincaré lemma on
the rectangle (`rect_poincare_lemma`). -/
theorem converse_exists_potential {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ}
    {u m : SpaceTime → ℝ} (hH : HypothesisH H DpH) (h : IsClassicalMFP T H DpH m₀ mT u m) :
    ∃ φ : SpaceTime → ℝ, ContDiffOn ℝ 2 φ (closedRect T) ∧ φ (0, 0) = 0 ∧
      (∀ z ∈ closedRect T, partialX T φ z = m z) ∧
      (∀ z ∈ closedRect T, partialT T φ z = m z * DpH z.2 (partialX T u z)) := by
  obtain ⟨φ, h2, h0, hparts, -⟩ := rect_poincare_lemma (a := 0) (b := T) (c := 0) (d := 1) hT
    zero_lt_one h.contDiffOn_m (converse_contDiffOn_flux hT hH h) (converse_flux_compat hT hH h)
  exact ⟨φ, h2, h0, fun z hz => (hparts z hz).1, fun z hz => (hparts z hz).2⟩

/-! ## 2. The Legendre identities (`eq:ux.from.phi`, `eq:legendre_perspective_relations`) -/

/-- `F_j(x, -(m D_pH(x,p)), m) = -p` for `m > 0` and `x ∈ [0,1]`
(`eq:ux.from.phi`, line 588, by `compos D_{v}L and D_{p}H`). -/
theorem converse_Fj_eq {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (p : ℝ) {m : ℝ} (hm : 0 < m) :
    Fj H x (-(m * DpH x p)) m = -p := by
  have hm' : m ≠ 0 := hm.ne'
  have hv : -(m * DpH x p) / m = -(DpH x p) := by field_simp
  unfold Fj
  rw [hv, DvL_neg_DpH hH hx]

/-- `F_m(x, -(m D_pH(x,p)), m) = -H(x,p)` for `m > 0` and `x ∈ [0,1]`
(`eq:legendre_perspective_relations`, line 589). -/
theorem converse_Fm_eq {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (p : ℝ) {m : ℝ} (hm : 0 < m) :
    Fm H x (-(m * DpH x p)) m = -(H x p) := by
  have hm' : m ≠ 0 := hm.ne'
  have hv : -(m * DpH x p) / m = -(DpH x p) := by field_simp
  have h2 := H_neg_DvL hH hx (-(DpH x p))
  rw [DvL_neg_DpH hH hx, neg_neg] at h2
  unfold Fm
  rw [hv, DvL_neg_DpH hH hx, h2]
  ring

/-- Along `φ` with `φ_x = m` and `φ_t = m D_pH(x, u_x)`: `F_j(x, -φ_t, φ_x) = -u_x` on `Ω̄`
(`eq:ux.from.phi`, line 588). -/
theorem converse_FjAlong_eq {T : ℝ} {H DpH : ℝ → ℝ → ℝ} {u m φ : SpaceTime → ℝ}
    (hH : HypothesisH H DpH) (hpos : ∀ z ∈ closedRect T, 0 < m z)
    (hφx : ∀ z ∈ closedRect T, partialX T φ z = m z)
    (hφt : ∀ z ∈ closedRect T, partialT T φ z = m z * DpH z.2 (partialX T u z)) :
    ∀ z ∈ closedRect T, FjAlong T H φ z = -(partialX T u z) := by
  intro z hz
  unfold FjAlong
  rw [hφx z hz, hφt z hz]
  exact converse_Fj_eq hH hz.2 _ (hpos z hz)

/-- Along `φ` with `φ_x = m` and `φ_t = m D_pH(x, u_x)`: `F_m(x, -φ_t, φ_x) = -H(x, u_x)` on `Ω̄`
(`eq:legendre_perspective_relations`, line 589). -/
theorem converse_FmAlong_eq {T : ℝ} {H DpH : ℝ → ℝ → ℝ} {u m φ : SpaceTime → ℝ}
    (hH : HypothesisH H DpH) (hpos : ∀ z ∈ closedRect T, 0 < m z)
    (hφx : ∀ z ∈ closedRect T, partialX T φ z = m z)
    (hφt : ∀ z ∈ closedRect T, partialT T φ z = m z * DpH z.2 (partialX T u z)) :
    ∀ z ∈ closedRect T, FmAlong T H φ z = -(H z.2 (partialX T u z)) := by
  intro z hz
  unfold FmAlong
  rw [hφx z hz, hφt z hz]
  exact converse_Fm_eq hH hz.2 _ (hpos z hz)

/-! ## 3. The Hamilton–Jacobi equation up to the boundary -/

/-- The Hamilton–Jacobi equation of `IsClassicalMFP`, asked only in `Ω`, holds on all of `Ω̄`:
both sides are continuous on `Ω̄`, which is the closure of `Ω` (used at `x = 0` in the proof of
`u(t,0)_from_phi`, line 616). -/
theorem converse_hamilton_jacobi_closed {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ}
    {m₀ mT : ℝ → ℝ} {u m : SpaceTime → ℝ} (hH : HypothesisH H DpH)
    (h : IsClassicalMFP T H DpH m₀ mT u m) :
    ∀ z ∈ closedRect T, -(partialT T u z) + H z.2 (partialX T u z) =
      ∫ y in (0 : ℝ)..z.2, m (z.1, y) := by
  have hu1 : ContDiffOn ℝ 1 u (closedRect T) := h.contDiffOn_u.of_le (by norm_num)
  obtain ⟨hut, hux⟩ := rect_continuousOn_partials (a := 0) (b := T) (c := 0) (d := 1) hT
    zero_lt_one hu1
  have hmap : MapsTo (fun z : SpaceTime => (z.2, partialX T u z)) (closedRect T)
      (Icc (0 : ℝ) 1 ×ˢ univ) := fun z hz => ⟨hz.2, mem_univ _⟩
  have hHc : ContinuousOn (fun z : SpaceTime => H z.2 (partialX T u z)) (closedRect T) :=
    hH.contDiffOn_H.continuousOn.comp (continuous_snd.continuousOn.prodMk hux) hmap
  have hI : ContinuousOn (fun z : SpaceTime => ∫ y in (0 : ℝ)..z.2, m (z.1, y)) (closedRect T) :=
    (rect_c1_integral_snd (a := 0) (b := T) (c := 0) (d := 1) hT zero_lt_one
      h.contDiffOn_m).1.continuousOn
  have hcl_eq : closure (openRect T) = closedRect T := by
    show closure (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) = Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1
    rw [closure_prod_eq, closure_Ioo hT.ne, closure_Ioo zero_ne_one]
  have hsub : openRect T ⊆ closedRect T := fun z hz =>
    ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  exact Set.EqOn.of_subset_closure h.hamilton_jacobi (hut.neg.add hHc) hI hsub
    hcl_eq.symm.subset

/-! ## 4. The associated equation (`persp_HJ`) -/

/-- The derivative of `y ↦ ∫₀ʸ m(t, s) ds` at an interior point is `m (t, x)`. -/
theorem converse_hasDerivAt_integral {T : ℝ} (hT : 0 < T) {m : SpaceTime → ℝ}
    (hm : ContDiffOn ℝ 1 m (closedRect T)) {t x : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => ∫ s in (0 : ℝ)..y, m (t, s)) (m (t, x)) x := by
  obtain ⟨hΦ, hparts⟩ := rect_c1_integral_snd (a := 0) (b := T) (c := 0) (d := 1) hT
    zero_lt_one hm
  have hzR : (t, x) ∈ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1 :=
    ⟨Ioo_subset_Icc_self ht, Ioo_subset_Icc_self hx⟩
  have h1 := (rect_hasDerivAt_interior (a := 0) (b := T) (c := 0) (d := 1) hT zero_lt_one hΦ
    ht hx).2.2.2.1
  have h2 := (hparts (t, x) hzR).2.2.1
  rw [h2] at h1
  exact h1

/-- The associated equation `(F_j)_t - (F_m)_x - φ_x = 0` in `Ω`, with both derivatives existing
(`persp_HJ`, lines 596–600): `F_j = -u_x` and `F_m = -H(x, u_x) = -u_t - ∫₀ˣ m` on `Ω̄`, so the
two derivatives are `-u_{xt}` and `-u_{tx} - m`, and `u_{xt} = u_{tx}`. -/
theorem converse_potential_equation {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ}
    {u m φ : SpaceTime → ℝ} (hH : HypothesisH H DpH) (h : IsClassicalMFP T H DpH m₀ mT u m)
    (hpos : ∀ z ∈ closedRect T, 0 < m z)
    (hφx : ∀ z ∈ closedRect T, partialX T φ z = m z)
    (hφt : ∀ z ∈ closedRect T, partialT T φ z = m z * DpH z.2 (partialX T u z)) :
    ∀ z ∈ openRect T, ∃ a b : ℝ,
      HasDerivAt (fun s : ℝ => FjAlong T H φ (s, z.2)) a z.1 ∧
        HasDerivAt (fun y : ℝ => FmAlong T H φ (z.1, y)) b z.2 ∧
        a - b - partialX T φ z = 0 := by
  rintro ⟨t, x⟩ hz
  have hzR : (t, x) ∈ closedRect T :=
    ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hux := converse_contDiffOn_partialX hT h.contDiffOn_u
  have hut := converse_contDiffOn_partialT hT h.contDiffOn_u
  have hFj := converse_FjAlong_eq (T := T) (u := u) hH hpos hφx hφt
  have hFm := converse_FmAlong_eq (T := T) (u := u) hH hpos hφx hφt
  have hsymm : fderivWithin ℝ (partialT T u) (closedRect T) (t, x) (0, 1) =
      fderivWithin ℝ (partialX T u) (closedRect T) (t, x) (1, 0) :=
    rect_mixed_partials_symm (a := 0) (b := T) (c := 0) (d := 1) hT zero_lt_one h.contDiffOn_u
      hzR
  refine ⟨-(fderivWithin ℝ (partialX T u) (closedRect T) (t, x) (1, 0)),
    -(fderivWithin ℝ (partialT T u) (closedRect T) (t, x) (0, 1)) - m (t, x), ?_, ?_, ?_⟩
  · have h1 := (rect_hasDerivAt_interior (a := 0) (b := T) (c := 0) (d := 1) hT zero_lt_one hux
      hz.1 hz.2).1
    refine h1.neg.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hz.1.1 hz.1.2] with s hs
    exact hFj (s, x) ⟨hs, hzR.2⟩
  · have h1 := (rect_hasDerivAt_interior (a := 0) (b := T) (c := 0) (d := 1) hT zero_lt_one hut
      hz.1 hz.2).2.2.2.1
    have h2 := converse_hasDerivAt_integral hT h.contDiffOn_m hz.1 hz.2
    refine (h1.neg.sub h2).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hz.2.1 hz.2.2] with y hy
    have hyz : (t, y) ∈ openRect T := ⟨hz.1, hy⟩
    have hHJ : -(partialT T u (t, y)) + H y (partialX T u (t, y)) =
        ∫ s in (0 : ℝ)..y, m (t, s) := h.hamilton_jacobi (t, y) hyz
    have hF : FmAlong T H φ (t, y) = -(H y (partialX T u (t, y))) :=
      hFm (t, y) ⟨hzR.1, Ioo_subset_Icc_self hy⟩
    show FmAlong T H φ (t, y) = -(partialT T u (t, y)) - ∫ s in (0 : ℝ)..y, m (t, s)
    rw [hF]
    linarith
  · rw [hφx _ hzR]
    linarith

/-! ## 5. Reconstruction of `u` (`eq:u_from_phi`, `u(t,0)_from_phi`) -/

/-- `u = reconstructU T H φ` on `Ω̄`, using `u (0, 0) = 0` (`eq:u_from_phi`, `u(t,0)_from_phi`,
lines 612–626): `u (t, x) = u (t, 0) - ∫₀ˣ F_j` by integrating `u_x = -F_j`, and
`u (t, 0) = -∫₀ᵗ F_m (0, ·)` by integrating the Hamilton–Jacobi equation at `x = 0`. -/
theorem converse_u_eq_reconstruct {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ}
    {u m φ : SpaceTime → ℝ} (hH : HypothesisH H DpH) (h : IsClassicalMFP T H DpH m₀ mT u m)
    (hpos : ∀ z ∈ closedRect T, 0 < m z) (hnorm : u (0, 0) = 0)
    (hφx : ∀ z ∈ closedRect T, partialX T φ z = m z)
    (hφt : ∀ z ∈ closedRect T, partialT T φ z = m z * DpH z.2 (partialX T u z)) :
    ∀ z ∈ closedRect T, u z = reconstructU T H φ z := by
  rintro ⟨t, x⟩ hz
  have hu1 : ContDiffOn ℝ 1 u (closedRect T) := h.contDiffOn_u.of_le (by norm_num)
  have hFj := converse_FjAlong_eq (T := T) (u := u) hH hpos hφx hφt
  have hFm := converse_FmAlong_eq (T := T) (u := u) hH hpos hφx hφt
  have hHJ := converse_hamilton_jacobi_closed hT hH h
  have h1 : ∫ y in (0 : ℝ)..x, FjAlong T H φ (t, y) = -(u (t, x) - u (t, 0)) := by
    have hftc := (rect_ftc_slice_snd (a := 0) (b := T) (c := 0) (d := 1) hT zero_lt_one hu1
      hz.1 (left_mem_Icc.2 zero_le_one) hz.2).2
    have hcongr : EqOn (fun y => FjAlong T H φ (t, y)) (fun y => -(partialX T u (t, y)))
        (uIcc 0 x) := by
      intro y hy
      rw [uIcc_of_le hz.2.1] at hy
      exact hFj (t, y) ⟨hz.1, ⟨hy.1, hy.2.trans hz.2.2⟩⟩
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg]
    exact congrArg Neg.neg hftc.symm
  have h2 : ∫ s in (0 : ℝ)..t, FmAlong T H φ (s, 0) = -(u (t, 0) - u (0, 0)) := by
    have hftc := (rect_ftc_slice_fst (a := 0) (b := T) (c := 0) (d := 1) hT zero_lt_one hu1
      (left_mem_Icc.2 hT.le) hz.1 (left_mem_Icc.2 zero_le_one)).2
    have hcongr : EqOn (fun s => FmAlong T H φ (s, 0)) (fun s => -(partialT T u (s, 0)))
        (uIcc 0 t) := by
      intro s hs
      rw [uIcc_of_le hz.1.1] at hs
      have hsR : (s, 0) ∈ closedRect T :=
        ⟨⟨hs.1, hs.2.trans hz.1.2⟩, left_mem_Icc.2 zero_le_one⟩
      have hF : FmAlong T H φ (s, 0) = -(H 0 (partialX T u (s, 0))) := hFm (s, 0) hsR
      have hj : -(partialT T u (s, 0)) + H 0 (partialX T u (s, 0)) =
          ∫ y in (0 : ℝ)..0, m (s, y) := hHJ (s, 0) hsR
      rw [intervalIntegral.integral_same] at hj
      show FmAlong T H φ (s, 0) = -(partialT T u (s, 0))
      rw [hF]
      linarith
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg]
    exact congrArg Neg.neg hftc.symm
  show u (t, x) = -(∫ y in (0 : ℝ)..x, FjAlong T H φ (t, y)) -
    ∫ s in (0 : ℝ)..t, FmAlong T H φ (s, 0)
  rw [h1, h2, hnorm]
  ring

/-! ## 6. The boundary conditions -/

/-- `φ = φ⁰` on `∂Ω` (lines 619–626): the zero flux gives `φ_t (t, 0) = φ_t (t, 1) = 0`, so
`φ (t, 0) = φ (0, 0) = 0` and `φ (t, 1) = φ (0, 1) = ∫₀¹ m₀ = 1`; the planning conditions and
`φ_x = m` give `φ (0, x) = ∫₀ˣ m₀` and `φ (T, x) = ∫₀ˣ m_T`. -/
theorem converse_potential_boundary {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ}
    {u m φ : SpaceTime → ℝ} (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (h : IsClassicalMFP T H DpH m₀ mT u m)
    (hφ2 : ContDiffOn ℝ 2 φ (closedRect T)) (hφ0 : φ (0, 0) = 0)
    (hφx : ∀ z ∈ closedRect T, partialX T φ z = m z)
    (hφt : ∀ z ∈ closedRect T, partialT T φ z = m z * DpH z.2 (partialX T u z)) :
    ∀ z ∈ boundaryRect T, φ z = phi0 T m₀ mT z := by
  have hφ1 : ContDiffOn ℝ 1 φ (closedRect T) := hφ2.of_le (by norm_num)
  have hQ := converse_contDiffOn_flux hT hH h
  -- the flux vanishes on the lateral sides, for all `s ∈ [0, T]` by continuity
  have hflux : ∀ x ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (0 : ℝ) T,
      m (s, x) * DpH x (partialX T u (s, x)) = 0 := by
    intro x hx s hs
    have hxI : x ∈ Icc (0 : ℝ) 1 := by
      rcases hx with rfl | rfl
      · exact left_mem_Icc.2 zero_le_one
      · exact right_mem_Icc.2 zero_le_one
    have hc : ContinuousOn (fun s : ℝ => m (s, x) * DpH x (partialX T u (s, x))) (Icc (0 : ℝ) T) :=
      hQ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs, hxI⟩)
    have hzero : EqOn (fun s : ℝ => m (s, x) * DpH x (partialX T u (s, x))) (fun _ => 0)
        (Ioo (0 : ℝ) T) := by
      intro s hs
      rcases hx with rfl | rfl
      · exact (h.zero_flux s hs).1
      · exact (h.zero_flux s hs).2
    exact Set.EqOn.of_subset_closure hzero hc continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hT.ne]) hs
  -- vertical slices at `x = 0, 1`
  have hvert : ∀ x ∈ ({0, 1} : Set ℝ), ∀ t ∈ Icc (0 : ℝ) T, φ (t, x) = φ (0, x) := by
    intro x hx t ht
    have hxI : x ∈ Icc (0 : ℝ) 1 := by
      rcases hx with rfl | rfl
      · exact left_mem_Icc.2 zero_le_one
      · exact right_mem_Icc.2 zero_le_one
    have hftc := (rect_ftc_slice_fst (a := 0) (b := T) (c := 0) (d := 1) hT zero_lt_one hφ1
      (left_mem_Icc.2 hT.le) ht hxI).2
    have hcongr : EqOn (fun s => fderivWithin ℝ φ (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) (s, x) (1, 0))
        (fun _ => 0)
        (uIcc 0 t) := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      have hsR : (s, x) ∈ closedRect T := ⟨⟨hs.1, hs.2.trans ht.2⟩, hxI⟩
      have := hφt (s, x) hsR
      have h0 := hflux x hx s ⟨hs.1, hs.2.trans ht.2⟩
      have : partialT T φ (s, x) = 0 := by rw [this]; exact h0
      exact this
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero] at hftc
    linarith
  -- horizontal slices
  have hhor : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (0 : ℝ) 1,
      φ (t, x) - φ (t, 0) = ∫ y in (0 : ℝ)..x, m (t, y) := by
    intro t ht x hx
    have hftc := (rect_ftc_slice_snd (a := 0) (b := T) (c := 0) (d := 1) hT zero_lt_one hφ1
      ht (left_mem_Icc.2 zero_le_one) hx).2
    rw [hftc]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx.1] at hy
    exact hφx (t, y) ⟨ht, ⟨hy.1, hy.2.trans hx.2⟩⟩
  have h0Icc : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.2 hT.le
  have hTIcc : T ∈ Icc (0 : ℝ) T := right_mem_Icc.2 hT.le
  have hφt0 : ∀ t ∈ Icc (0 : ℝ) T, φ (t, 0) = 0 := fun t ht => by
    rw [hvert 0 (by simp) t ht]
    simp [hφ0]
  -- `φ (0, x) = ∫₀ˣ m₀` and `φ (T, x) = ∫₀ˣ m_T`
  have hφ0x : ∀ x ∈ Icc (0 : ℝ) 1, φ (0, x) = ∫ y in (0 : ℝ)..x, m₀ y := by
    intro x hx
    have := hhor 0 h0Icc x hx
    rw [hφt0 0 h0Icc, sub_zero] at this
    rw [this]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx.1] at hy
    exact h.initial y ⟨hy.1, hy.2.trans hx.2⟩
  have hφTx : ∀ x ∈ Icc (0 : ℝ) 1, φ (T, x) = ∫ y in (0 : ℝ)..x, mT y := by
    intro x hx
    have := hhor T hTIcc x hx
    rw [hφt0 T hTIcc, sub_zero] at this
    rw [this]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx.1] at hy
    exact h.terminal y ⟨hy.1, hy.2.trans hx.2⟩
  have hφ01 : φ (0, 1) = 1 := by
    rw [hφ0x 1 (right_mem_Icc.2 zero_le_one), hdata.initial_mass]
  have hφt1 : ∀ t ∈ Icc (0 : ℝ) T, φ (t, 1) = 1 := fun t ht => by
    rw [hvert 1 (by simp) t ht, hφ01]
  rintro ⟨t, x⟩ hz
  have hzR : (t, x) ∈ closedRect T := hz.1
  rcases (mem_boundaryRect_iff hzR).1 hz with h0 | hT' | hx0 | hx1
  · have h0' : t = 0 := h0
    rw [h0', phi0_at_zero_t hT]
    exact hφ0x x hzR.2
  · have hT'' : t = T := hT'
    rw [hT'', phi0_at_T_t hT]
    exact hφTx x hzR.2
  · have hx0' : x = 0 := hx0
    rw [hx0', phi0_at_zero_x]
    exact hφt0 t hzR.1
  · have hx1' : x = 1 := hx1
    rw [hx1', phi0_at_one_x hT hdata]
    exact hφt1 t hzR.1

/-! ## 7. The converse half of the Linking Lemma -/

/-- Paper Lemma 2.4 (ii) (`Linking Lemma`, line 509; proof lines 572–626): under Assumptions 1
and 2, a classical solution `(u, m)` of the ranking problem with `m > 0` and `u(0,0) = 0` comes
from a classical solution `φ` of the associated problem, with `m = φ_x` and `u` reconstructed
from `φ`. -/
theorem Theorems.linking_mfp_to_potential (T : ℝ) (hT : 0 < T) (H DpH : ℝ → ℝ → ℝ)
    (m₀ mT : ℝ → ℝ) (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (u m : SpaceTime → ℝ) (h : IsClassicalMFP T H DpH m₀ mT u m)
    (hpos : ∀ z ∈ closedRect T, 0 < m z) (hnorm : u (0, 0) = 0) :
    ∃ φ : SpaceTime → ℝ, IsClassicalPotential T H m₀ mT φ ∧
      (∀ z ∈ closedRect T, m z = partialX T φ z) ∧
      ∀ z ∈ closedRect T, u z = reconstructU T H φ z := by
  obtain ⟨φ, hφ2, hφ0, hφx, hφt⟩ := converse_exists_potential hT hH h
  refine ⟨φ, ⟨hφ2, fun z hz => ?_, converse_potential_equation hT hH h hpos hφx hφt,
    converse_potential_boundary hT hH hdata h hφ2 hφ0 hφx hφt⟩,
    fun z hz => (hφx z hz).symm, converse_u_eq_reconstruct hT hH h hpos hnorm hφx hφt⟩
  rw [hφx z hz]
  exact hpos z hz

end RankingMFPChallenge
end
