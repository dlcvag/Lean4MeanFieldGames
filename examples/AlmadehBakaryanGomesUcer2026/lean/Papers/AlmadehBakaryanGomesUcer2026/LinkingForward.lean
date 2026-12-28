/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.RectangleCalculus
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions
import Papers.AlmadehBakaryanGomesUcer2026.Lagrangian
import Papers.AlmadehBakaryanGomesUcer2026.Perspective
import Papers.AlmadehBakaryanGomesUcer2026.ReferencePotential

/-!
# The Linking Lemma, from the potential to the game (Lemma 2.4 (i))

For Almadeh, Bakaryan, Gomes, and Üçer, *Ranking Mean-Field Planning Games*: under Assumptions 1
and 2, a classical solution `φ` of the associated problem with `φ_x > 0` gives the classical
solution `(u, m) = (reconstructU T H φ, partialX T φ)` of the ranking problem
(Lemma 2.4 (i), `Linking Lemma`, lines 494–508; proof, lines 512–560).

The steps follow the paper:
1. `FjAlong`, `FmAlong` and the partials of `φ` are `C¹` on `Ω̄`.
2. `u_x = -F_j` on `Ω̄` (`eq:ux.from.phi`).
3. The Legendre relations (`eq:legendre_perspective_relations`).
4. The transport equation, by symmetry of the mixed partials.
5. `u_t = -F_m(t,x) - ∫₀ˣ φ_x`, by differentiation under the integral
   (`u_t in tilde{F}_j and tilde{F}_m`) and the associated equation, extended from `Ω` to `Ω̄`
   by continuity; hence the Hamilton–Jacobi equation.
6. `u ∈ C²(Ω̄)`: `u_x = -F_j` and `u_t = -F_m - ∫₀ˣ φ_x` are `C¹`.
7. The planning and zero-flux conditions from `φ = φ⁰` on `∂Ω`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open AnalysisBase.Domains

namespace RankingMFPChallenge

/-! ## 1. Regularity of `φ_t`, `φ_x`, `F_j`, `F_m` along `φ` -/

/-- Step (1), partials: for `φ ∈ C²(Ω̄)`, `φ_t` and `φ_x` are `C¹` on `Ω̄`
(Lemma 2.4, lines 497–507). -/
theorem contDiffOn_partials_of_C2 {T : ℝ} (hT : 0 < T) {φ : SpaceTime → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (closedRect T)) :
    ContDiffOn ℝ 1 (partialT T φ) (closedRect T) ∧
      ContDiffOn ℝ 1 (partialX T φ) (closedRect T) :=
  rect_contDiffOn_partials hT zero_lt_one hφ

/-- Step (1): `z ↦ F_j(z_2, -φ_t(z), φ_x(z))` is `C¹` on `Ω̄` when `φ ∈ C²(Ω̄)` and `φ_x > 0`
(Lemma 2.4, lines 497–507, with Remark 2.1, `rem:Lagrangian`, line 446). -/
theorem contDiffOn_FjAlong {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ}
    (hH : HypothesisH H DpH) {φ : SpaceTime → ℝ} (hφ : ContDiffOn ℝ 2 φ (closedRect T))
    (hpos : ∀ z ∈ closedRect T, 0 < partialX T φ z) :
    ContDiffOn ℝ 1 (FjAlong T H φ) (closedRect T) := by
  obtain ⟨hQ, hP⟩ := contDiffOn_partials_of_C2 hT hφ
  have hmap : ContDiffOn ℝ 1
      (fun z : SpaceTime => (z.2, -(partialT T φ z), partialX T φ z)) (closedRect T) :=
    contDiff_snd.contDiffOn.prodMk (hQ.neg.prodMk hP)
  exact (contDiffOn_Fj hH).comp hmap fun z hz => ⟨hz.2, mem_univ _, hpos z hz⟩

/-- Step (1): `z ↦ F_m(z_2, -φ_t(z), φ_x(z))` is `C¹` on `Ω̄` when `φ ∈ C²(Ω̄)` and `φ_x > 0`
(Lemma 2.4, lines 497–507, with Remark 2.1, `rem:Lagrangian`, line 446). -/
theorem contDiffOn_FmAlong {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ}
    (hH : HypothesisH H DpH) {φ : SpaceTime → ℝ} (hφ : ContDiffOn ℝ 2 φ (closedRect T))
    (hpos : ∀ z ∈ closedRect T, 0 < partialX T φ z) :
    ContDiffOn ℝ 1 (FmAlong T H φ) (closedRect T) := by
  obtain ⟨hQ, hP⟩ := contDiffOn_partials_of_C2 hT hφ
  have hmap : ContDiffOn ℝ 1
      (fun z : SpaceTime => (z.2, -(partialT T φ z), partialX T φ z)) (closedRect T) :=
    contDiff_snd.contDiffOn.prodMk (hQ.neg.prodMk hP)
  exact (contDiffOn_Fm hH).comp hmap fun z hz => ⟨hz.2, mem_univ _, hpos z hz⟩

/-! ## 2. The Legendre relations (`eq:legendre_perspective_relations`) -/

/-- Step (3), first relation (`eq:legendre_perspective_relations`, line 523):
for `x ∈ [0,1]` and `m ≠ 0`, `m * D_pH(x, -F_j(x,j,m)) = -j`; with `j = -φ_t`, `m = φ_x` this
is `m D_pH(x,u_x) = φ_t`. -/
theorem mul_DpH_neg_Fj {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (j : ℝ) {m : ℝ} (hm : m ≠ 0) :
    m * DpH x (-(Fj H x j m)) = -j := by
  unfold Fj
  rw [DpH_neg_DvL hH hx (j / m)]
  field_simp

/-- Step (3), second relation (`eq:legendre_perspective_relations`, line 524):
for `x ∈ [0,1]`, `H(x, -F_j(x,j,m)) = -F_m(x,j,m)`. -/
theorem H_neg_Fj {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (j m : ℝ) :
    H x (-(Fj H x j m)) = -(Fm H x j m) := by
  unfold Fj Fm
  rw [H_neg_DvL hH hx (j / m)]
  ring

/-! ## 3. Slice facts -/

private theorem closure_openRect_eq {T : ℝ} (hT : 0 < T) :
    closure (openRect T) = closedRect T := by
  unfold openRect closedRect
  rw [closure_prod_eq, closure_Ioo hT.ne, closure_Ioo zero_lt_one.ne]

private theorem openRect_subset_closedRect (T : ℝ) : openRect T ⊆ closedRect T :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

/-- Two functions continuous on `Ω̄` that agree on `Ω` agree on `Ω̄`. -/
private theorem eqOn_closedRect_of_eqOn_openRect {T : ℝ} (hT : 0 < T) {f g : SpaceTime → ℝ}
    (hf : ContinuousOn f (closedRect T)) (hg : ContinuousOn g (closedRect T))
    (h : EqOn f g (openRect T)) : EqOn f g (closedRect T) :=
  Set.EqOn.of_subset_closure h hf hg (openRect_subset_closedRect T)
    (closure_openRect_eq hT).symm.subset

/-- A `C¹` function on `Ω̄` that agrees with another on a side `t = const` has the same `x`-partial
along that side (used with `φ = φ⁰` on `t = 0` and `t = T`). -/
theorem partialX_congr_of_eq_time {T : ℝ} (hT : 0 < T) {φ ψ : SpaceTime → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (closedRect T)) (hψ : ContDiffOn ℝ 1 ψ (closedRect T))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (h : ∀ y ∈ Icc (0 : ℝ) 1, φ (t, y) = ψ (t, y))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    partialX T φ (t, x) = partialX T ψ (t, x) := by
  obtain ⟨-, -, h1, -⟩ := rect_hasDerivWithinAt_slices hT zero_lt_one hφ ht hx
  obtain ⟨-, -, h2, -⟩ := rect_hasDerivWithinAt_slices hT zero_lt_one hψ ht hx
  have h1' : HasDerivWithinAt (fun y => ψ (t, y))
      (fderivWithin ℝ φ (closedRect T) (t, x) (0, 1)) (Icc (0 : ℝ) 1) x :=
    h1.congr (fun y hy => (h y hy).symm) (h x hx).symm
  exact (uniqueDiffOn_Icc zero_lt_one x hx).eq_deriv _ h1' h2

/-- A `C¹` function on `Ω̄` that agrees with another on a side `x = const` has the same
`t`-partial along that side (used with `φ = φ⁰` on `x = 0` and `x = 1`). -/
theorem partialT_congr_of_eq_space {T : ℝ} (hT : 0 < T) {φ ψ : SpaceTime → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (closedRect T)) (hψ : ContDiffOn ℝ 1 ψ (closedRect T))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (h : ∀ s ∈ Icc (0 : ℝ) T, φ (s, x) = ψ (s, x))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    partialT T φ (t, x) = partialT T ψ (t, x) := by
  obtain ⟨h1, -, -, -⟩ := rect_hasDerivWithinAt_slices hT zero_lt_one hφ ht hx
  obtain ⟨h2, -, -, -⟩ := rect_hasDerivWithinAt_slices hT zero_lt_one hψ ht hx
  have h1' : HasDerivWithinAt (fun s => ψ (s, x))
      (fderivWithin ℝ φ (closedRect T) (t, x) (1, 0)) (Icc (0 : ℝ) T) t :=
    h1.congr (fun s hs => (h s hs).symm) (h t ht).symm
  exact (uniqueDiffOn_Icc hT t ht).eq_deriv _ h1' h2

/-! ## 4. The associated equation extended to `Ω̄` -/

/-- Step (5), pointwise form of the associated equation (`assoc prob`, lines 540–543 of the
proof): `∂ₜ F_j(·,-φ_t,φ_x) = ∂ₓ F_m(·,-φ_t,φ_x) + φ_x` on `Ω`, extended to `Ω̄` by continuity of
both sides (both are continuous because `F_j`, `F_m`, `φ_x` are `C¹` on `Ω̄`). The paper
differentiates under the integral without comment; this is the continuity it needs. -/
theorem equation_on_closedRect {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ}
    (hH : HypothesisH H DpH) {m₀ mT : ℝ → ℝ} {φ : SpaceTime → ℝ}
    (hφ : IsClassicalPotential T H m₀ mT φ) :
    ∀ z ∈ closedRect T,
      fderivWithin ℝ (FjAlong T H φ) (closedRect T) z (1, 0) =
        fderivWithin ℝ (FmAlong T H φ) (closedRect T) z (0, 1) + partialX T φ z := by
  have hgj := contDiffOn_FjAlong hT hH hφ.contDiffOn hφ.partialX_pos
  have hgm := contDiffOn_FmAlong hT hH hφ.contDiffOn hφ.partialX_pos
  have hP := (contDiffOn_partials_of_C2 hT hφ.contDiffOn).2
  refine eqOn_closedRect_of_eqOn_openRect hT
    (rect_continuousOn_partials hT zero_lt_one hgj).1
    (((rect_continuousOn_partials hT zero_lt_one hgm).2).add hP.continuousOn) ?_
  rintro ⟨t, x⟩ hz
  obtain ⟨a, b, ha, hb, hab⟩ := hφ.equation (t, x) hz
  have ht : t ∈ Ioo (0 : ℝ) T := hz.1
  have hx : x ∈ Ioo (0 : ℝ) 1 := hz.2
  have h1 := (rect_hasDerivAt_interior hT zero_lt_one hgj ht hx).1
  have h2 := (rect_hasDerivAt_interior hT zero_lt_one hgm ht hx).2.2.2.1
  have ha' : HasDerivAt (fun s : ℝ => FjAlong T H φ (s, x)) a t := ha
  have hb' : HasDerivAt (fun y : ℝ => FmAlong T H φ (t, y)) b x := hb
  have e1 : a = fderivWithin ℝ (FjAlong T H φ) (closedRect T) (t, x) (1, 0) := ha'.unique h1
  have e2 : b = fderivWithin ℝ (FmAlong T H φ) (closedRect T) (t, x) (0, 1) := hb'.unique h2
  have hab' : a - b - partialX T φ (t, x) = 0 := hab
  change fderivWithin ℝ (FjAlong T H φ) (closedRect T) (t, x) (1, 0) =
    fderivWithin ℝ (FmAlong T H φ) (closedRect T) (t, x) (0, 1) + partialX T φ (t, x)
  rw [← e1, ← e2]
  linarith

/-! ## 5. Partial derivatives of the reconstructed value function -/

/-- Step (2) and the first half of step (5): for `g = F_j` and `k = F_m` along `φ`, both `C¹` on
`Ω̄`, `u = reconstructU T H φ` is `C¹` on `Ω̄`, `u_x = -F_j` and
`u_t(t,x) = -∫₀ˣ ∂ₜ F_j(t,y) dy - F_m(t,0)` on all of `Ω̄`
(`eq:ux.from.phi`; `u_t in tilde{F}_j and tilde{F}_m`, lines 531–535). -/
theorem reconstructU_c1_partials {T : ℝ} (hT : 0 < T) {H : ℝ → ℝ → ℝ} {φ : SpaceTime → ℝ}
    (hg : ContDiffOn ℝ 1 (FjAlong T H φ) (closedRect T))
    (hk : ContDiffOn ℝ 1 (FmAlong T H φ) (closedRect T)) :
    ContDiffOn ℝ 1 (reconstructU T H φ) (closedRect T) ∧
      (∀ z ∈ closedRect T,
        fderivWithin ℝ (reconstructU T H φ) (closedRect T) z (0, 1) = -(FjAlong T H φ z)) ∧
      (∀ z ∈ closedRect T,
        fderivWithin ℝ (reconstructU T H φ) (closedRect T) z (1, 0) =
          -(∫ y in (0 : ℝ)..z.2,
              fderivWithin ℝ (FjAlong T H φ) (closedRect T) (z.1, y) (1, 0)) -
            FmAlong T H φ (z.1, 0)) := by
  have hU : UniqueDiffOn ℝ (closedRect T) := uniqueDiffOn_closedRect_of_pos hT
  obtain ⟨hA, hAp⟩ := rect_c1_integral_snd hT zero_lt_one hg
  have hg' : ContDiffOn ℝ 1 (fun z : SpaceTime => FmAlong T H φ (z.1, 0)) (closedRect T) :=
    hk.comp (contDiff_fst.prodMk contDiff_const).contDiffOn
      (fun z hz => ⟨hz.1, left_mem_Icc.mpr zero_le_one⟩)
  obtain ⟨hB, hBp⟩ := rect_c1_integral_fst hT zero_lt_one hg'
  have hA' : ContDiffOn ℝ 1
      (fun z : SpaceTime => ∫ y in (0 : ℝ)..z.2, FjAlong T H φ (z.1, y)) (closedRect T) := hA
  have hB' : ContDiffOn ℝ 1
      (fun z : SpaceTime => ∫ s in (0 : ℝ)..z.1, FmAlong T H φ (s, 0)) (closedRect T) := hB
  have hu : ContDiffOn ℝ 1 (reconstructU T H φ) (closedRect T) := hA'.neg.sub hB'
  have hderiv : ∀ z ∈ closedRect T, ∀ v : SpaceTime,
      fderivWithin ℝ (reconstructU T H φ) (closedRect T) z v =
        -(fderivWithin ℝ (fun z : SpaceTime => ∫ y in (0 : ℝ)..z.2, FjAlong T H φ (z.1, y))
            (closedRect T) z v) -
          fderivWithin ℝ (fun z : SpaceTime => ∫ s in (0 : ℝ)..z.1, FmAlong T H φ (s, 0))
            (closedRect T) z v := by
    intro z hz v
    have hdA := (hA'.differentiableOn one_ne_zero) z hz
    have hdB := (hB'.differentiableOn one_ne_zero) z hz
    have : fderivWithin ℝ (reconstructU T H φ) (closedRect T) z =
        -(fderivWithin ℝ (fun z : SpaceTime => ∫ y in (0 : ℝ)..z.2, FjAlong T H φ (z.1, y))
            (closedRect T) z) -
          fderivWithin ℝ (fun z : SpaceTime => ∫ s in (0 : ℝ)..z.1, FmAlong T H φ (s, 0))
            (closedRect T) z := by
      change fderivWithin ℝ (fun w : SpaceTime =>
          -(∫ y in (0 : ℝ)..w.2, FjAlong T H φ (w.1, y)) -
            ∫ s in (0 : ℝ)..w.1, FmAlong T H φ (s, 0)) (closedRect T) z = _
      exact ((hdA.hasFDerivWithinAt.neg).sub hdB.hasFDerivWithinAt).fderivWithin (hU z hz)
    rw [this]
    simp
  -- the `x`-derivative of the `t`-primitive vanishes
  have hBx : ∀ z ∈ closedRect T,
      fderivWithin ℝ (fun z : SpaceTime => ∫ s in (0 : ℝ)..z.1, FmAlong T H φ (s, 0))
        (closedRect T) z (0, 1) = 0 := by
    intro z hz
    have h := (hBp z hz).2.2.2
    have h' : fderivWithin ℝ (fun w : SpaceTime => ∫ s in (0 : ℝ)..w.1, FmAlong T H φ (s, 0))
        (closedRect T) z (0, 1) =
        ∫ s in (0 : ℝ)..z.1,
          fderivWithin ℝ (fun z : SpaceTime => FmAlong T H φ (z.1, 0)) (closedRect T)
            (s, z.2) (0, 1) := h
    rw [h']
    have hzero : ∀ s ∈ uIcc (0 : ℝ) z.1,
        fderivWithin ℝ (fun z : SpaceTime => FmAlong T H φ (z.1, 0)) (closedRect T)
          (s, z.2) (0, 1) = 0 := by
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) T := by
        rw [uIcc_of_le hz.1.1] at hs
        exact ⟨hs.1, hs.2.trans hz.1.2⟩
      obtain ⟨-, -, h3, -⟩ := rect_hasDerivWithinAt_slices hT zero_lt_one hg' hs' hz.2
      exact (uniqueDiffOn_Icc zero_lt_one z.2 hz.2).eq_deriv _ h3
        (hasDerivWithinAt_const z.2 (Icc (0 : ℝ) 1) (FmAlong T H φ (s, 0)))
    rw [intervalIntegral.integral_congr hzero]
    simp
  refine ⟨hu, ?_, ?_⟩
  · intro z hz
    have h3 : fderivWithin ℝ
        (fun z : SpaceTime => ∫ y in (0 : ℝ)..z.2, FjAlong T H φ (z.1, y)) (closedRect T) z
          (0, 1) = FjAlong T H φ z := (hAp z hz).2.2.1
    rw [hderiv z hz, hBx z hz, h3]
    simp
  · intro z hz
    rw [hderiv z hz]
    have h4 := (hAp z hz).2.2.2
    have h5 := (hBp z hz).2.2.1
    have h4' : fderivWithin ℝ
        (fun z : SpaceTime => ∫ y in (0 : ℝ)..z.2, FjAlong T H φ (z.1, y)) (closedRect T) z
          (1, 0) = ∫ y in (0 : ℝ)..z.2,
            fderivWithin ℝ (FjAlong T H φ) (closedRect T) (z.1, y) (1, 0) := h4
    have h5' : fderivWithin ℝ
        (fun z : SpaceTime => ∫ s in (0 : ℝ)..z.1, FmAlong T H φ (s, 0)) (closedRect T) z
          (1, 0) = FmAlong T H φ (z.1, 0) := h5
    rw [h4', h5']

/-! ## 6. The Hamilton–Jacobi equation and `u ∈ C²` -/

/-- Slices of a continuous function on `Ω̄` are interval integrable. -/
private theorem intervalIntegrable_slice {T : ℝ} {f : SpaceTime → ℝ}
    (hf : ContinuousOn f (closedRect T)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun y => f (t, y)) volume 0 x := by
  have hsub : uIcc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) hx
  exact (hf.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun y hy => ⟨ht, hsub hy⟩)).intervalIntegrable

/-- Step (5): `u_t(t,x) = -F_m(t,x) - ∫₀ˣ φ_x(t,y) dy` on all of `Ω̄`, for `u` reconstructed from a
classical potential (`u_t in tilde{F}_j and tilde{F}_m` and the display after it, lines 531–545):
differentiate under the integral, use `∂ₜ F_j = ∂ₓ F_m + φ_x`, and the fundamental theorem in `y`. -/
theorem partialT_reconstructU {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ}
    (hH : HypothesisH H DpH) {m₀ mT : ℝ → ℝ} {φ : SpaceTime → ℝ}
    (hφ : IsClassicalPotential T H m₀ mT φ) {z : SpaceTime} (hz : z ∈ closedRect T) :
    partialT T (reconstructU T H φ) z =
      -(FmAlong T H φ z) - ∫ y in (0 : ℝ)..z.2, partialX T φ (z.1, y) := by
  have hgj := contDiffOn_FjAlong hT hH hφ.contDiffOn hφ.partialX_pos
  have hgm := contDiffOn_FmAlong hT hH hφ.contDiffOn hφ.partialX_pos
  have hP := (contDiffOn_partials_of_C2 hT hφ.contDiffOn).2
  obtain ⟨-, -, hut⟩ := reconstructU_c1_partials hT hgj hgm
  change fderivWithin ℝ (reconstructU T H φ) (closedRect T) z (1, 0) = _
  rw [hut z hz]
  obtain ⟨t, x⟩ := z
  have ht : t ∈ Icc (0 : ℝ) T := hz.1
  have hx : x ∈ Icc (0 : ℝ) 1 := hz.2
  have hsub : uIcc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) hx
  have hE := equation_on_closedRect hT hH hφ
  have hcong : ∫ y in (0 : ℝ)..x, fderivWithin ℝ (FjAlong T H φ) (closedRect T) (t, y) (1, 0) =
      ∫ y in (0 : ℝ)..x, (fderivWithin ℝ (FmAlong T H φ) (closedRect T) (t, y) (0, 1) +
        partialX T φ (t, y)) :=
    intervalIntegral.integral_congr fun y hy => hE (t, y) ⟨ht, hsub hy⟩
  obtain ⟨hint, hftc⟩ := rect_ftc_slice_snd hT zero_lt_one hgm ht (left_mem_Icc.mpr zero_le_one) hx
  have hPint : IntervalIntegrable (fun y => partialX T φ (t, y)) volume 0 x :=
    intervalIntegrable_slice hP.continuousOn ht hx
  have hint' : IntervalIntegrable
      (fun y => fderivWithin ℝ (FmAlong T H φ) (closedRect T) (t, y) (0, 1)) volume 0 x := hint
  have hftc' : FmAlong T H φ (t, x) - FmAlong T H φ (t, 0) =
      ∫ y in (0 : ℝ)..x, fderivWithin ℝ (FmAlong T H φ) (closedRect T) (t, y) (0, 1) := hftc
  change -(∫ y in (0 : ℝ)..x,
      fderivWithin ℝ (FjAlong T H φ) (closedRect T) (t, y) (1, 0)) - FmAlong T H φ (t, 0) =
    -(FmAlong T H φ (t, x)) - ∫ y in (0 : ℝ)..x, partialX T φ (t, y)
  rw [hcong, intervalIntegral.integral_add hint' hPint, ← hftc']
  ring

/-- Step (6): `u = reconstructU T H φ` is `C²` on `Ω̄`, because `u_x = -F_j` and
`u_t = -F_m - ∫₀ˣ φ_x` are `C¹` (Lemma 2.4, line 551). Only `φ ∈ C²(Ω̄)`, `φ_x > 0`,
Assumption 1 and the equation are used. -/
theorem contDiffOn_reconstructU {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ}
    (hH : HypothesisH H DpH) {m₀ mT : ℝ → ℝ} {φ : SpaceTime → ℝ}
    (hφ : IsClassicalPotential T H m₀ mT φ) :
    ContDiffOn ℝ 2 (reconstructU T H φ) (closedRect T) := by
  have hgj := contDiffOn_FjAlong hT hH hφ.contDiffOn hφ.partialX_pos
  have hgm := contDiffOn_FmAlong hT hH hφ.contDiffOn hφ.partialX_pos
  have hP := (contDiffOn_partials_of_C2 hT hφ.contDiffOn).2
  obtain ⟨hu1, hux, -⟩ := reconstructU_c1_partials hT hgj hgm
  have hI : ContDiffOn ℝ 1
      (fun z : SpaceTime => ∫ y in (0 : ℝ)..z.2, partialX T φ (z.1, y)) (closedRect T) :=
    (rect_c1_integral_snd hT zero_lt_one hP).1
  refine rect_contDiffOn_two_of_partials hT zero_lt_one hu1 ?_ ?_
  · exact (hgm.neg.sub hI).congr fun z hz => partialT_reconstructU hT hH hφ hz
  · exact hgj.neg.congr fun z hz => hux z hz

/-- Step (2) (`eq:ux.from.phi`, line 518): `u_x = -F_j(x,-φ_t,φ_x)` on `Ω̄`. -/
theorem partialX_reconstructU {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ}
    (hH : HypothesisH H DpH) {m₀ mT : ℝ → ℝ} {φ : SpaceTime → ℝ}
    (hφ : IsClassicalPotential T H m₀ mT φ) {z : SpaceTime} (hz : z ∈ closedRect T) :
    partialX T (reconstructU T H φ) z = -(FjAlong T H φ z) := by
  have hgj := contDiffOn_FjAlong hT hH hφ.contDiffOn hφ.partialX_pos
  have hgm := contDiffOn_FmAlong hT hH hφ.contDiffOn hφ.partialX_pos
  exact (reconstructU_c1_partials hT hgj hgm).2.1 z hz

/-- Step (3), in the form used below (`eq:legendre_perspective_relations`, line 523):
`φ_x * D_pH(x, u_x) = φ_t` on `Ω̄`. -/
theorem flux_reconstructU {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ}
    (hH : HypothesisH H DpH) {m₀ mT : ℝ → ℝ} {φ : SpaceTime → ℝ}
    (hφ : IsClassicalPotential T H m₀ mT φ) {z : SpaceTime} (hz : z ∈ closedRect T) :
    partialX T φ z * DpH z.2 (partialX T (reconstructU T H φ) z) = partialT T φ z := by
  rw [partialX_reconstructU hT hH hφ hz]
  have h := mul_DpH_neg_Fj hH hz.2 (-(partialT T φ z)) (hφ.partialX_pos z hz).ne'
  rw [neg_neg] at h
  exact h

/-- Step (3), second relation: `H(x, u_x) = -F_m(x,-φ_t,φ_x)` on `Ω̄`
(`eq:legendre_perspective_relations`, line 524). -/
theorem H_reconstructU {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ}
    (hH : HypothesisH H DpH) {m₀ mT : ℝ → ℝ} {φ : SpaceTime → ℝ}
    (hφ : IsClassicalPotential T H m₀ mT φ) {z : SpaceTime} (hz : z ∈ closedRect T) :
    H z.2 (partialX T (reconstructU T H φ) z) = -(FmAlong T H φ z) := by
  rw [partialX_reconstructU hT hH hφ hz]
  exact H_neg_Fj hH hz.2 _ _

/-- The Hamilton–Jacobi equation for `(u, m)` (lines 536–545): on `Ω̄`,
`-u_t + H(x, u_x) = ∫₀ˣ m(t,y) dy`. -/
theorem hamilton_jacobi_reconstructU {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ}
    (hH : HypothesisH H DpH) {m₀ mT : ℝ → ℝ} {φ : SpaceTime → ℝ}
    (hφ : IsClassicalPotential T H m₀ mT φ) {z : SpaceTime} (hz : z ∈ closedRect T) :
    -(partialT T (reconstructU T H φ) z) + H z.2 (partialX T (reconstructU T H φ) z) =
      ∫ y in (0 : ℝ)..z.2, partialX T φ (z.1, y) := by
  rw [partialT_reconstructU hT hH hφ hz, H_reconstructU hT hH hφ hz]
  ring

/-! ## 7. Transport, boundary conditions, and the theorem -/

/-- Step (4): the transport equation (lines 529–532): for `z ∈ Ω`, the `x`-derivative of the flux
`m D_pH(x, u_x) = φ_t` exists and equals `m_t`, by `(φ_x)_t = (φ_t)_x`. -/
theorem transport_reconstructU {T : ℝ} (hT : 0 < T) {H DpH : ℝ → ℝ → ℝ}
    (hH : HypothesisH H DpH) {m₀ mT : ℝ → ℝ} {φ : SpaceTime → ℝ}
    (hφ : IsClassicalPotential T H m₀ mT φ) {z : SpaceTime} (hz : z ∈ openRect T) :
    ∃ b : ℝ,
      HasDerivAt (fun y : ℝ => partialX T φ (z.1, y) *
        DpH y (partialX T (reconstructU T H φ) (z.1, y))) b z.2 ∧
        partialT T (partialX T φ) z - b = 0 := by
  obtain ⟨t, x⟩ := z
  have ht : t ∈ Ioo (0 : ℝ) T := hz.1
  have hx : x ∈ Ioo (0 : ℝ) 1 := hz.2
  have hzR : (t, x) ∈ closedRect T := openRect_subset_closedRect T hz
  have hQ := (contDiffOn_partials_of_C2 hT hφ.contDiffOn).1
  have hd := (rect_hasDerivAt_interior hT zero_lt_one hQ ht hx).2.2.2.1
  have hev : (fun y : ℝ => partialX T φ (t, y) *
      DpH y (partialX T (reconstructU T H φ) (t, y))) =ᶠ[𝓝 x] fun y => partialT T φ (t, y) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact flux_reconstructU hT hH hφ (z := (t, y)) ⟨Ioo_subset_Icc_self ht, Ioo_subset_Icc_self hy⟩
  refine ⟨_, hd.congr_of_eventuallyEq hev, ?_⟩
  exact sub_eq_zero.mpr (rect_mixed_partials_symm hT zero_lt_one hφ.contDiffOn hzR).symm

/-- **Lemma 2.4 (i)** (`Linking Lemma`, lines 494–508; proof, lines 512–560): under Assumptions 1
and 2, a classical solution `φ` of the associated problem with `φ_x > 0` gives the classical
solution `(u, m)` of the ranking problem with `m = φ_x` and `u` reconstructed from `φ`. -/
theorem Theorems.linking_potential_to_mfp (T : ℝ) (hT : 0 < T) (H DpH : ℝ → ℝ → ℝ)
    (m₀ mT : ℝ → ℝ) (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (φ : SpaceTime → ℝ) (hφ : IsClassicalPotential T H m₀ mT φ) :
    IsClassicalMFP T H DpH m₀ mT (reconstructU T H φ) (partialX T φ) := by
  have hφ1 : ContDiffOn ℝ 1 φ (closedRect T) := hφ.contDiffOn.of_le (by norm_num)
  have hφ0 : ContDiffOn ℝ 1 (phi0 T m₀ mT) (closedRect T) :=
    (contDiffOn_phi0 hdata).of_le (by norm_num)
  have hI0 : Icc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := subset_rfl
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr hT.le
  have hTT : T ∈ Icc (0 : ℝ) T := right_mem_Icc.mpr hT.le
  have hbd : ∀ z ∈ closedRect T, (z.1 = 0 ∨ z.1 = T ∨ z.2 = 0 ∨ z.2 = 1) → φ z = phi0 T m₀ mT z :=
    fun z hz h => hφ.boundary z ((mem_boundaryRect_iff hz).mpr h)
  refine
    { contDiffOn_u := contDiffOn_reconstructU hT hH hφ
      contDiffOn_m := (contDiffOn_partials_of_C2 hT hφ.contDiffOn).2
      nonneg := fun z hz => (hφ.partialX_pos z hz).le
      hamilton_jacobi := fun z hz =>
        hamilton_jacobi_reconstructU hT hH hφ (openRect_subset_closedRect T hz)
      transport := fun z hz => transport_reconstructU hT hH hφ hz
      initial := ?_
      terminal := ?_
      zero_flux := ?_ }
  · intro x hx
    have := partialX_congr_of_eq_time hT hφ1 hφ0 h0T
      (fun y hy => hbd (0, y) ⟨h0T, hy⟩ (Or.inl rfl)) hx
    rw [this, partialX_phi0 hT hdata (⟨h0T, hx⟩ : ((0 : ℝ), x) ∈ closedRect T)]
    simp [div_self hT.ne']
  · intro x hx
    have := partialX_congr_of_eq_time hT hφ1 hφ0 hTT
      (fun y hy => hbd (T, y) ⟨hTT, hy⟩ (Or.inr (Or.inl rfl))) hx
    rw [this, partialX_phi0 hT hdata (⟨hTT, hx⟩ : (T, x) ∈ closedRect T)]
    simp [div_self hT.ne']
  · intro t ht
    have htI : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    constructor
    · have e := flux_reconstructU hT hH hφ (z := (t, 0)) ⟨htI, h0⟩
      have e2 := partialT_congr_of_eq_space hT hφ1 hφ0 h0
        (fun s hs => hbd (s, 0) ⟨hs, h0⟩ (Or.inr (Or.inr (Or.inl rfl)))) htI
      change partialX T φ (t, 0) * DpH 0 (partialX T (reconstructU T H φ) (t, 0)) = 0
      rw [e, e2, partialT_phi0_at_zero_x hT hdata htI]
    · have e := flux_reconstructU hT hH hφ (z := (t, 1)) ⟨htI, h1⟩
      have e2 := partialT_congr_of_eq_space hT hφ1 hφ0 h1
        (fun s hs => hbd (s, 1) ⟨hs, h1⟩ (Or.inr (Or.inr (Or.inr rfl)))) htI
      change partialX T φ (t, 1) * DpH 1 (partialX T (reconstructU T H φ) (t, 1)) = 0
      rw [e, e2, partialT_phi0_at_one_x hT hdata htI]

end RankingMFPChallenge
end
