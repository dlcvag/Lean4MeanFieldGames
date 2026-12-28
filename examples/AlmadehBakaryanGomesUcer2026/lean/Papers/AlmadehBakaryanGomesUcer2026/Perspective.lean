/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.Perspective
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions
import Papers.AlmadehBakaryanGomesUcer2026.Lagrangian

/-!
# Properties of the perspective function `F`, `F_j`, `F_m`, and Lemma 2.2

This module transfers `AnalysisBase.Convex.Perspective` and
`Papers.AlmadehBakaryanGomesUcer2026.Lagrangian` to the paper's definitions `perspective`,
`Fj`, and `Fm` under `HypothesisH H DpH` (Assumption 1, `assump:H`, lines 412–421) for Almadeh,
Bakaryan, Gomes, and Üçer, *Ranking Mean-Field Planning Games*:
- `non-sing pers func` (lines 326–330): `perspective H x j m = m * lagrangian H x (j / m)` for
  `m > 0`;
- Remark 2.1 (`rem:Lagrangian`, `eq:pers-derivatives`, lines 438–446): partial derivatives, joint
  `C¹` regularity on `[0, 1] × ℝ × (0, ∞)`, and joint convexity of `perspective H x`;
- Lemma 2.2 (`lem:pers-mu`, lines 449–461): linear minorant inequality and Euler identity;
- Pointwise monotonicity of `(Fj, Fm)` and its case of equality (Theorem 1.2, lines 640–652;
  Proposition 3.14, lines 1119–1134);
- Zero-flux values `Fm H x 0 m = lagrangian H x 0` and `Fj H x 0 m = DvL H x 0` (remark after
  Definition 1.4, lines 393–398).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open AnalysisBase.Convex

namespace RankingMFPChallenge

/-! ## 1. Representation for positive density (`non-sing pers func`) -/

/-- For `x ∈ [0, 1]` and `m > 0`, the partial Legendre transform `perspective H x j m` equals
`m * lagrangian H x (j / m)` (`non-sing pers func`, lines 326–330). -/
theorem perspective_eq_mul_lagrangian {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (j : ℝ) {m : ℝ} (hm : 0 < m) :
    perspective H x j m = m * lagrangian H x (j / m) := by
  obtain ⟨_, ⟨p₀, hp₀, _⟩, hatt⟩ := lagrangian_attainment_unique hH hx (j / m)
  have hmax : ∀ p : ℝ, -((j / m) * p) - H x p ≤ -((j / m) * p₀) - H x p₀ := fun p =>
    (hatt p₀ hp₀).1.2 ⟨p, rfl⟩
  exact (perspective_legendre_eq hm rfl ⟨p₀, hmax⟩).2

/-! ## 2. Partial derivatives and joint `C¹` regularity (`rem:Lagrangian`, `eq:pers-derivatives`) -/

/-- For `x ∈ [0, 1]` and `m > 0`, `Fj H x j m` and `Fm H x j m` are the partial derivatives
(and components of the Fréchet derivative) of `perspective H x` at `(j, m)`
(Remark 2.1, `eq:pers-derivatives`, lines 438–445). -/
theorem hasFDerivAt_perspective_paper {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (j : ℝ) {m : ℝ} (hm : 0 < m) :
    HasFDerivAt (fun p : ℝ × ℝ => perspective H x p.1 p.2)
      (Fj H x j m • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Fm H x j m • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (j, m) ∧
      HasDerivAt (fun j' : ℝ => perspective H x j' m) (Fj H x j m) j ∧
      HasDerivAt (fun m' : ℝ => perspective H x j m') (Fm H x j m) m := by
  obtain ⟨hfderiv, hderiv_j, hderiv_m⟩ :=
    hasFDerivAt_perspective hm (lagrangian_hasDerivAt hH hx (j / m))
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hmem : (j, m) ∈ univ ×ˢ Ioi (0 : ℝ) := ⟨mem_univ j, hm⟩
  have hcongr_prod : (fun p : ℝ × ℝ => perspective H x p.1 p.2) =ᶠ[𝓝 (j, m)]
      fun p : ℝ × ℝ => p.2 * lagrangian H x (p.1 / p.2) := by
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact perspective_eq_mul_lagrangian hH hx p.1 hp.2
  have hcongr_j : (fun j' : ℝ => perspective H x j' m) =ᶠ[𝓝 j]
      fun j' : ℝ => m * lagrangian H x (j' / m) :=
    Filter.Eventually.of_forall fun j' => perspective_eq_mul_lagrangian hH hx j' hm
  have hcongr_m : (fun m' : ℝ => perspective H x j m') =ᶠ[𝓝 m]
      fun m' : ℝ => m' * lagrangian H x (j / m') := by
    filter_upwards [isOpen_Ioi.mem_nhds hm] with m' hm'
    exact perspective_eq_mul_lagrangian hH hx j hm'
  exact ⟨hfderiv.congr_of_eventuallyEq hcongr_prod,
    hderiv_j.congr_of_eventuallyEq hcongr_j,
    hderiv_m.congr_of_eventuallyEq hcongr_m⟩

/-- Helper: `(x, j, m) ↦ (x, j / m)` is `C¹` on `[0, 1] × ℝ × (0, ∞)`. -/
private theorem contDiffOn_vel_map :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 / q.2.2))
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ))) := by
  have h1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => q.1)
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ))) := contDiff_fst.contDiffOn
  have h2 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => q.2.1)
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ))) := (contDiff_fst.comp contDiff_snd).contDiffOn
  have h3 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => q.2.2)
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ))) := (contDiff_snd.comp contDiff_snd).contDiffOn
  exact h1.prodMk (h2.div h3 fun q hq => ne_of_gt hq.2.2)

/-- Joint `C¹` regularity of `(x, j, m) ↦ Fj H x j m` on `[0, 1] × ℝ × (0, ∞)`
(Remark 2.1, `rem:Lagrangian`, line 446). -/
theorem contDiffOn_Fj {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => Fj H q.1 q.2.1 q.2.2)
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ))) := by
  have hmaps : MapsTo (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 / q.2.2))
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ))) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    fun q hq => ⟨hq.1, mem_univ _⟩
  exact (contDiffOn_DvL hH).comp contDiffOn_vel_map hmaps

/-- Joint `C¹` regularity of `(x, j, m) ↦ Fm H x j m` on `[0, 1] × ℝ × (0, ∞)`
(Remark 2.1, `rem:Lagrangian`, line 446). -/
theorem contDiffOn_Fm {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => Fm H q.1 q.2.1 q.2.2)
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ))) := by
  have hmaps : MapsTo (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 / q.2.2))
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ))) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    fun q hq => ⟨hq.1, mem_univ _⟩
  have hDvL : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => DvL H q.1 (q.2.1 / q.2.2))
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ))) :=
    (contDiffOn_DvL hH).comp contDiffOn_vel_map hmaps
  have hL : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => lagrangian H q.1 (q.2.1 / q.2.2))
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ))) :=
    (contDiffOn_lagrangian hH).comp contDiffOn_vel_map hmaps
  have hvel : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => q.2.1 / q.2.2)
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ))) :=
    contDiff_snd.contDiffOn.comp contDiffOn_vel_map (mapsTo_univ _ _)
  unfold Fm
  exact (hDvL.neg.mul hvel).add hL

/-- Joint `C¹` regularity of `(x, j, m) ↦ perspective H x j m` on `[0, 1] × ℝ × (0, ∞)`
(Remark 2.1, `rem:Lagrangian`, line 446). -/
theorem contDiffOn_perspective {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => perspective H q.1 q.2.1 q.2.2)
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ))) := by
  have hmaps : MapsTo (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 / q.2.2))
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ))) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    fun q hq => ⟨hq.1, mem_univ _⟩
  have hL : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => lagrangian H q.1 (q.2.1 / q.2.2))
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ))) :=
    (contDiffOn_lagrangian hH).comp contDiffOn_vel_map hmaps
  have hm : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => q.2.2)
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ))) := (contDiff_snd.comp contDiff_snd).contDiffOn
  exact (hm.mul hL).congr fun q hq => perspective_eq_mul_lagrangian hH hq.1 q.2.1 hq.2.2

/-- Joint convexity of `(j, m) ↦ perspective H x j m` on `ℝ × (0, ∞)` for `x ∈ [0, 1]`
(Remark 2.1, `rem:Lagrangian`, line 446). -/
theorem convexOn_perspective_paper {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ (univ ×ˢ Ioi (0 : ℝ)) (fun p : ℝ × ℝ => perspective H x p.1 p.2) := by
  have hconv := convexOn_perspective (lagrangian_strictConvexOn hH hx).convexOn
  refine ⟨hconv.1, ?_⟩
  intro p hp q hq a b ha hb hab
  have hcomb : a • p + b • q ∈ univ ×ˢ Ioi (0 : ℝ) := hconv.1 hp hq ha hb hab
  dsimp only
  rw [perspective_eq_mul_lagrangian hH hx _ hcomb.2,
    perspective_eq_mul_lagrangian hH hx _ hp.2,
    perspective_eq_mul_lagrangian hH hx _ hq.2]
  exact hconv.2 hp hq ha hb hab

/-! ## 3. Euler identity and Lemma 2.2 (`lem:pers-mu`) -/

/-- Euler's 1-homogeneity identity for `perspective H x`: for `x ∈ [0, 1]` and `m > 0`,
`Fj H x j m * j + Fm H x j m * m = perspective H x j m`
(Remark 2.1, lines 439–444; Theorem 1.2, lines 641–643). -/
theorem perspective_euler_paper {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (j : ℝ) {m : ℝ} (hm : 0 < m) :
    Fj H x j m * j + Fm H x j m * m = perspective H x j m := by
  rw [perspective_eq_mul_lagrangian hH hx j hm]
  exact perspective_euler (lagrangian H x) (DvL H x) j hm

/-- Lemma 2.2 (`lem:pers-mu`, lines 449–461): under Assumption 1, for `x ∈ [0, 1]` and
`m, m₀ > 0`, `Fj H x j m * j₀ + Fm H x j m * m₀ ≤ perspective H x j₀ m₀`. -/
theorem perspective_tangent_le_paper {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (j : ℝ) {m : ℝ} (j₀ : ℝ) {m₀ : ℝ}
    (hm : 0 < m) (hm₀ : 0 < m₀) :
    Fj H x j m * j₀ + Fm H x j m * m₀ ≤ perspective H x j₀ m₀ := by
  rw [perspective_eq_mul_lagrangian hH hx j₀ hm₀]
  exact perspective_tangent_le (lagrangian_strictConvexOn hH hx).convexOn j₀ hm hm₀
    (lagrangian_hasDerivAt hH hx (j / m))

/-- Equality case in Lemma 2.2 (`lem:pers-mu`, lines 449–461; Theorem 1.2, lines 645–650):
under Assumption 1, for `x ∈ [0, 1]` and `m, m₀ > 0`,
`Fj H x j m * j₀ + Fm H x j m * m₀ = perspective H x j₀ m₀ ↔ j / m = j₀ / m₀`. -/
theorem perspective_tangent_eq_iff_paper {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {j m j₀ m₀ : ℝ} (hm : 0 < m) (hm₀ : 0 < m₀) :
    Fj H x j m * j₀ + Fm H x j m * m₀ = perspective H x j₀ m₀ ↔ j / m = j₀ / m₀ := by
  rw [perspective_eq_mul_lagrangian hH hx j₀ hm₀]
  exact perspective_tangent_eq_iff (lagrangian_strictConvexOn hH hx) hm hm₀
    (lagrangian_hasDerivAt hH hx (j / m))

/-! ## 4. Pointwise monotonicity of `(Fj, Fm)` -/

/-- Pointwise monotonicity of `(Fj, Fm)` on `ℝ × (0, ∞)` (Theorem 1.2, `uniq. assoc. prob.`,
lines 640–648; Proposition 3.14, `Monotonicity theorem`, lines 1119–1134). -/
theorem perspective_monotone_nonneg_paper {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {j₁ m₁ j₂ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    0 ≤ (Fj H x j₁ m₁ - Fj H x j₂ m₂) * (j₁ - j₂) +
      (Fm H x j₁ m₁ - Fm H x j₂ m₂) * (m₁ - m₂) :=
  perspective_monotone_nonneg (lagrangian_strictConvexOn hH hx).convexOn hm₁ hm₂
    (lagrangian_hasDerivAt hH hx (j₁ / m₁)) (lagrangian_hasDerivAt hH hx (j₂ / m₂))

/-- Case of equality in the pointwise monotonicity inequality for `(Fj, Fm)`
(Theorem 1.2, `uniq. assoc. prob.`, lines 640–652): the pairing vanishes if and only if
`j₁ / m₁ = j₂ / m₂`. -/
theorem perspective_monotone_eq_zero_iff_paper {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {j₁ m₁ j₂ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (Fj H x j₁ m₁ - Fj H x j₂ m₂) * (j₁ - j₂) +
        (Fm H x j₁ m₁ - Fm H x j₂ m₂) * (m₁ - m₂) = 0 ↔
      j₁ / m₁ = j₂ / m₂ :=
  perspective_monotone_eq_zero_iff (lagrangian_strictConvexOn hH hx) hm₁ hm₂
    (lagrangian_hasDerivAt hH hx (j₁ / m₁)) (lagrangian_hasDerivAt hH hx (j₂ / m₂))

/-! ## 5. Values at zero flux (`j = 0`) -/

/-- `Fm H x 0 m = lagrangian H x 0` (remark after Definition 1.4, lines 393–398). -/
theorem Fm_zero_j (H : ℝ → ℝ → ℝ) (x m : ℝ) :
    Fm H x 0 m = lagrangian H x 0 := by
  simp [Fm]

/-- `Fj H x 0 m = DvL H x 0` (remark after Definition 1.4, lines 393–398). -/
theorem Fj_zero_j (H : ℝ → ℝ → ℝ) (x m : ℝ) :
    Fj H x 0 m = DvL H x 0 := by
  simp [Fj]

end RankingMFPChallenge
end
