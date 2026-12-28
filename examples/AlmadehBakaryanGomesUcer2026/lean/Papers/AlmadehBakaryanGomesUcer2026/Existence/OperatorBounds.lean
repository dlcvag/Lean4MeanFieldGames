/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Nemytskii
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions
import Papers.AlmadehBakaryanGomesUcer2026.Lagrangian
import Papers.AlmadehBakaryanGomesUcer2026.Perspective
import Papers.AlmadehBakaryanGomesUcer2026.ReferencePotential
import Papers.AlmadehBakaryanGomesUcer2026.Existence.AdmissibleSet
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Operator

/-!
# `A_ε w` is a bounded linear functional on `W` (Proposition 3.13)

Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*, Remark 3.9 (`upp_bnd_L`),
Proposition 3.13 (`p and l`, lines 1080-1117) with the bounds `bound tilde{F}_j` (line 1099) and
`bound tilde{F}_m` (line 1116).

The standing hypotheses are `hH : HypothesisH H DpH` (Assumption 1), `hdata : HypothesisData m₀ mT`
(Assumption 2), `hg : HypothesisLGrowth H` (Assumption 3, `l = hg.l`, `c = hg.c`), `0 < T`, a
Sobolev exponent `q` with `hq : l + 1 ≤ q` (`relation:q_and_l`), and `ε > 0` (the paper takes
`0 < ε < 1`; `ε < 1` is not used).

Steps, as in the paper:

1. Remark 3.9: `abs_lagrangian_le` (`|L| ≤ c |v|^l + c`, from Assumption 3 by integrating `D_v L`
   from `0`), then `abs_Fj_le`, `abs_Fm_le`: `|F_j|`, `|F_m|` at density `≥ ε`.
2. Pointwise bounds `abs_Gj_le`, `abs_Gm_le` for the coefficients `G_j`, `G_m` of
   `Existence.Operator`
   (`|F̃_j| ≤ c |(w_t + φ⁰_t)/(w_x + φ⁰_x + ε)|^{l-1} + c ≤ C(ε) |w_t + φ⁰_t|^{l-1} + c`).
3. Measurability of the compositions (`aestronglyMeasurable_Gj`, `aestronglyMeasurable_Gm`), from
   the continuity of `F_j`, `F_m` on `[0,1] × ℝ × (0,∞)` (`contDiffOn_Fj`, `contDiffOn_Fm`).
4. `memLp_Gj`, `memLp_Gm`: `F̃_j, F̃_m ∈ L^{q'}(Ω)`, since `(l-1) q' ≤ q` and `l q' ≤ q`.
5. Young's inequality: `bound_Ftj`, `bound_Ftm` (the paper's two displayed bounds).
6. `regOperator_apply`: `A_ε w` is the bounded linear functional given by the integral of
   `reg. operator`, for every `w ∈ W`; `regOperator_apply_of_mem` for `w ∈ M₀⁺` in the paper's form.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set AnalysisBase.Sobolev
open scoped ENNReal

namespace RankingMFPChallenge.Existence

/-! ## 1. Real-variable lemmas -/

theorem rpow_le_one_add_rpow {y p r : ℝ} (hy : 0 ≤ y) (hp : 0 ≤ p) (hpr : p ≤ r) :
    y ^ p ≤ 1 + y ^ r := by
  rcases le_total y 1 with h | h
  · have h1 : y ^ p ≤ 1 := Real.rpow_le_one hy h hp
    have h2 : 0 ≤ y ^ r := Real.rpow_nonneg hy r
    linarith
  · have h1 : y ^ p ≤ y ^ r := Real.rpow_le_rpow_of_exponent_le h hpr
    linarith

theorem rpow_add_le {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  have h1 : x + y ≤ 2 * max x y := by
    have := le_max_left x y
    have := le_max_right x y
    linarith
  have hm : 0 ≤ max x y := le_max_of_le_left hx
  have h2 : (max x y) ^ p ≤ x ^ p + y ^ p := by
    have hx' := Real.rpow_nonneg hx p
    have hy' := Real.rpow_nonneg hy p
    rcases le_total x y with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  calc (x + y) ^ p ≤ (2 * max x y) ^ p := Real.rpow_le_rpow (by positivity) h1 hp
    _ = 2 ^ p * (max x y) ^ p := Real.mul_rpow (by norm_num) hm
    _ ≤ 2 ^ p * (x ^ p + y ^ p) := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem rpow_sub_one_mul_self {y l : ℝ} (hy : 0 ≤ y) (hl : 1 < l) :
    y ^ (l - 1) * y = y ^ l := by
  rcases hy.eq_or_lt with h | h
  · subst h
    simp [Real.zero_rpow (show l ≠ 0 by linarith)]
  · rw [← Real.rpow_add_one h.ne', sub_add_cancel]

theorem abs_neg_sub (a p : ℝ) : |-a - p| = |a + p| := by
  rw [show -a - p = -(a + p) by ring, abs_neg]

theorem abs_le_abs_of_mem_uIcc {s v : ℝ} (h : s ∈ uIcc 0 v) : |s| ≤ |v| := by
  rcases le_total 0 v with hv | hv
  · rw [uIcc_of_le hv] at h
    rw [abs_of_nonneg h.1, abs_of_nonneg hv]
    exact h.2
  · rw [uIcc_of_ge hv] at h
    rw [abs_of_nonpos h.2, abs_of_nonpos hv]
    linarith [h.1]

/-- `|G| ≤ A u^p + c` gives `|G|^s ≤ 2^s A^s u^{p s} + 2^s c^s`. -/
theorem rpow_bound {G u A c p s : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c) (hu : 0 ≤ u) (hs : 0 ≤ s)
    (h : |G| ≤ A * u ^ p + c) :
    |G| ^ s ≤ 2 ^ s * A ^ s * u ^ (p * s) + 2 ^ s * c ^ s := by
  have hup : 0 ≤ u ^ p := Real.rpow_nonneg hu p
  have h1 : |G| ^ s ≤ (A * u ^ p + c) ^ s := Real.rpow_le_rpow (abs_nonneg _) h hs
  have h2 := rpow_add_le (mul_nonneg hA hup) hc hs
  have h3 : (A * u ^ p) ^ s = A ^ s * u ^ (p * s) := by
    rw [Real.mul_rpow hA hup, Real.rpow_mul hu]
  rw [h3] at h2
  calc |G| ^ s ≤ 2 ^ s * (A ^ s * u ^ (p * s) + c ^ s) := h1.trans h2
    _ = _ := by ring

theorem mul_conj_le {q p : ℝ} (hq : 1 < q) (hp0 : 0 ≤ p) (hp : p ≤ q - 1) :
    p * Real.conjExponent q ≤ q := by
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  have e : Real.conjExponent q = q / (q - 1) := rfl
  rw [e, ← mul_div_assoc, div_le_iff₀ hq1]
  nlinarith

theorem conj_le_self {q : ℝ} (hq : 2 ≤ q) : Real.conjExponent q ≤ q := by
  have hq1 : 0 < q - 1 := by linarith
  have e : Real.conjExponent q = q / (q - 1) := rfl
  rw [e, div_le_iff₀ hq1]
  nlinarith

/-! ## 2. Remark 3.9 and the bounds on `F_j`, `F_m` -/

/-- `L(x, ·)` increments (the integration of `D_vL` from `0` in Remark 3.9, `upp_bnd_L`): by the
mean value inequality for `L(x,·)` on the segment `[0,v]` and Assumption 3. -/
theorem abs_lagrangian_sub_le {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    (hg : HypothesisLGrowth H) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    |lagrangian H x v - lagrangian H x 0| ≤ (hg.c * |v| ^ (hg.l - 1) + hg.c) * |v| := by
  have hl : 0 ≤ hg.l - 1 := by linarith [hg.one_lt_l]
  have hder : ∀ s ∈ uIcc 0 v, HasDerivWithinAt (lagrangian H x) (DvL H x s) (uIcc 0 v) s :=
    fun s _ => (lagrangian_hasDerivAt hH hx s).hasDerivWithinAt
  have hbd : ∀ s ∈ uIcc 0 v, ‖DvL H x s‖ ≤ hg.c * |v| ^ (hg.l - 1) + hg.c := by
    intro s hs
    rw [Real.norm_eq_abs]
    refine (hg.bound x hx s).trans ?_
    have h1 : |s| ^ (hg.l - 1) ≤ |v| ^ (hg.l - 1) :=
      Real.rpow_le_rpow (abs_nonneg _) (abs_le_abs_of_mem_uIcc hs) hl
    have := mul_le_mul_of_nonneg_left h1 hg.c_pos.le
    linarith
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_uIcc 0 v)
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using this

theorem exists_bound_lagrangian_zero {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH) :
    ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |lagrangian H x 0| ≤ M := by
  have h1 : ContinuousOn (fun x : ℝ => Function.uncurry (lagrangian H) (x, (0 : ℝ)))
      (Icc (0 : ℝ) 1) :=
    (contDiffOn_lagrangian hH).continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      (fun x hx => ⟨hx, mem_univ _⟩)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h1
  exact ⟨M, fun x hx => by simpa [Real.norm_eq_abs] using hM x hx⟩

/-- **Remark 3.9** (`upp_bnd_L`, line 1103 ff.): `|L(x,v)| ≤ C |v|^l + C` on `[0,1] × ℝ`, from
Assumption 3. -/
theorem abs_lagrangian_le {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    (hg : HypothesisLGrowth H) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ v : ℝ, |lagrangian H x v| ≤ C * |v| ^ hg.l + C := by
  obtain ⟨M, hM⟩ := exists_bound_lagrangian_zero hH
  have hc := hg.c_pos
  refine ⟨2 * hg.c + |M| + 1, by positivity, fun x hx v => ?_⟩
  have hl1 := hg.one_lt_l
  have h0 := (abs_nonneg (lagrangian H x 0)).trans (hM x hx)
  have hv0 : 0 ≤ |v| ^ hg.l := Real.rpow_nonneg (abs_nonneg v) _
  have e := rpow_sub_one_mul_self (abs_nonneg v) hl1
  have hvl : |v| ≤ 1 + |v| ^ hg.l := by
    have := rpow_le_one_add_rpow (abs_nonneg v) (zero_le_one) (show (1 : ℝ) ≤ hg.l from hl1.le)
    simpa using this
  have h1 := abs_lagrangian_sub_le hH hg hx v
  have h2 : |lagrangian H x v| ≤ |lagrangian H x 0| + (hg.c * |v| ^ (hg.l - 1) + hg.c) * |v| := by
    have := abs_sub_abs_le_abs_sub (lagrangian H x v) (lagrangian H x 0)
    linarith
  have h3 : (hg.c * |v| ^ (hg.l - 1) + hg.c) * |v| = hg.c * |v| ^ hg.l + hg.c * |v| := by
    rw [add_mul, mul_assoc, e]
  have h4 : hg.c * |v| ≤ hg.c * (1 + |v| ^ hg.l) := mul_le_mul_of_nonneg_left hvl hc.le
  have h5 : 2 * hg.c * |v| ^ hg.l ≤ (2 * hg.c + |M| + 1) * |v| ^ hg.l :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg M]) hv0
  have h6 := le_abs_self M
  have h7 := hM x hx
  nlinarith

/-- `|F_j(x, j, m)| ≤ c (|j|/ε)^{l-1} + c` when the density `m` is at least `ε`. -/
theorem abs_Fj_le {H : ℝ → ℝ → ℝ} (hg : HypothesisLGrowth H) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) {j m : ℝ} (hm : ε ≤ m) :
    |Fj H x j m| ≤ hg.c * (|j| / ε) ^ (hg.l - 1) + hg.c := by
  have hm0 : 0 < m := lt_of_lt_of_le hε hm
  have h1 : |j / m| ≤ |j| / ε := by
    rw [abs_div, abs_of_pos hm0]
    exact div_le_div_of_nonneg_left (abs_nonneg j) hε hm
  have h2 := Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith [hg.one_lt_l] : 0 ≤ hg.l - 1)
  have h3 := mul_le_mul_of_nonneg_left h2 hg.c_pos.le
  have h4 := hg.bound x hx (j / m)
  unfold Fj
  linarith

/-- `|F_m(x, j, m)| ≤ C (|j|/ε)^l + C` when the density `m` is at least `ε`, with `C` depending
only on `H` and Assumption 3. -/
theorem abs_Fm_le {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH) (hg : HypothesisLGrowth H) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ j m : ℝ, ε ≤ m →
      |Fm H x j m| ≤ C * (|j| / ε) ^ hg.l + C := by
  obtain ⟨C₀, hC₀, hL⟩ := abs_lagrangian_le hH hg
  have hc := hg.c_pos
  have hl1 := hg.one_lt_l
  refine ⟨2 * hg.c + C₀, by positivity, fun x hx ε hε j m hm => ?_⟩
  have hm0 : 0 < m := lt_of_lt_of_le hε hm
  have h1 : |j / m| ≤ |j| / ε := by
    rw [abs_div, abs_of_pos hm0]
    exact div_le_div_of_nonneg_left (abs_nonneg j) hε hm
  have h2 : |j / m| ^ hg.l ≤ (|j| / ε) ^ hg.l :=
    Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
  set v := j / m with hv
  have hv0 : 0 ≤ |v| ^ hg.l := Real.rpow_nonneg (abs_nonneg v) _
  have e := rpow_sub_one_mul_self (abs_nonneg v) hl1
  have hvl : |v| ≤ 1 + |v| ^ hg.l := by
    have := rpow_le_one_add_rpow (abs_nonneg v) (zero_le_one) (show (1 : ℝ) ≤ hg.l from hl1.le)
    simpa using this
  have hD := hg.bound x hx v
  have hLv := hL x hx v
  have h3 : |DvL H x v| * |v| ≤ hg.c * |v| ^ hg.l + hg.c * |v| := by
    have := mul_le_mul_of_nonneg_right hD (abs_nonneg v)
    have e2 : (hg.c * |v| ^ (hg.l - 1) + hg.c) * |v| = hg.c * |v| ^ hg.l + hg.c * |v| := by
      rw [add_mul, mul_assoc, e]
    linarith
  have h4 : |Fm H x j m| ≤ |DvL H x v| * |v| + |lagrangian H x v| := by
    unfold Fm
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg]
  have h5 : hg.c * |v| ≤ hg.c * (1 + |v| ^ hg.l) := mul_le_mul_of_nonneg_left hvl hc.le
  have h6 : (2 * hg.c + C₀) * |v| ^ hg.l ≤ (2 * hg.c + C₀) * (|j| / ε) ^ hg.l :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith

/-! ## 3. Pointwise formulas and bounds for `G_j`, `G_m` -/

section Pointwise

variable {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ} {T ε : ℝ}

theorem Gj_eq (H : ℝ → ℝ → ℝ) (T : ℝ) (m₀ mT : ℝ → ℝ) (ε : ℝ) (z : SpaceTime) (a b : ℝ) :
    Gj H T m₀ mT ε z a b =
      -(Fj H z.2 (-a - partialT T (phi0 T m₀ mT) z)
        (max (b + partialX T (phi0 T m₀ mT) z) 0 + ε)) := by
  simp only [Gj, Ftj, projX, Prod.mk.eta]
  have e : max (b + partialX T (phi0 T m₀ mT) z) 0 - partialX T (phi0 T m₀ mT) z + ε +
      partialX T (phi0 T m₀ mT) z = max (b + partialX T (phi0 T m₀ mT) z) 0 + ε := by ring
  rw [e]

theorem Gm_eq (H : ℝ → ℝ → ℝ) (T : ℝ) (m₀ mT : ℝ → ℝ) (ε : ℝ) (z : SpaceTime) (a b : ℝ) :
    Gm H T m₀ mT ε z a b =
      Fm H z.2 (-a - partialT T (phi0 T m₀ mT) z)
        (max (b + partialX T (phi0 T m₀ mT) z) 0 + ε) := by
  simp only [Gm, Ftm, projX, Prod.mk.eta]
  have e : max (b + partialX T (phi0 T m₀ mT) z) 0 - partialX T (phi0 T m₀ mT) z + ε +
      partialX T (phi0 T m₀ mT) z = max (b + partialX T (phi0 T m₀ mT) z) 0 + ε := by ring
  rw [e]

theorem le_density (b p ε : ℝ) (hε : 0 ≤ ε) : ε ≤ max (b + p) 0 + ε :=
  le_add_of_nonneg_left (le_max_right _ _)

/-- `|F̃_j| ≤ c |(w_t + φ⁰_t)/(w_x + φ⁰_x + ε)|^{l-1} + c ≤ c (|w_t + φ⁰_t|/ε)^{l-1} + c`
(the pointwise step of Proposition 3.13, line 1097). -/
theorem abs_Gj_le (hg : HypothesisLGrowth H) (hε : 0 < ε) {z : SpaceTime}
    (hz : z.2 ∈ Icc (0 : ℝ) 1) (a b : ℝ) :
    |Gj H T m₀ mT ε z a b| ≤
      hg.c * (|a + partialT T (phi0 T m₀ mT) z| / ε) ^ (hg.l - 1) + hg.c := by
  rw [Gj_eq, abs_neg]
  have := abs_Fj_le hg hz hε (j := -a - partialT T (phi0 T m₀ mT) z)
    (le_density b (partialX T (phi0 T m₀ mT) z) ε hε.le)
  rwa [abs_neg_sub] at this

theorem abs_Gm_le (hH : HypothesisH H DpH) (hg : HypothesisLGrowth H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (m₀ mT : ℝ → ℝ) (ε : ℝ), 0 < ε → ∀ z : SpaceTime,
      z.2 ∈ Icc (0 : ℝ) 1 → ∀ a b : ℝ,
      |Gm H T m₀ mT ε z a b| ≤
        C * (|a + partialT T (phi0 T m₀ mT) z| / ε) ^ hg.l + C := by
  obtain ⟨C, hC, h⟩ := abs_Fm_le hH hg
  refine ⟨C, hC, fun T m₀ mT ε hε z hz a b => ?_⟩
  rw [Gm_eq]
  have := h z.2 hz ε hε (-a - partialT T (phi0 T m₀ mT) z)
    (max (b + partialX T (phi0 T m₀ mT) z) 0 + ε)
    (le_density b (partialX T (phi0 T m₀ mT) z) ε hε.le)
  rwa [abs_neg_sub] at this

end Pointwise

/-! ## 4. Continuity and measurability -/

section Measurability

variable {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ} {T ε : ℝ}

theorem aestronglyMeasurable_of_continuousOn {f : SpaceTime → ℝ}
    (hf : ContinuousOn f (closedRect T)) : AEStronglyMeasurable f (rectMeasure 0 T 0 1) := by
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hsub : openRect T ⊆ closedRect T := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  exact (hf.mono hsub).aestronglyMeasurable hopen

theorem memLp_of_continuousOn {f : SpaceTime → ℝ} (hf : ContinuousOn f (closedRect T))
    (p : ℝ≥0∞) : MemLp f p (rectMeasure 0 T 0 1) := by
  have hcomp : IsCompact (closedRect T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hf
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hsub : openRect T ⊆ closedRect T := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  refine (memLp_top_of_bound (aestronglyMeasurable_of_continuousOn hf) C ?_).mono_exponent le_top
  exact ae_restrict_of_forall_mem hopen fun z hz => hC z (hsub hz)

/-- `φ⁰_t` is continuous on `Ω̄`. -/
theorem continuousOn_partialT_phi0 (hT : 0 < T) (hdata : HypothesisData m₀ mT) :
    ContinuousOn (partialT T (phi0 T m₀ mT)) (closedRect T) :=
  (AnalysisBase.Domains.rect_continuousOn_partials hT (zero_lt_one : (0 : ℝ) < 1)
    ((contDiffOn_phi0 (T := T) hdata).of_le (by norm_num))).1

theorem continuousOn_density (hT : 0 < T) (hdata : HypothesisData m₀ mT) (b ε : ℝ) :
    ContinuousOn (fun z : SpaceTime => max (b + partialX T (phi0 T m₀ mT) z) 0 + ε)
      (closedRect T) :=
  by
  have h1 : ContinuousOn (fun z : SpaceTime => b + partialX T (phi0 T m₀ mT) z) (closedRect T) :=
    continuousOn_const.add (continuousOn_partialX_phi0 hT hdata)
  have h2 : ContinuousOn (fun z : SpaceTime => max (b + partialX T (phi0 T m₀ mT) z) 0)
      (closedRect T) := continuous_max.comp_continuousOn (h1.prodMk continuousOn_const)
  exact h2.add continuousOn_const

theorem continuousOn_Gj (hH : HypothesisH H DpH) (hT : 0 < T) (hdata : HypothesisData m₀ mT)
    (hε : 0 < ε) (a b : ℝ) :
    ContinuousOn (fun z => Gj H T m₀ mT ε z a b) (closedRect T) := by
  have hF := (contDiffOn_Fj hH).continuousOn
  have hmap : ContinuousOn (fun z : SpaceTime => (z.2, -a - partialT T (phi0 T m₀ mT) z,
      max (b + partialX T (phi0 T m₀ mT) z) 0 + ε)) (closedRect T) :=
    continuousOn_snd.prodMk ((continuousOn_const.sub (continuousOn_partialT_phi0 hT hdata)).prodMk
      (continuousOn_density hT hdata b ε))
  have hmaps : MapsTo (fun z : SpaceTime => (z.2, -a - partialT T (phi0 T m₀ mT) z,
      max (b + partialX T (phi0 T m₀ mT) z) 0 + ε)) (closedRect T)
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ))) :=
    fun z hz => ⟨hz.2, mem_univ _, lt_of_lt_of_le hε (le_density b _ ε hε.le)⟩
  have key := (hF.comp hmap hmaps).neg
  refine key.congr (fun z _ => ?_)
  exact Gj_eq H T m₀ mT ε z a b

theorem continuousOn_Gm (hH : HypothesisH H DpH) (hT : 0 < T) (hdata : HypothesisData m₀ mT)
    (hε : 0 < ε) (a b : ℝ) :
    ContinuousOn (fun z => Gm H T m₀ mT ε z a b) (closedRect T) := by
  have hF := (contDiffOn_Fm hH).continuousOn
  have hmap : ContinuousOn (fun z : SpaceTime => (z.2, -a - partialT T (phi0 T m₀ mT) z,
      max (b + partialX T (phi0 T m₀ mT) z) 0 + ε)) (closedRect T) :=
    continuousOn_snd.prodMk ((continuousOn_const.sub (continuousOn_partialT_phi0 hT hdata)).prodMk
      (continuousOn_density hT hdata b ε))
  have hmaps : MapsTo (fun z : SpaceTime => (z.2, -a - partialT T (phi0 T m₀ mT) z,
      max (b + partialX T (phi0 T m₀ mT) z) 0 + ε)) (closedRect T)
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ Ioi (0 : ℝ))) :=
    fun z hz => ⟨hz.2, mem_univ _, lt_of_lt_of_le hε (le_density b _ ε hε.le)⟩
  have key := hF.comp hmap hmaps
  refine key.congr (fun z _ => ?_)
  exact Gm_eq H T m₀ mT ε z a b

theorem continuous_Gj_v (hH : HypothesisH H DpH) (hε : 0 < ε) {z : SpaceTime}
    (hz : z.2 ∈ Icc (0 : ℝ) 1) :
    Continuous (fun v : ℝ × ℝ => Gj H T m₀ mT ε z v.1 v.2) := by
  simp only [Gj_eq]
  have hF := (contDiffOn_Fj hH).continuousOn
  have hc : Continuous (fun v : ℝ × ℝ => (z.2, -v.1 - partialT T (phi0 T m₀ mT) z,
      max (v.2 + partialX T (phi0 T m₀ mT) z) 0 + ε)) :=
    continuous_const.prodMk ((continuous_fst.neg.sub continuous_const).prodMk
      (((continuous_snd.add continuous_const).max continuous_const).add continuous_const))
  exact (hF.comp_continuous hc (fun v => ⟨hz, mem_univ _,
    lt_of_lt_of_le hε (le_density v.2 _ ε hε.le)⟩)).neg

theorem continuous_Gm_v (hH : HypothesisH H DpH) (hε : 0 < ε) {z : SpaceTime}
    (hz : z.2 ∈ Icc (0 : ℝ) 1) :
    Continuous (fun v : ℝ × ℝ => Gm H T m₀ mT ε z v.1 v.2) := by
  simp only [Gm_eq]
  have hF := (contDiffOn_Fm hH).continuousOn
  have hc : Continuous (fun v : ℝ × ℝ => (z.2, -v.1 - partialT T (phi0 T m₀ mT) z,
      max (v.2 + partialX T (phi0 T m₀ mT) z) 0 + ε)) :=
    continuous_const.prodMk ((continuous_fst.neg.sub continuous_const).prodMk
      (((continuous_snd.add continuous_const).max continuous_const).add continuous_const))
  exact hF.comp_continuous hc (fun v => ⟨hz, mem_univ _,
    lt_of_lt_of_le hε (le_density v.2 _ ε hε.le)⟩)

variable {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

/-- Measurability of `z ↦ F̃_j(z, w_t, w_x + ε)` (Proposition 3.13). -/
theorem aestronglyMeasurable_Gj (hH : HypothesisH H DpH) (hT : 0 < T)
    (hdata : HypothesisData m₀ mT) (hε : 0 < ε) (w : W hT (ENNReal.ofReal q)) :
    AEStronglyMeasurable (fun z => Gj H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z))
      (rectMeasure 0 T 0 1) := by
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hu : AEStronglyMeasurable (fun z => (Wt hT q w z, Wx hT q w z)) (rectMeasure 0 T 0 1) :=
    (Lp.aestronglyMeasurable _).prodMk (Lp.aestronglyMeasurable _)
  have hmeas : ∀ v : ℝ × ℝ,
      AEStronglyMeasurable (fun z => Gj H T m₀ mT ε z v.1 v.2) (rectMeasure 0 T 0 1) :=
    fun v => aestronglyMeasurable_of_continuousOn (continuousOn_Gj hH hT hdata hε v.1 v.2)
  have hcont : ∀ᵐ z ∂(rectMeasure 0 T 0 1),
      Continuous (fun v : ℝ × ℝ => Gj H T m₀ mT ε z v.1 v.2) :=
    ae_restrict_of_forall_mem hopen fun z hz =>
      continuous_Gj_v hH hε (Ioo_subset_Icc_self hz.2)
  have h := AnalysisBase.Lp.aestronglyMeasurable_nemytskii
    (H := fun z (v : ℝ × ℝ) => Gj H T m₀ mT ε z v.1 v.2) hmeas hcont hu
  exact h

/-- Measurability of `z ↦ F̃_m(z, w_t, w_x + ε)` (Proposition 3.13). -/
theorem aestronglyMeasurable_Gm (hH : HypothesisH H DpH) (hT : 0 < T)
    (hdata : HypothesisData m₀ mT) (hε : 0 < ε) (w : W hT (ENNReal.ofReal q)) :
    AEStronglyMeasurable (fun z => Gm H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z))
      (rectMeasure 0 T 0 1) := by
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hu : AEStronglyMeasurable (fun z => (Wt hT q w z, Wx hT q w z)) (rectMeasure 0 T 0 1) :=
    (Lp.aestronglyMeasurable _).prodMk (Lp.aestronglyMeasurable _)
  have hmeas : ∀ v : ℝ × ℝ,
      AEStronglyMeasurable (fun z => Gm H T m₀ mT ε z v.1 v.2) (rectMeasure 0 T 0 1) :=
    fun v => aestronglyMeasurable_of_continuousOn (continuousOn_Gm hH hT hdata hε v.1 v.2)
  have hcont : ∀ᵐ z ∂(rectMeasure 0 T 0 1),
      Continuous (fun v : ℝ × ℝ => Gm H T m₀ mT ε z v.1 v.2) :=
    ae_restrict_of_forall_mem hopen fun z hz =>
      continuous_Gm_v hH hε (Ioo_subset_Icc_self hz.2)
  have h := AnalysisBase.Lp.aestronglyMeasurable_nemytskii
    (H := fun z (v : ℝ × ℝ) => Gm H T m₀ mT ε z v.1 v.2) hmeas hcont hu
  exact h

end Measurability

/-! ## 5. Integrability: `F̃_j, F̃_m ∈ L^{q'}(Ω)` -/

theorem memLp_norm_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} {q p₀ s : ℝ} (hp₀ : 0 < p₀) (h : p₀ * s ≤ q)
    (hf : MemLp f (ENNReal.ofReal q) μ) :
    MemLp (fun z => ‖f z‖ ^ p₀) (ENNReal.ofReal s) μ := by
  have h1 := hf.norm_rpow_div (ENNReal.ofReal p₀)
  rw [ENNReal.toReal_ofReal hp₀.le] at h1
  refine h1.mono_exponent ?_
  rw [← ENNReal.ofReal_div_of_pos hp₀]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hp₀).mpr (by rw [mul_comm]; exact h))

theorem integrable_abs_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} {q p₀ : ℝ} (hp₀ : 0 < p₀) (hle : p₀ ≤ q)
    (hf : MemLp f (ENNReal.ofReal q) μ) : Integrable (fun z => |f z| ^ p₀) μ := by
  have := memLp_norm_rpow (s := 1) hp₀ (by rw [mul_one]; exact hle) hf
  rw [ENNReal.ofReal_one, memLp_one_iff_integrable] at this
  simpa [Real.norm_eq_abs] using this

section Integrability

variable {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ} {T ε : ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

theorem one_lt_of_growth (hg : HypothesisLGrowth H) (hq : hg.l + 1 ≤ q) : 1 < q := by
  linarith [hg.one_lt_l]

theorem two_le_of_growth (hg : HypothesisLGrowth H) (hq : hg.l + 1 ≤ q) : 2 ≤ q := by
  linarith [hg.one_lt_l]

/-- `w_t + φ⁰_t ∈ L^q(Ω)`. -/
theorem memLp_Wt_add (hT : 0 < T) (hdata : HypothesisData m₀ mT) (w : W hT (ENNReal.ofReal q)) :
    MemLp (fun z => Wt hT q w z + partialT T (phi0 T m₀ mT) z) (ENNReal.ofReal q)
      (rectMeasure 0 T 0 1) :=
  (Lp.memLp (RectW1p0.derivFstMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w)).add
    (memLp_of_continuousOn (continuousOn_partialT_phi0 hT hdata) _)

/-- **`F̃_j(·, w_t, w_x + ε) ∈ L^{q'}(Ω)`** (Proposition 3.13, line 1096 ff.: `(l-1) q' ≤ q`
since `q ≥ l + 1`). -/
theorem memLp_Gj (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) (hε : 0 < ε)
    (w : W hT (ENNReal.ofReal q)) :
    MemLp (fun z => Gj H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z))
      (ENNReal.ofReal (Real.conjExponent q)) (rectMeasure 0 T 0 1) := by
  have hq1 := one_lt_of_growth hg hq
  have hl := hg.one_lt_l
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hD := memLp_norm_rpow (p₀ := hg.l - 1) (s := Real.conjExponent q) (by linarith)
    (mul_conj_le hq1 (by linarith) (by linarith)) (memLp_Wt_add hT hdata w)
  have hD2 := (hD.const_mul (hg.c / ε ^ (hg.l - 1))).add (memLp_const hg.c)
  refine hD2.mono' (aestronglyMeasurable_Gj hH hT hdata hε w) ?_
  filter_upwards [ae_restrict_mem hopen] with z hz
  have h := abs_Gj_le (T := T) (m₀ := m₀) (mT := mT) hg hε (z := z)
    (Ioo_subset_Icc_self hz.2) (Wt hT q w z) (Wx hT q w z)
  rw [Real.norm_eq_abs]
  refine h.trans (le_of_eq ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [Real.div_rpow (abs_nonneg _) hε.le]
  ring

/-- **`F̃_m(·, w_t, w_x + ε) ∈ L^{q'}(Ω)`** (Proposition 3.13, line 1105 ff.: `l q' ≤ q`
since `q ≥ l + 1`). -/
theorem memLp_Gm (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) (hε : 0 < ε)
    (w : W hT (ENNReal.ofReal q)) :
    MemLp (fun z => Gm H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z))
      (ENNReal.ofReal (Real.conjExponent q)) (rectMeasure 0 T 0 1) := by
  have hq1 := one_lt_of_growth hg hq
  have hl := hg.one_lt_l
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  obtain ⟨C, hC, hGm⟩ := abs_Gm_le hH hg
  have hD := memLp_norm_rpow (p₀ := hg.l) (s := Real.conjExponent q) (by linarith)
    (mul_conj_le hq1 (by linarith) (by linarith)) (memLp_Wt_add hT hdata w)
  have hD2 := (hD.const_mul (C / ε ^ hg.l)).add (memLp_const C)
  refine hD2.mono' (aestronglyMeasurable_Gm hH hT hdata hε w) ?_
  filter_upwards [ae_restrict_mem hopen] with z hz
  have h := hGm T m₀ mT ε hε z (Ioo_subset_Icc_self hz.2) (Wt hT q w z) (Wx hT q w z)
  rw [Real.norm_eq_abs]
  refine h.trans (le_of_eq ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [Real.div_rpow (abs_nonneg _) hε.le]
  ring

/-- `w + φ⁰ ∈ L^{q'}(Ω)` (the ranking part; `q' ≤ q` as `q ≥ 2`). -/
theorem memLp_rank (hdata : HypothesisData m₀ mT) (hg : HypothesisLGrowth H) (hT : 0 < T)
    (hq : hg.l + 1 ≤ q) (w : W hT (ENNReal.ofReal q)) :
    MemLp (fun z => Wv hT q w z + phi0 T m₀ mT z) (ENNReal.ofReal (Real.conjExponent q))
      (rectMeasure 0 T 0 1) := by
  have h : MemLp (fun z => Wv hT q w z + phi0 T m₀ mT z) (ENNReal.ofReal q)
      (rectMeasure 0 T 0 1) :=
    (Lp.memLp (RectW1p0.valueMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w)).add
      (memLp_of_continuousOn ((contDiffOn_phi0 (T := T) hdata).continuousOn) _)
  exact h.mono_exponent (ENNReal.ofReal_le_ofReal (conj_le_self (two_le_of_growth hg hq)))

/-- Hölder: `F̃_j ζ_t` is integrable for every `ζ ∈ W`. -/
theorem integrable_Gj_mul (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) (hε : 0 < ε)
    (w ζ : W hT (ENNReal.ofReal q)) :
    Integrable (fun z => Gj H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z) * Wt hT q ζ z)
      (rectMeasure 0 T 0 1) := by
  have hpq := Real.HolderConjugate.conjExponent (one_lt_of_growth hg hq)
  haveI : ENNReal.HolderConjugate (ENNReal.ofReal (Real.conjExponent q)) (ENNReal.ofReal q) :=
    hpq.symm.ennrealOfReal
  exact (memLp_Gj hH hdata hg hT hq hε w).integrable_mul
    (Lp.memLp (RectW1p0.derivFstMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) ζ))

/-- Hölder: `F̃_m ζ_x` is integrable for every `ζ ∈ W`. -/
theorem integrable_Gm_mul (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) (hε : 0 < ε)
    (w ζ : W hT (ENNReal.ofReal q)) :
    Integrable (fun z => Gm H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z) * Wx hT q ζ z)
      (rectMeasure 0 T 0 1) := by
  have hpq := Real.HolderConjugate.conjExponent (one_lt_of_growth hg hq)
  haveI : ENNReal.HolderConjugate (ENNReal.ofReal (Real.conjExponent q)) (ENNReal.ofReal q) :=
    hpq.symm.ennrealOfReal
  exact (memLp_Gm hH hdata hg hT hq hε w).integrable_mul
    (Lp.memLp (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) ζ))

/-- Hölder: `(w + φ⁰) ζ_x` is integrable for every `ζ ∈ W`. -/
theorem integrable_rank_mul (hdata : HypothesisData m₀ mT) (hg : HypothesisLGrowth H)
    (hT : 0 < T) (hq : hg.l + 1 ≤ q) (w ζ : W hT (ENNReal.ofReal q)) :
    Integrable (fun z => (Wv hT q w z + phi0 T m₀ mT z) * Wx hT q ζ z) (rectMeasure 0 T 0 1) := by
  have hpq := Real.HolderConjugate.conjExponent (one_lt_of_growth hg hq)
  haveI : ENNReal.HolderConjugate (ENNReal.ofReal (Real.conjExponent q)) (ENNReal.ofReal q) :=
    hpq.symm.ennrealOfReal
  exact (memLp_rank hdata hg hT hq w).integrable_mul
    (Lp.memLp (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) ζ))

end Integrability

/-! ## 6. Young's inequality: the bounds `bound tilde{F}_j`, `bound tilde{F}_m` -/

/-- Young's inequality step of Proposition 3.13 (line 1089): if `|G|^{q'} ≤ B₁ |f|^{p₁} + B₂`
almost everywhere, then `|∫ G ζ| ≤ (B₁/q') ∫ |f|^{p₁} + (1/q) ∫ |ζ|^q + (B₂/q') μ(Ω)`. -/
theorem abs_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {q : ℝ} (hq : 1 < q) {G ζ f : α → ℝ} {p₁ B₁ B₂ : ℝ}
    (hGζ : Integrable (fun z => G z * ζ z) μ) (hf : Integrable (fun z => |f z| ^ p₁) μ)
    (hζ : Integrable (fun z => |ζ z| ^ q) μ)
    (hG : ∀ᵐ z ∂μ, |G z| ^ Real.conjExponent q ≤ B₁ * |f z| ^ p₁ + B₂) :
    |∫ z, G z * ζ z ∂μ| ≤ (B₁ / Real.conjExponent q) * ∫ z, |f z| ^ p₁ ∂μ +
      (1 / q) * ∫ z, |ζ z| ^ q ∂μ + B₂ / Real.conjExponent q * μ.real Set.univ := by
  have hpq : (Real.conjExponent q).HolderConjugate q :=
    (Real.HolderConjugate.conjExponent hq).symm
  have hq'pos : 0 < Real.conjExponent q := hpq.pos
  have hqpos : 0 < q := by linarith
  set q' := Real.conjExponent q with hq'
  let R : α → ℝ := fun z => B₁ / q' * |f z| ^ p₁ + 1 / q * |ζ z| ^ q + B₂ / q'
  have hR1 : Integrable (fun z => B₁ / q' * |f z| ^ p₁ + 1 / q * |ζ z| ^ q) μ :=
    (hf.const_mul _).add (hζ.const_mul _)
  have hR : Integrable R μ := hR1.add (integrable_const _)
  have hpt : ∀ᵐ z ∂μ, |G z * ζ z| ≤ R z := by
    filter_upwards [hG] with z hz
    have hy := Real.young_inequality_of_nonneg (abs_nonneg (G z)) (abs_nonneg (ζ z)) hpq
    rw [abs_mul]
    have h1 : |G z| ^ q' / q' ≤ (B₁ * |f z| ^ p₁ + B₂) / q' :=
      div_le_div_of_nonneg_right hz hq'pos.le
    have e : (B₁ * |f z| ^ p₁ + B₂) / q' = B₁ / q' * |f z| ^ p₁ + B₂ / q' := by ring
    have e2 : |ζ z| ^ q / q = 1 / q * |ζ z| ^ q := by ring
    simp only [R]
    linarith
  calc |∫ z, G z * ζ z ∂μ| ≤ ∫ z, |G z * ζ z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z, R z ∂μ := integral_mono_ae hGζ.abs hR hpt
    _ = _ := by
      simp only [R]
      rw [integral_add hR1 (integrable_const _), integral_add (hf.const_mul _) (hζ.const_mul _),
        integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
      ring

section Bounds

variable {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ} {T ε : ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

/-- **The bound `bound tilde{F}_j`** (Proposition 3.13, line 1099): there are constants `C₁ = C(ε)`
and `C₂` such that, for all `w, ζ ∈ W`,
`|∫ F̃_j ζ_t| ≤ C₁ ∫ |w_t + φ⁰_t|^{(l-1) q/(q-1)} + (1/q) ∫ |ζ_t|^q + C₂`. -/
theorem bound_Ftj (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) (hε : 0 < ε) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ w ζ : W hT (ENNReal.ofReal q),
      |∫ z, Gj H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z) * Wt hT q ζ z
          ∂(rectMeasure 0 T 0 1)| ≤
        C₁ * ∫ z, |Wt hT q w z + partialT T (phi0 T m₀ mT) z| ^ ((hg.l - 1) * (q / (q - 1)))
            ∂(rectMeasure 0 T 0 1) +
          (1 / q) * ∫ z, |Wt hT q ζ z| ^ q ∂(rectMeasure 0 T 0 1) + C₂ := by
  have hq1 := one_lt_of_growth hg hq
  have hl := hg.one_lt_l
  have hc := hg.c_pos
  have hq'pos : 0 < Real.conjExponent q := (Real.HolderConjugate.conjExponent hq1).symm.pos
  set A : ℝ := hg.c / ε ^ (hg.l - 1) with hA
  have hA0 : 0 ≤ A := by positivity
  set q' := Real.conjExponent q with hq'
  refine ⟨2 ^ q' * A ^ q' / q', 2 ^ q' * hg.c ^ q' / q' * (rectMeasure 0 T 0 1).real Set.univ,
    by positivity, by positivity, fun w ζ => ?_⟩
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hp₁ : 0 < (hg.l - 1) * q' := mul_pos (by linarith) hq'pos
  have hf := integrable_abs_rpow hp₁ (mul_conj_le hq1 (by linarith) (by linarith))
    (memLp_Wt_add hT hdata w)
  have hζ := integrable_abs_rpow (p₀ := q) (by linarith) le_rfl
    (Lp.memLp (RectW1p0.derivFstMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) ζ))
  have := abs_integral_mul_le (μ := rectMeasure 0 T 0 1) hq1
    (G := fun z => Gj H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z)) (ζ := Wt hT q ζ)
    (f := fun z => Wt hT q w z + partialT T (phi0 T m₀ mT) z) (p₁ := (hg.l - 1) * q')
    (B₁ := 2 ^ q' * A ^ q') (B₂ := 2 ^ q' * hg.c ^ q')
    (integrable_Gj_mul hH hdata hg hT hq hε w ζ) hf hζ ?_
  · exact this
  · filter_upwards [ae_restrict_mem hopen] with z hz
    have h := abs_Gj_le (T := T) (m₀ := m₀) (mT := mT) hg hε (z := z)
      (Ioo_subset_Icc_self hz.2) (Wt hT q w z) (Wx hT q w z)
    have h' : |Gj H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z)| ≤
        A * |Wt hT q w z + partialT T (phi0 T m₀ mT) z| ^ (hg.l - 1) + hg.c := by
      refine h.trans (le_of_eq ?_)
      rw [Real.div_rpow (abs_nonneg _) hε.le, hA]
      ring
    exact rpow_bound hA0 hc.le (abs_nonneg _) hq'pos.le h'

/-- **The bound `bound tilde{F}_m`** (Proposition 3.13, line 1116): there are constants `C₁ = C(ε)`
and `C₂` such that, for all `w, ζ ∈ W`,
`|∫ F̃_m ζ_x| ≤ C₁ ∫ |w_t + φ⁰_t|^{l q/(q-1)} + (1/q) ∫ |ζ_x|^q + C₂`. -/
theorem bound_Ftm (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) (hε : 0 < ε) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ w ζ : W hT (ENNReal.ofReal q),
      |∫ z, Gm H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z) * Wx hT q ζ z
          ∂(rectMeasure 0 T 0 1)| ≤
        C₁ * ∫ z, |Wt hT q w z + partialT T (phi0 T m₀ mT) z| ^ (hg.l * (q / (q - 1)))
            ∂(rectMeasure 0 T 0 1) +
          (1 / q) * ∫ z, |Wx hT q ζ z| ^ q ∂(rectMeasure 0 T 0 1) + C₂ := by
  have hq1 := one_lt_of_growth hg hq
  have hl := hg.one_lt_l
  have hq'pos : 0 < Real.conjExponent q := (Real.HolderConjugate.conjExponent hq1).symm.pos
  obtain ⟨C, hC, hGm⟩ := abs_Gm_le hH hg
  set A : ℝ := C / ε ^ hg.l with hA
  have hA0 : 0 ≤ A := by positivity
  set q' := Real.conjExponent q with hq'
  refine ⟨2 ^ q' * A ^ q' / q', 2 ^ q' * C ^ q' / q' * (rectMeasure 0 T 0 1).real Set.univ,
    by positivity, by positivity, fun w ζ => ?_⟩
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hp₁ : 0 < hg.l * q' := mul_pos (by linarith) hq'pos
  have hf := integrable_abs_rpow hp₁ (mul_conj_le hq1 (by linarith) (by linarith))
    (memLp_Wt_add hT hdata w)
  have hζ := integrable_abs_rpow (p₀ := q) (by linarith) le_rfl
    (Lp.memLp (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) ζ))
  have := abs_integral_mul_le (μ := rectMeasure 0 T 0 1) hq1
    (G := fun z => Gm H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z)) (ζ := Wx hT q ζ)
    (f := fun z => Wt hT q w z + partialT T (phi0 T m₀ mT) z) (p₁ := hg.l * q')
    (B₁ := 2 ^ q' * A ^ q') (B₂ := 2 ^ q' * C ^ q')
    (integrable_Gm_mul hH hdata hg hT hq hε w ζ) hf hζ ?_
  · exact this
  · filter_upwards [ae_restrict_mem hopen] with z hz
    have h := hGm T m₀ mT ε hε z (Ioo_subset_Icc_self hz.2) (Wt hT q w z) (Wx hT q w z)
    have h' : |Gm H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z)| ≤
        A * |Wt hT q w z + partialT T (phi0 T m₀ mT) z| ^ hg.l + C := by
      refine h.trans (le_of_eq ?_)
      rw [Real.div_rpow (abs_nonneg _) hε.le, hA]
      ring
    exact rpow_bound hA0 hC.le (abs_nonneg _) hq'pos.le h'

/-! ## 7. Proposition 3.13: `A_ε w` is a bounded linear functional on `W` -/

/-- **Proposition 3.13** (`p and l`, lines 1080-1117). Under Assumptions 1-3 and `l + 1 ≤ q`,
for every `w ∈ W` the functional `regOperator ... w : StrongDual ℝ W` is the bounded linear
functional
`ζ ↦ ∫ F̃_j ζ_t + ∫ F̃_m ζ_x + ∫ (w + φ⁰) ζ_x + ε ⟨R w, ζ⟩`
of `reg. operator` (line 1041), each of the three integrals being absolutely convergent
(`integrable_Gj_mul`, `integrable_Gm_mul`, `integrable_rank_mul`), and the last term is `ε` times
the library's regularizer (`RectW1p0.regularizer_apply`: `∫ |w|^{q-2} w ζ + |w_t|^{q-2} w_t ζ_t +
|w_x|^{q-2} w_x ζ_x`). -/
theorem regOperator_apply (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) (hε : 0 < ε)
    (w ζ : W hT (ENNReal.ofReal q)) :
    regOperator H hT m₀ mT (one_lt_of_growth hg hq) ε w ζ =
      (∫ z, Gj H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z) * Wt hT q ζ z
          ∂(rectMeasure 0 T 0 1)) +
        (∫ z, Gm H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z) * Wx hT q ζ z
          ∂(rectMeasure 0 T 0 1)) +
        (∫ z, (Wv hT q w z + phi0 T m₀ mT z) * Wx hT q ζ z ∂(rectMeasure 0 T 0 1)) +
        ε * RectW1p0.regularizer (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1))
          (one_lt_of_growth hg hq) w ζ := by
  have hq1 := one_lt_of_growth hg hq
  have h1 := lpDualOr_of_memLp (rectMeasure 0 T 0 1) hq1 (memLp_Gj hH hdata hg hT hq hε w)
    (RectW1p0.derivFstMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) ζ)
  have h2 := lpDualOr_of_memLp (rectMeasure 0 T 0 1) hq1 (memLp_Gm hH hdata hg hT hq hε w)
    (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) ζ)
  have h3 := lpDualOr_of_memLp (rectMeasure 0 T 0 1) hq1 (memLp_rank hdata hg hT hq w)
    (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) ζ)
  simp only [regOperator, perspPart, rankPart, regPart, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [h1, h2, h3]

/-- On `M₀⁺` the projection `projX` is the identity almost everywhere, so `G_j`, `G_m` are the
paper's `F̃_j(t,x,w_t,w_x+ε)`, `F̃_m(t,x,w_t,w_x+ε)`. -/
theorem Gj_ae_eq_Ftj (hT : 0 < T) {w : W hT (ENNReal.ofReal q)} (H : ℝ → ℝ → ℝ)
    (hw : w ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT) :
    (fun z => Gj H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z)) =ᵐ[rectMeasure 0 T 0 1]
      fun z => Ftj H T m₀ mT z.1 z.2 (Wt hT q w z) (Wx hT q w z + ε) := by
  filter_upwards [hw] with z hz
  have e : projX T m₀ mT z (Wx hT q w z) = Wx hT q w z := by
    simp only [projX]
    rw [max_eq_left hz]
    ring
  simp only [Gj, e]

/-- See `Gj_ae_eq_Ftj`. -/
theorem Gm_ae_eq_Ftm (hT : 0 < T) {w : W hT (ENNReal.ofReal q)} (H : ℝ → ℝ → ℝ)
    (hw : w ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT) :
    (fun z => Gm H T m₀ mT ε z (Wt hT q w z) (Wx hT q w z)) =ᵐ[rectMeasure 0 T 0 1]
      fun z => Ftm H T m₀ mT z.1 z.2 (Wt hT q w z) (Wx hT q w z + ε) := by
  filter_upwards [hw] with z hz
  have e : projX T m₀ mT z (Wx hT q w z) = Wx hT q w z := by
    simp only [projX]
    rw [max_eq_left hz]
    ring
  simp only [Gm, e]

/-- **The paper's formula for `w ∈ M₀⁺`** (`reg. operator`, line 1041): for `w ∈ M₀⁺` and
`ζ ∈ W`, `⟨A_ε w, ζ⟩ = ∫ F̃_j(t,x,w_t,w_x+ε) ζ_t + F̃_m(t,x,w_t,w_x+ε) ζ_x + (w + φ⁰) ζ_x
+ ε (|w|^{q-2} w ζ + |Dw|^{q-2} Dw · Dζ)`. -/
theorem regOperator_apply_of_mem (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) (hε : 0 < ε)
    {w : W hT (ENNReal.ofReal q)} (hw : w ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT)
    (ζ : W hT (ENNReal.ofReal q)) :
    regOperator H hT m₀ mT (one_lt_of_growth hg hq) ε w ζ =
      (∫ z, Ftj H T m₀ mT z.1 z.2 (Wt hT q w z) (Wx hT q w z + ε) * Wt hT q ζ z
          ∂(rectMeasure 0 T 0 1)) +
        (∫ z, Ftm H T m₀ mT z.1 z.2 (Wt hT q w z) (Wx hT q w z + ε) * Wx hT q ζ z
          ∂(rectMeasure 0 T 0 1)) +
        (∫ z, (Wv hT q w z + phi0 T m₀ mT z) * Wx hT q ζ z ∂(rectMeasure 0 T 0 1)) +
        ε * RectW1p0.regularizer (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1))
          (one_lt_of_growth hg hq) w ζ := by
  rw [regOperator_apply hH hdata hg hT hq hε]
  have e1 := Gj_ae_eq_Ftj (ε := ε) (m₀ := m₀) (mT := mT) (q := q) hT H hw
  have e2 := Gm_ae_eq_Ftm (ε := ε) (m₀ := m₀) (mT := mT) (q := q) hT H hw
  congr 3
  · exact integral_congr_ae (by filter_upwards [e1] with z hz; simp only [hz])
  · exact integral_congr_ae (by filter_upwards [e2] with z hz; simp only [hz])

end Bounds

end RankingMFPChallenge.Existence
end
