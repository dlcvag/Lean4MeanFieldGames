/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.RectangleCalculus

/-!
# Poincaré lemma on a closed rectangle

This module proves the Poincaré lemma on a non-degenerate closed rectangle
`Icc a b ×ˢ Icc c d` in `ℝ × ℝ` (`a < b`, `c < d`), as used in the second half of Lemma 2.4
(`Linking Lemma`, display `potential function`, lines 572–586) of Almadeh, Bakaryan, Gomes, and
Üçer, *Ranking Mean-Field Planning Games* (`almadehRankingMeanFieldPlanning2026`,
`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`).

Given a `C¹` vector field `(P, Q)` on `R = [a, b] × [c, d]` satisfying the compatibility condition
`P_t = Q_x` on the open interior `Ω = (a, b) × (c, d)`, we build the explicit potential
`φ (t, x) = (∫ y in c..x, P (t, y)) + ∫ s in a..t, Q (s, c)` and prove:

1. `rect_potential_c1_and_partials`: `φ` is `C¹` on `R`, vanishes at `(a, c)`, has explicit
   `IntervalIntegrable` witnesses for both integrals at every point of `R`, and satisfies
   `φ_x = P` and `φ_t = Q` on all of `R`.
2. `rect_potential_contDiffOn_two`: `φ` is `C²` on `R`, obtained directly from
   `rect_contDiffOn_two_of_partials`.
3. `rect_potential_unique_up_to_const`: any two `C¹` functions on `R` whose partial derivatives
   agree on `Ω` differ by a constant on `R`, equal to their difference at `(a, c)`.
4. `rect_poincare_lemma`: existence and uniqueness (up to the value at `(a, c)`) of a `C²`
   potential on `R` with `(φ_x, φ_t) = (P, Q)` on `R` and `φ (a, c) = 0`.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace AnalysisBase.Domains

private theorem rect_compat_on_closed {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {P Q : ℝ × ℝ → ℝ}
    (hP : ContDiffOn ℝ 1 P (Icc a b ×ˢ Icc c d))
    (hQ : ContDiffOn ℝ 1 Q (Icc a b ×ˢ Icc c d))
    (hcompat : ∀ z ∈ Ioo a b ×ˢ Ioo c d,
      fderivWithin ℝ P (Icc a b ×ˢ Icc c d) z (1, 0) =
        fderivWithin ℝ Q (Icc a b ×ˢ Icc c d) z (0, 1)) :
    EqOn (fun z => fderivWithin ℝ P (Icc a b ×ˢ Icc c d) z (1, 0))
      (fun z => fderivWithin ℝ Q (Icc a b ×ˢ Icc c d) z (0, 1))
      (Icc a b ×ˢ Icc c d) := by
  have hPt_cont := (rect_continuousOn_partials hab hcd hP).1
  have hQx_cont := (rect_continuousOn_partials hab hcd hQ).2
  have hsub : Ioo a b ×ˢ Ioo c d ⊆ Icc a b ×ˢ Icc c d :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hcl : Icc a b ×ˢ Icc c d ⊆ closure (Ioo a b ×ˢ Ioo c d) := by
    rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hcd.ne]
  exact Set.EqOn.of_subset_closure hcompat hPt_cont hQx_cont hsub hcl

/-- **Explicit potential of a compatible `C¹` field on a closed rectangle**
(`almadehRankingMeanFieldPlanning2026`, Lemma 2.4, `Linking Lemma`, `potential function`,
lines 574–585). Let `a < b` and `c < d`, and let `P, Q : ℝ × ℝ → ℝ` be `C¹` on the closed
rectangle `R = [a, b] × [c, d]` with `P_t = Q_x` on the open rectangle `(a, b) × (c, d)`. Then
`φ (t, x) = (∫ y in c..x, P (t, y)) + ∫ s in a..t, Q (s, c)` is `C¹` on `R`, satisfies
`φ (a, c) = 0`, has interval-integrable integrands at every `(t, x) ∈ R`, and satisfies
`φ_x = P` and `φ_t = Q` on all of `R`.

Where the paper invokes the Poincaré lemma on the simply connected rectangle `Ω = (0, T) × (0, 1)`
for the divergence-free field `(m, -m D_p H(x, u_x))`, here `P = m` and `Q = m D_p H(x, u_x)` so
that `div (P, -Q) = P_t - Q_x = 0` is equivalent to `P_t = Q_x`, and the explicit integral formula
produces the potential on an arbitrary non-degenerate closed rectangle `[a, b] × [c, d]` with
boundary regularity included. -/
theorem rect_potential_c1_and_partials {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {P Q : ℝ × ℝ → ℝ}
    (hP : ContDiffOn ℝ 1 P (Icc a b ×ˢ Icc c d))
    (hQ : ContDiffOn ℝ 1 Q (Icc a b ×ˢ Icc c d))
    (hcompat : ∀ z ∈ Ioo a b ×ˢ Ioo c d,
      fderivWithin ℝ P (Icc a b ×ˢ Icc c d) z (1, 0) =
        fderivWithin ℝ Q (Icc a b ×ˢ Icc c d) z (0, 1)) :
    ContDiffOn ℝ 1
        (fun z : ℝ × ℝ => (∫ y in c..z.2, P (z.1, y)) + ∫ s in a..z.1, Q (s, c))
        (Icc a b ×ˢ Icc c d) ∧
      ((∫ y in c..c, P (a, y)) + ∫ s in a..a, Q (s, c)) = 0 ∧
      (∀ z ∈ Icc a b ×ˢ Icc c d,
        IntervalIntegrable (fun y => P (z.1, y)) volume c z.2 ∧
        IntervalIntegrable (fun s => Q (s, c)) volume a z.1 ∧
        fderivWithin ℝ
          (fun w : ℝ × ℝ => (∫ y in c..w.2, P (w.1, y)) + ∫ s in a..w.1, Q (s, c))
          (Icc a b ×ˢ Icc c d) z (0, 1) = P z ∧
        fderivWithin ℝ
          (fun w : ℝ × ℝ => (∫ y in c..w.2, P (w.1, y)) + ∫ s in a..w.1, Q (s, c))
          (Icc a b ×ˢ Icc c d) z (1, 0) = Q z) := by
  let R := Icc a b ×ˢ Icc c d
  let Φ₁ : ℝ × ℝ → ℝ := fun z => ∫ y in c..z.2, P (z.1, y)
  let Q₀ : ℝ × ℝ → ℝ := fun z => Q (z.1, c)
  let Φ₂ : ℝ × ℝ → ℝ := fun z => ∫ s in a..z.1, Q₀ (s, z.2)
  have hU : UniqueDiffOn ℝ R := rect_uniqueDiffOn hab hcd
  have hc_mem : c ∈ Icc c d := left_mem_Icc.mpr hcd.le
  have hcompat_R := rect_compat_on_closed hab hcd hP hQ hcompat
  obtain ⟨hΦ₁_c1, hΦ₁_parts⟩ := rect_c1_integral_snd hab hcd hP
  have hQ₀_c1 : ContDiffOn ℝ 1 Q₀ R := by
    have hproj : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => (z.1, c)) R :=
      (contDiff_fst.prodMk contDiff_const).contDiffOn
    exact hQ.comp hproj fun z hz => ⟨hz.1, hc_mem⟩
  obtain ⟨hΦ₂_c1, hΦ₂_parts⟩ := rect_c1_integral_fst hab hcd hQ₀_c1
  have hφ_c1 : ContDiffOn ℝ 1 (fun z => Φ₁ z + Φ₂ z) R := hΦ₁_c1.add hΦ₂_c1
  have hcorner : ((∫ y in c..c, P (a, y)) + ∫ s in a..a, Q (s, c)) = 0 := by
    simp
  refine ⟨hφ_c1, hcorner, fun z hz => ?_⟩
  obtain ⟨hP_int, -, hΦ₁_x, hΦ₁_t⟩ := hΦ₁_parts z hz
  obtain ⟨hQ_int, -, hΦ₂_t, hΦ₂_x⟩ := hΦ₂_parts z hz
  have hd₁ : DifferentiableWithinAt ℝ Φ₁ R z :=
    (hΦ₁_c1.differentiableOn one_ne_zero) z hz
  have hd₂ : DifferentiableWithinAt ℝ Φ₂ R z :=
    (hΦ₂_c1.differentiableOn one_ne_zero) z hz
  have hfd_add : fderivWithin ℝ (fun w => Φ₁ w + Φ₂ w) R z =
      fderivWithin ℝ Φ₁ R z + fderivWithin ℝ Φ₂ R z :=
    fderivWithin_add (hU z hz) hd₁ hd₂
  have hΦ₂_x_zero : fderivWithin ℝ Φ₂ R z (0, 1) = 0 := by
    rw [hΦ₂_x]
    have hzero : EqOn (fun s => fderivWithin ℝ Q₀ R (s, z.2) (0, 1)) (fun _ => 0) (uIcc a z.1) := by
      intro s hs
      have hs_ab : s ∈ Icc a b := uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hz.1 hs
      have hslice := (rect_hasDerivWithinAt_slices hab hcd hQ₀_c1 hs_ab hz.2).2.2.2
      have hconst : derivWithin (fun y => Q₀ (s, y)) (Icc c d) z.2 = 0 :=
        (hasDerivWithinAt_const z.2 (Icc c d) (Q (s, c))).derivWithin
          (uniqueDiffOn_Icc hcd z.2 hz.2)
      exact hslice.symm.trans hconst
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  have hφ_x : fderivWithin ℝ (fun w => Φ₁ w + Φ₂ w) R z (0, 1) = P z := by
    rw [hfd_add, add_apply, hΦ₁_x, hΦ₂_x_zero, add_zero]
  have hφ_t : fderivWithin ℝ (fun w => Φ₁ w + Φ₂ w) R z (1, 0) = Q z := by
    rw [hfd_add, add_apply, hΦ₁_t, hΦ₂_t]
    have hcongr : EqOn (fun y => fderivWithin ℝ P R (z.1, y) (1, 0))
        (fun y => fderivWithin ℝ Q R (z.1, y) (0, 1)) (uIcc c z.2) := by
      intro y hy
      have hy_cd : y ∈ Icc c d := uIcc_subset_Icc hc_mem hz.2 hy
      exact hcompat_R ⟨hz.1, hy_cd⟩
    rw [intervalIntegral.integral_congr hcongr]
    have hftc := (rect_ftc_slice_snd hab hcd hQ hz.1 hc_mem hz.2).2
    rw [← hftc]
    change Q (z.1, z.2) - Q (z.1, c) + Q (z.1, c) = Q z
    ring
  exact ⟨hP_int, hQ_int, hφ_x, hφ_t⟩

/-- **`C²` regularity of the explicit rectangle potential**
(`almadehRankingMeanFieldPlanning2026`, Lemma 2.4, `Linking Lemma`, `potential function`,
lines 578–586). Under the hypotheses of `rect_potential_c1_and_partials`, the explicit potential
`φ (t, x) = (∫ y in c..x, P (t, y)) + ∫ s in a..t, Q (s, c)` is `C²` on the closed rectangle
`[a, b] × [c, d]`, since `φ` is `C¹` and its two within-rectangle partial derivatives `Q` and `P`
are `C¹` on `[a, b] × [c, d]` (`rect_contDiffOn_two_of_partials`). -/
theorem rect_potential_contDiffOn_two {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {P Q : ℝ × ℝ → ℝ}
    (hP : ContDiffOn ℝ 1 P (Icc a b ×ˢ Icc c d))
    (hQ : ContDiffOn ℝ 1 Q (Icc a b ×ˢ Icc c d))
    (hcompat : ∀ z ∈ Ioo a b ×ˢ Ioo c d,
      fderivWithin ℝ P (Icc a b ×ˢ Icc c d) z (1, 0) =
        fderivWithin ℝ Q (Icc a b ×ˢ Icc c d) z (0, 1)) :
    ContDiffOn ℝ 2
      (fun z : ℝ × ℝ => (∫ y in c..z.2, P (z.1, y)) + ∫ s in a..z.1, Q (s, c))
      (Icc a b ×ˢ Icc c d) := by
  obtain ⟨hφ_c1, -, hparts⟩ := rect_potential_c1_and_partials hab hcd hP hQ hcompat
  refine rect_contDiffOn_two_of_partials hab hcd hφ_c1 ?_ ?_
  · exact hQ.congr fun z hz => (hparts z hz).2.2.2
  · exact hP.congr fun z hz => (hparts z hz).2.2.1

/-- **Uniqueness up to a constant of a potential on a closed rectangle**
(`almadehRankingMeanFieldPlanning2026`, Lemma 2.4, `Linking Lemma`, `potential function`,
lines 578–585). If `φ₁` and `φ₂` are `C¹` on the closed rectangle `R = [a, b] × [c, d]`
(`a < b`, `c < d`) and have the same within-rectangle partial derivatives on the open rectangle
`(a, b) × (c, d)`, then `φ₁` and `φ₂` differ by a constant on all of `R`, specifically
`φ₁ z - φ₂ z = φ₁ (a, c) - φ₂ (a, c)` for every `z ∈ R`. Proved directly from
`rect_is_const_of_partials_eq_zero` applied to `φ₁ - φ₂`. -/
theorem rect_potential_unique_up_to_const {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {φ₁ φ₂ : ℝ × ℝ → ℝ}
    (hφ₁ : ContDiffOn ℝ 1 φ₁ (Icc a b ×ˢ Icc c d))
    (hφ₂ : ContDiffOn ℝ 1 φ₂ (Icc a b ×ˢ Icc c d))
    (ht : ∀ z ∈ Ioo a b ×ˢ Ioo c d,
      fderivWithin ℝ φ₁ (Icc a b ×ˢ Icc c d) z (1, 0) =
        fderivWithin ℝ φ₂ (Icc a b ×ˢ Icc c d) z (1, 0))
    (hx : ∀ z ∈ Ioo a b ×ˢ Ioo c d,
      fderivWithin ℝ φ₁ (Icc a b ×ˢ Icc c d) z (0, 1) =
        fderivWithin ℝ φ₂ (Icc a b ×ˢ Icc c d) z (0, 1)) :
    (∃ C : ℝ, ∀ z ∈ Icc a b ×ˢ Icc c d, φ₁ z = φ₂ z + C) ∧
      (∀ z ∈ Icc a b ×ˢ Icc c d, φ₁ z - φ₂ z = φ₁ (a, c) - φ₂ (a, c)) := by
  let R := Icc a b ×ˢ Icc c d
  have hU : UniqueDiffOn ℝ R := rect_uniqueDiffOn hab hcd
  have hsub_c1 : ContDiffOn ℝ 1 (fun z => φ₁ z - φ₂ z) R := hφ₁.sub hφ₂
  have hsub_fd : ∀ z ∈ R,
      fderivWithin ℝ (fun w => φ₁ w - φ₂ w) R z =
        fderivWithin ℝ φ₁ R z - fderivWithin ℝ φ₂ R z := fun z hz =>
    fderivWithin_sub (hU z hz)
      ((hφ₁.differentiableOn one_ne_zero) z hz)
      ((hφ₂.differentiableOn one_ne_zero) z hz)
  have hft : ∀ z ∈ Ioo a b ×ˢ Ioo c d,
      fderivWithin ℝ (fun w => φ₁ w - φ₂ w) R z (1, 0) = 0 := by
    intro z hz
    have hz_R : z ∈ R := ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    rw [hsub_fd z hz_R, sub_apply, ht z hz, sub_self]
  have hfx : ∀ z ∈ Ioo a b ×ˢ Ioo c d,
      fderivWithin ℝ (fun w => φ₁ w - φ₂ w) R z (0, 1) = 0 := by
    intro z hz
    have hz_R : z ∈ R := ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    rw [hsub_fd z hz_R, sub_apply, hx z hz, sub_self]
  have hcorner : (a, c) ∈ R := ⟨left_mem_Icc.mpr hab.le, left_mem_Icc.mpr hcd.le⟩
  have hdiff : ∀ z ∈ R, φ₁ z - φ₂ z = φ₁ (a, c) - φ₂ (a, c) := fun z hz =>
    rect_is_const_of_partials_eq_zero hab hcd hsub_c1 hft hfx hz hcorner
  refine ⟨⟨φ₁ (a, c) - φ₂ (a, c), fun z hz => ?_⟩, hdiff⟩
  linarith [hdiff z hz]

/-- **Poincaré lemma on a closed rectangle** (`almadehRankingMeanFieldPlanning2026`, Lemma 2.4,
`Linking Lemma`, `potential function`, lines 574–586). Let `a < b` and `c < d`, and let
`P, Q : ℝ × ℝ → ℝ` be `C¹` on the closed rectangle `R = [a, b] × [c, d]` satisfying `P_t = Q_x` on
the open rectangle `(a, b) × (c, d)`. Then there exists a `C²` function `φ : ℝ × ℝ → ℝ` on `R`
such that `φ (a, c) = 0`, `φ_x = P` and `φ_t = Q` on all of `R`, and `φ` is unique on `R` among
all `C¹` functions on `R` vanishing at `(a, c)` with `(ψ_x, ψ_t) = (P, Q)` on `(a, b) × (c, d)`.

This combines `rect_potential_c1_and_partials`, `rect_potential_contDiffOn_two`, and
`rect_potential_unique_up_to_const` into the exact existence-and-uniqueness form invoked at lines
578–586 of the paper. -/
theorem rect_poincare_lemma {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {P Q : ℝ × ℝ → ℝ}
    (hP : ContDiffOn ℝ 1 P (Icc a b ×ˢ Icc c d))
    (hQ : ContDiffOn ℝ 1 Q (Icc a b ×ˢ Icc c d))
    (hcompat : ∀ z ∈ Ioo a b ×ˢ Ioo c d,
      fderivWithin ℝ P (Icc a b ×ˢ Icc c d) z (1, 0) =
        fderivWithin ℝ Q (Icc a b ×ˢ Icc c d) z (0, 1)) :
    ∃ φ : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 2 φ (Icc a b ×ˢ Icc c d) ∧
      φ (a, c) = 0 ∧
      (∀ z ∈ Icc a b ×ˢ Icc c d,
        fderivWithin ℝ φ (Icc a b ×ˢ Icc c d) z (0, 1) = P z ∧
        fderivWithin ℝ φ (Icc a b ×ˢ Icc c d) z (1, 0) = Q z) ∧
      (∀ ψ : ℝ × ℝ → ℝ,
        ContDiffOn ℝ 1 ψ (Icc a b ×ˢ Icc c d) →
        ψ (a, c) = 0 →
        (∀ z ∈ Ioo a b ×ˢ Ioo c d,
          fderivWithin ℝ ψ (Icc a b ×ˢ Icc c d) z (0, 1) = P z ∧
          fderivWithin ℝ ψ (Icc a b ×ˢ Icc c d) z (1, 0) = Q z) →
        ∀ z ∈ Icc a b ×ˢ Icc c d, ψ z = φ z) := by
  let φ : ℝ × ℝ → ℝ := fun z => (∫ y in c..z.2, P (z.1, y)) + ∫ s in a..z.1, Q (s, c)
  obtain ⟨hφ_c1, hφ_zero, hφ_parts⟩ := rect_potential_c1_and_partials hab hcd hP hQ hcompat
  have hφ_c2 : ContDiffOn ℝ 2 φ (Icc a b ×ˢ Icc c d) :=
    rect_potential_contDiffOn_two hab hcd hP hQ hcompat
  refine ⟨φ, hφ_c2, hφ_zero, fun z hz => ⟨(hφ_parts z hz).2.2.1, (hφ_parts z hz).2.2.2⟩, ?_⟩
  intro ψ hψ_c1 hψ_zero hψ_parts z hz
  have hdiff := (rect_potential_unique_up_to_const hab hcd hψ_c1 hφ_c1
    (fun w hw => by
      have hw_R : w ∈ Icc a b ×ˢ Icc c d := ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
      rw [(hψ_parts w hw).2, (hφ_parts w hw_R).2.2.2])
    (fun w hw => by
      have hw_R : w ∈ Icc a b ×ˢ Icc c d := ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
      rw [(hψ_parts w hw).1, (hφ_parts w hw_R).2.2.1])).2 z hz
  linarith [hdiff, hψ_zero, hφ_zero]

end AnalysisBase.Domains
