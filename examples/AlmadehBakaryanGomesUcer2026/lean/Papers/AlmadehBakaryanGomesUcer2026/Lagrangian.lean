/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.LegendreParameter
import AnalysisBase.Convex.LegendreParameterRegularity
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions

/-!
# Properties of the Lagrangian `L` and `D_v L` under Assumption 1

This module transfers `AnalysisBase.Convex.LegendreParameter` and
`AnalysisBase.Convex.LegendreParameterRegularity` to the paper's definitions `lagrangian` and
`DvL` under `HypothesisH H DpH` (Assumption 1, `assump:H`, lines 412–421) for Almadeh, Bakaryan,
Gomes, and Üçer, *Ranking Mean-Field Planning Games* (Remark 2.1, `rem:Lagrangian`, lines 424–437;
and the converse Legendre identity used in Lemma 2.4, line 588).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open AnalysisBase.Convex

namespace RankingMFPChallenge

/-! ## 1. Attainment and boundedness of the Legendre supremum -/

/-- Under Assumption 1 (`assump:H`, lines 412–421), for each `x ∈ [0, 1]` and `v : ℝ`, the
objective `p ↦ -(v * p) - H x p` is bounded above, there is a unique `p` with `DpH x p = -v`,
and that `p` attains `lagrangian H x v` (`Legendre trans`, line 263; `rem:Lagrangian`,
lines 424–431). -/
theorem lagrangian_attainment_unique {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    BddAbove (Set.range fun p : ℝ => -(v * p) - H x p) ∧
      (∃! p : ℝ, DpH x p = -v) ∧
      ∀ p : ℝ, DpH x p = -v →
        IsGreatest (Set.range fun q : ℝ => -(v * q) - H x q) (-(v * p) - H x p) ∧
          lagrangian H x v = -(v * p) - H x p :=
  paramLegendre_attainment_unique (hH.hasDerivAt_p x hx) (hH.superlinear x hx)
    (hH.DppH_pos x hx) v

/-! ## 2. Differentiability in `v` and Legendre duality identities -/

/-- Under Assumption 1 (`assump:H`), `lagrangian H x` is `C¹` on `ℝ` for every `x ∈ [0, 1]`
(Remark 2.1, `rem:Lagrangian`, lines 424–428). -/
theorem contDiff_lagrangian_v {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ 1 (lagrangian H x) :=
  (paramLegendre_hasDerivAt_and_duality (hH.hasDerivAt_p x hx) (hH.superlinear x hx)
    (hH.DppH_pos x hx)).1

/-- Under Assumption 1 (`assump:H`), `lagrangian H x` has derivative `DvL H x v` at every `v : ℝ`
(Remark 2.1, `rem:Lagrangian`, lines 424–431). -/
theorem lagrangian_hasDerivAt {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    HasDerivAt (lagrangian H x) (DvL H x v) v :=
  ((contDiff_lagrangian_v hH hx).differentiable (by norm_num) v).hasDerivAt

/-- First Legendre identity (`compos D_{v}L and D_{p}H`, line 434):
`DpH x (-(DvL H x v)) = -v` for `x ∈ [0, 1]` and `v : ℝ`. -/
theorem DpH_neg_DvL {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    DpH x (-(DvL H x v)) = -v :=
  (paramLegendre_hasDerivAt_and_duality (hH.hasDerivAt_p x hx) (hH.superlinear x hx)
    (hH.DppH_pos x hx)).2.2.1 v

/-- Second Legendre identity (`compos D_{v}L and D_{p}H`, line 435):
`H x (-(DvL H x v)) = v * DvL H x v - lagrangian H x v` for `x ∈ [0, 1]` and `v : ℝ`. -/
theorem H_neg_DvL {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    H x (-(DvL H x v)) = v * DvL H x v - lagrangian H x v :=
  (paramLegendre_hasDerivAt_and_duality (hH.hasDerivAt_p x hx) (hH.superlinear x hx)
    (hH.DppH_pos x hx)).2.2.2.1 v

/-- Converse Legendre identity (Remark 2.1, line 431; used in Lemma 2.4, line 588):
`DvL H x (-(DpH x p)) = -p` for `x ∈ [0, 1]` and `p : ℝ`. -/
theorem DvL_neg_DpH {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (p : ℝ) :
    DvL H x (-(DpH x p)) = -p :=
  (paramLegendre_hasDerivAt_and_duality (hH.hasDerivAt_p x hx) (hH.superlinear x hx)
    (hH.DppH_pos x hx)).2.2.2.2 p

/-! ## 3. Strict convexity and tangent inequality -/

/-- Under Assumption 1 (`assump:H`), `lagrangian H x` is strictly convex on `ℝ` for every
`x ∈ [0, 1]` (Remark 2.1, `rem:Lagrangian`, line 425). -/
theorem lagrangian_strictConvexOn {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    StrictConvexOn ℝ univ (lagrangian H x) :=
  (paramLegendre_strictConvexOn (hH.hasDerivAt_p x hx) (hH.superlinear x hx)
    (hH.DppH_pos x hx)).1

/-- Strict supporting-tangent inequality for `lagrangian H x` (Remark 2.1, line 425;
Theorem 1.2, `uniq. assoc. prob.`, line 645): for `w ≠ v`,
`lagrangian H x v + DvL H x v * (w - v) < lagrangian H x w`. -/
theorem lagrangian_strict_tangent_lt {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {v w : ℝ} (hwv : w ≠ v) :
    lagrangian H x v + DvL H x v * (w - v) < lagrangian H x w :=
  (paramLegendre_strictConvexOn (hH.hasDerivAt_p x hx) (hH.superlinear x hx)
    (hH.DppH_pos x hx)).2 v w hwv

/-! ## 4. Joint `C¹` regularity in `(x, v)` -/

/-- Joint `C¹` regularity of `(x, v) ↦ lagrangian H x v` on `[0, 1] × ℝ` under Assumption 1
(Remark 2.1, `rem:Lagrangian`, line 427). -/
theorem contDiffOn_lagrangian {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH) :
    ContDiffOn ℝ 1 (Function.uncurry (lagrangian H)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
  (contDiffOn_paramLegendre zero_lt_one hH.contDiffOn_H hH.hasDerivAt_p hH.contDiffOn_DpH
    hH.superlinear hH.DppH_pos).1

/-- Joint `C¹` regularity of `(x, v) ↦ DvL H x v` on `[0, 1] × ℝ` under Assumption 1
(Remark 2.1, `rem:Lagrangian`, line 427). -/
theorem contDiffOn_DvL {H DpH : ℝ → ℝ → ℝ} (hH : HypothesisH H DpH) :
    ContDiffOn ℝ 1 (Function.uncurry (DvL H)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
  contDiffOn_paramLegendre_deriv zero_lt_one hH.hasDerivAt_p hH.contDiffOn_DpH
    hH.superlinear hH.DppH_pos

end RankingMFPChallenge
end
