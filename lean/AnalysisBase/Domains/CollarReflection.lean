/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Domains.C2CollarProjection

/-!
# Reflection across the boundary of a `C²` domain: algebra

With `d = signedDist Ω` and `h : C2Collar Ω δ U` (so `d` is `C²` on the open set `U` containing the
collar `{|d| ≤ δ}`), the *reflection* is
`collarReflection Ω x = x - (2 * d x) • ∇d x`.

On the whole closed collar `{|d| ≤ δ}` (so in particular on any half collar `{|d| ≤ δ/2}`):

* `C2Collar.signedDist_collarReflection`: `d (R x) = -d x`;
* `C2Collar.gradient_collarReflection`: `∇d (R x) = ∇d x`;
* `C2Collar.collarReflection_collarReflection`: `R (R x) = x`;
* `C2Collar.collarReflection_eq_self_iff`: `R x = x ↔ d x = 0`, so `R` fixes `frontier Ω`;
* `C2Collar.bijOn_collarReflection`: `R` is a bijection `{0 < d < ε} → {-ε < d < 0}` for
  `0 < ε ≤ δ`, i.e. from the inner strip onto the outer strip, with its inverse `R`;
* `C2Collar.dist_collarReflection`: `dist x (R x) = 2 |d x|`;
* `C2Collar.dist_collarReflection_le`: for `0 ≤ d x` and `-δ ≤ d y ≤ 0`,
  `dist x (R y) ≤ 3 * dist x y` (the estimate of Gomes–Ricciardi, proof of
  `lem:regularization`).

Regularity of `R` is in `CollarReflectionDeriv`, the convex case in `CollarReflectionConvex`.
-/

namespace AnalysisBase.Domains

open Set Metric

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E}

/-- **Reflection across the boundary.**  `R x = x - 2 d(x) ∇d(x)` with `d = signedDist Ω`.
It is meaningful (an involution exchanging `Ω` and its exterior) on the collar of a `C²` domain. -/
noncomputable def collarReflection (Ω : Set E) (x : E) : E :=
  x - (2 * signedDist Ω x) • gradient (signedDist Ω) x

theorem collarReflection_def (Ω : Set E) (x : E) :
    collarReflection Ω x = x - (2 * signedDist Ω x) • gradient (signedDist Ω) x := rfl

section Collar

variable [Nontrivial E] {δ : ℝ} {U : Set E}

/-- **`d (R x) = -d x`** on the collar. -/
theorem C2Collar.signedDist_collarReflection (h : C2Collar Ω δ U) {x : E}
    (hx : |signedDist Ω x| ≤ δ) : signedDist Ω (collarReflection Ω x) = -signedDist Ω x := by
  have := h.signedDist_sub_smul_gradient hx (t := 2 * signedDist Ω x)
    (by rw [show signedDist Ω x - 2 * signedDist Ω x = -signedDist Ω x by ring, abs_neg]; exact hx)
  rw [collarReflection_def, this]; ring

/-- **`∇d (R x) = ∇d x`** on the collar. -/
theorem C2Collar.gradient_collarReflection (h : C2Collar Ω δ U) {x : E}
    (hx : |signedDist Ω x| ≤ δ) :
    gradient (signedDist Ω) (collarReflection Ω x) = gradient (signedDist Ω) x := by
  have := h.gradient_sub_smul_gradient hx (t := 2 * signedDist Ω x)
    (by rw [show signedDist Ω x - 2 * signedDist Ω x = -signedDist Ω x by ring, abs_neg]; exact hx)
  rw [collarReflection_def, this]

/-- `R` maps the collar `{|d| ≤ δ}` into itself. -/
theorem C2Collar.abs_signedDist_collarReflection (h : C2Collar Ω δ U) {x : E}
    (hx : |signedDist Ω x| ≤ δ) : |signedDist Ω (collarReflection Ω x)| ≤ δ := by
  rw [h.signedDist_collarReflection hx, abs_neg]; exact hx

/-- **`R` is an involution** on the collar. -/
theorem C2Collar.collarReflection_collarReflection (h : C2Collar Ω δ U) {x : E}
    (hx : |signedDist Ω x| ≤ δ) : collarReflection Ω (collarReflection Ω x) = x := by
  conv_lhs => rw [collarReflection_def, h.signedDist_collarReflection hx,
    h.gradient_collarReflection hx]
  rw [collarReflection_def]
  simp only [mul_neg, neg_smul, sub_neg_eq_add]
  abel

/-- `R x = x` exactly when `x` lies on the frontier, for `x` in the collar. -/
theorem C2Collar.collarReflection_eq_self_iff (h : C2Collar Ω δ U) {x : E}
    (hx : |signedDist Ω x| ≤ δ) : collarReflection Ω x = x ↔ signedDist Ω x = 0 := by
  have hn := h.norm_gradient_eq_one (h.collar_subset hx)
  rw [collarReflection_def, sub_eq_self, smul_eq_zero]
  constructor
  · rintro (h0 | h0)
    · linarith
    · rw [h0] at hn; simp at hn
  · intro h0; left; rw [h0]; ring

/-- **`R` fixes the frontier.** -/
theorem C2Collar.collarReflection_eq_of_mem_frontier (h : C2Collar Ω δ U) {x : E}
    (hx : x ∈ frontier Ω) : collarReflection Ω x = x := by
  have h0 := (signedDist_eq_zero_iff h.isOpen_domain h.frontier_nonempty).2 hx
  exact (h.collarReflection_eq_self_iff (by rw [h0]; simpa using h.delta_pos.le)).2 h0

/-- **Distance moved.**  `dist x (R x) = 2 |d x|`. -/
theorem C2Collar.dist_collarReflection (h : C2Collar Ω δ U) {x : E}
    (hx : |signedDist Ω x| ≤ δ) : dist x (collarReflection Ω x) = 2 * |signedDist Ω x| := by
  have hn := h.norm_gradient_eq_one (h.collar_subset hx)
  rw [dist_eq_norm, collarReflection_def, sub_sub_cancel, norm_smul, hn, Real.norm_eq_abs,
    abs_mul, abs_two, mul_one]

/-- **Inner strip to outer strip.**  For `0 < ε ≤ δ`, `R` is a bijection from
`{0 < d < ε}` (the part of `Ω` within `ε` of the boundary) onto `{-ε < d < 0}` (the part of the
exterior of `closure Ω` within `ε`). -/
theorem C2Collar.bijOn_collarReflection (h : C2Collar Ω δ U) {ε : ℝ} (hε : ε ≤ δ) :
    BijOn (collarReflection Ω) {x | 0 < signedDist Ω x ∧ signedDist Ω x < ε}
      {x | -ε < signedDist Ω x ∧ signedDist Ω x < 0} := by
  have hmaps : ∀ x, 0 < signedDist Ω x → signedDist Ω x < ε →
      -ε < signedDist Ω (collarReflection Ω x) ∧ signedDist Ω (collarReflection Ω x) < 0 := by
    intro x h0 h1
    rw [h.signedDist_collarReflection (by rw [abs_of_pos h0]; linarith)]
    constructor <;> linarith
  have hmaps' : ∀ x, -ε < signedDist Ω x → signedDist Ω x < 0 →
      0 < signedDist Ω (collarReflection Ω x) ∧ signedDist Ω (collarReflection Ω x) < ε := by
    intro x h0 h1
    rw [h.signedDist_collarReflection (by rw [abs_of_neg h1]; linarith)]
    constructor <;> linarith
  refine ⟨fun x hx => hmaps x hx.1 hx.2, ?_, ?_⟩
  · intro x hx y hy hxy
    have := congrArg (collarReflection Ω) hxy
    rwa [h.collarReflection_collarReflection (by rw [abs_of_pos hx.1]; linarith [hx.2]),
      h.collarReflection_collarReflection (by rw [abs_of_pos hy.1]; linarith [hy.2])] at this
  · intro y hy
    refine ⟨collarReflection Ω y, hmaps' y hy.1 hy.2, ?_⟩
    exact h.collarReflection_collarReflection (by rw [abs_of_neg hy.2]; linarith [hy.1])

/-- The same, in terms of `Ω`: `R` exchanges `Ω ∩ {d < ε}` and `{d > -ε} \ closure Ω`. -/
theorem C2Collar.bijOn_collarReflection_domain (h : C2Collar Ω δ U) {ε : ℝ} (hε : ε ≤ δ) :
    BijOn (collarReflection Ω) {x ∈ Ω | signedDist Ω x < ε}
      {x | x ∉ closure Ω ∧ -ε < signedDist Ω x} := by
  have e1 : {x ∈ Ω | signedDist Ω x < ε} = {x | 0 < signedDist Ω x ∧ signedDist Ω x < ε} := by
    ext x
    simp only [mem_ofPred_eq, ← signedDist_pos_iff h.isOpen_domain h.frontier_nonempty (x := x)]
  have e2 : {x | x ∉ closure Ω ∧ -ε < signedDist Ω x} =
      {x | -ε < signedDist Ω x ∧ signedDist Ω x < 0} := by
    ext x
    simp only [mem_ofPred_eq, ← signedDist_neg_iff h.isOpen_domain h.frontier_nonempty (x := x)]
    tauto
  rw [e1, e2]
  exact h.bijOn_collarReflection hε

/-- **Distance estimate** (Gomes–Ricciardi, proof of `lem:regularization`, estimate of
`|x - R y|`).  If `x ∈ closure Ω` (`0 ≤ d x`) and `y` lies outside with `-δ ≤ d y ≤ 0`, then
`dist x (R y) ≤ 3 * dist x y`.  Indeed `|d y| ≤ d x - d y ≤ dist x y`. -/
theorem C2Collar.dist_collarReflection_le (h : C2Collar Ω δ U) {x y : E}
    (hx : 0 ≤ signedDist Ω x) (hy : -δ ≤ signedDist Ω y) (hy' : signedDist Ω y ≤ 0) :
    dist x (collarReflection Ω y) ≤ 3 * dist x y := by
  have hy2 : |signedDist Ω y| ≤ δ := by rw [abs_of_nonpos hy']; linarith
  have hd : |signedDist Ω y| ≤ dist x y := by
    have := (signedDist_lipschitz Ω).dist_le_mul x y
    rw [Real.dist_eq] at this
    simp only [NNReal.coe_one, one_mul] at this
    rw [abs_of_nonpos hy']
    calc -signedDist Ω y ≤ signedDist Ω x - signedDist Ω y := by linarith
      _ ≤ |signedDist Ω x - signedDist Ω y| := le_abs_self _
      _ ≤ dist x y := this
  have := h.dist_collarReflection hy2
  calc dist x (collarReflection Ω y) ≤ dist x y + dist y (collarReflection Ω y) :=
        dist_triangle _ _ _
    _ = dist x y + 2 * |signedDist Ω y| := by rw [this]
    _ ≤ 3 * dist x y := by linarith

end Collar

end AnalysisBase.Domains
