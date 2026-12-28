/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.RegExistOperator
import AnalysisBase.Monotone.VariationalInequality
import AnalysisBase.Monotone.CoerciveCriteria

/-!
# Regularized existence, step 3: the operator `A_ε` on `X = L^β × W^{1,γ}_T` and its monotonicity

Gomes and Üçer, `main.tex` 1452–1456 (the space `X`, the base point `z₀ = (0, u_T)` and the set
`𝒦`), 1461–1466 (`defA`), 1500–1506 (`defAepsi`), and the monotonicity part of the proofs of the
proposition before `defAepsi` and of `prop:regularized-solutions` (1486–1498, 1516–1519).

Definitions (new, for the owner's approval):

* `toSob`: the inclusion `W^{1,γ}_T → W^{1,γ}` as a continuous linear map;
* `liftU D x = u_T + x.2`, the physical `υ` of a displacement `x = (μ, ν) ∈ X`;
* `regOp D ε : X → X'`, the translated operator `x ↦ A_ε[x.1, u_T + x.2]`, chosen with
  `regOp_apply : regOp D ε x w = form D ε x.1 (liftU D x) w.1 (toSob w.2)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem

namespace Papers.GomesUcer2026

noncomputable section

section Operator

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]

/-- The inclusion `W^{1,γ}_T(Q) → W^{1,γ}(Q)` of the zero-terminal subspace. -/
def toSob (d : ℕ) (T : ℝ) (g : ℝ≥0∞) [Fact (1 ≤ g)] :
    ↥(terminalWeakGraph d T g) →L[ℝ] SobolevGraph d T g :=
  (Submodule.subtypeL (terminalWeakGraph d T g)).codRestrict (weakGraph d T g)
    (fun w => terminalWeakGraph_le d T g w.2)

@[simp] theorem toSob_apply (w : ↥(terminalWeakGraph d T g)) :
    toSob d T g w = ⟨w.1, terminalWeakGraph_le d T g w.2⟩ := rfl

variable (D : Data d T α β b g)

/-- The physical `υ = u_T + ν` of a displacement `(μ, ν) ∈ X = L^β × W^{1,γ}_T`. -/
def liftU (x : CylinderLp d T b × ↥(terminalWeakGraph d T g)) : SobolevGraph d T g :=
  liftT D + toSob d T g x.2

theorem liftU_sub (x y : CylinderLp d T b × ↥(terminalWeakGraph d T g)) :
    liftU D x - liftU D y = toSob d T g (x - y).2 := by
  simp only [liftU, Prod.snd_sub, map_sub]
  abel

/-- The translated operator `x ↦ A_ε[x.1, u_T + x.2]` of `defAepsi`, an element of `X'` for every
`x`, by `exists_functional`. -/
def regOp (ε : ℝ) (x : CylinderLp d T b × ↥(terminalWeakGraph d T g)) :
    StrongDual ℝ (CylinderLp d T b × ↥(terminalWeakGraph d T g)) :=
  (Classical.choose (exists_functional D ε x.1 (liftU D x))).comp
    ((ContinuousLinearMap.id ℝ (CylinderLp d T b)).prodMap (toSob d T g))

/-- `⟨A_ε[x], w⟩` is `form`: the paper's `defAepsi` with test `(η, ν) = w`. -/
theorem regOp_apply (ε : ℝ) (x w : CylinderLp d T b × ↥(terminalWeakGraph d T g)) :
    regOp D ε x w = form D ε x.1 (liftU D x) w.1 (toSob d T g w.2) :=
  Classical.choose_spec (exists_functional D ε x.1 (liftU D x)) w.1 (toSob d T g w.2)

end Operator

section Monotone

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- **Monotonicity of `A_ε`** (`main.tex` 1486–1498, 1516–1519), pointwise form. The coupled
monotonicity of `H` at `(Dφ, ρ)` and `(Du, m)`, the monotone `γ`-Laplacian, and the cancellation of
the terms `u_t η` and the boundary terms. -/
theorem form_mono {ε : ℝ} (hε : 0 ≤ ε) {m ρ : CylinderLp d T b}
    {u φ : SobolevGraph d T g} (hm : 0 ≤ m) (hρ : 0 ≤ ρ) :
    form D ε m u (ρ - m) (φ - u) ≤ form D ε ρ φ (ρ - m) (φ - u) := by
  obtain ⟨g1, g2, g3, -⟩ := integrable_form_parts D m u (ρ - m) (φ - u)
  obtain ⟨h1, h2, h3, -⟩ := integrable_form_parts D ρ φ (ρ - m) (φ - u)
  exact form_le_of_monotone D hε hm hρ h1 h2 h3 g1 g2 g3

/-- `A_ε` is monotone on `𝒦 = {x | 0 ≤ x.1}`. -/
theorem regOp_monotone {ε : ℝ} (hε : 0 ≤ ε) :
    AnalysisBase.Monotone.IsMonotoneOperator {x : CylinderLp d T b × ↥(terminalWeakGraph d T g) |
      0 ≤ x.1} (regOp D ε) := by
  intro x hx y hy
  have h := form_mono D hε (m := y.1) (ρ := x.1) (u := liftU D y) (φ := liftU D x) hy hx
  rw [liftU_sub] at h
  simp only [sub_apply, regOp_apply]
  exact sub_nonneg.2 h

end Monotone

end

end Papers.GomesUcer2026
