/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import MFG.Spec.Potential.Basic
import AnalysisBase.Spec.Domains.Torus
import AnalysisBase.Spec.Sobolev.Cylinder
import AnalysisBase.Interface.Domains

/-!
# Challenge: Pointwise Fenchel–Young defects for potential mean-field games

Targets from `MFG.Potential.Defect`: nonnegativity and the equality cases of the Hamiltonian-flux
and coupling defects, and the clipped Hamilton–Jacobi source.
-/

set_option autoImplicit false

set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

open scoped RealInnerProductSpace Topology

open AnalysisBase.Convex

namespace MFG.Potential

/-- For a strictly increasing coupling `f` on `[0, ∞)` with right-differentiable primitive `F`,
the half-line Fenchel defect `(F^*(α)).toReal + F(m) - α m` is nonnegative whenever `m ≥ 0` and
`F^*(α) < ⊤`, and vanishes if and only if the potential-MFG vacuum-complementarity relation
`(0 < m ∧ α = f m) ∨ (m = 0 ∧ α ≤ f 0)` holds.

Sources: Gomes & Ricciardi (`gomesTimeDependentFirstOrder2024`), §2.2, eqs. (2.8)–(2.11) and
Remark 2.3, pp. 6–7, and §6, proof of Theorem 2.6, pp. 26–28; Ekeland & Témam (`Ekeland`),
Ch. I, §4–5, Propositions 4.1 & 5.1, pp. 17–22.
Representation note: `F` need not be normalized by `F 0 = 0` because any additive constant in
`F` cancels identically in `(F^*(α)).toReal + F m`, and the one-sided supremum over `m ≥ 0` is
encoded by `conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ)` with explicit
finiteness hypothesis `hconj` so `.toReal` is never evaluated at `⊤` or `⊥`. -/
theorem coupling_fenchel_defect_nonneg_and_eq_zero_iff
    {f F : ℝ → ℝ} (hf_mono : StrictMonoOn f (Ici 0))
    (hF_deriv : ∀ m : ℝ, 0 ≤ m → HasDerivWithinAt F (f m) (Ici 0) m)
    {α m : ℝ} (hm : 0 ≤ m)
    (hconj : conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ) < ⊤) :
    0 ≤ (conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ)).toReal +
        F m - α * m ∧
      ((conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ)).toReal +
          F m - α * m = 0 ↔
        (0 < m ∧ α = f m) ∨ (m = 0 ∧ α ≤ f 0)) := by
  sorry

/-- Clipping the Hamilton–Jacobi source `α` from below at the vacuum threshold `f 0` satisfies
`α ≤ max α (f 0)`, preserves the extended-real half-line conjugate `F^*` identically, and
collapses the zero-defect complementarity condition to the single equation `max α (f 0) = f m`
for every `m ≥ 0`.

Sources: Gomes & Ricciardi (`gomesTimeDependentFirstOrder2024`), §2.2, eq. (2.11) and
Remark 2.3, pp. 6–7, and §6, proof of Theorem 2.6, pp. 26–28.
Representation note: stated pointwise for an arbitrary scalar `α` before specializing to
`α = -∂_t u + H(x, ∇u)`; equality of conjugates holds in `EReal` without any finiteness
assumption on `F^*(α)`. -/
theorem clipped_source_preserves_conjugate_and_identifies_coupling
    {f F : ℝ → ℝ} (hf_mono : StrictMonoOn f (Ici 0))
    (hF_deriv : ∀ m : ℝ, 0 ≤ m → HasDerivWithinAt F (f m) (Ici 0) m)
    (α : ℝ) :
    α ≤ max α (f 0) ∧
      conjugate (halfLineExtend F) (max α (f 0) • ContinuousLinearMap.id ℝ ℝ) =
        conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ) ∧
      ∀ m : ℝ, 0 ≤ m →
        conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ) < ⊤ →
        (conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ)).toReal +
            F m - α * m = 0 →
          max α (f 0) = f m := by
  sorry

/-- Pointwise Fenchel–Young inequality between a Hamiltonian `H : E → ℝ` on a real inner product
space and the density-flux perspective `perspective (hamiltonianLagrangian H) m w`: whenever
`m ≥ 0` and the perspective is `< ⊤`, one has `0 ≤ m H(p) + Φ(m, w).toReal + ⟪w, p⟫`.

Sources: Gomes & Ricciardi (`gomesTimeDependentFirstOrder2024`), §2.2, Definition 2.4, p. 7,
§3.1, Proposition 3.2, pp. 9–10, and §6, proof of Theorem 2.6, pp. 26–27; Ekeland & Témam
(`Ekeland`), Ch. I, §4, Proposition 4.1, p. 18.
Representation note: requires no convexity or differentiability of `H`, only the definition of
`hamiltonianLagrangian` as a Fenchel supremum and `hpersp : perspective ... < ⊤` so `.toReal` is
evaluated on a finite `EReal` value (handling both `m > 0` and the vacuum pair `(0, 0)`). -/
theorem hamiltonian_flux_defect_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E → ℝ) {m : ℝ} (hm : 0 ≤ m) {w p : E}
    (hpersp : perspective (hamiltonianLagrangian H) m w < ⊤) :
    0 ≤ m * H p + (perspective (hamiltonianLagrangian H) m w).toReal + ⟪w, p⟫ := by
  sorry

/-- For a convex Hamiltonian `H : E → ℝ` with Fréchet derivative `innerSL ℝ g` at `p`, and
`m ≥ 0`, finite perspective together with vanishing Hamiltonian-flux defect holds if and only if
the momentum flux equals `w = -m • g`, in which case `Φ(m, -m • g).toReal = m * (⟪g, p⟫ - H p)`.

Sources: Gomes & Ricciardi (`gomesTimeDependentFirstOrder2024`), §2.2, Definition 2.4, p. 7,
§3.1, Proposition 3.2, pp. 9–10, and §6, proof of Theorem 2.6, pp. 26–27; Ekeland & Témam
(`Ekeland`), Ch. I, §5, Proposition 5.1 & Corollary 5.2, pp. 21–22.
Representation note: bundling `perspective ... m w < ⊤` with the real defect equation avoids
spurious `.toReal = 0` zeroes at `⊤` (for instance when `m = 0` and `w ≠ 0`, where `m * H p = 0`
and `(⊤ : EReal).toReal = 0` would otherwise falsely satisfy the equation whenever `⟪w, p⟫ = 0`). -/
theorem hamiltonian_flux_defect_eq_zero_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : E → ℝ} (hH_conv : ConvexOn ℝ univ H)
    {p g : E} (hH_diff : HasFDerivAt H (innerSL ℝ g) p)
    {m : ℝ} (hm : 0 ≤ m) (w : E) :
    ((perspective (hamiltonianLagrangian H) m w < ⊤ ∧
        m * H p + (perspective (hamiltonianLagrangian H) m w).toReal + ⟪w, p⟫ = 0) ↔
      w = -m • g) ∧
      (perspective (hamiltonianLagrangian H) m (-m • g)).toReal =
        m * (⟪g, p⟫ - H p) := by
  sorry

end MFG.Potential
