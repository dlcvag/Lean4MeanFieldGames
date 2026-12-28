/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.WeakGrowth.Regularity

/-!
# Monotonicity of the regularized Hamiltonian

This file proves `lem:H.delta.monotone` of Ferreira, Gomes and Üçer (paper, lines 1754–1778):
for every `ε > 0` the regularized pair `(H^ε, D_pH^ε)` satisfies the Lasry–Lions monotonicity
condition (eq:h-epsilon-mon), so that `H^ε` satisfies `HypothesisMonotone`.

The proof follows the paper's. Write `q_i = q^ε(x,p_i,m_i)` and substitute
`H^ε(x,p_i,m_i) = H(x,p_i−q_i,m_i) + K(q_i)/ε` (eq:H-epsilon-formula, `ae_regHamiltonian_eq`)
and `D_pH^ε(x,p_i,m_i) = D_pH(x,p_i−q_i,m_i)` (eq:DpH-epsilon-formula, `regFlux`). The
monotonicity expression then splits as in the paper's display (`monotoneExpr_split`):

* the (A1) expression for `H` at `(p_1−q_1, m_1)` and `(p_2−q_2, m_2)`, nonnegative by the
  monotonicity of `H`;
* `m_1(−D_pH(x,p_1−q_1,m_1)·(q_2−q_1) − K(q_1)/ε + K(q_2)/ε)`, and the same with the indices
  exchanged, each nonnegative because `ε D_pH(x,p_i−q_i,m_i)` is a subgradient of the convex
  kernel `K` at `q_i` (the first inclusion of (eq:inf-conv.diff-relation1),
  `ae_isSubgradient_kernel_regFlux`) and `m_i > 0`.

The identity and the two inequalities are proved for arbitrary reals and vectors
(`monotoneExpr_split`, `kernelTerm_nonneg`, `monotoneExpr_nonneg_of_inclusions`), and then
applied on the full-measure set where the formulas and inclusions hold.

## Main declarations

* `monotoneExpr`: the Lasry–Lions expression of (eq:h-epsilon-mon).
* `monotoneExpr_split`: the paper's decomposition of the expression.
* `ae_monotone_regHamiltonian`: (eq:h-epsilon-mon) for a.e. `x`, every `ε > 0`.
* `hypothesisMonotone_regHamiltonian`: `HypothesisMonotone (H^ε) (D_pH^ε)`.
-/

open Filter Set Topology

open StationaryMFGChallenge StationaryMFGChallenge.Periodic StationaryMFGChallenge.Hamiltonian

namespace Papers.FerreiraGomesUcer2025.WeakGrowth

variable {d : ℕ}

/-! ## The algebra of the paper's proof -/

/-- The Lasry–Lions monotonicity expression of (eq:h-epsilon-mon) and `HypothesisMonotone`,
for values `h_i` of a Hamiltonian and `g_i` of its momentum derivative at `(p_i, m_i)`:
`(−h_1 + h_2)(m_1 − m_2) + (m_1 g_1 − m_2 g_2)·(p_1 − p_2)`. -/
def monotoneExpr (h₁ h₂ m₁ m₂ : ℝ) (g₁ g₂ p₁ p₂ : Point d) : ℝ :=
  (-h₁ + h₂) * (m₁ - m₂) + (m₁ • g₁ - m₂ • g₂) ⬝ᵥ (p₁ - p₂)

/-- The paper's decomposition (lines 1767–1775). With `H^ε(p_i) = h_i + K_i/ε`, where `h_i`
is the value of `H` at `(p_i − q_i, m_i)` and `K_i = K(q_i)`, and with the flux `g_i` of `H`
at `(p_i − q_i, m_i)`, the monotonicity expression of `H^ε` is the (A1) expression of `H` at
the shifted momenta `p_i − q_i`, plus `m_1(−g_1·(q_2 − q_1) − K_1/ε + K_2/ε)` and the same
with the indices exchanged. -/
theorem monotoneExpr_split (h₁ h₂ K₁ K₂ m₁ m₂ ε : ℝ) (g₁ g₂ p₁ p₂ q₁ q₂ : Point d) :
    monotoneExpr (h₁ + K₁ / ε) (h₂ + K₂ / ε) m₁ m₂ g₁ g₂ p₁ p₂
      = monotoneExpr h₁ h₂ m₁ m₂ g₁ g₂ (p₁ - q₁) (p₂ - q₂)
        + m₁ * (-(g₁ ⬝ᵥ (q₂ - q₁)) - K₁ / ε + K₂ / ε)
        + m₂ * (-(g₂ ⬝ᵥ (q₁ - q₂)) - K₂ / ε + K₁ / ε) := by
  unfold monotoneExpr
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, smul_eq_mul]
  ring

/-- One of the two kernel terms of the paper's decomposition is nonnegative: if `ε g` is a
subgradient of `K` at `q` and `m ≥ 0`, then `m(−g·(q' − q) − K(q)/ε + K(q')/ε) ≥ 0`. This is
the paper's "convexity of `K` and the first inclusion" (line 1777). -/
theorem kernelTerm_nonneg {K : Point d → ℝ} {ε m : ℝ} (hε : 0 < ε) (hm : 0 ≤ m)
    {g q : Point d} (hg : IsSubgradient K (ε • g) q) (q' : Point d) :
    0 ≤ m * (-(g ⬝ᵥ (q' - q)) - K q / ε + K q' / ε) := by
  refine mul_nonneg hm ?_
  have h := hg q'
  rw [smul_dotProduct, smul_eq_mul] at h
  have e : -(g ⬝ᵥ (q' - q)) - K q / ε + K q' / ε = (K q' - K q - ε * (g ⬝ᵥ (q' - q))) / ε := by
    rw [sub_div, sub_div, mul_div_cancel_left₀ _ hε.ne']
    ring
  rw [e]
  exact div_nonneg (by linarith) hε.le

/-- The pointwise form of `lem:H.delta.monotone`. If `h_i` and `g_i` are the values of a
Hamiltonian and of its flux at `(p_i − q_i, m_i)`, whose (A1) expression there is nonnegative,
and `ε g_i` is a subgradient of `K` at `q_i`, then the monotonicity expression of the pair
`(h_i + K(q_i)/ε, g_i)` at `(p_i, m_i)` is nonnegative. -/
theorem monotoneExpr_nonneg_of_inclusions {K : Point d → ℝ} {h₁ h₂ m₁ m₂ ε : ℝ}
    {g₁ g₂ p₁ p₂ q₁ q₂ : Point d} (hε : 0 < ε) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hmon : 0 ≤ monotoneExpr h₁ h₂ m₁ m₂ g₁ g₂ (p₁ - q₁) (p₂ - q₂))
    (hg₁ : IsSubgradient K (ε • g₁) q₁) (hg₂ : IsSubgradient K (ε • g₂) q₂) :
    0 ≤ monotoneExpr (h₁ + K q₁ / ε) (h₂ + K q₂ / ε) m₁ m₂ g₁ g₂ p₁ p₂ := by
  rw [monotoneExpr_split h₁ h₂ (K q₁) (K q₂) m₁ m₂ ε g₁ g₂ p₁ p₂ q₁ q₂]
  have t₁ := kernelTerm_nonneg hε hm₁ hg₁ q₂
  have t₂ := kernelTerm_nonneg hε hm₂ hg₂ q₁
  linarith

/-! ## Monotonicity of `H^ε` -/

variable {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}

/-- `lem:H.delta.monotone` (paper, lines 1754–1778), (eq:h-epsilon-mon): for a.e. `x`, every
`ε > 0` and all `(p_1,m_1)`, `(p_2,m_2)` with `m_1, m_2 > 0`,
`(−H^ε(x,p_1,m_1) + H^ε(x,p_2,m_2))(m_1 − m_2)
  + (m_1 D_pH^ε(x,p_1,m_1) − m_2 D_pH^ε(x,p_2,m_2))·(p_1 − p_2) ≥ 0`.

The null set is chosen once, for every `ε`. -/
theorem ae_monotone_regHamiltonian (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ ε, 0 < ε → ∀ p₁ m₁ p₂ m₂, 0 < m₁ → 0 < m₂ →
      0 ≤ (-regHamiltonian H hweak.α ε x p₁ m₁ + regHamiltonian H hweak.α ε x p₂ m₂)
            * (m₁ - m₂)
        + (m₁ • regFlux H DpH hweak.α ε x p₁ m₁ - m₂ • regFlux H DpH hweak.α ε x p₂ m₂)
            ⬝ᵥ (p₁ - p₂) := by
  filter_upwards [ae_regHamiltonian_eq hmon hweak, ae_isSubgradient_kernel_regFlux hmon hweak,
    hmon.monotone] with x hE hS hM
  intro ε hε p₁ m₁ p₂ m₂ hm₁ hm₂
  -- the paper's substitution of (eq:H-epsilon-formula); (eq:DpH-epsilon-formula) is `regFlux`
  rw [(hE ε hε p₁ m₁ hm₁).1, (hE ε hε p₂ m₂ hm₂).1]
  exact monotoneExpr_nonneg_of_inclusions hε hm₁.le hm₂.le
    (hM (p₁ - regMinimizer H hweak.α ε x p₁ m₁) m₁ (p₂ - regMinimizer H hweak.α ε x p₂ m₂) m₂
      hm₁ hm₂)
    (hS ε hε p₁ m₁ hm₁) (hS ε hε p₂ m₂ hm₂)

/-- `lem:H.delta.monotone` in the form of the challenge's assumption: for every `ε > 0`, the
regularized Hamiltonian `H^ε` with momentum derivative `D_pH^ε` satisfies
`HypothesisMonotone`, that is, the standing regularity (H1) (`lem:inf-conv-props`,
`regularityH_regHamiltonian`) and the Lasry–Lions monotonicity (A1). -/
theorem hypothesisMonotone_regHamiltonian (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) {ε : ℝ} (hε : 0 < ε) :
    HypothesisMonotone (regHamiltonian H hweak.α ε) (regFlux H DpH hweak.α ε) :=
  { regularityH_regHamiltonian hmon hweak hε with
    monotone := by
      filter_upwards [ae_monotone_regHamiltonian hmon hweak] with x hx
      exact hx ε hε }

end Papers.FerreiraGomesUcer2025.WeakGrowth
