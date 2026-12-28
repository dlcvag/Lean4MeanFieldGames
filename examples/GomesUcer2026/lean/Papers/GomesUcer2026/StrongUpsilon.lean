/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongSingular
import Papers.GomesUcer2026.StrongDeviation

/-!
# The conclusion of Lemma `lem:upsilon-improved`, as a predicate

Lemma `lem:upsilon-improved` (`main.tex` 2238-2540) is **not proved** in this package: it needs the
asymmetric mollification, the trace approximation and the adapted maximal function. Steps 3-6 of
the proof of Theorem `weak.is.strong` use it only through its conclusion. So that no result here
rests on a hidden hypothesis, the conclusion is a `Prop`-valued definition, `UpsilonImproved`, and
every later theorem is an implication `UpsilonImproved ... → ...` (suffix `_of_upsilonImproved`).
When Step 2 is proved, `upsilon_improved : HighestOrderFree D → FiniteVI ... → FourBounds ... →
UpsilonImproved D m gr τ a` makes each of them unconditional in one line.

* `AdmissibleBV D m υ gυ τυ aυ bυ`: the class of test values of the lemma:
  `υ ∈ BV(Q)` with `Dυ = gυ` and `υ_t = τυ`, traces `aυ = υ(0,·)`, `bυ = υ(T,·)`, and
  `(Dυ.L^α)`, `(upsilon.jumps.forward)`, `(upsilon-HJB-upper)`, `(mDupsilon-shift-L1)`.
* `UpsilonIntegrand`: the integrand of `weak-sol-upsilon-improved`.
* `UpsilonImproved D m gr τ a`: for every bounded nonnegative `μ` and every admissible `υ`, the
  integrand is integrable and `weak-sol-upsilon-improved` holds. The statement says the integrand
  *as a whole* is integrable (the paper's remark `rmk:m-upsilon-t-integrable` is the observation
  that this carries `m |υ_t^ac| ∈ L¹`); the splitting into the paper's three groups is not used,
  since the separate integrals need not be finite before the lemma is proved.
* `admissible_of_weak`: the solution's own `u` is admissible (the paper's first sentence of the
  proof of `lem:vi-gives-hjb`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Admissible

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]

/-- The class of test values `υ` of Lemma `lem:upsilon-improved`
(`Dupsilon.Lalpha`, `upsilon.jumps.forward`, `upsilon-HJB-upper`, `mDupsilon-shift-L1`),
with their derivative data: `gυ = Dυ`, `τυ = υ_t`, `aυ = υ(0,·)`, `bυ = υ(T,·)`.
The slack `ℓ` is in `L^∞`. -/
structure AdmissibleBV (D : Data d T α β b g) (m : Q d → ℝ) (υ : Q d → ℝ) (gυ : Q d → E d)
    (τυ : SignedMeasure (Q d)) (aυ bυ : UnitAddTorus (Fin d) → ℝ) : Prop where
  bv : HasAnisotropicBV T υ gυ τυ
  traces : HasTimeTraces T υ aυ bυ
  grad_memLp : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)
  sing_nonneg : ∀ A : Set (Q d), MeasurableSet A → 0 ≤ τυ.singularPart (cylinderMeasure d T) A
  terminal_le : ∀ᵐ x ∂torusMeasure d, bυ x ≤ terminalValue D x
  hjb_upper : ∃ ℓ : Q d → E d, MemLp ℓ ⊤ (cylinderMeasure d T) ∧
    MemLp (fun z => max (-(τυ.rnDeriv (cylinderMeasure d T) z) + D.H z (gυ z + ℓ z) 0) 0)
      (ENNReal.ofReal (bp β)) (cylinderMeasure d T)
  shift : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 T, ∀ y : UnitAddTorus (Fin d),
    Integrable (fun z => m z * ‖gυ (z.1 + s, z.2 + y)‖ ^ α) (cylinderMeasure d (T - s)) ∧
    (∫ z, m z * ‖gυ (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) ≤ C

/-- The integrand of `weak-sol-upsilon-improved` (`main.tex` 2243-2248), `υ_t^ac` being
`τυ.rnDeriv`: `(μ-m)(υ_t^ac - H(Dυ,μ)) + μ(u_t^ac - υ_t^ac) + μ D_pH(Dυ,μ)·(Dυ - Du)`. -/
def UpsilonIntegrand (D : Data d T α β b g) (m : Q d → ℝ) (gr : Q d → E d)
    (τ : SignedMeasure (Q d)) (μt : Q d → ℝ) (gυ : Q d → E d) (τυ : SignedMeasure (Q d))
    (z : Q d) : ℝ :=
  (μt z - m z) * (τυ.rnDeriv (cylinderMeasure d T) z - D.H z (gυ z) (Real.toNNReal (μt z))) +
    (μt z * (τ.rnDeriv (cylinderMeasure d T) z - τυ.rnDeriv (cylinderMeasure d T) z) +
      μt z * inner ℝ (D.G z (gυ z) (Real.toNNReal (μt z))) (gυ z - gr z))

/-- **The conclusion of Lemma `lem:upsilon-improved`** (`main.tex` 2238-2260) for the solution
data `(m, Du = gr, u_t = τ, u(0,·) = a)`: for all `μ ∈ L^∞(Q; ℝ⁺₀)` and all admissible BV test
values `υ`, the integrand of `weak-sol-upsilon-improved` is integrable and
`0 ≤ ∫ integrand - ∫ m₀ (υ(0,·) - u(0,·))`.

**This is not proved here** (Step 2 of `docs/proposals/GU-WEAK-IS-STRONG.md`). It is neither trivial
nor vacuous: `υ = u` with `μ = 0` says `∫ m (-u_t^ac + H(Du,0)) ≥ 0` with the integrand integrable;
`υ = u_T` with `μ = m` (when `m ∈ L^∞`) is the terminal inequality. It is false for data which
are not a weak solution, and it uses `AdmissibleBV` (which is satisfiable: the solution's own `u`
is admissible, `admissible_of_weak`). -/
def UpsilonImproved (D : Data d T α β b g) (m : Q d → ℝ) (gr : Q d → E d)
    (τ : SignedMeasure (Q d)) (a : UnitAddTorus (Fin d) → ℝ) : Prop :=
  ∀ (μt : Q d → ℝ), MemLp μt ⊤ (cylinderMeasure d T) →
    (∀ᵐ z ∂cylinderMeasure d T, 0 ≤ μt z) →
    ∀ (υ : Q d → ℝ) (gυ : Q d → E d) (τυ : SignedMeasure (Q d))
      (aυ bυ : UnitAddTorus (Fin d) → ℝ), AdmissibleBV D m υ gυ τυ aυ bυ →
      Integrable (UpsilonIntegrand D m gr τ μt gυ τυ) (cylinderMeasure d T) ∧
        0 ≤ (∫ z, UpsilonIntegrand D m gr τ μt gυ τυ z ∂cylinderMeasure d T) -
          ∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d

variable {D : Data d T α β b g} {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}

/-- The solution's own `u` is an admissible test value (`main.tex` 2589-2594): `Du ∈ L^α`
(`FourBounds`), `u_t^s ≥ 0` (`mu_improved_singular`), `u(T,·) ≤ u_T` (`mu_improved_terminal`),
`(-u_t^ac + H(Du,0))⁺ ∈ L^β'` with `ℓ = 0` (`FifthBound`), and the shifted energy bound
(`FourBounds`). -/
theorem admissible_of_weak (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) (h5 : FifthBound T β D.H gr τ) :
    AdmissibleBV D m u gr τ a bT := by
  have hβ := D.hβ
  refine ⟨hvi.2.2.1, hvi.2.2.2.1, h4.2.1, mu_improved_singular D hvi h4,
    mu_improved_terminal D hvi h4, ⟨fun _ => 0, memLp_const 0, ?_⟩, ?_⟩
  · have := (acPart_of_fifthBound hβ h5).2
    simpa using this
  · obtain ⟨C, hC, hs⟩ := h4.2.2.2
    exact ⟨C, hC, hs⟩

end Admissible

end

end Papers.GomesUcer2026
