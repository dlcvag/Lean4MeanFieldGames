# Fidelity comparison: Cylinder-Time-Positive-Part

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is Evans–Gariepy Theorem 4.4(iii) for the time partial derivative on `(0,T) × 𝕋^d`, with the weak time derivative in the approved D3 sense (periodic `C^1` tests vanishing at `t = 0` and `t = T`). Assuming only the time derivative is a true generalization (sketch below). Formulas and signs match. No `excess` hypothesis. One prose slip in the note (below) does not affect the statement.

## Source premises (read before the Lean)

Evans–Gariepy 2015, `literature/books/foundations/EvansGariepy2015.pdf`.

- Definition 4.1 (p. 143): weak partial derivative of `f ∈ L^1_loc(U)` against `φ ∈ C^1_c(U)`.
- Theorem 4.4(iii) (p. 153): for `f ∈ W^{1,p}(U)`, `Df^+ = Df` on `{f > 0}` and `0` on `{f ≤ 0}`; `Df^- = −Df` on `{f < 0}` and `0` on `{f ≥ 0}`; `D|f| = Df`, `0`, `−Df` on `{f > 0}`, `{f = 0}`, `{f < 0}`. `f^- = max(−f, 0)`.
- Brezis Corollary 8.11 is the one-dimensional chain rule; Evans–Gariepy suffices.
- For all `f`, componentwise; no constants.

## Project definitions used (`lean/AnalysisBase/Spec/Sobolev/Cylinder.lean`)

- `cylinderMeasure d T = (volume|(0,T)) ⊗ torusMeasure d`.
- `C1PeriodicTest d`: `C^1` on `ℝ × ℝ^d`, integer-periodic in `x`. `InteriorTime T`: `φ(0,·) = 0` and `φ(T,·) = 0`.
- `HasWeakTimeDeriv f g` := `Integrable f` ∧ `Integrable g` ∧ `∀ φ, φ.InteriorTime T → ∫ g φ = −∫ f ∂_tφ`.
- Decision D3 (`pending_decisions.md` line 13), `docs/SPEC_CHANGES.md` "3 November 2026".

Tests that only vanish at the faces are equivalent, for `f ∈ L^1`, to `C^1_c((0,T))` tests in time: `φχ_ε` has `|φ ∂_tχ_ε| ≤ C` (since `|φ(t,x)| ≤ C t` near `0`, similarly near `T`) supported on sets of measure `O(ε)`, so `∫ f φ ∂_tχ_ε → 0` by dominated convergence. The predicate is the standard `L^1` weak `t`-derivative.

## Note against source

States the three formulas for the weak time derivative on the cylinder. Generalizations: one partial derivative only; approved cylinder setting; `p = 1`.

Prose slip: the note's vacuity check says the tests are "compactly supported smooth cylinder test functions"; the D3 definition uses periodic `C^1` tests vanishing at the two time faces. By the equivalence above this does not change meaning, but the sentence is inaccurate and could be corrected.

## Lean against note

Identical to the challenge `Challenges.AnalysisBase.Sobolev.CylinderLattice` and to `lean/AnalysisBase/Sobolev/CylinderLattice.lean` line 787 (checked). Derivative expressions as in the source with `max (−f z) 0 = f^-`.

## Proof sketch

As for the spatial case: for `Φ ∈ C^1`, `Φ(0) = 0`, `|Φ'| ≤ M`, mollify `f` in `(t, x)` (periodically in `x`; in `t` with radius below the distance of a compactly supported test's time support from the faces, after the reduction above). `∂_t f_k = ρ_k * g` on the test's support, `L^1` and a.e. convergence along a subsequence, and dominated convergence give `∂_t Φ(f) = Φ'(f) g`. Then `Φ_ε → (·)^+` with `Φ_ε' → 1_{(0,∞)}` and `0 ≤ Φ_ε' ≤ 1` gives `f^+`; `f^- = (−f)^+`; `|f| = f^+ + f^-`. Only the time derivative is used. True.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | ruled | cylinder setting: plan.md section 14 and decision D3 (`pending_decisions.md` line 13; `docs/SPEC_CHANGES.md`, 3 November 2026) |
| `T : ℝ` | ruled | same; `T ≤ 0` is trivial (plan.md section 14; decision D3; docs/SPEC_CHANGES.md`, 3 November 2026) |
| `f g : ℝ × UnitAddTorus (Fin d) → ℝ` | source | `f` and `f_t` |
| `hfg` field `Integrable f μ_{d,T}` | ruled | D3 definition, `docs/SPEC_CHANGES.md` 3 November 2026; `p = 1` case |
| `hfg` field `Integrable g μ_{d,T}` | ruled | same (docs/SPEC_CHANGES.md` 3 November 2026) |
| `hfg` field `∀ φ, φ.InteriorTime T → ∫ g φ = −∫ f ∂_tφ` | source | Definition 4.1 for the time coordinate (equivalent to `C^1_c` tests); one direction only is a generalization by the sketch, plan.md section 14 |

## Vacuity and junk values

Integrability is bundled; tests and their time derivatives are bounded on the cylinder; no junk integrals. Explicit `if` branches. Satisfiable for `T > 0`.

## Constants and witnesses

None.
