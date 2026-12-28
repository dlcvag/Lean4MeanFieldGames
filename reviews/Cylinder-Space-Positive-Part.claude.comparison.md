# Fidelity comparison: Cylinder-Space-Positive-Part

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is Evans–Gariepy Theorem 4.4(iii) (formulas for `Df^+`, `Df^-`, `D|f|`) for one spatial partial derivative on the periodic cylinder `(0,T) × 𝕋^d`, with weak derivatives in the project's approved cylinder sense (decision D3). Assuming only the `i`-th weak derivative, rather than all of `Df`, is a true generalization (sketch below). The formulas, signs and junk-free `if` branches match the source. No `excess` hypothesis.

## Source premises (read before the Lean)

Evans–Gariepy 2015, `literature/books/foundations/EvansGariepy2015.pdf`.

- Definition 4.1 (p. 143): `f ∈ L^1_loc(U)`, `g_i ∈ L^1_loc(U)` with `∫ f φ_{x_i} = −∫ g_i φ` for all `φ ∈ C^1_c(U)`; uniqueness a.e.
- Theorem 4.4(iii) (p. 153): `U ⊂ ℝ^n` open, `f ∈ W^{1,p}(U)`. Then `f^+, f^-, |f| ∈ W^{1,p}(U)` and `Df^+ = Df` a.e. on `{f > 0}`, `0` a.e. on `{f ≤ 0}`; `Df^- = 0` a.e. on `{f ≥ 0}`, `−Df` a.e. on `{f < 0}`; `D|f| = Df` on `{f > 0}`, `0` on `{f = 0}`, `−Df` on `{f < 0}`. Here `f^- = max(−f, 0)` (p. 294 notation).
- Quantification: for every `f ∈ W^{1,p}(U)`, componentwise for each `i`. No constants.
- Brezis is also cited; the Evans–Gariepy statement suffices for the comparison.

## Project definitions used (`lean/AnalysisBase/Spec/Sobolev/Cylinder.lean`)

- `cylinderMeasure d T = (volume.restrict (Ioo 0 T)).prod (torusMeasure d)`, the product of Lebesgue measure on `(0,T)` and normalized Haar measure on `𝕋^d`. For `T ≤ 0` it is 0.
- `C1PeriodicTest d`: `φ : ℝ × ℝ^d → ℝ`, `ContDiff ℝ 1`, integer-periodic in `x` for every `t`. Evaluated on the cylinder through the measurable cell section; `spaceDeriv i` is `∂_{x_i}φ` there.
- `HasWeakSpaceDeriv i f g` := `Integrable f μ_{d,T}` ∧ `Integrable g μ_{d,T}` ∧ `∀ φ, ∫ g φ = −∫ f ∂_{x_i}φ` (no vanishing at the time faces).
- Adopted by decision D3 (`pending_decisions.md` line 13) and logged in `docs/SPEC_CHANGES.md`, section "3 November 2026: torus, cylinder and BV definitions, decisions D1–D4".

Testing against periodic `C^1` functions not vanishing at `t = 0, T` is equivalent, for `L^1` functions, to testing against `C^1_c((0,T) × 𝕋^d)`: multiply a test by a cutoff `χ_ε(t)`; no derivative of `χ_ε` appears in a spatial pairing, and dominated convergence gives the limit. So the predicate is the standard `L^1` weak `x_i`-derivative on the cylinder.

## Note against source

The note states the three formulas for the `i`-th weak spatial derivative on `(0,T) × 𝕋^d`, linking the D3 definitions. Domain changed from open `U ⊂ ℝ^n` to the periodic cylinder (an approved setting), `p = 1` (global integrability), and one partial derivative assumed instead of all. These are generalizations or the approved concrete setting.

## Lean against note

Identical to the challenge `Challenges.AnalysisBase.Sobolev.CylinderLattice` and to `lean/AnalysisBase/Sobolev/CylinderLattice.lean` line 811 (checked). Derivatives: `if 0 < f z then g z else 0`; `if f z < 0 then −g z else 0`; `if 0 < f z then g z else if f z < 0 then −g z else 0`. These are the source's case formulas exactly, with `max (−f z) 0 = f^-`.

## Proof sketch (single-direction generalization)

Let `Φ ∈ C^1(ℝ)`, `Φ(0) = 0`, `|Φ'| ≤ M`. If `∂_i f = g` weakly with `f, g ∈ L^1`, then `∂_i Φ(f) = Φ'(f) g`: mollify `f` (periodic in `x`, and in `t` with radius smaller than the distance of a test's time support from the faces, using the cutoff equivalence above); `∂_i f_k = ρ_k * g`, `f_k → f` and `ρ_k * g → g` in `L^1` and a.e. along a subsequence; pass to the limit in `∫ Φ(f_k) ∂_iφ = −∫ Φ'(f_k)(ρ_k * g) φ` using `|Φ'(f_k)ρ_k*g − Φ'(f)g| ≤ M|ρ_k*g − g| + |Φ'(f_k) − Φ'(f)||g|` and dominated convergence. Only the `x_i`-derivative is used. Then take `Φ_ε` with `Φ_ε = 0` on `(−∞,0]`, `0 ≤ Φ_ε' ≤ 1`, `Φ_ε' → 1_{(0,∞)}`, `Φ_ε → (·)^+`, and pass `ε → 0` by dominated convergence. `f^- = (−f)^+` and `|f| = f^+ + f^-` give the rest. True.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | ruled | cylinder setting `(0,T) × 𝕋^d`: plan.md section 14 (Sobolev spaces on space-time cylinders) and decision D3 (`pending_decisions.md` line 13; `docs/SPEC_CHANGES.md`, 3 November 2026) |
| `T : ℝ` | ruled | same; `T ≤ 0` gives the zero measure and a trivial statement (plan.md section 14; decision D3; docs/SPEC_CHANGES.md`, 3 November 2026) |
| `i : Fin d` | source | coordinate `x_i` |
| `f g : ℝ × UnitAddTorus (Fin d) → ℝ` | source | `f` and `f_{x_i}` |
| `hfg` field `Integrable f μ_{d,T}` | ruled | D3 definition (`docs/SPEC_CHANGES.md`, 3 November 2026); `L^1` on the finite-measure cylinder, the `p = 1` case of `W^{1,p}` |
| `hfg` field `Integrable g μ_{d,T}` | ruled | same (docs/SPEC_CHANGES.md`, 3 November 2026) |
| `hfg` field `∀ φ : C1PeriodicTest d, ∫ g φ = −∫ f ∂_{x_i}φ` | source | Definition 4.1 on the cylinder (equivalent to `C^1_c` tests, see above); one direction only is a generalization by the sketch, plan.md section 14 |

## Vacuity and junk values

The predicate bundles integrability of `f` and `g`, and tests and their derivatives are bounded, so neither side of a pairing is a junk integral. The conclusion's predicates also assert integrability of the new functions, which holds. `if` branches are explicit, not defaults. Satisfiable with `T > 0`, `d ≥ 1`, `f` smooth periodic.

## Constants and witnesses

None; the derivatives are given explicitly.
