# Fidelity comparison: Interval-Dirichlet-Weak-Solution

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is Brezis's Proposition 8.15 in full: for `f ∈ L^2(0,1)` there is a weak solution `u ∈ H^1_0(0,1)` of (15), it minimizes the Dirichlet energy over `H^1_0`, and it is unique. `H^1_0` is written inline as a continuous representative vanishing at `0, 1` with an `L^2` weak derivative tested against `C^1_c(0,1)`, which is exactly Brezis's `H^1_0` (Theorem 8.12). No `excess` hypothesis.

## Source premises (read before the Lean)

Brezis, *Functional Analysis, Sobolev Spaces and PDE*, 2011, `literature/books/foundations/Brezis2011.pdf`, §8.4, printed p. 221; definitions in §8.2–8.3.

- `I = (0,1)`. `H^1(I) = {u ∈ L^2 : ∃ g ∈ L^2, ∫ u φ' = −∫ g φ ∀ φ ∈ C^1_c(I)}`; every element has a continuous representative on `Ī`.
- `H^1_0(I)`: closure of `C^1_c(I)` in `H^1`; equivalently (Theorem 8.12) `u ∈ H^1` with `u = 0` on `∂I`.
- Weak solution of (14): `u ∈ H^1_0` with `∫ u'v' + ∫ uv = ∫ fv` for all `v ∈ H^1_0` (15).
- Proposition 8.15: for every `f ∈ L^2(I)` there is a unique solution `u ∈ H^1_0` of (15), and `u` is obtained by `min_{v ∈ H^1_0} ½∫(v'^2 + v^2) − ∫fv`.
- Quantifiers: `∀ f ∃! u`; no constants.

## Note against source

The note states existence, the weak equation, energy minimization and uniqueness (pointwise for the continuous representative, a.e. for the derivative). It discloses the inline encoding. Nothing restricted or lost.

## Lean against note

Challenge `Challenges.PDEBase.Elliptic.IntervalDirichlet` and `lean/PDEBase/Elliptic/IntervalDirichlet.lean` line 445 have identical signatures.

- Test functions: `ContDiff ℝ 1 φ`, `HasCompactSupport φ`, `tsupport φ ⊆ Ioo 0 1`, i.e. `C^1_c((0,1))` extended by zero (the `tsupport ⊆ Ω` trap is avoided).
- Admissible pairs: `v` continuous on `[0,1]`, `v 0 = v 1 = 0`, `v, v' ∈ L^2(0,1)`, weak-derivative identity. Since every `H^1` class has a continuous representative, requiring continuity restricts no class, and with Theorem 8.12 this is `H^1_0`.
- Integrals are interval integrals over `(0,1]`, a.e. equal to `(0,1)`. Every integrand is a product of `L^2(0,1)` functions or a square of one, so integrable: no junk `0`.
- Uniqueness: `v = u` on `[0,1]` (continuous representatives agreeing a.e. agree everywhere on `[0,1]`) and `v' = u'` a.e., the right notion for weak derivatives.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `f : ℝ → ℝ` | source | right-hand side |
| `hf : MemLp f 2 (volume.restrict (Ioo 0 1))` | source | `f ∈ L^2(I)` |
| `u, u'` (existential) | source | the solution and its weak derivative |
| `ContinuousOn u (Icc 0 1)`, `u 0 = 0`, `u 1 = 0` | source | `u ∈ H^1_0` via its continuous representative |
| `MemLp u 2`, `MemLp u' 2` | source | `u ∈ H^1` |
| weak-derivative identity for `u` | source | definition of `H^1` |
| test pairs `v, v'` with continuity, zero ends, `L^2`, weak-derivative identity | source | `v ∈ H^1_0` |
| weak equation | source | (15) |
| energy inequality | source | Dirichlet's principle |
| uniqueness clause (with pairs `w, w'` as tests) | source | uniqueness in Proposition 8.15 |
| `φ` with `ContDiff ℝ 1`, `HasCompactSupport`, `tsupport ⊆ Ioo 0 1` | source | `C^1_c(I)` in the definition of `H^1` |

## Constants and witnesses

The witnesses `u, u'` depend on `f` only, as in the source. No constants.

## Vacuity

`f ≡ 0` with `u = u' = 0` satisfies everything; the admissible class contains `C^1_c(0,1)`. The only division is `1/2`. No `Classical.choose`, no project definitions. `MemLp u 2` is implied by continuity on `[0,1]` and is harmless.
