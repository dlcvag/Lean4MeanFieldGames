# Fidelity comparison: Interval-Neumann-Classical-Regularity

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is the classical-regularity clause of Brezis's Propositions 8.17 (`α = β = 0`) and 8.18, as the note says. The `L^2`/`H^2` parts are formalized in the homogeneous and inhomogeneous Neumann notes. For `f ∈ C([0,1])` and any `α, β` there is a `C^2` solution of `−u'' + u = f`, `u'(0) = α`, `u'(1) = β`. It satisfies the weak Neumann formulation with the boundary term `−αv(0) + βv(1)`, and it is unique among `C^2` solutions. No `excess` hypothesis, and the boundary derivatives are genuine.

## Source premises (read before the Lean)

Brezis 2011, `literature/books/foundations/Brezis2011.pdf`, §8.4, Examples 3–4, printed pp. 225–226.

- Problem (24): `−u'' + u = f` on `I = (0,1)`, `u'(0) = α`, `u'(1) = β`.
- Proposition 8.18: for `f ∈ L^2(I)` and `α, β ∈ ℝ` there is a unique `u ∈ H^2(I)` satisfying (24), obtained by minimizing `½∫(v'^2 + v^2) − ∫fv + αv(0) − βv(1)` over `H^1`. If in addition `f ∈ C(Ī)`, then `u ∈ C^2(Ī)`. Proposition 8.17 is the case `α = β = 0`.
- Weak form (proof of 8.18): `∫ u'v' + ∫ uv = ∫ fv − αv(0) + βv(1)` for all `v ∈ H^1(I)`.

## Note against source

Explicitly scoped to the classical-regularity clauses. It states existence, the pointwise equation on `[0,1]`, the weak formulation and uniqueness among `C^2` solutions, and discloses the global `C^2` encoding. The rest of 8.17 and 8.18 is covered by sibling notes in the same challenge (`interval_neumann_homogeneous_solution`, `interval_neumann_inhomogeneous_solution`), so nothing is silently lost.

## Lean against note

Challenge `Challenges.PDEBase.Elliptic.IntervalSturmLiouville` and `lean/PDEBase/Elliptic/IntervalSturmLiouville.lean` line 1643 have identical signatures.

- `ContDiff ℝ 2 u` on `ℝ` makes `deriv u 0`, `deriv u 1` two-sided genuine derivatives. For a `C^2(Ī)` function these agree with the one-sided derivatives of any `C^2` extension, so the Neumann conditions mean the source's. Uniqueness among global `C^2` `w` is uniqueness among `C^2(Ī)` solutions, since every `C^2([0,1])` function has a `C^2(ℝ)` extension.
- Weak formulation: test pairs `v, v' ∈ L^2` with the weak-derivative identity and `v` continuous on `[0,1]`, so `v 0`, `v 1` are values of the continuous representative. Every `H^1` class has one, so this is all of `H^1`. The sign check: `∫u'v' = [u'v]_0^1 − ∫u''v = βv(1) − αv(0) − ∫u''v`, which gives the stated identity.
- All integrands integrable; no junk derivatives (`φ ∈ C^1`, `u ∈ C^2`).

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `α β : ℝ` | source | Neumann data |
| `f`, `hf : ContinuousOn f (Icc 0 1)` | source | "if in addition `f ∈ C(Ī)`" |
| `u` (existential), `ContDiff ℝ 2 u`, `deriv u 0 = α`, `deriv u 1 = β`, equation on `Icc 0 1` | source | `C^2` solution of (24) |
| test pairs `v, v'` with continuity on `Icc 0 1`, `L^2`, weak derivative | source | `v ∈ H^1(I)` |
| weak identity with `− α * v 0 + β * v 1` | source | weak form in the proof of 8.18 |
| `w`, `ContDiff ℝ 2 w`, Neumann data, equation | source | uniqueness |
| `φ` (`ContDiff ℝ 1`, `HasCompactSupport`, `tsupport ⊆ Ioo 0 1`) | source | `C^1_c(I)` |

## Constants and witnesses

The witness `u` depends on `α, β, f`. No constants.

## Vacuity

Satisfiable (`α = β = 0`, `f ≡ 0`, `u ≡ 0`; or `f ≡ 1`, `u ≡ 1`). No division, no `Classical.choose`, no project definitions.
