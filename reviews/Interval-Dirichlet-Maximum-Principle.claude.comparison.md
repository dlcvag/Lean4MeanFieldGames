# Fidelity comparison: Interval-Dirichlet-Maximum-Principle

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is Brezis's Theorem 8.19 with the essential supremum and infimum of `f` replaced by every real a.e. upper and lower bound (equivalent, and it avoids Mathlib's junk `essSup`), for a weak `H^1` solution of (34) with boundary values `α, β`. Requiring only `H^1` instead of `H^2` is a true generalization (the source's proof uses only (34)). No `excess` hypothesis.

## Source premises (read before the Lean)

Brezis 2011, `literature/books/foundations/Brezis2011.pdf`, §8.5, printed pp. 229–230.

- `I = (0,1)`, `f ∈ L^2(I)`, `u ∈ H^2(I)` the solution of `−u'' + u = f` on `I`, `u(0) = α`, `u(1) = β` (32).
- Conclusion (33): for every `x ∈ I`, `min{α, β, inf_I f} ≤ u(x) ≤ max{α, β, sup_I f}`, with `sup`/`inf` the essential supremum/infimum, possibly `±∞` (footnote 16).
- The proof uses only (34): `∫ u'v' + ∫ uv = ∫ fv` for all `v ∈ H^1_0`, the boundary values, and continuity of `u` (Stampacchia truncation).
- Quantifiers: `∀ f, α, β, u`; pointwise conclusion, no constants.

## Note against source

Same statement, split into an upper bound for every real `M ≥ f` a.e. and a lower bound for every real `m ≤ f` a.e., on `[0,1]`. Disclosed. Equivalence: if `ess sup f < ∞`, take `M = ess sup f` (an a.e. bound); if `= ∞` the source's bound is trivial. Conversely each real `M ≥ ess sup f` gives a weaker bound. Endpoints `0, 1` are added and are trivial (`u(0) = α`, `u(1) = β`).

## Lean against note

Challenge `Challenges.PDEBase.Elliptic.IntervalDirichlet` and `lean/PDEBase/Elliptic/IntervalDirichlet.lean` line 900 have identical signatures. `H^1` and `H^1_0` are encoded inline exactly as in Proposition 8.15 (continuous representative, `L^2` weak derivative against `C^1_c((0,1))` with `tsupport ⊆ Ioo 0 1`). All integrands are products of `L^2(0,1)` functions, so integrable. The a.e. bounds are with respect to `volume.restrict (Ioo 0 1)`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `u, u', f : ℝ → ℝ`, `α β : ℝ` | source | solution, its derivative, data |
| `hu_cont : ContinuousOn u (Icc 0 1)` | source | continuous representative of `u ∈ H^1` |
| `hu0 : u 0 = α`, `hu1 : u 1 = β` | source | (32) boundary values |
| `hu : MemLp u 2`, `hu' : MemLp u' 2` | source | `u ∈ H^1` |
| `hf : MemLp f 2` | source | `f ∈ L^2(I)` |
| `hu_weak` | source | `u'` is the weak derivative of `u` |
| `hu_sol` | source | (34), the identity the source's proof uses |
| `u ∈ H^1` rather than `u ∈ H^2` | ruled | plan.md section 14 (most general version, weakest hypotheses); sketch below |
| `M`, `∀ᵐ x, f x ≤ M` | source | `sup_I f` (essential), real case |
| `m`, `∀ᵐ x, m ≤ f x` | source | `inf_I f` (essential), real case |

Sketch: (34) with `u ∈ H^1` already forces `u ∈ H^2` (Brezis p. 222: `∫ u'φ' = ∫ (f − u)φ` for `φ ∈ C^1_c`), so the classes coincide; and directly, with `K = max{α, β, M}`, the source's argument tests (34) with `v = G(u − K) ∈ H^1_0`, giving `∫ G'(u−K) u'^2 + ∫ (u − K) G(u − K) = ∫ (f − K) G(u − K) ≤ 0`, so `(u − K)G(u − K) = 0` a.e. and, by continuity, `u ≤ K` on `[0,1]`. The lower bound follows from `−u`, `−f`.

## Constants and witnesses

None.

## Vacuity

Satisfiable by any classical solution (e.g. `f ≡ 0`, `α = β = 0`, `u ≡ 0`). Each bound is non-vacuous when `f` is essentially bounded on that side. No division, no `essSup`, no `Classical.choose`, no project definitions.
