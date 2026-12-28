# Fidelity comparison: Interval-Dirichlet-Comparison

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is Brezis's Corollary 8.20 (i)–(iii) for a solution of (34) with boundary values `α, β`; (ii) is stated with every real a.e. bound `M` of `|f|` in place of `‖f‖_∞`, which is equivalent, and (iii) with `‖u‖_{L^∞(∂I)} = max{|α|, |β|}`. No `excess` hypothesis.

## Source premises (read before the Lean)

Brezis 2011, `literature/books/foundations/Brezis2011.pdf`, §8.5, printed p. 230.

- "Let `u` be a solution of (34)", i.e. `u ∈ H^1(I)` (with boundary values, in the setting of (32)) satisfying `∫ u'v' + ∫ uv = ∫ fv` for all `v ∈ H^1_0`, `f ∈ L^2(I)`, `I = (0,1)`.
- (i) `u ≥ 0` on `∂I` and `f ≥ 0` on `I` ⇒ `u ≥ 0` on `I`.
- (ii) `u = 0` on `∂I`, `f ∈ L^∞(I)` ⇒ `‖u‖_{L^∞(I)} ≤ ‖f‖_{L^∞(I)}`.
- (iii) `f = 0` on `I` ⇒ `‖u‖_{L^∞(I)} ≤ ‖u‖_{L^∞(∂I)}`.
- Statements about `f` are a.e. (`f ∈ L^2`).

## Note against source

States the three parts with a.e. hypotheses on `f`, pointwise conclusions on `[0,1]` for the continuous `u`, and discloses the `M` form of (ii). Since `u` is continuous, `‖u‖_{L^∞(I)} = max_{[0,1]} |u|`, so pointwise bounds are the source's. Nothing lost.

## Lean against note

Challenge and `lean/PDEBase/Elliptic/IntervalDirichlet.lean` line 945 have identical signatures. Hypotheses are the same inline `H^1`/`H^1_0` encoding as Proposition 8.15 (checked there). (ii): for `f ∈ L^∞`, `M = ‖f‖_∞` satisfies `abs f ≤ M` a.e., giving the source's bound; for `M < 0` the hypothesis is impossible on a set of positive measure, so nothing junk is asserted. (iii): `max |α| |β|` is `‖u‖_{L^∞(∂I)}` since `∂I = {0, 1}`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `u, u', f`, `α, β` | source | solution, derivative, data |
| `hu_cont`, `hu0`, `hu1` | source | continuous representative and boundary values of `u` |
| `hu`, `hu'` | source | `u ∈ H^1` |
| `hf : MemLp f 2` | source | `f ∈ L^2` |
| `hu_weak` | source | weak derivative |
| `hu_sol` | source | (34) |
| (i) `0 ≤ α`, `0 ≤ β`, `0 ≤ f` a.e. | source | `u ≥ 0` on `∂I`, `f ≥ 0` |
| (ii) `M`, `α = 0`, `β = 0`, `abs f ≤ M` a.e. | source | `u = 0` on `∂I`, `f ∈ L^∞`, `‖f‖_∞` |
| (iii) `f = 0` a.e. | source | `f = 0` on `I` |

## Constants and witnesses

None.

## Vacuity

Satisfiable by `u ≡ 0`, `f ≡ 0`, `α = β = 0`, and non-trivially by classical solutions with nonzero data. No division, no `Classical.choose`, no project definitions.
