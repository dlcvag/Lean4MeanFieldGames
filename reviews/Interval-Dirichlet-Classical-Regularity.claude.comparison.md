# Fidelity comparison: Interval-Dirichlet-Classical-Regularity

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: FAIL. The Lean is a correct and non-vacuous statement, but it is a strictly weaker target than the source it claims to be, and the note does not say so. The note says "This is Brezis (2011), … Proposition 8.16", and `paper_registry/inventory/Brezis2011-map.csv` records Proposition 8.16 as covered by this declaration. Proposition 8.16 is the inhomogeneous Dirichlet problem for every `f ∈ L^2(I)`: a unique solution `u ∈ H^2(I)`, obtained by minimizing the energy over `K = {v ∈ H^1 : v(0) = α, v(1) = β}`, and, if in addition `f ∈ C(Ī)`, `u ∈ C^2(Ī)`. The Lean assumes `f` continuous on `[0,1]` and so states only the last clause, with classical existence and uniqueness. The `L^2`/`H^2` existence and uniqueness and the Dirichlet principle over `K` are lost. No other note states them: Proposition 8.15 (`Interval-Dirichlet-Weak-Solution`) is only the homogeneous case. Counterexample to coverage: `f = 1_{(1/2,1)} ∈ L^2(0,1)`, `α = 0`, `β = 1`. Brezis gives a unique `H^2` solution and its variational characterization, but the Lean says nothing, since `ContinuousOn f (Icc 0 1)` fails. Fix: either restate the note's Fidelity to say it formalizes only the classical-regularity clause of Proposition 8.16, as `Interval-Neumann-Classical-Regularity` does for 8.17–8.18, and add a separate `L^2` inhomogeneous result, or strengthen the statement. Correct the inventory map row either way. Every binder below is justified; the failure is the loss from source to note.

## Source premises (read before the Lean)

Brezis 2011, `literature/books/foundations/Brezis2011.pdf`, §8.4, Example 1, printed p. 222.

- Problem (16): `−u'' + u = f` on `I = (0,1)`, `u(0) = α`, `u(1) = β`, with `α, β ∈ ℝ`.
- Proposition 8.16: given `α, β ∈ ℝ` and `f ∈ L^2(I)`, there is a unique `u ∈ H^2(I)` satisfying (16), and `u` is obtained by `min_{v ∈ H^1, v(0) = α, v(1) = β} ½∫(v'^2 + v^2) − ∫fv`. If in addition `f ∈ C(Ī)`, then `u ∈ C^2(Ī)`.
- Step A (p. 221): every classical solution is a weak solution.
- Quantifiers: `∀ α β f ∃! u`; no constants.

## Note against source

The note keeps only `f ∈ C([0,1])`. It states existence of a `C^2` solution with the boundary values and the pointwise equation on `[0,1]`, the weak equation against `H^1_0` tests, and uniqueness among `C^2` solutions. It discloses the global `C^2` encoding but not that the `f ∈ L^2` case and the minimization are omitted. This is the failure.

## Lean against note

Challenge `Challenges.PDEBase.Elliptic.IntervalDirichlet` and `lean/PDEBase/Elliptic/IntervalDirichlet.lean` line 619 have identical signatures, and the note matches the Lean.

- Global `ContDiff ℝ 2 u` makes `deriv u` and `deriv (deriv u)` genuine on `[0,1]`, endpoints included. Uniqueness among global `C^2` `w` loses nothing against `C^2(Ī)`, since any `C^2([0,1])` function extends to a `C^2(ℝ)` one (e.g. by Taylor polynomials at the ends). For continuous `f`, any `H^2` solution is `C^2(Ī)`, so this uniqueness is the source's for that case.
- The weak-equation clause uses the inline `H^1_0` encoding of Proposition 8.15 (continuous representative vanishing at `0, 1`, `L^2` weak derivative against `C^1_c((0,1))` with `tsupport ⊆ Ioo 0 1`). All integrands are integrable: no junk `0`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `α β : ℝ` | source | boundary values in (16) |
| `f : ℝ → ℝ` | source | right-hand side |
| `hf : ContinuousOn f (Icc 0 1)` | source | the "if in addition `f ∈ C(Ī)`" clause; it is also the restriction that loses the `L^2` case (see verdict) |
| `u` (existential), `ContDiff ℝ 2 u`, `u 0 = α`, `u 1 = β`, equation on `Icc 0 1` | source | classical solution of (16) |
| test pairs `v, v'` (continuity, zero ends, `L^2`, weak derivative) | source | `v ∈ H^1_0`, Step A |
| `w`, `ContDiff ℝ 2 w`, boundary values, equation | source | uniqueness |
| `φ` (`ContDiff ℝ 1`, `HasCompactSupport`, `tsupport ⊆ Ioo 0 1`) | source | `C^1_c(I)` |

## Constants and witnesses

The witness `u` depends on `α, β, f`, as in the source.

## Vacuity

Satisfiable (`f ≡ 0`, `α = β = 0`, `u ≡ 0`). No division, no `Classical.choose`, no project definitions.
