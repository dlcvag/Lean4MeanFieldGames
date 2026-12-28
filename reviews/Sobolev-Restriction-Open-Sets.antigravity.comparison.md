# Fidelity audit of `Sobolev-Restriction-Open-Sets`

## Premises from the source

- **Evans (2010), §5.2.2, p. 258**:
  - Weak derivatives on an open set $\Omega \subseteq \mathbb{R}^d$ are defined by integration against test functions in $C_c^\infty(\Omega)$. For an open subset $U \subseteq \Omega$, every $\varphi \in C_c^\infty(U)$ belongs to $C_c^\infty(\Omega)$, so restricting $u \in W^{1,p}(\Omega)$ ($1 \le p \le \infty$) to $U$ yields an element of $W^{1,p}(U)$ whose value and weak gradient agree a.e. on $U$ with those of $u$, defining a continuous linear map $W^{1,p}(\Omega) \to W^{1,p}(U)$ of norm at most $1$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type u_1}` with `[MeasurableSpace E]`, `[NormedAddCommGroup E]`, `[InnerProductSpace ℝ E]`, `[FiniteDimensional ℝ E]`, `[BorelSpace E]` | `ruled` | `docs/SPEC_CHANGES.md` (25 November 2026, "owner ruling on the setting of the TauCeti Sobolev spaces"): permits any finite-dimensional real inner-product space `E`. |
| `{mu : Measure E}`, `[mu.IsAddHaarMeasure]` | `ruled` | `docs/SPEC_CHANGES.md` (25 November 2026, same owner ruling): permits any additive Haar measure `mu`. |
| `{Omega : Opens E}` | `source` | Open set $\Omega$. |
| `{p : ℝ≥0∞}`, `[Fact (1 ≤ p)]` | `source` | Sobolev exponent $1 \le p \le \infty$. |
| `{U : Opens E}`, `(hU : U ≤ Omega)` | `source` | Smaller open set $U \subseteq \Omega$. |

## Definition verdicts

- **Body:** Exact. `abbrev w1p_restrictL (hU : U ≤ Omega) := TauCeti.W1p.restrictL hU`, which restricts both value and weak gradient to `mu.restrict U` as a continuous linear map of norm $\le 1$.
- **Carrier / type:** `W1p mu Omega p →L[ℝ] W1p mu U p`, matching the note's Statement.
- **Representative independence:** Completely representative-independent (`W1p` stores $L^p$ equivalence classes of value and gradient, restricted to `mu.restrict U`).
- **Characterization:** Characterizes the exact restriction operator $W^{1,p}(\Omega) \to W^{1,p}(U)$ (confirmed by `w1p_value_restrictL_ae` and `w1p_gradient_restrictL_ae`).
- **Arbitrary choices:** None.

## Source vs. note vs. Lean

- Source against note: Accurately states the restriction map, its norm bound $\le 1$, and documents the TauCeti abbreviation and the 25 November 2026 owner ruling in Fidelity.
- Note against Lean: `AnalysisBase.Sobolev.w1p_restrictL` matches the note's Statement verbatim.
- Vacuity / junk values: Non-vacuous. No junk values.

## Mechanical warnings

`mfg.py coherence` reports no mechanical warnings for `Sobolev-Restriction-Open-Sets`.

Verdict: PASS
