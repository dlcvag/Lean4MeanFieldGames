# Fidelity audit of `Sobolev-Spaces-Open-Sets`

## Premises from the source

- **Evans (2010), §5.2.2 (pp. 258–259)**:
  - For an open set $U \subseteq \mathbb{R}^d$, $1 \le p \le \infty$, and $k \in \mathbb{N}$:
    - $W^{1,p}(U)$ consists of $u \in L^p(U)$ having a weak gradient $\nabla u \in L^p(U; \mathbb{R}^d)$, equipped with the Sobolev norm.
    - $W_0^{1,p}(U)$ is the closure of $C_c^\infty(U)$ in $W^{1,p}(U)$.
    - $W^{k,p}(U)$ consists of functions whose weak derivatives up to order $k$ belong to $L^p(U)$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type u_1}` with `[MeasurableSpace E]`, `[NormedAddCommGroup E]`, `[InnerProductSpace ℝ E]`, `[FiniteDimensional ℝ E]`, `[BorelSpace E]` | `ruled` | `docs/SPEC_CHANGES.md` (25 November 2026, "owner ruling on the setting of the TauCeti Sobolev spaces"): permits any finite-dimensional real inner-product space `E`. |
| `(mu : Measure E)`, `[mu.IsAddHaarMeasure]` | `ruled` | `docs/SPEC_CHANGES.md` (25 November 2026, same owner ruling): permits any additive Haar measure `mu`. |
| `(Omega : Opens E)` | `source` | Open set $U$. |
| `(p : ENNReal)`, `[Fact (1 ≤ p)]` | `source` | Sobolev exponent $1 \le p \le \infty$. |
| `(k : ℕ)` in `Wkp` | `source` | Sobolev order $k \in \mathbb{N}$. |

## Definition verdicts

- **Body:** Exact. `W1p`, `w1p0Submodule`, and `Wkp` are thin `abbrev`s for `TauCeti.W1p`, `TauCeti.w1p0Submodule`, and `TauCeti.Wkp` at the pinned TauCeti revision.
- **Carrier / type:** `W1p` is a `Submodule ℝ (TauCeti.Sobolev1JetLp mu Omega p)` (a Banach space of $(u, \nabla u)$ pairs in $L^p$); `w1p0Submodule` is a `Submodule ℝ (W1p mu Omega p)` (the closure of $C_c^\infty(\Omega)$); `Wkp` is the recursive order-$k$ Sobolev space.
- **Representative independence:** Completely representative-independent (elements are $L^p$ equivalence classes of values and weak derivatives).
- **Characterization:** Characterizes Evans's $W^{1,p}(\Omega)$, $W_0^{1,p}(\Omega)$, and $W^{k,p}(\Omega)$ (with the equivalent pair-$L^p$ norm and full iterated weak derivatives, both documented in Fidelity).
- **Arbitrary choices:** None.

## Source vs. note vs. Lean

- Source against note: Accurately describes all three spaces and documents in Fidelity the TauCeti abbreviations, norm equivalence, iterated derivatives, and the 25 November 2026 owner ruling.
- Note against Lean: `W1p`, `w1p0Submodule`, and `Wkp` in `AnalysisBase.Interface.Sobolev.WholeSpace` match the note's Statement verbatim.
- Vacuity / junk values: Non-vacuous. No junk values.

## Mechanical warnings

`mfg.py coherence` reports no mechanical warnings for `Sobolev-Spaces-Open-Sets`.

Verdict: PASS
