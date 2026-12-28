# Fidelity audit of `Lipschitz-Domain-Surface-Measure-Finite`

## Premises from the source

- **Evans and Gariepy (2015), §4.3 & §5.8, Theorem 5.16**:
  - Standing assumption (§4.1): $U \subseteq \mathbb{R}^d$ ($d \ge 1$) is open.
  - Hypotheses: $U$ is bounded and $\partial U$ is Lipschitz.
  - Conclusion: $\mathcal{H}^{d-1}(\partial U) < \infty$, i.e., the surface measure $\mathcal{H}^{d-1} \llcorner \partial U$ is finite.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $d = n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{Ω : Opens (Ambient (n + 1))}` | `source` | Open set $U \subseteq \mathbb{R}^{n+1}$. |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | `source` | Boundedness of $U$. |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` | `source` | Lipschitz boundary $\partial U$. |

## Theorem verdicts (constants and witnesses)

No existential constants; the conclusion is `IsFiniteMeasure (boundaryMeasure Ω)`.

## Source vs. note vs. Lean

- Source against note: Accurately states that a bounded open set with Lipschitz boundary has finite surface measure $\mathcal{H}^n(\partial\Omega) < \infty$, as used in Evans–Gariepy §4.3 and §5.8.
- Note against Lean: `isFiniteMeasure_boundaryMeasure_of_hasLipschitzBoundary` matches the note's Statement and `Challenges.AnalysisBase.Sobolev.LipschitzTrace` verbatim.
- Vacuity / junk values: Non-vacuous (e.g. unit ball). No junk values.

## Mechanical warnings

`mfg.py coherence` reports no mechanical warnings for `Lipschitz-Domain-Surface-Measure-Finite`.

Verdict: PASS
