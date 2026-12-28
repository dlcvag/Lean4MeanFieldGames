# Fidelity audit of `Lipschitz-Domain-Trace-Top`

Rechecked on 3 December 2026; the statement is unchanged.

## Premises from the source

- This note is a `project-lemma` giving the $p = \infty$ endpoint of `Lipschitz-Domain-Trace` (Evans & Gariepy §4.3 Theorem 4.6(i) states $1 \le p < \infty$; added per `docs/SPEC_CHANGES.md`, 1 December 2026):
  - Let $\Omega \subseteq \mathbb{R}^{n+1}$ be a bounded open set with Lipschitz boundary.
  - Conclusion: There exists a unique bounded linear operator $T : W^{1,\infty}(\Omega) \to L^\infty(\partial\Omega, \mathcal{H}^n)$ satisfying `IsBoundaryTrace Ω ⊤ T`.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $d = n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{Ω : Opens (Ambient (n + 1))}` | `source` | Open set $\Omega \subseteq \mathbb{R}^{n+1}$. |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | `source` | Boundedness of $\Omega$. |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` | `source` | Lipschitz boundary condition. |
| `{T₁ T₂ : W1p volume Ω ⊤ →L[ℝ] Lp ℝ ⊤ (boundaryMeasure Ω)}`, `(h₁ : IsBoundaryTrace Ω ⊤ T₁)`, `(h₂ : IsBoundaryTrace Ω ⊤ T₂)` in `unique_top` | `source` | Two boundary trace operators at $p = \infty$. |

## Theorem verdicts (constants and witnesses)

- In `exists_isBoundaryTrace_top`, the witness `T : W1p volume Ω ⊤ →L[ℝ] Lp ℝ ⊤ (boundaryMeasure Ω)` depends only on `n, Ω` and is unique by `IsBoundaryTrace.unique_top`.

## Source vs. note vs. Lean

- Source against note: Project lemma (`docs/SPEC_CHANGES.md`, 1 December 2026); the note accurately explains why $p = \infty$ is proved separately via Morrey's inequality rather than density.
- Note against Lean: Both `exists_isBoundaryTrace_top` and `IsBoundaryTrace.unique_top` match the note's Statement and `Challenges.AnalysisBase.Sobolev.LipschitzTrace` verbatim.
- Vacuity / junk values: Non-vacuous (e.g. unit ball). No junk values.

## Mechanical warnings

`mfg.py coherence` reports no argumentless `Prop` in closure. It reports one missing wikilink (`Sobolev-Spaces-Open-Sets`), which is a vault-linking issue rather than a mathematical fidelity issue.

Verdict: PASS
