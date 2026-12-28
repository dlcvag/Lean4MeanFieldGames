# Fidelity audit of `Lipschitz-Domain-Trace-Maximum-Top`

Rechecked on 3 December 2026; the statement is unchanged.

## Premises from the source

- This note is a `project-lemma` giving the $p = \infty$ endpoint of `Lipschitz-Domain-Trace-Maximum` (added per `docs/SPEC_CHANGES.md`, 1 December 2026):
  - Let $\Omega \subseteq \mathbb{R}^{n+1}$ be a bounded open set with Lipschitz boundary, $T : W^{1,\infty}(\Omega) \to L^\infty(\partial\Omega, \sigma)$ a trace operator, $u \in W^{1,\infty}(\Omega)$, and $m \in \mathbb{R}$.
  - If $u \le m$ a.e. in $\Omega$, then $T u \le m$ $\sigma$-a.e. on $\partial\Omega$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $d = n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{Ω : Opens (Ambient (n + 1))}` | `source` | Open set $\Omega \subseteq \mathbb{R}^{n+1}$. |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | `source` | Boundedness of $\Omega$. |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` | `source` | Lipschitz boundary condition. |
| `{T : W1p volume Ω ⊤ →L[ℝ] Lp ℝ ⊤ (boundaryMeasure Ω)}`, `(hT : IsBoundaryTrace Ω ⊤ T)` | `source` | Boundary trace operator at $p = \infty$. |
| `(u : W1p volume Ω ⊤)` | `source` | Sobolev function $u \in W^{1,\infty}(\Omega)$. |
| `{m : ℝ}` | `source` | Upper bound level $m \in \mathbb{R}$. |
| `(hu : ∀ᵐ z ∂volume.restrict Ω, value u z ≤ m)` | `source` | Almost-everywhere upper bound $u \le m$ in $\Omega$. |

## Theorem verdicts (constants and witnesses)

No existential constants; the conclusion is `∀ᵐ z ∂boundaryMeasure Ω, T u z ≤ m`.

## Source vs. note vs. Lean

- Source against note: Project lemma (`docs/SPEC_CHANGES.md`, 1 December 2026); the note accurately states the level-$m$ form and notes its relation to `Lipschitz-Domain-Trace-Maximum`.
- Note against Lean: `IsBoundaryTrace.ae_le_of_ae_le_top` matches the note's Statement and `Challenges.AnalysisBase.Sobolev.LipschitzTrace` verbatim.
- Vacuity / junk values: Non-vacuous (e.g. unit ball, $u = 0, m = 0$). No junk values.

## Mechanical warnings

`mfg.py coherence` reports no argumentless `Prop` in closure. It reports three missing wikilinks (`Boundary-Trace-Definitions`, `Lipschitz-Boundary`, `Sobolev-Spaces-Open-Sets`), which is a vault-linking issue rather than a mathematical fidelity issue.

Verdict: PASS
