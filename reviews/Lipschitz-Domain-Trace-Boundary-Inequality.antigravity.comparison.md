# Fidelity audit of `Lipschitz-Domain-Trace-Boundary-Inequality`

Rechecked on 3 December 2026; the statement is unchanged.

## Premises from the source

- This note is a `project-lemma` connecting `BoundaryLEOn` (from Gilbarg & Trudinger §8.1 / §8.10, `Boundary-Inequality-Sobolev-Sense`) with the boundary trace operator `T` (`Lipschitz-Domain-Trace`):
  - Let $\Omega \subseteq \mathbb{R}^{n+1}$ be a bounded open set with Lipschitz boundary, $1 \le p < \infty$, $T : W^{1,p}(\Omega) \to L^p(\partial\Omega, \sigma)$ a trace operator, $u \in W^{1,p}(\Omega)$, $k \in \mathbb{R}$, and $B \subseteq \mathbb{R}^{n+1}$ open.
  - Conclusion: `BoundaryLEOn u k B` holds if and only if $T u \le k$ $\sigma$-a.e. on $\partial\Omega \cap B$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $d = n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{Ω : Opens (Ambient (n + 1))}` | `source` | Open set $\Omega \subseteq \mathbb{R}^{n+1}$. |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | `source` | Boundedness of $\Omega$. |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` | `source` | Lipschitz boundary condition. |
| `{p : ℝ≥0∞}`, `[Fact (1 ≤ p)]` | `source` | Sobolev exponent $1 \le p$. |
| `(hp : p ≠ ⊤)` | `ruled` | `plan.md` section 14 ("Endpoints") and `docs/SPEC_CHANGES.md` (1 December 2026): fails at $p = \infty$ (on $\Omega = (-2, 2)$, $B = (-3/2, 3/2)$, $k = 0$, the tent $u(x) = \max(0, 1 - \operatorname{abs}(x)) \in W^{1,\infty}(\Omega)$ has $Tu = 0 \le 0$ on $\partial\Omega \cap B = \emptyset$, yet `BoundaryLEOn u 0 B` fails since $u$ is not $C^1$). |
| `{T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure Ω)}`, `(hT : IsBoundaryTrace Ω p T)` | `source` | Boundary trace operator $T$. |
| `(u : W1p volume Ω p)` | `source` | Sobolev function $u \in W^{1,p}(\Omega)$. |
| `(k : ℝ)` | `source` | Real level $k$. |
| `(B : Opens (Ambient (n + 1)))` | `ruled` | `docs/SPEC_CHANGES.md` (25 November 2026, "the portion `B` in `BoundaryLEOn` becomes open"): open set determining the relatively open portion $\partial\Omega \cap B$. |

## Theorem verdicts (constants and witnesses)

No existential constants; the conclusion is an `↔` equivalence.

## Source vs. note vs. Lean

- Source against note: Project lemma; the Fidelity section honestly distinguishes `BoundaryLEOn` (Gilbarg–Trudinger style) from Kinderlehrer–Stampacchia's Definition 5.1 (capacity-sensitive).
- Note against Lean: `IsBoundaryTrace.boundaryLEOn_iff` matches the note's Statement and `Challenges.AnalysisBase.Sobolev.LipschitzTrace` verbatim.
- Vacuity / junk values: Non-vacuous (e.g. unit ball, $u = 0, k = 0$). No junk values.

## Mechanical warnings

`mfg.py coherence` reports no argumentless `Prop` in closure. It reports three missing wikilinks (`Boundary-Trace-Definitions`, `Lipschitz-Boundary`, `Sobolev-Spaces-Open-Sets`), which is a vault-linking issue rather than a mathematical fidelity issue.

Verdict: PASS
