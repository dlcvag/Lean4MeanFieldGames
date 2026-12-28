# Fidelity audit of `Lipschitz-Domain-Trace-Composition-Top`

Rechecked on 3 December 2026; the statement is unchanged.

## Premises from the source

- This note is a `project-lemma` giving the $p = \infty$ endpoint of `Lipschitz-Domain-Trace-Composition` (motivated by Kinderlehrer & Stampacchia 2000, Chapter II, Appendix A, Theorem A.1, p. 50, which treats composition/truncation inside $\Omega$ for $1 \le s \le \infty$; added per `docs/SPEC_CHANGES.md`, 1 December 2026):
  - Let $\Omega \subseteq \mathbb{R}^{n+1}$ be a bounded open set with Lipschitz boundary, $T : W^{1,\infty}(\Omega) \to L^\infty(\partial\Omega, \sigma)$ a trace operator, $\theta : \mathbb{R} \to \mathbb{R}$ Lipschitz, and $u, v \in W^{1,\infty}(\Omega)$.
  - If $v = \theta \circ u$ a.e. in $\Omega$, then $Tv = \theta \circ Tu$ $\sigma$-a.e. on $\partial\Omega$.
  - In particular, for any $k \in \mathbb{R}$, if $v = (u - k)^+$ a.e. in $\Omega$, then $Tv = (Tu - k)^+$ $\sigma$-a.e. on $\partial\Omega$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $d = n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{Ω : Opens (Ambient (n + 1))}` | `source` | Open set $\Omega \subseteq \mathbb{R}^{n+1}$. |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | `source` | Boundedness of $\Omega$. |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` | `source` | Lipschitz boundary condition. |
| `{T : W1p volume Ω ⊤ →L[ℝ] Lp ℝ ⊤ (boundaryMeasure Ω)}`, `(hT : IsBoundaryTrace Ω ⊤ T)` | `source` | Boundary trace operator at $p = \infty$. |
| `{θ : ℝ → ℝ}`, `{L : NNReal}`, `(hθ : LipschitzWith L θ)` in `comp_ae_eq_top` | `source` | Lipschitz function $\theta : \mathbb{R} \to \mathbb{R}$. |
| `(k : ℝ)` in `posPart_sub_ae_eq_top` | `source` | Truncation level $k \in \mathbb{R}$. |
| `(u v : W1p volume Ω ⊤)` | `source` | Sobolev functions $u, v \in W^{1,\infty}(\Omega)$. |
| `(hv : value v =ᵐ[volume.restrict Ω] fun z => θ (value u z))` (resp. `max (value u z - k) 0`) | `source` | Composition/truncation identity a.e. in $\Omega$. |

## Theorem verdicts (constants and witnesses)

No existential constants; both conclusions are `=ᵐ[boundaryMeasure Ω]` identities.

## Source vs. note vs. Lean

- Source against note: Project lemma (`docs/SPEC_CHANGES.md`, 1 December 2026); the note accurately explains that membership $\theta \circ u \in W^{1,\infty}(\Omega)$ is taken as a hypothesis for general $\theta$ and points to `exists_value_eq_posPart_sub` in `Lipschitz-Domain-Trace-Composition` for $(u - k)^+$.
- Note against Lean: Both `IsBoundaryTrace.comp_ae_eq_top` and `IsBoundaryTrace.posPart_sub_ae_eq_top` match the note's Statement and `Challenges.AnalysisBase.Sobolev.LipschitzTrace` verbatim.
- Vacuity / junk values: Non-vacuous (`exists_value_eq_posPart_sub` guarantees existence of $v$ for $(u - k)^+$ at $p = \infty$). No junk values.

## Mechanical warnings

`mfg.py coherence` reports no argumentless `Prop` in closure. It reports three missing wikilinks (`Boundary-Trace-Definitions`, `Lipschitz-Boundary`, `Sobolev-Spaces-Open-Sets`), which is a vault-linking issue rather than a mathematical fidelity issue.

Verdict: PASS
