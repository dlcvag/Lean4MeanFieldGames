# Fidelity audit of `Lipschitz-Domain-Zero-Trace`

Rechecked on 3 December 2026; the statement is unchanged.

## Premises from the source

- **Evans (2010), §5.5, Theorem 2 (pp. 273–275)**:
  - Standing assumption (§5.5): $1 \le p < \infty$.
  - Hypotheses: $U \subseteq \mathbb{R}^d$ ($d \ge 1$) is a bounded open set with $C^1$ boundary, $u \in W^{1,p}(U)$.
  - Conclusion: $u \in W_0^{1,p}(U)$ if and only if $Tu = 0$ on $\partial U$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $d = n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{Ω : Opens (Ambient (n + 1))}` | `source` | Open set $U \subseteq \mathbb{R}^{n+1}$. |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | `source` | Boundedness of $U$. |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` | `ruled` | `plan.md` section 14 ("Several sources"): relaxes Evans's $C^1$ boundary to Lipschitz boundary; see proof sketch below. |
| `{p : ℝ≥0∞}`, `[Fact (1 ≤ p)]` | `source` | Sobolev exponent $1 \le p$. |
| `(hp : p ≠ ⊤)` | `source` | Standing assumption of Evans §5.5 and necessary: fails at $p = \infty$ (on $(0, 1)$, $u(x) = x(1 - x) \in W^{1,\infty}(0, 1)$ has $Tu = 0$ but $\|u' - \varphi'\|_{L^\infty} \ge 1/2$ for all $\varphi \in C_c^\infty(0, 1)$). |
| `{T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure Ω)}`, `(hT : IsBoundaryTrace Ω p T)` | `source` | Boundary trace operator $T$. |
| `(u : W1p volume Ω p)` | `source` | Sobolev function $u \in W^{1,p}(U)$. |

## Proof sketch for the `plan.md` section 14 generalization (Lipschitz boundary)

If $u \in W_0^{1,p}(\Omega)$, $u$ is a $W^{1,p}$-limit of $\varphi_k \in C_c^\infty(\Omega)$, which have $T\varphi_k = 0$, so $Tu = 0$ by continuity of $T$. Conversely, if $Tu = 0$, a partition of unity reduces to a piece supported in a single Lipschitz chart where $\Omega$ lies above the graph of $\varphi$; the strip Hardy/Poincaré estimate $\|u\|_{L^p(S_h)} \le h \|\nabla u\|_{L^p(S_h)}$ holds along vertical lines, and multiplying by smooth cut-offs vanishing near the smoothed graph produces $W_0^{1,p}(\Omega)$ approximants converging to $u$ in $W^{1,p}(\Omega)$.

## Theorem verdicts (constants and witnesses)

No existential constants; the conclusion is `u ∈ w1p0Submodule volume Ω p ↔ T u = 0`.

## Source vs. note vs. Lean

- Source against note: Matches Evans §5.5 Theorem 2 accurately, with the Lipschitz-boundary generalization and the $p = \infty$ counterexample recorded in Fidelity.
- Note against Lean: `IsBoundaryTrace.mem_w1p0Submodule_iff` matches the note's Statement and `Challenges.AnalysisBase.Sobolev.LipschitzTrace` verbatim.
- Vacuity / junk values: Non-vacuous (e.g. unit ball, $u = 0$). No junk values.

## Mechanical warnings

`mfg.py coherence` reports no argumentless `Prop` in closure. It reports three missing wikilinks (`Boundary-Trace-Definitions`, `Lipschitz-Boundary`, `Sobolev-Spaces-Open-Sets`), which is a vault-linking issue rather than a mathematical fidelity issue.

Verdict: PASS
