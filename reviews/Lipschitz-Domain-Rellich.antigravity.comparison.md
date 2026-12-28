# Fidelity audit of `Lipschitz-Domain-Rellich`

## Premises from the source

- **Evans (2010), §5.7, Theorem 1 and Remark (pp. 286–287)**:
  - Hypotheses: $U \subseteq \mathbb{R}^d$ ($d \ge 1$) is a bounded open set with $C^1$ boundary, $1 \le p < d$ and $1 \le q < p^*$; the Remark states that in particular $W^{1,p}(U) \subset\subset L^p(U)$ for every $1 \le p \le \infty$.
- **Evans and Gariepy (2015), §4.6, Theorem 4.11 (p. 168)**:
  - Same compactness theorem for bounded open $U$ with Lipschitz boundary and $1 \le p < d$, $1 \le q < p^*$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $d = n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{Ω : Opens (Ambient (n + 1))}` | `source` | Open set $U \subseteq \mathbb{R}^{n+1}$. |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | `source` | Boundedness of $U$. |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` | `source` | Lipschitz boundary $\partial U$ (Evans–Gariepy Theorem 4.11). |
| `{p : ℝ≥0∞}`, `[Fact (1 ≤ p)]` | `source` | Sobolev exponent $1 \le p$. |
| `(hp : p ≠ ⊤)` | `ruled` | `plan.md` section 14 ("Endpoints"): "Where a different proof is needed, the endpoint is a separate result until both cases can be combined into one statement." At $p = \infty$ the $W_0^{1,p}$ Rellich–Kondrachov proof does not apply (a different Morrey + Arzelà–Ascoli proof is needed), and the $p = \infty$ endpoint is proved separately in `Lipschitz-Domain-Compact-Embedding-Linfty` (`exists_isCompactOperator_valueTop_of_hasLipschitzBoundary`). |

## Proof sketch for the `plan.md` section 14 endpoint separation

For finite $1 \le p < \infty$, extending $u \in W^{1,p}(\Omega)$ to $W_0^{1,p}(B')$ on a containing ball $B'$ and applying Rellich–Kondrachov on $W_0^{1,p}(B')$ followed by restriction gives compactness of `valueL : W1p volume Ω p →L[ℝ] Lp ℝ p (volume.restrict Ω)`. For $p = \infty$, $W_0^{1,\infty}(B')$ is not used; instead `Lipschitz-Domain-Compact-Embedding-Linfty` proves compactness of $W^{1,\infty}(\Omega) \to L^\infty(\Omega)$ via $W^{1,\infty}(\Omega) \hookrightarrow W^{1,r}(\Omega)$ ($r > n + 1$), extension, Morrey's embedding into $C^{0,\gamma}$, and Arzelà–Ascoli.

## Theorem verdicts (constants and witnesses)

No existential constants; the conclusion is `IsCompactOperator TauCeti.W1p.valueL`.

## Source vs. note vs. Lean

- Source against note: The note states the $q = p$, $1 \le p < \infty$ case (matching Evans's Remark for finite $p$ on Lipschitz domains), and the Fidelity section explicitly notes that $p < q < p^*$ is not included here and that $p = \infty$ is left to a separate result.
- Note against Lean: `isCompactOperator_valueL_of_hasLipschitzBoundary` matches the note's Statement and `Challenges.AnalysisBase.Sobolev.LipschitzExtension` verbatim.
- Vacuity / junk values: Non-vacuous (e.g. unit ball). No junk values.

## Mechanical warnings

`mfg.py coherence` reports no mechanical warnings for `Lipschitz-Domain-Rellich`.

Verdict: PASS
