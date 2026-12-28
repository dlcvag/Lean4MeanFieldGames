# Fidelity audit of `Lipschitz-Domain-Trace`

Rechecked on 3 December 2026; the statement is unchanged.

## Premises from the source

- **Evans and Gariepy (2015), §4.3, Theorem 4.6(i) & Definition 4.5 (pp. 156–157)**:
  - Standing assumption (§4.1): $U \subseteq \mathbb{R}^d$ ($d \ge 1$) is open.
  - Hypotheses: $U$ is bounded, $\partial U$ is Lipschitz, $1 \le p < \infty$.
  - Conclusion: There exists a unique bounded linear operator $T : W^{1,p}(U) \to L^p(\partial U; \mathcal{H}^{d-1})$ such that $Tf = f|_{\partial U}$ $\mathcal{H}^{d-1}$-a.e. for all $f \in W^{1,p}(U) \cap C(\overline{U})$.
- **Evans (2010), §5.5, Theorem 1 (p. 272)**:
  - Same result for bounded open $U$ with $C^1$ boundary and $1 \le p < \infty$, with $\|Tu\|_{L^p(\partial U)} \le C(p, U) \|u\|_{W^{1,p}(U)}$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $d = n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{Ω : Opens (Ambient (n + 1))}` | `source` | Open set $U \subseteq \mathbb{R}^{n+1}$. |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | `source` | Boundedness of $U$. |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` | `source` | Lipschitz boundary $\partial U$ (Evans–Gariepy Theorem 4.6(i)). |
| `{p : ℝ≥0∞}`, `[Fact (1 ≤ p)]` | `source` | Sobolev exponent $1 \le p$. |
| `(hp : p ≠ ⊤)` | `source` | Explicitly assumed in both Evans §5.5 and Evans–Gariepy Theorem 4.6(i); per `plan.md` section 14 ("Endpoints") and `docs/SPEC_CHANGES.md` (1 December 2026), the $p = \infty$ endpoint uses a different proof and is proved separately in `Lipschitz-Domain-Trace-Top`. |
| `{T₁ T₂ : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure Ω)}`, `(h₁ : IsBoundaryTrace Ω p T₁)`, `(h₂ : IsBoundaryTrace Ω p T₂)` in `unique` | `source` | Two boundary trace operators. |

## Theorem verdicts (constants and witnesses)

- In `exists_isBoundaryTrace`, the witness `T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure Ω)` (and hence its operator norm `‖T‖`) depends only on `n, Ω, p`, independent of `u`, matching Evans §5.5 Theorem 1 and Evans–Gariepy Theorem 4.6(i); it is unique by `IsBoundaryTrace.unique`.

## Source vs. note vs. Lean

- Source against note: Matches Evans §5.5 Theorem 1 and Evans–Gariepy §4.3 Theorem 4.6(i) accurately, with the separate $p = \infty$ note referenced in Statement and Fidelity.
- Note against Lean: Both `exists_isBoundaryTrace` and `IsBoundaryTrace.unique` match the note's Statement and `Challenges.AnalysisBase.Sobolev.LipschitzTrace` verbatim.
- Vacuity / junk values: Non-vacuous (e.g. unit ball). No junk values.

## Mechanical warnings

`mfg.py coherence` reports no argumentless `Prop` in closure. It reports one missing wikilink (`Sobolev-Spaces-Open-Sets`), which is a vault-linking issue rather than a mathematical fidelity issue.

Verdict: PASS
