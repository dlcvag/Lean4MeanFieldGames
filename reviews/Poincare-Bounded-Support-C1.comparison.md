Verdict: PASS

Rechecked on 15 December 2026; the statement is unchanged.

# Audit Comparison: Poincare-Bounded-Support-C1

- **Note:** `vault/AnalysisBase/Sobolev/Poincare-Bounded-Support-C1.md`
- **Lean declaration:** `AnalysisBase.Sobolev.poincare_bounded_support_c1`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.SobolevInequalitiesC1`
- **Fingerprint:** `4172d714f6305859912dc537948ff83c136bbb5b56fc96774b1becdaceb8a732`
- **Source:** Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Corollary 9.19, p. 290.

## Source Reconstruction

In Brezis (2011), Corollary 9.19 (p. 290), for a bounded open set $U \subset \mathbb{R}^n$ ($n \ge 1$) and $1 \le p < \infty$, there exists $C = C(\operatorname{diam}(U), p)$ such that $\|u\|_{L^p(U)} \le C \|\nabla u\|_{L^p(U)}$ for all $u \in W^{1,p}_0(U)$. As in Chapter 8, the condition $p < \infty$ in Brezis is inherited from the definition of $W^{1,p}_0(U)$ as the closure of $C^\infty_c(U)$ in $W^{1,p}(U)$.

For $C^1$ functions compactly supported in a bounded open set $U \subset \mathbb{R}^n$ ($n \ge 1$), the inequality
$$
\|u\|_{L^p(U)} \le C \|Du\|_{L^p(U)}
$$
holds verbatim for all $1 \le p \le \infty$, including $p = \infty$, with the very same constant $C = 2 \operatorname{diam}(U) + 1$: for any $x \in U$, moving along a coordinate direction $e_0$ by at most $2 \operatorname{diam}(U) + 1$ reaches a point outside $U$ where $u = 0$, so by the mean value theorem $|u(x)| \le (2 \operatorname{diam}(U) + 1) \|Du\|_{L^\infty(U)}$ (and when $U = \emptyset$, both sides are $0$).

## Comparison

1. **Resolution of earlier objection:** The previous excess hypothesis `(hp_top : p ≠ ⊤)` has been removed from both `Challenges/AnalysisBase/Sobolev/SobolevInequalitiesC1.lean` and `lean/AnalysisBase/Sobolev/SobolevInequalitiesC1.lean`. The statement now covers the full sharp range $1 \le p \le \infty$, and the Statement and Fidelity sections accurately document the $p = \infty$ endpoint.
2. **Note vs. Lean/Challenge:** The Lean and challenge signatures match each other verbatim. (The note's generated status block still shows the pre-refresh signature prior to `collect`.)
3. **Constants and other aspects:** `hn : 0 < n` is genuinely needed (at $n = 0$, $U = \mathbb{R}^0$, $u = 1$ is a counterexample), the $C^1_c(U)$ restriction is clearly named in the title, Statement, and Fidelity (matching the 22 November 2026 restricted-statement ruling in `plan.md` section 7), and `C > 0` is quantified outside `u`, depending only on `n, U, p`.
4. **Coherence:** No mechanical warnings for `Poincare-Bounded-Support-C1`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ in Brezis Corollary 9.19. |
| `(hn : 0 < n)` | standing | Positive dimension $n \ge 1$ in Brezis Ch. 9 (necessary since $n = 0$, $U = \mathbb{R}^0$, $u = 1$ fails). |
| `{U : Set (EuclideanSpace ℝ (Fin n))}` | source | Domain $U \subset \mathbb{R}^n$ in Brezis Corollary 9.19. |
| `(hU_open : IsOpen U)` | source | Openness of $U$ in Brezis Corollary 9.19. |
| `(hU_bdd : Bornology.IsBounded U)` | source | Boundedness of $U$ in Brezis Corollary 9.19. |
| `{p : ℝ≥0∞}` | source | Integrability exponent $p$ in Brezis Corollary 9.19, extended to $[1, \infty]$ per `plan.md` section 14 endpoint rule. |
| `(hp : 1 ≤ p)` | source | Lower exponent bound $1 \le p \le \infty$. |
| `∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Test function quantified uniformly inside the existence of $C$. |
| `ContDiff ℝ 1 u` | ruled | Restriction to $C^1$ functions as a stepping-stone estimate (decided 22 November 2026 in `plan.md` section 7). |
| `HasCompactSupport u` | ruled | Restriction to compactly supported functions as a stepping-stone estimate (decided 22 November 2026 in `plan.md` section 7). |
| `tsupport u ⊆ U` | ruled | Support contained in $U$ ($C^1_c(U)$ restriction, decided 22 November 2026 in `plan.md` section 7). |

## Verdict

Theorem verdict: **PASS**. With `(hp_top : p ≠ ⊤)` removed, the statement covers the full sharp range $1 \le p \le \infty$ with no excess hypotheses and faithfully formalizes the $C^1$ compact-support Poincaré inequality.
