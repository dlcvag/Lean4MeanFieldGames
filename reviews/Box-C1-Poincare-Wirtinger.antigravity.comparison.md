# Audit comparison: `Box-C1-Poincare-Wirtinger`

Verdict: PASS

Revised on 4 December 2026: the $p = \infty$ endpoint has now been added and proved separately in `Box-C1-Poincare-Wirtinger-Top` (`box_c1_poincare_wirtinger_top`, logged in `docs/SPEC_CHANGES.md`, 29 November 2026), resolving the previous objection on `hp_top : p ≠ ⊤`.

## Source reconstruction

- **Source:** L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Chapter 5, §5.8.1, Theorem 1 (Poincaré's inequality, printed p. 290), adapted to a closed coordinate box $Q = \prod_{j=1}^n [a_j, b_j]$ as a `project-lemma`.
- **Premises in source:**
  - Bounded connected open set $U \subseteq \mathbb{R}^n$ with $C^1$ boundary (here replaced by a closed coordinate box $Q = \prod_{j=1}^n [a_j, b_j]$ with $a_j \le b_j$).
  - Exponent $1 \le p \le \infty$ (here $1 \le p < \infty$, with the $p = \infty$ endpoint proved separately in `Box-C1-Poincare-Wirtinger-Top`).
  - Function $u \in W^{1,p}(U)$ (here restricted to ambient $C^1$ functions on a neighborhood of $Q$).
- **Conclusion in source:** $\|u - \bar{u}\|_{L^p(U)} \le C(n, p, U) \|Du\|_{L^p(U)}$ for all $1 \le p \le \infty$; here with explicit constant $2^n \sum_{j=1}^n (b_j - a_j)$ depending only on the dimension $n$ and the box side lengths.

## Binder table

Target declaration: `AnalysisBase.Sobolev.box_c1_poincare_wirtinger` in `Challenges.AnalysisBase.Sobolev.BoxPoincare`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $n$ of $\mathbb{R}^n$ (including $n = 0$). |
| `{a b : Fin n → ℝ}`, `(hle : a ≤ b)` | `source` | Coordinate endpoints defining the closed box $Q = \prod_j [a_j, b_j]$ (box analogue of Evans's domain $U$). |
| `{p : ℝ≥0∞}`, `(hp : 1 ≤ p)` | `source` | Lower bound $1 \le p$ of Evans §5.8.1 Theorem 1. |
| `(hp_top : p ≠ ⊤)` | `ruled` | `plan.md` section 14 ("Endpoints") and `docs/SPEC_CHANGES.md` (29 November 2026): splits the result into two statements, with the $p = \infty$ endpoint proved separately in `Box-C1-Poincare-Wirtinger-Top` with the same constant, so no exponent is omitted. |
| `{u : (Fin n → ℝ) → ℝ}` | `source` | Ambient scalar function $u$. |
| `(hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)` | `ruled` | Restricts Evans's $W^{1,p}(U)$ to ambient $C^1$ functions on a neighborhood of `Icc a b`; satisfies the restricted-statement and project-lemma rule decided 22 November 2026 in `plan.md` section 7 (named in title and Statement, true as written, explained in Fidelity). |

## Theorem verdicts (constants and witnesses)

- No existential constants in the conclusion; the explicit constant `2 ^ n * ∑ j, (b j - a j)` depends only on the dimension `n` and the box side lengths `b j - a j`, independent of `u` and `p`, strictly stronger than Evans's $C(n, p, U)$.

## Source vs. note vs. Lean

- **Source against note:** Accurately states the box Poincaré–Wirtinger inequality, tags `project-lemma`, discloses the $C^1$ restriction, and links `[[Box-C1-Poincare-Wirtinger-Top]]` for the $p = \infty$ endpoint.
- **Note against Lean:** `AnalysisBase.Sobolev.box_c1_poincare_wirtinger` matches the note's Statement and `Challenges.AnalysisBase.Sobolev.BoxPoincare` verbatim.
- **Vacuity and junk values:** Non-vacuous (e.g. $n = 1$, $a = 0$, $b = 1$, $u(x) = x$). `fderiv ℝ u x` is guarded by `ContDiffAt ℝ 1 u x` on `Icc a b`. When a side is collapsed (`a j = b j`), the measure is zero and both sides are `0`.

## Coherence warnings

None reported by `mfg.py coherence` for `Box-C1-Poincare-Wirtinger`.
