# Fidelity Audit: `Box-C1-Poincare-Face`

Verdict: PASS

Rechecked on 15 December 2026; the statement is unchanged.

Rechecked on 8 December 2026 against the updated note and Lean statement after the earlier objection (`hp_top : p ≠ ⊤`) was resolved by dropping `hp_top` and extending the statement to `1 ≤ p ≤ ∞`.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Chapter 8, §8.3, Proposition 8.13 (Poincaré's inequality, printed p. 218, PDF p. 233). Also tagged `project-lemma`.

- **Brezis Proposition 8.13 (p. 218):**
  - Standing assumption of §8.3: $1 \le p < \infty$ (for $W_0^{1,p}(I)$, the closure of $C_c^1(I)$ in $W^{1,p}(I)$).
  - Explicit premises: $I = (a, b)$ is a bounded open interval, $u \in W_0^{1,p}(I)$.
  - Conclusion: $\|u\|_{W^{1,p}(I)} \le C\|u'\|_{L^p(I)}$ for a constant $C$ depending only on $|I| < \infty$. (The proof immediately shows $\|u\|_{L^\infty(I)} \le \|u'\|_{L^1(I)} \le |I|\|u'\|_{L^\infty(I)}$.)

## 2. Table of binders and hypotheses

The statement `AnalysisBase.Sobolev.box_c1_poincare_face` uses only Mathlib types and predicates (no project-defined structures):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `ruled` | Dimension $n+1 \ge 1$ in the coordinate-box project lemma (`plan.md` section 7, decided 22 November 2026). |
| `{a b : Fin (n + 1) → ℝ}` | `ruled` | Box endpoints defining $Q = \prod_j [a_j, b_j]$ in the project lemma (`plan.md` section 7, decided 22 November 2026). |
| `(hle : a ≤ b)` | `ruled` | Ensures $a_j \le b_j$ so $Q$ is nonempty (and $b_i - a_i \ge 0$) in the project lemma (`plan.md` section 7, decided 22 November 2026). |
| `{p : ENNReal}` | `source` | Exponent $p \in [1, \infty]$ (extended to include $p = \infty$ per `plan.md` section 14 and `pending_decisions.md` R12). |
| `(hp : 1 ≤ p)` | `source` | Lower endpoint $p \ge 1$ (needed for Hölder/Jensen along coordinate $i$; fails for $0 < p < 1$). |
| `{u : (Fin (n + 1) → ℝ) → ℝ}` | `source` | Real-valued function on $\mathbb{R}^{n+1}$. |
| `(hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)` | `ruled` | Restricts from Sobolev functions to $C^1$ near $Q$, documented in title, Statement, and Fidelity (`plan.md` section 7, decided 22 November 2026). |
| `(i : Fin (n + 1))` | `ruled` | Coordinate direction of the vanishing face (`plan.md` section 7, decided 22 November 2026). |
| `(hu_face : ∀ x ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), u (i.insertNth (a i) x) = 0)` | `ruled` | Vanishing on the lower $i$-th face of $Q$ (`plan.md` section 7, decided 22 November 2026). |

## 3. Constants and witnesses in the conclusion

The constant is explicitly $b_i - a_i$, depending only on the box's width in coordinate $i$, and holds uniformly for every $1 \le p \le \infty$ (including $p = \infty$, where no exponent arithmetic appears in the constant).

## 4. Source against note

- The stepping-stone / project-lemma framing (coordinate box $Q$, $C^1$ functions vanishing on one face, single partial derivative) is clearly stated in the title, Statement, and Fidelity section.
- The earlier objection (unexplained exclusion of $p = \infty$ via `hp_top : p ≠ ⊤`) has been resolved: `hp_top` was removed and both the prose Statement and the Lean signature now cover $1 \le p \le \infty$, matching `plan.md` sections 7 and 14 and `pending_decisions.md` R12.

## 5. Note against Lean

The Statement and the Lean signature `AnalysisBase.Sobolev.box_c1_poincare_face` (in both `Challenges/AnalysisBase/Sobolev/BoxPoincare.lean` and `lean/AnalysisBase/Sobolev/BoxPoincare.lean`) match each other: both require $1 \le p \le \infty$, $a \le b$, $u$ $C^1$ near $Q$, and vanishing on the lower $i$-th face, with the exact constant $b_i - a_i$.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous (e.g., $n = 0$, $a_0 = 0$, $b_0 = 1$, $p = 1$ or $p = \infty$, $u(x) = x_0$).
- **Junk values:** Ambient `ContDiffAt ℝ 1 u x` on all of `Set.Icc a b` guarantees `fderiv ℝ u x` is genuine and continuous on $Q$, so all `eLpNorm` values are finite and non-junk.
- **Definitions:** Only standard Mathlib definitions are used.
- **Readability:** Clear mathematical statement.
- **Known traps:** None.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` produced no warnings for `Box-C1-Poincare-Face` / `box_c1_poincare_face`.
