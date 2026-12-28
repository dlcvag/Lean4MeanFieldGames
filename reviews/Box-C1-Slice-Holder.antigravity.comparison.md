# Fidelity Audit: `Box-C1-Slice-Holder`

Verdict: PASS

Rechecked on 15 December 2026; the statement is unchanged.

## 1. Premises from the source (reconstructed before reading Lean)

**Sources listed:** Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Theorem 8.2 / Remark 5 (p. 204), Lemmas 8.1–8.2 (pp. 204–205), Theorem 8.8 (6) (p. 213, which holds for $1 < p \le \infty$); Evans, *Partial Differential Equations*, 2nd ed. (2010), §5.5 Theorem 1 step 1 (p. 272) and Theorem 2 step 2 (p. 274). Also tagged `project-lemma`.

- **Brezis Theorem 8.8 (6) (p. 213):** For $1 < p \le \infty$ and $u \in W^{1,p}(I)$, $|u(x) - u(y)| \le |x - y|^{1 - 1/p}\|u'\|_{L^p(I)}$ for all $x, y \in \bar I$ (and at $p = 1$, $|u(x) - u(y)| \le \|u'\|_{L^1(I)}$).
- **Project-lemma setting:** $n \ge 0$, closed box $Q = \prod_{j=0}^n [a_j, b_j]$ ($a_j \le b_j$), $u : \mathbb{R}^{n+1} \to \mathbb{R}$ of class $C^1$ near $Q$, slice coordinate $i$, $s, t \in [a_i, b_i]$, and exponent $1 \le p \le \infty$.

## 2. Table of binders and hypotheses

The statement `AnalysisBase.Sobolev.box_c1_slice_holder` uses only Mathlib types and predicates (no project-defined structures):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | ruled | Dimension $n+1 \ge 1$ in the project lemma (`plan.md` section 7, decided 22 November 2026). |
| `{a b : Fin (n + 1) → ℝ}` | ruled | Endpoints of the box $Q = \prod_j [a_j, b_j]$ in the project lemma (`plan.md` section 7, decided 22 November 2026). |
| `(hab : a ≤ b)` | ruled | Ensures $a_j \le b_j$ so $Q$ is nonempty in the project lemma (`plan.md` section 7, decided 22 November 2026). |
| `(i : Fin (n + 1))` | ruled | Coordinate direction of the slices in the project lemma (`plan.md` section 7, decided 22 November 2026). |
| `{p : ENNReal}` | source | Exponent $p \in [1, \infty]$. |
| `(hp : 1 ≤ p)` | source | Lower endpoint $1 \le p \le \infty$ (needed for Hölder/Jensen along coordinate $i$; `p = ⊤` is now included). |
| `{u : (Fin (n + 1) → ℝ) → ℝ}` | source | Real-valued function on $\mathbb{R}^{n+1}$. |
| `(hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)` | ruled | Restricts from Sobolev functions to $C^1$ near $Q$, documented in title, Statement, and Fidelity (`plan.md` section 7, decided 22 November 2026). |
| `{s t : ℝ}` | ruled | Slice coordinates in the project lemma (`plan.md` section 7, decided 22 November 2026). |
| `(hs : s ∈ Set.Icc (a i) (b i))` | ruled | Ensures $s \in [a_i, b_i]$ (`plan.md` section 7, decided 22 November 2026). |
| `(ht : t ∈ Set.Icc (a i) (b i))` | ruled | Ensures $t \in [a_i, b_i]$ (`plan.md` section 7, decided 22 November 2026). |

## 3. Resolution of earlier objection and constants

- **Resolution:** The previous excess hypothesis `(hp_top : p ≠ ⊤)` has been removed from both `Challenges/AnalysisBase/Sobolev/BoxTrace.lean` and `lean/AnalysisBase/Sobolev/BoxTrace.lean`. The statement now covers the full sharp range $1 \le p \le \infty$, where at `p = ⊤`, `1 - p.toReal⁻¹ = 1` gives the exact Lipschitz slice bound `ENNReal.ofReal |s - t| * eLpNorm (∂_i u) ⊤`.
- **Constants and witnesses:** The constant is explicitly $1$ (with separation factor $|s - t|^{1 - 1/p}$), matching the Statement.

## 4. Source against note and note against Lean

- The stepping-stone / project-lemma framing ($C^1$ functions on a closed box, single partial derivative, constant $1$) and the $p = \infty$ endpoint are clearly stated in the title, Statement, and Fidelity section.
- The Lean and Challenge signatures `AnalysisBase.Sobolev.box_c1_slice_holder` match each other verbatim.

## 5. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous for both finite $p$ and $p = \infty$ (e.g., $n = 0$, $a_0 = 0$, $b_0 = 1$, $u(x) = x_0$, $s = 0$, $t = 1$).
- **Junk values:** Ambient `ContDiffAt ℝ 1 u x` on all of `Set.Icc a b` guarantees `fderiv ℝ u x` is genuine and continuous on $Q$, so all `eLpNorm` terms are finite and non-junk.
- **Definitions:** Only standard Mathlib definitions are used.

## 6. Mechanical warnings

`python3 tools/mfg.py coherence` produced no warnings for `Box-C1-Slice-Holder` / `box_c1_slice_holder`.

## Verdict

Theorem verdict: **PASS**. With `(hp_top : p ≠ ⊤)` removed, the statement covers the full sharp range $1 \le p \le \infty$ with no excess hypotheses.
