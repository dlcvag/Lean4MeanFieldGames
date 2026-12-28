# Fidelity Audit: `Box-Higher-Order-Reflection-C1`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source:** Evans, *Partial Differential Equations*, 2nd ed. (2010), Chapter 5, §5.4, Theorem 1 (Extension theorem, printed pp. 268–270, proof steps 1–4).

- **Full theorem (Evans §5.4, Theorem 1):**
  - $U \subset \mathbb{R}^n$ is bounded and open with $C^1$ boundary $\partial U$, $V \subset \mathbb{R}^n$ is bounded and open with $U \Subset V$, and $1 \le p \le \infty$.
  - Produces a bounded linear extension operator $E : W^{1,p}(U) \to W^{1,p}(\mathbb{R}^n)$ supported in $V$ with $\|Eu\|_{W^{1,p}(\mathbb{R}^n)} \le C\|u\|_{W^{1,p}(U)}$, $C = C(p, U, V)$.
- **Local reflection step (Steps 1–4, pp. 268–270):**
  - For $u \in C^1(\bar U)$ near a flat boundary piece $x_n = 0$, the higher-order reflection $\bar u(x', x_n) = -3u(x', -x_n) + 4u(x', -x_n/2)$ ($x_n < 0$) is $C^1$ across $x_n = 0$ and satisfies $\|\bar u\|_{W^{1,p}(B)} \le C\|u\|_{W^{1,p}(B^+)}$.

## 2. Table of binders and hypotheses

The statement `AnalysisBase.Sobolev.box_higher_order_reflection_c1` uses only Mathlib types and predicates (no project-defined structures):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n$ of $\mathbb{R}^n$ (`i : Fin n` forces $n \ge 1$). |
| `{a b : Fin n → ℝ}` | `ruled` | Restricts the domain to a closed coordinate box $Q = \prod_k [a_k, b_k]$ (stepping stone per `plan.md` section 7, decided 22 November 2026) and allows empty/degenerate boxes (generalization per `plan.md` section 14; see proof sketch below). |
| `(i : Fin n)` | `ruled` | Allows reflection across any coordinate face $x_i = a_i$ rather than only $x_n = 0$; generalization per `plan.md` section 14 (see proof sketch below). |
| `{u : (Fin n → ℝ) → ℝ}` | `source` | Real-valued function $u$. |
| `(hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)` | `ruled` | Restricts from $W^{1,p}$ to $C^1$ in a neighborhood of $Q$; stepping stone documented in title, Statement, and Fidelity per `plan.md` section 7 (decided 22 November 2026). |
| `{p : ENNReal}` | `source` | Exponent $p$. |
| `(hp : 1 ≤ p)` | `source` | Range $1 \le p \le \infty$ (including both endpoints $p = 1$ and $p = \infty$), matching Evans §5.4 Theorem 1; needed for the $L^p$ triangle inequality. |

### Proof sketch for the generalizations (arbitrary face `i`, empty/degenerate boxes, and full `1 ≤ p ≤ ∞`)

- **Empty boxes (`¬ (a ≤ b)`):** If $a_k > b_k$ for some $k \ne i$, then $a'_k = a_k > b_k$. If $a_i > b_i$, then $a'_i = 2a_i - b_i > a_i > b_i$. In every case where `¬ (a ≤ b)`, both $Q = \mathrm{Icc}\ a\ b$ and $Q' = \mathrm{Icc}\ a'\ b$ are empty, so `ContDiffAt` on $Q'$ is vacuously true and all `eLpNorm`s are $0 \le 18 \cdot 0$.
- **Arbitrary face $i$ and $C^1$ gluing (`a ≤ b`):** For $x \in Q'$ with $x_i < a_i$, $R_1(x) \in Q$ and $R_2(x) \in Q$ (since $2a_i - b_i \le x_i < a_i$ implies $a_i < 2a_i - x_i \le b_i$ and $a_i < (3a_i - x_i)/2 \le (a_i + b_i)/2 \le b_i$). At $x_i = a_i$, $R_1(x) = R_2(x) = x \in Q$, where $u$ is $C^1$ in an open neighborhood of $x$; the two branches match in value ($-3 + 4 = 1$), tangential derivatives ($-3 + 4 = 1$), and normal derivative ($-3(-1) + 4(-1/2) = 1$). Hence $w$ is $C^1$ in a neighborhood of every point of $Q'$.
- **$L^p$ bounds for $1 \le p \le \infty$:** If any side has $a_k = b_k$, both boxes have measure $0$ and all seminorms are $0$. Otherwise, on $Q' = Q \cup Q_-$:
  - For $1 \le p < \infty$, $R_1$ has Jacobian $1$ and $R_2$ has Jacobian $2$ (mapping $Q_-$ into $Q$), so by the $L^p$ triangle inequality $\|w\|_{L^p(Q')} \le \|u\|_{L^p(Q)} + 3\|u\|_{L^p(Q)} + 4 \cdot 2^{1/p}\|u\|_{L^p(Q)} \le 12\|u\|_{L^p(Q)} \le 18\|u\|_{L^p(Q)}$, and similarly for each $\partial_j w$.
  - For $p = \infty$, $R_1$ and $R_2$ preserve null sets, so $\|w\|_{L^\infty(Q')} \le 7\|u\|_{L^\infty(Q)} \le 18\|u\|_{L^\infty(Q)}$ and $\|\partial_j w\|_{L^\infty(Q')} \le 7\|\partial_j u\|_{L^\infty(Q)} \le 18\|\partial_j u\|_{L^\infty(Q)}$.
  - Summing the value bound and the $n$ partial-derivative bounds gives the fourth conjunct.

## 3. Constants and witnesses in the conclusion

The constant is explicitly $18$, independent of $n$, $a$, $b$, $p$, and $u$ (matching the Statement and sharper than Evans's unspecified $C(p, U, V)$).

## 4. Source against note

- Meets all three requirements of the 22 November 2026 stepping-stone ruling in `plan.md` section 7:
  1. Title and Statement explicitly name the coordinate box $Q$ and $C^1$ regularity.
  2. Statement is true as written, including both endpoints $p = 1$ and $p = \infty$, as well as empty and degenerate boxes.
  3. Fidelity section explicitly states what Evans §5.4 Theorem 1 proves and that this note covers only the local $C^1$ coordinate-box reflection step.

## 5. Note against Lean

Every binder, inline definition (`a'`, `w`), and all four conjuncts (`∀ x ∈ Icc a' b, ContDiffAt ℝ 1 w x`, `eLpNorm w p`, `∀ j, eLpNorm (∂_j w) p`, and the summed bound) match `AnalysisBase.Sobolev.box_higher_order_reflection_c1` term-for-term.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous (e.g., $n = 1$, $a_0 = 0$, $b_0 = 1$, $i = 0$, $u(x) = x_0$, $p = 2$).
- **Junk values:** `hu` ensures `fderiv ℝ u x` is genuine on `Q`, and the first conjunct guarantees `fderiv ℝ w x` is genuine on `Q'`, so all `eLpNorm` terms are finite and non-junk.
- **Definitions:** Only standard Mathlib definitions are used.
- **Readability:** Clear, standard mathematical statement.
- **Weak targets:** Properly framed as the $C^1$ box reflection stepping stone to Evans §5.4 Theorem 1, covering the full range $1 \le p \le \infty$.
- **Known traps:** None triggered.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` produced no warnings for `Box-Higher-Order-Reflection-C1` / `box_higher_order_reflection_c1`.
