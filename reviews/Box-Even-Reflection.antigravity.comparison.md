# Fidelity Audit: `Box-Even-Reflection`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source:** Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Chapter 9, §9.2, Lemma 9.2 (printed p. 273, domains on p. 272; PDF pp. 285–287).

- **Standing assumptions and explicit premises of Lemma 9.2:**
  - Dimension $N \ge 1$; $Q = \{(x', x_N) \in \mathbb{R}^N : |x'| < 1, |x_N| < 1\}$ and $Q_+ = \{x \in Q : x_N > 0\}$.
  - $1 \le p \le \infty$.
  - $u \in W^{1,p}(Q_+)$.
- **Conclusion of Lemma 9.2:**
  - The even reflection $u^*$ across $x_N = 0$ belongs to $W^{1,p}(Q)$, with weak derivatives $\partial_i(u^*) = (\partial_i u)^*$ for $1 \le i \le N-1$ and $\partial_N(u^*) = (\partial_N u)^{\mathrm{odd}}$ (eqs. (7)–(8)), and $\|u^*\|_{L^p(Q)} \le 2\|u\|_{L^p(Q_+)}$, $\|u^*\|_{W^{1,p}(Q)} \le 2\|u\|_{W^{1,p}(Q_+)}$.

## 2. Table of binders and hypotheses

The statement `AnalysisBase.Sobolev.box_even_reflection` uses only Mathlib types and predicates (no project-defined structures):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n$ of $\mathbb{R}^n$ (`i : Fin n` forces $n \ge 1$). |
| `{a b : Fin n → ℝ}` | `ruled` | Restricts the domain to a closed coordinate box $Q = \prod_k [a_k, b_k]$ (and allows degenerate boxes); stepping stone per `plan.md` section 7 (decided 22 November 2026) and section 14. |
| `(hle : a ≤ b)` | `ruled` | Ensures $a_k \le b_k$ so $Q$ is nonempty and $a'_i = 2a_i - b_i \le a_i \le b_i$; stepping stone per `plan.md` section 7 (decided 22 November 2026). |
| `(i : Fin n)` | `ruled` | Allows reflection across any coordinate face $x_i = a_i$ rather than only $x_N = 0$; generalization allowed by `plan.md` section 14 (see proof sketch below). |
| `{u : (Fin n → ℝ) → ℝ}` | `source` | Real-valued function $u$. |
| `(hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)` | `ruled` | Restricts from $W^{1,p}(Q_+)$ to $C^1$ in a neighborhood of $Q$; stepping stone documented in title, Statement, and Fidelity per `plan.md` section 7 (decided 22 November 2026). |
| `(p : ENNReal)` | `ruled` | Generalizes Brezis's $1 \le p \le \infty$ to all $p \in [0, \infty]$ (including $0 \le p < 1$); allowed by `plan.md` section 14 (see proof sketch below). |

### Proof sketch for the generalizations (arbitrary coordinate face `i`, degenerate boxes, and `0 ≤ p < 1`)

- **Arbitrary coordinate face $i$:** Reflecting across $x_i = a_i$ is isometric and volume-preserving, equivalent by coordinate permutation and translation to reflecting across $x_N = 0$.
- **Weak derivative identity on $U = \operatorname{int}(Q')$:** Split $U$ along the hyperplane $x_i = a_i$ (which has measure $0$) into $U_- = \{x \in U : x_i < a_i\}$ and $U_+ = \{x \in U : x_i > a_i\}$. On $U_+$, $w = u$ and $g_j = \partial_j u$ are $C^1$ up to $\overline{U_+}$. On $U_-$, $R$ maps $U_-$ diffeomorphically onto $U_+$ with Jacobian determinant $-1$ and chain-rule factor $\sigma_{ij}$, so $w$ is $C^1$ on $U_-$ with $\partial_j w = g_j$. Integrating by parts on $U_+$ and $U_-$ separately gives zero boundary terms on $\partial Q'$ (since $\operatorname{tsupport}\varphi \subseteq U$) and cancelling boundary terms on $x_i = a_i$ (since $w$ is continuous across $x_i = a_i$ and the outward normals are opposite for $j = i$, while for $j \ne i$ the derivative is tangential).
- **Exact $L^p$ scaling for all $p \in [0, \infty]$:**
  - $p = 0$: `eLpNorm _ 0 _ = 0` and $2^{1/0} = 2^0 = 1$, so $0 = 1 \cdot 0$.
  - $0 < p < \infty$: Since $Q' = Q \cup R(Q)$, $Q \cap R(Q) \subseteq \{x_i = a_i\}$ has measure $0$, and $R$ preserves Lebesgue measure, $\int_{Q'} |w|^p = 2\int_Q |u|^p$, so $\|w\|_{p, Q'} = 2^{1/p}\|u\|_{p, Q}$; similarly $|g_j \circ R| = |\partial_j u|$ on $Q$ (since $|\sigma_{ij}| = 1$) gives $\|g_j\|_{p, Q'} = 2^{1/p}\|\partial_j u\|_{p, Q}$.
  - $p = \infty$: $2^{1/0} = 1$, and $R$ preserves null sets, so $\operatorname{ess\,sup}_{Q'} |w| = \operatorname{ess\,sup}_Q |u|$ and $\operatorname{ess\,sup}_{Q'} |g_j| = \operatorname{ess\,sup}_Q |\partial_j u|$.
- **Degenerate boxes ($a_k = b_k$ for some $k$):** Then $a'_k = b_k$, so $U = \varnothing$ and $\operatorname{vol}(Q) = \operatorname{vol}(Q') = 0$; the weak identity is $0 = -0$ and all `eLpNorm`s are $0$.

## 3. Constants and witnesses in the conclusion

The exact scaling factor is $c_p = 2^{1/p}$ for $0 < p < \infty$ and $1$ for $p \in \{0, \infty\}$, depending only on $p$ (sharper than Brezis's constant $2$).

## 4. Source against note

- Meets all three requirements of the 22 November 2026 stepping-stone ruling in `plan.md` section 7:
  1. Title and Statement explicitly specify the coordinate box $Q$ and $C^1$ regularity near $Q$.
  2. Statement is true as written (including all $p \in [0, \infty]$, explicitly stating the $p = 0$ convention so no unstated Lean convention is hidden).
  3. Fidelity section explicitly states that Brezis Lemma 9.2 proves the full $W^{1,p}(Q_+)$ result and that this formalization covers only the $C^1$ case on closed boxes.

## 5. Note against Lean

Every binder, inline definition (`a'`, `w`, `g`), test-function condition (`∀ x ∈ Icc a' b, ContDiffAt ℝ 1 φ x`, `HasCompactSupport φ`, `tsupport φ ⊆ interior (Icc a' b)`), weak derivative identity, and both `eLpNorm` scaling equalities match `AnalysisBase.Sobolev.box_even_reflection` term-for-term.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous (e.g., $n = 1$, $a_0 = 0$, $b_0 = 1$, $i = 0$, $u(x) = x_0$, $p = 2$).
- **Junk values:** Ambient `ContDiffAt ℝ 1` on `Icc a b` (for $u$) and `Icc a' b` (for $\varphi$) guarantees all `fderiv`s are genuine and continuous and all integrands in the weak identity are integrable on `interior (Icc a' b)`. The $p = 0$ convention for `eLpNorm` is explicitly stated in the Statement.
- **Definitions:** Only standard Mathlib definitions are used.
- **Readability:** Clear and complete mathematical statement.
- **Weak targets:** Properly framed as a $C^1$ box stepping stone to Brezis Lemma 9.2, with sharper exact $L^p$ scaling constants and all endpoints $p \in [0, \infty]$.
- **Known traps:** `tsupport φ ⊆ interior (Icc a' b)` is properly used alongside `HasCompactSupport φ`.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` produced no warnings for `Box-Even-Reflection` / `box_even_reflection`.
