# Fidelity Audit: `Box-Odd-Reflection-C1`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source:** Project lemma (`tags` includes `project-lemma`), adapted from the reflection technique of Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), §9.2, Lemma 9.2 (printed p. 273), which treats even reflection of $W^{1,p}$ functions on a half-cylinder and does not print this $C^1$ odd-reflection theorem.

- **Mathematical statement:** Let $n \in \mathbb{N}$, $i \in \{1, \ldots, n\}$, and $a \le b \in \mathbb{R}^n$. Let $Q = \prod_k [a_k, b_k]$, $a' = \mathrm{update}\ a\ i\ (2a_i - b_i)$, $Q' = \prod_k [a'_k, b_k]$, and $R(x) = \mathrm{update}\ x\ i\ (2a_i - x_i)$. If $u : \mathbb{R}^n \to \mathbb{R}$ is $C^1$ in an ambient neighborhood of every point of $Q$ and $u(x) = 0$ for all $x \in Q$ with $x_i = a_i$, then the odd reflection $w(x) = -u(R(x))$ ($x_i < a_i$), $w(x) = u(x)$ ($x_i \ge a_i$) is $C^1$ on $\operatorname{int}(Q')$.

## 2. Table of binders and hypotheses

The statement `AnalysisBase.Sobolev.box_odd_reflection_c1` uses only Mathlib types and predicates (no project-defined structures):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `ruled` | Dimension $n$ (`i : Fin n` requires $n \ge 1$) in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `{a b : Fin n → ℝ}` | `ruled` | Box endpoints defining $Q = \prod_k [a_k, b_k]$ in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `(hle : a ≤ b)` | `ruled` | Ensures $a_k \le b_k$ so $Q$ is nonempty and $a'_i \le a_i \le b_i$ in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `(i : Fin n)` | `ruled` | Reflecting coordinate face $x_i = a_i$ in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `{u : (Fin n → ℝ) → ℝ}` | `ruled` | Real-valued function in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `(hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)` | `ruled` | Ambient $C^1$ regularity near every point of $Q$ in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `(hface : ∀ x ∈ Set.Icc a b, x i = a i → u x = 0)` | `ruled` | Vanishing on the reflecting face (necessary for odd reflection to be continuous and $C^1$ across $x_i = a_i$) in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |

### Proof sketch (for the project lemma)

Let $U = \operatorname{int}(Q')$.
- If $a_k = b_k$ for some $k$, then $U = \varnothing$ and `ContDiffOn ℝ 1 w ∅` holds trivially.
- Otherwise $a_k < b_k$ for all $k$, so $U = \prod_k (a'_k, b_k)$ is open and nonempty.
  - On $\{x \in U : x_i > a_i\}$, $x \in Q$ and $w = u$ locally, so $w$ is $C^1$ with $Dw(x) = Du(x)$.
  - On $\{x \in U : x_i < a_i\}$, $R(x) \in Q$ (since $2a_i - b_i < x_i < a_i \implies a_i < 2a_i - x_i < b_i$) and $w = -u \circ R$ locally, so $w$ is $C^1$ with $Dw(x) = -Du(R(x)) \circ DR$.
  - On $\{x \in U : x_i = a_i\}$, $x$ lies in the relative interior of the face $\{y \in Q : y_i = a_i\}$. Since $u$ vanishes on this face, every tangential partial derivative $\partial_j u(x) = 0$ ($j \ne i$). Hence $-Du(x) \circ DR = Du(x)$ (tangential components are $0$, normal component is $-(-1)\partial_i u(x) = \partial_i u(x)$). Since $u(x) = 0$ and $R(y) - x$ flips only coordinate $i$, $w$ is Fréchet differentiable at $x$ with $Dw(x) = Du(x)$, and $Dw$ is continuous at $x$ because $-Du(R(y)) \circ DR \to -Du(x) \circ DR = Du(x)$ as $y \to x$.
  Therefore $w$ is $C^1$ on the open set $U$.

## 3. Constants and witnesses in the conclusion

There are no existential witnesses or quantitative constants; the conclusion is the predicate `ContDiffOn ℝ 1 w (interior (Set.Icc a' b))`.

## 4. Source against note

- Front matter includes `"project-lemma"` in `tags`.
- Fidelity section explicitly states that Brezis Lemma 9.2 treats even reflection of $W^{1,p}$ functions on a half-cylinder and does not state this odd-reflection $C^1$ theorem, complying with the 22 November 2026 ruling in `plan.md` section 7.

## 5. Note against Lean

Every binder, hypothesis, reflection definition, and the conclusion `ContDiffOn ℝ 1 w (interior (Set.Icc a' b))` match `AnalysisBase.Sobolev.box_odd_reflection_c1` term-for-term.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous. Take $n = 1$, $a_0 = 0$, $b_0 = 1$, $i = 0$, $u(x) = x_0$: `hface` holds ($u(0) = 0$), and $w(x) = x_0$ is $C^1$ on $(-1, 1)$.
- **Junk values:** No integrals or raw `fderiv` values appear in the statement; `ContDiffAt ℝ 1` and `ContDiffOn ℝ 1` are genuine differentiability predicates.
- **Definitions:** Only standard Mathlib definitions are used.
- **Readability:** Clear, standard mathematical statement.
- **Weak targets:** Exact $C^1$ odd-reflection lemma on an open doubled box.
- **Known traps:** None triggered.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` produced no warnings for `Box-Odd-Reflection-C1` / `box_odd_reflection_c1`.
