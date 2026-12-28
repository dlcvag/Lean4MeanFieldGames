# Fidelity Audit Comparison: `Subdifferential`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Sources**:
  - Ekeland & Temam (`Ekeland`), *Convex Analysis and Variational Problems*, Chapter I, §5.1, Definition 5.1, p. 20.
  - Brezis (`brezisFunctionalAnalysisSobolev2010`), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §1.4 and Exercise 1.8.
- **Standing assumptions**:
  - $E$ is a real normed vector space with continuous dual $E^*$.
- **Source definition and quantifiers**:
  - Given $f : E \to [-\infty, +\infty]$ and $x \in E$, the subdifferential $\partial f(x) \subseteq E^*$ is the set of continuous linear functionals $p \in E^*$ such that $f(x)$ is finite ($f(x) \ne -\infty$ and $f(x) \ne +\infty$) and
    $$
    f(x) + \langle p, y - x \rangle \le f(y) \quad \forall y \in E
    $$
    (so $\partial f(x) = \emptyset$ whenever $f(x) = \pm\infty$).

---

## 2. Comparison: Source vs. Note vs. Lean (`Spec`)

- **Vault Note (`vault/AnalysisBase/Convex/Subdifferential.md`)**:
  Defines $\partial f(x)$ for $f : E \to [-\infty, +\infty]$ and $x \in E$ as the set of continuous linear functionals $p$ with $f(x) + p(y - x) \le f(y)$ for all $y \in E$ when $f(x)$ is finite, and empty when $f(x) = \pm\infty$.
- **Lean Definition (`lean/AnalysisBase/Spec/Convex/Basic.lean`)**:
  ```lean
  def subdifferential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → EReal) (x : E) : Set (StrongDual ℝ E) :=
    {p | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y, f x + (p (y - x) : EReal) ≤ f y}
  ```

---

## 3. Five Separate Verdicts for the Definition

1. **Body (`PASS`)**:
   `{p | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y, f x + (p (y - x) : EReal) ≤ f y}` requires $f(x)$ to be finite (`f x ≠ ⊥ ∧ f x ≠ ⊤`) and $f(x) + p(y - x) \le f(y)$ for all $y \in E$. Because both `f x` and `(p (y - x) : EReal)` are finite reals under `f x ≠ ⊥ ∧ f x ≠ ⊤`, the addition `f x + (p (y - x) : EReal)` in `EReal` is ordinary real addition with no indeterminate `⊤ + ⊥` case.
2. **Carrier or type (`PASS`)**:
   `E` is a real normed space (`[NormedAddCommGroup E] [NormedSpace ℝ E]`), `f : E → EReal`, `x : E`, and the return type is `Set (StrongDual ℝ E)` (subsets of the continuous dual $E^*$).
3. **Well-definedness independently of representatives (`PASS`)**:
   `subdifferential` is defined on pointwise functions `f : E → EReal` and points `x : E`; no equivalence classes or quotient representatives are involved.
4. **Characterizes what the source means (`PASS`)**:
   Exact formalization of Definition 5.1 in Ekeland & Temam (Ch. I, §5.1, p. 20).
5. **Independence from arbitrary choice (`Classical.choose` or junk values) (`PASS`)**:
   Set comprehension over `StrongDual ℝ E` with no `Classical.choose` or junk-value dependence.

---

## 4. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | `source` | Ambient real normed vector space $E$. |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$. |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$. |
| `(f : E → EReal)` | `source` | Extended-real-valued function $f : E \to [-\infty, +\infty]$. |
| `(x : E)` | `source` | Point $x \in E$ at which the subdifferential is taken. |

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this definition.
