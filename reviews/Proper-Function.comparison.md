# Fidelity Audit Comparison: `Proper-Function`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Sources**:
  - Ekeland & Temam (`Ekeland`), *Convex Analysis and Variational Problems*, Chapter I, §2.1, Definition 2.3, p. 9.
  - Brezis (`brezisFunctionalAnalysisSobolev2010`), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §1.2, p. 5, and §1.4, p. 12.
- **Source definition and quantifiers**:
  - An extended-real-valued function $f : E \to [-\infty, +\infty]$ is *proper* if:
    1. For every $x \in E$, $f(x) \ne -\infty$ (so $f$ takes values in $(-\infty, +\infty]$), and
    2. There exists $x \in E$ such that $f(x) \ne +\infty$ (i.e., $f$ is not identically $+\infty$, so $\operatorname{dom}(f) \ne \emptyset$).

---

## 2. Comparison: Source vs. Note vs. Lean (`Spec`)

- **Vault Note (`vault/AnalysisBase/Convex/Proper-Function.md`)**:
  Defines a function $f : E \to [-\infty, +\infty]$ to be proper if $f(x) \ne -\infty$ for every $x \in E$ and $f(x) < +\infty$ for some $x \in E$.
- **Lean Definition (`lean/AnalysisBase/Spec/Convex/Basic.lean`)**:
  ```lean
  def IsProper {E : Type*} (f : E → EReal) : Prop :=
    (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤
  ```

---

## 3. Five Separate Verdicts for the Definition

1. **Body (`PASS`)**:
   `(∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤` in `EReal` (where `⊥ = -\infty` and `⊤ = +\infty`) states that $f(x) \ne -\infty$ for all $x \in E$ and $f(x) \ne +\infty$ for at least one $x \in E$ (which, together with $f(x) \ne -\infty$, means $f(x) \in \mathbb{R}$ is finite).
2. **Carrier or type (`PASS`)**:
   `{E : Type*}` (any type, as no algebraic or topological structure on $E$ enters the definition of properness), `(f : E → EReal)`, returning `Prop`.
3. **Well-definedness independently of representatives (`PASS`)**:
   `IsProper` is a predicate on pointwise functions `f : E → EReal`; no equivalence classes or quotient representatives are involved.
4. **Characterizes what the source means (`PASS`)**:
   Exact characterization of a proper extended-real-valued function in Ekeland & Temam (Ch. I, §2.1) and Brezis (§1.4).
5. **Independence from arbitrary choice (`Classical.choose` or junk values) (`PASS`)**:
   Purely logical conjunction of universal and existential quantifiers on `EReal`, with no `Classical.choose` or junk values.

---

## 4. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | `source` | Domain type $E$. |
| `(f : E → EReal)` | `source` | Extended-real-valued function $f : E \to [-\infty, +\infty]$. |

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this definition.
