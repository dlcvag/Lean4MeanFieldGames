# Fidelity Audit Comparison: `Fenchel-Conjugate`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Sources**:
  - Brezis (`brezisFunctionalAnalysisSobolev2010`), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §1.4, Definition on p. 12 (2011 printing p. 10).
  - Ekeland & Temam (`Ekeland`), *Convex Analysis and Variational Problems*, Chapter I, §4, Definition 4.1, p. 16.
- **Standing assumptions**:
  - $E$ is a real normed vector space, and $E^*$ is its topological dual (the space of continuous linear functionals on $E$).
- **Source definition and quantifiers**:
  - Given a function $f : E \to [-\infty, +\infty]$ (or $(-\infty, +\infty]$) and a continuous linear functional $p \in E^*$, the Fenchel–Legendre conjugate $f^* : E^* \to [-\infty, +\infty]$ is defined by
    $$
    f^*(p) = \sup_{x \in E} \bigl( \langle p, x \rangle - f(x) \bigr) \in [-\infty, +\infty],
    $$
    where for finite $\langle p, x \rangle \in \mathbb{R}$, $\langle p, x \rangle - (+\infty) = -\infty$ and $\langle p, x \rangle - (-\infty) = +\infty$.

---

## 2. Comparison: Source vs. Note vs. Lean (`Spec`)

- **Vault Note (`vault/AnalysisBase/Convex/Fenchel-Conjugate.md`)**:
  Defines the conjugate of $f : E \to [-\infty, +\infty]$ at a continuous linear functional $p$ as $f^*(p) = \sup_{x \in E} (p(x) - f(x)) \in [-\infty, +\infty]$.
- **Lean Definition (`lean/AnalysisBase/Spec/Convex/Basic.lean`)**:
  ```lean
  noncomputable def conjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → EReal) (p : StrongDual ℝ E) : EReal :=
    ⨆ x, (p x : EReal) - f x
  ```

---

## 3. Five Separate Verdicts for the Definition

1. **Body (`PASS`)**:
   `⨆ x, (p x : EReal) - f x` computes the supremum over $x \in E$ in the complete lattice `EReal = [-\infty, +\infty]`. Because `p x : ℝ` is always finite, `(p x : EReal)` is never `⊤` or `⊥`, so `(p x : EReal) - f x` evaluates to `((p x - r : ℝ) : EReal)` when `f x = (r : EReal)`, to `⊥` ($-\infty$) when `f x = ⊤` ($+\infty$), and to `⊤` ($+\infty$) when `f x = ⊥` ($-\infty$). No indeterminate `(+\infty) - (+\infty)` or `(-\infty) - (-\infty)` arithmetic can occur.
2. **Carrier or type (`PASS`)**:
   `E` is a real normed space (`[NormedAddCommGroup E] [NormedSpace ℝ E]`), `f : E → EReal` maps into $[-\infty, +\infty]$, `p : StrongDual ℝ E` (`E →L[ℝ] ℝ`) belongs to the continuous dual $E^*$, and the output type is `EReal`.
3. **Well-definedness independently of representatives (`PASS`)**:
   `conjugate` operates on pointwise functions `f : E → EReal` and continuous linear functionals `p : StrongDual ℝ E`; no equivalence classes or quotient representatives are involved.
4. **Characterizes what the source means (`PASS`)**:
   Exact formalization of $f^*(p) = \sup_{x \in E} (\langle p, x \rangle - f(x))$ from Brezis (§1.4) and Ekeland & Temam (Ch. I, Definition 4.1).
5. **Independence from arbitrary choice (`Classical.choose` or junk values) (`PASS`)**:
   `⨆` (`iSup`) on the complete linear order `EReal` is canonical, and `(p x : EReal) - f x` never hits a junk fallback because `(p x : EReal)` is finite.

---

## 4. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | `source` | Ambient real normed vector space $E$. |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$ (Brezis §1.4). |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$ (Brezis §1.4). |
| `(f : E → EReal)` | `source` | Extended-real-valued function $f : E \to [-\infty, +\infty]$. |
| `(p : StrongDual ℝ E)` | `source` | Continuous linear functional $p \in E^*$. |

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this definition.
