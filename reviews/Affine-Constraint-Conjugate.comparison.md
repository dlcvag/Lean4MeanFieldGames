# Fidelity Audit Comparison: `Affine-Constraint-Conjugate`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Sources**:
  - Brezis (`brezisFunctionalAnalysisSobolev2010`), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §1.4, Example 2 ("Indicator function of a subspace", p. 14).
  - Ekeland & Temam (`Ekeland`), *Convex Analysis and Variational Problems*, Chapter I, §4, Example 4.1 and Equations (4.5), (4.7)–(4.9), p. 17.
- **Standing assumptions**:
  - $E$ is a real normed vector space with continuous dual $E^*$.
- **Source premises and quantifiers**:
  - Let $S \subseteq E$ be a linear subspace, $x_0 \in E$, $\ell, p \in E^*$, and $c \in \mathbb{R}$.
  - Define $f : E \to (-\infty, +\infty]$ by $f(x) = \ell(x) + c$ if $x - x_0 \in S$ and $+\infty$ otherwise.
- **Source conclusion**:
  - The Fenchel conjugate $f^*(p)$ equals $(p - \ell)(x_0) - c$ if $p(v) = \ell(v)$ for every $v \in S$ (i.e., $p - \ell \in S^\perp$), and $+\infty$ otherwise.

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges` / `lean`)

- **Vault Note (`vault/AnalysisBase/Convex/Affine-Constraint-Conjugate.md`)**:
  States the formula for $f^*(p)$ for a real normed space $E$, linear subspace $S \subseteq E$, $x_0 \in E$, $\ell, p \in E^*$, and $c \in \mathbb{R}$.
- **Challenge (`Challenges/AnalysisBase/Convex/AffineConstraint.lean`)**:
  ```lean
  theorem affine_constraint_conjugate {E : Type*} [NormedAddCommGroup E]
      [NormedSpace ℝ E] (S : Submodule ℝ E) (x₀ : E)
      (ℓ p : StrongDual ℝ E) (c : ℝ) :
      AnalysisBase.Convex.conjugate
        (fun x => if x - x₀ ∈ S then ((ℓ x + c : ℝ) : EReal) else ⊤) p =
        if ∀ v ∈ S, p v = ℓ v then (((p - ℓ) x₀ - c : ℝ) : EReal) else ⊤
  ```
- **Mathematical Fidelity & Edge Cases**:
  - Exact match between source, note, and Lean (and proved in `lean/AnalysisBase/Convex/AffineConstraint.lean`).
  - Both `(ℓ x + c : ℝ)` and `((p - ℓ) x₀ - c : ℝ)` are coerced to `EReal` as finite real values, and points outside $x_0 + S$ take `⊤ : EReal`, so `(p x : EReal) - ⊤ = ⊥` contributes nothing to the supremum in `conjugate`.
  - No closedness assumption on $S$ is needed or imposed.

---

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | `source` | Ambient real normed space $E$. |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$. |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$. |
| `(S : Submodule ℝ E)` | `source` | Linear subspace $S \subseteq E$. |
| `(x₀ : E)` | `source` | Translation vector $x_0 \in E$. |
| `(ℓ : StrongDual ℝ E)` | `source` | Continuous linear functional $\ell \in E^*$ in the affine cost. |
| `(p : StrongDual ℝ E)` | `source` | Continuous linear functional $p \in E^*$ at which $f^*$ is evaluated. |
| `(c : ℝ)` | `source` | Constant shift $c \in \mathbb{R}$ in the affine cost. |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Conclusion dependencies**:
  - The conclusion is an equality in `EReal` depending on `E`, `S`, `x₀`, `ℓ`, `p`, and `c`, with no existential witnesses or unspecified constants.
- **Definitions in closure**:
  - `AnalysisBase.Convex.conjugate` (in `lean/AnalysisBase/Spec/Convex/Basic.lean`), audited in `Fenchel-Conjugate`.
  - Mathlib definitions: `NormedAddCommGroup`, `NormedSpace`, `Submodule`, `StrongDual`, `EReal`.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
