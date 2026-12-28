# Fidelity Audit Comparison: `Affine-Minorant-Conjugate`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Sources**:
  - Brezis (`brezisFunctionalAnalysisSobolev2010`), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §1.4 ("Conjugate Convex Functions"), p. 12.
  - Ekeland & Temam (`Ekeland`), *Convex Analysis and Variational Problems*, Chapter I, §4.1, Equation (4.2), p. 16.
- **Standing assumptions**:
  - $E$ is a real normed vector space with continuous dual $E^*$.
  - In Brezis §1.4 (p. 12), $f : E \to (-\infty, +\infty]$ is a proper function ($\forall x,\, f(x) \ne -\infty$ and $\operatorname{dom}(f) \ne \emptyset$).
- **Source premises and quantifiers**:
  - For any proper $f : E \to [-\infty, +\infty]$, $p \in E^*$, and $c \in \mathbb{R}$, the affine function $x \mapsto \langle p, x \rangle - c$ minorizes $f$ everywhere on $E$ ($\langle p, x \rangle - c \le f(x)$ for all $x \in E$) if and only if $f^*(p) \le c$.

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges` / `lean`)

- **Vault Note (`vault/AnalysisBase/Convex/Affine-Minorant-Conjugate.md`)**:
  States that for proper $f : E \to [-\infty, +\infty]$, continuous linear $p \in E^*$, and $c \in \mathbb{R}$, $p(x) - c \le f(x)$ for all $x \in E$ if and only if $f^*(p) \le c$.
- **Challenge (`Challenges/AnalysisBase/Convex/Conjugate.lean`)**:
  ```lean
  theorem affine_minorant_iff_conjugate_le {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
      (p : StrongDual ℝ E) (c : ℝ) :
      (∀ x, ((p x - c : ℝ) : EReal) ≤ f x) ↔ conjugate f p ≤ (c : EReal)
  ```
- **Mathematical Fidelity & Edge Cases**:
  - Exact match between source, note, and Lean (and proved in `lean/AnalysisBase/Convex/Conjugate.lean`).
  - For every $x \in E$, since $p(x)$ and $c$ are finite reals, `((p x - c : ℝ) : EReal) ≤ f x` is equivalent to `(p x : EReal) - f x ≤ (c : EReal)` in `EReal` (checking the cases $f(x) \in \mathbb{R}$, $f(x) = \top$, and $f(x) = \bot$), so taking the supremum over $x \in E$ gives `conjugate f p ≤ (c : EReal)`.
  - Non-vacuity: $f = 0$ on $E = \mathbb{R}$ is proper and satisfies the equivalence for any $p$ and $c$.

---

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | `source` | Ambient real normed space $E$. |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$. |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$. |
| `(f : E → EReal)` | `source` | Extended-real-valued function $f : E \to [-\infty, +\infty]$. |
| `(hf : IsProper f)` — `∀ x, f x ≠ ⊥` | `standing` | Standing assumption of Brezis §1.4 (p. 12) that $f$ takes values in $(-\infty, +\infty]$. |
| `(hf : IsProper f)` — `∃ x, f x ≠ ⊤` | `standing` | Standing assumption of Brezis §1.4 (p. 12) that $D(f) \ne \emptyset$. |
| `(p : StrongDual ℝ E)` | `source` | Continuous linear functional $p \in E^*$. |
| `(c : ℝ)` | `source` | Real constant $c \in \mathbb{R}$. |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Conclusion dependencies**:
  - The conclusion is a logical equivalence depending on `E`, `f`, `p`, and `c`, with no existential witnesses or unspecified constants.
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` and `AnalysisBase.Convex.conjugate` (in `lean/AnalysisBase/Spec/Convex/Basic.lean`), audited in `Proper-Function` and `Fenchel-Conjugate`.
  - Mathlib definitions: `NormedAddCommGroup`, `NormedSpace`, `StrongDual`, `EReal`.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
