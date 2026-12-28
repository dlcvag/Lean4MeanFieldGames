Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

In Brezis (2010, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Chapter 1, Section 1.4, p. 13) and Ekeland & Temam (1999, *Convex Analysis and Variational Problems*, Chapter I, Section 4.1, p. 17):

- **Standing assumptions**:
  - $E$ is a real normed vector space with topological dual $E^* = \mathcal{L}(E, \mathbb{R})$ (`StrongDual ℝ E`).
- **Quantified variables and hypotheses**:
  - $f : E \to [-\infty, +\infty]$ is a proper function (`hf : IsProper f`, i.e., $f(x) > -\infty$ for all $x \in E$ and there exists $x_0 \in E$ with $f(x_0) < +\infty$).
  - $p \in E^*$.
- **Source conclusion**:
  $$f^*(p) > -\infty \quad (\text{i.e., } f^*(p) \neq -\infty).$$

## 2. Comparison: Source vs. Note vs. Lean

- **Note (`vault/AnalysisBase/Convex/Conjugate-Never-Minus-Infinity.md`)**: States that the conjugate of a proper function never takes $-\infty$. Matches the source.
- **Lean (`AnalysisBase.Convex.conjugate_ne_bot`)**:
  ```lean
  theorem conjugate_ne_bot {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
      (p : StrongDual ℝ E) : conjugate f p ≠ ⊥
  ```
  - Matches both the note and the source.

## 3. Table of Binders and Hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | `typing` | Carrier type of the ambient space $E$. |
| `[NormedAddCommGroup E]` | `standing` | Standing assumption that $E$ is a normed space (Brezis Ch. 1; Ekeland–Temam Ch. I). |
| `[NormedSpace ℝ E]` | `standing` | Standing assumption that $E$ is a real normed vector space. |
| `(f : E → EReal)` | `source` | Extended-real function $f$. |
| `(hf : IsProper f)` | `source` | Hypothesis that $f$ is proper (finite at some point $x_0 \in E$ and never $-\infty$). |
| `(p : StrongDual ℝ E)` | `source` | Dual functional $p \in E^*$. |

## 4. Constants, Witnesses, and Closure Checks

- **Theorem dependencies of constants/witnesses**: The conclusion `conjugate f p ≠ ⊥` has no existential witnesses or constants.
- **Vacuity and junk values**: Non-vacuous; `⊥ : EReal` is $-\infty$.
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`Proper-Function`, audited and passed): `(∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤`.
  - `AnalysisBase.Convex.conjugate` (`Fenchel-Conjugate`, audited and passed): `⨆ x : E, ((p x : EReal) - f x)`.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No warnings from `mfg.py coherence` for `Conjugate-Never-Minus-Infinity` (`coherence: 244 notes, 0 problems`).
