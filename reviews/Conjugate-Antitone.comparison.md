Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

In Brezis (2010, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Chapter 1, Section 1.4, Remark 15, p. 16) and Ekeland & Temam (1999, *Convex Analysis and Variational Problems*, Chapter I, Section 4.1, Equation (4.4), p. 17):

- **Standing assumptions**:
  - $E$ is a real normed vector space with topological dual $E^* = \mathcal{L}(E, \mathbb{R})$ (`StrongDual ℝ E`).
  - Functions $f, g : E \to (-\infty, +\infty]$ are proper extended-real functions (never $-\infty$ and not identically $+\infty$; Brezis Section 1.4, p. 13).
- **Quantified variables and hypotheses**:
  - $f, g : E \to [-\infty, +\infty]$ are proper functions.
  - $f(x) \le g(x)$ for all $x \in E$.
  - $p \in E^*$.
- **Source conclusion**:
  $$g^*(p) \le f^*(p).$$

## 2. Comparison: Source vs. Note vs. Lean

- **Note (`vault/AnalysisBase/Convex/Conjugate-Antitone.md`)**: States that if proper $f \le g$, then $g^* \le f^*$. Matches the source.
- **Lean (`AnalysisBase.Convex.conjugate_antitone`)**:
  ```lean
  theorem conjugate_antitone {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : E → EReal)
      (hf : IsProper f) (hg : IsProper g) (hfg : ∀ x, f x ≤ g x) (p : StrongDual ℝ E) :
      conjugate g p ≤ conjugate f p
  ```
  - Matches both the note and the source.

## 3. Table of Binders and Hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | `typing` | Carrier type of the ambient space $E$. |
| `[NormedAddCommGroup E]` | `standing` | Standing assumption that $E$ is a normed space (Brezis Ch. 1; Ekeland–Temam Ch. I). |
| `[NormedSpace ℝ E]` | `standing` | Standing assumption that $E$ is a real normed vector space. |
| `(f : E → EReal)` | `source` | First extended-real function $f$. |
| `(g : E → EReal)` | `source` | Second extended-real function $g$. |
| `(hf : IsProper f)` | `standing` | Standing assumption in Brezis §1.4 (p. 13) and the note that $f$ is proper. |
| `(hg : IsProper g)` | `standing` | Standing assumption in Brezis §1.4 (p. 13) and the note that $g$ is proper. |
| `(hfg : ∀ x, f x ≤ g x)` | `source` | Pointwise ordering hypothesis $f \le g$. |
| `(p : StrongDual ℝ E)` | `source` | Dual element $p \in E^*$. |

## 4. Constants, Witnesses, and Closure Checks

- **Theorem dependencies of constants/witnesses**: The conclusion `conjugate g p ≤ conjugate f p` is an inequality in `EReal` with no existential witnesses or constants.
- **Vacuity and junk values**: Non-vacuous; `conjugate` is defined via `⨆ x : E, ((p x : EReal) - f x)` in the complete lattice `EReal`.
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`Proper-Function`, audited and passed): `(∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤`.
  - `AnalysisBase.Convex.conjugate` (`Fenchel-Conjugate`, audited and passed): `⨆ x : E, ((p x : EReal) - f x)`.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No warnings from `mfg.py coherence` for `Conjugate-Antitone` (`coherence: 244 notes, 0 problems`).
