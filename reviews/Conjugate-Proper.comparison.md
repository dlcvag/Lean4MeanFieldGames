Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

In Brezis (2010, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Chapter 1, Section 1.4, Theorem 1.10, p. 14) and Ekeland & Temam (1999, *Convex Analysis and Variational Problems*, Chapter I, Section 4.1, Proposition 4.1, p. 17):

- **Standing assumptions**:
  - $E$ is a real normed vector space with topological dual $E^* = \mathcal{L}(E, \mathbb{R})$ (`StrongDual ℝ E`).
- **Quantified variables and hypotheses**:
  - $f : E \to [-\infty, +\infty]$ is a proper function (`hf : IsProper f`).
  - $f$ is convex on its effective domain $\operatorname{dom} f = \{x \in E : f(x) < +\infty\}$.
  - $f$ is lower semicontinuous on $E$.
- **Source conclusion**:
  The Fenchel conjugate $f^* : E^* \to [-\infty, +\infty]$ is proper (`IsProper (conjugate f)`), i.e., $f^*(p) > -\infty$ for all $p \in E^*$ and there exists $p_0 \in E^*$ with $f^*(p_0) < +\infty$.

## 2. Comparison: Source vs. Note vs. Lean

- **Note (`vault/AnalysisBase/Convex/Conjugate-Proper.md`)**: States that for $f \in \Gamma_0$ (proper, convex on its domain, and lower semicontinuous), $f^*$ is proper. Matches the source.
- **Lean (`AnalysisBase.Convex.conjugate_proper`)**:
  ```lean
  theorem conjugate_proper {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
      (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
      (hl : LowerSemicontinuous f) :
      IsProper (conjugate f)
  ```
  - Matches both the note and the source.

## 3. Table of Binders and Hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | `typing` | Carrier type of the ambient space $E$. |
| `[NormedAddCommGroup E]` | `standing` | Standing assumption that $E$ is a normed space (Brezis Ch. 1; Ekeland–Temam Ch. I). |
| `[NormedSpace ℝ E]` | `standing` | Standing assumption that $E$ is a real normed vector space. |
| `(f : E → EReal)` | `source` | Extended-real function $f$. |
| `(hf : IsProper f)` | `source` | Hypothesis that $f$ is proper (never $\bot$ and finite somewhere). |
| `(hc : ConvexOn ℝ (setOf fun x => f x < ⊤) (fun x => (f x).toReal))` | `source` | Hypothesis that $f$ is convex on its effective domain $\operatorname{dom} f$. |
| `(hl : LowerSemicontinuous f)` | `source` | Hypothesis that $f$ is lower semicontinuous. |

## 4. Constants, Witnesses, and Closure Checks

- **Theorem dependencies of constants/witnesses**: The existential witness $p \in E^*$ inside `IsProper (conjugate f)` depends on $f$, matching the source.
- **Vacuity and junk values**: Non-vacuous; `EReal.toReal` in `hc` is restricted to $\operatorname{dom} f = \{x \mid f(x) < \top\}$, where `hf : IsProper f` ensures $f(x)$ is finite.
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`Proper-Function`, audited and passed): `(∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤`.
  - `AnalysisBase.Convex.conjugate` (`Fenchel-Conjugate`, audited and passed): `⨆ x : E, ((p x : EReal) - f x)`.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No warnings from `mfg.py coherence` for `Conjugate-Proper` (`coherence: 244 notes, 0 problems`).
