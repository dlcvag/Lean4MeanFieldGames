Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

In Brezis (2010, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Chapter 1, Section 1.4, Example 3, pp. 14–15) and Ekeland & Temam (1999, *Convex Analysis and Variational Problems*, Chapter I, Section 4.1, Example 4.1, p. 17):

- **Standing assumptions**:
  - $E$ is a real normed vector space with topological dual $E^* = \mathcal{L}(E, \mathbb{R})$ (`StrongDual ℝ E`).
- **Quantified variables and hypotheses**:
  - $C \subset E$ is a nonempty subset ($C \neq \emptyset$, so that its convex indicator function $I_C$ is proper; Brezis Section 1.4, Example 3, p. 14).
  - $p \in E^*$.
  - $I_C : E \to [-\infty, +\infty]$ is the convex indicator function of $C$, defined by $I_C(x) = 0$ if $x \in C$ and $I_C(x) = +\infty$ if $x \notin C$.
- **Source conclusion**:
  $$I_C^*(p) = \sup_{x \in C} \langle p, x \rangle.$$

## 2. Comparison: Source vs. Note vs. Lean

- **Note (`vault/AnalysisBase/Convex/Conjugate-Indicator.md`)**: States that for nonempty $C$, the convex indicator's conjugate is the support function $\sup_C p$, and notes that convexity and closedness of $C$ are unnecessary for this calculation. Matches the source.
- **Lean (`AnalysisBase.Convex.conjugate_indicator`)**:
  ```lean
  theorem conjugate_indicator {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (hC : C.Nonempty)
      (p : StrongDual ℝ E) :
      conjugate ((Cᶜ).indicator (fun _ => (⊤ : EReal))) p =
        ⨆ x ∈ C, (p x : EReal)
  ```
  - Matches both the note and the source. In Mathlib, `(Cᶜ).indicator (fun _ => (⊤ : EReal)) x` evaluates to `0` when `x ∈ C` (`x ∉ Cᶜ`) and to `⊤` (`+∞`) when `x ∉ C` (`x ∈ Cᶜ`), which is the exact convex indicator function $I_C$.

## 3. Table of Binders and Hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | `typing` | Carrier type of the ambient space $E$. |
| `[NormedAddCommGroup E]` | `standing` | Standing assumption that $E$ is a normed space (Brezis Ch. 1; Ekeland–Temam Ch. I). |
| `[NormedSpace ℝ E]` | `standing` | Standing assumption that $E$ is a real normed vector space. |
| `(C : Set E)` | `source` | Subset $C \subset E$. |
| `(hC : C.Nonempty)` | `source` | Hypothesis that $C$ is nonempty (Brezis §1.4, Example 3, p. 14). |
| `(p : StrongDual ℝ E)` | `source` | Dual functional $p \in E^*$. |

## 4. Constants, Witnesses, and Closure Checks

- **Theorem dependencies of constants/witnesses**: The conclusion is an exact identity in `EReal` with no existential witnesses or constants.
- **Vacuity and junk values**: Non-vacuous; both sides take values in `EReal`, where `⨆ x ∈ C, (p x : EReal)` is exact without boundedness assumptions.
- **Definitions in closure**:
  - `AnalysisBase.Convex.conjugate` (`Fenchel-Conjugate`, audited and passed): `⨆ x : E, ((p x : EReal) - f x)`.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No warnings from `mfg.py coherence` for `Conjugate-Indicator` (`coherence: 244 notes, 0 problems`).
