Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

In Brezis (2010, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Chapter 1, Section 1.2, Application 2 / Example 1, pp. 7–8, and Section 1.4, Example 3, pp. 14–15) and Ekeland & Temam (1999, *Convex Analysis and Variational Problems*, Chapter I, Section 1.3, Corollary 1.2, p. 6):

- **Standing assumptions**: $E$ is a real normed vector space with topological dual $E^* = \mathcal{L}(E, \mathbb{R})$ (`StrongDual ℝ E`).
- **Quantified variables and hypotheses**:
  - $C \subset E$ is a subset of $E$.
  - $C$ is nonempty ($C \neq \emptyset$).
  - $C$ is closed in $E$.
  - $C$ is convex in $E$.
- **Source conclusion**:
  $C$ is the intersection of all closed supporting half-spaces containing it:
  $$C = \bigcap_{p \in E^*} \left\{ x \in E \;\middle|\; \langle p, x \rangle \le \sup_{y \in C} \langle p, y \rangle \right\},$$
  where $\sup_{y \in C} \langle p, y \rangle \in (-\infty, +\infty]$ is the extended-real supremum (support function $\sigma_C(p)$).

## 2. Comparison: Source vs. Note vs. Lean

- **Note (`vault/AnalysisBase/Convex/Closed-Convex-Halfspaces.md`)**: States that a nonempty closed convex set $C$ is the intersection over all continuous linear functionals $p \in E^*$ of $\{x : p(x) \le \sup_C p\}$ with extended suprema. Matches the source.
- **Lean (`AnalysisBase.Convex.closed_convex_eq_support_halfspaces`)**:
  ```lean
  theorem closed_convex_eq_support_halfspaces {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      (C : Set E) (hC : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) :
      C = ⋂ p : StrongDual ℝ E, {x | (p x : EReal) ≤ ⨆ y ∈ C, (p y : EReal)}
  ```
  - Matches both the note and the source. Using `EReal` for `(p x : EReal) ≤ ⨆ y ∈ C, (p y : EReal)` ensures the supremum `⨆ y ∈ C, (p y : EReal)` takes values in the complete lattice `EReal` (`⊤` when $p$ is unbounded above on $C$, yielding the whole space $E$ for that factor in the intersection), avoiding any `Real.sSup` junk values on unbounded sets.

## 3. Table of Binders and Hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | `typing` | Carrier type of the ambient space $E$. |
| `[NormedAddCommGroup E]` | `standing` | Standing assumption that $E$ is a normed space (Brezis Ch. 1; Ekeland–Temam Ch. I). |
| `[NormedSpace ℝ E]` | `standing` | Standing assumption that $E$ is a real normed vector space. |
| `(C : Set E)` | `source` | Subset $C \subset E$. |
| `(hC : C.Nonempty)` | `source` | Hypothesis that $C$ is nonempty. |
| `(hcl : IsClosed C)` | `source` | Hypothesis that $C$ is closed. |
| `(hcv : Convex ℝ C)` | `source` | Hypothesis that $C$ is convex. |

## 4. Constants, Witnesses, and Closure Checks

- **Theorem dependencies of constants/witnesses**: The conclusion is the set identity `C = ⋂ p : StrongDual ℝ E, {x | (p x : EReal) ≤ ⨆ y ∈ C, (p y : EReal)}`; there are no existential witnesses or constants.
- **Vacuity and junk values**: Non-vacuous; `EReal` has a `CompleteLattice` instance so `⨆ y ∈ C, (p y : EReal)` is exact without boundedness assumptions.
- **Definitions in closure**: Uses only standard Mathlib definitions (`Set.Nonempty`, `IsClosed`, `Convex`, `StrongDual`, `Set.iInter`, `iSup`, `EReal`).

## 5. Mechanical Warnings (`mfg.py coherence`)

- No warnings from `mfg.py coherence` for `Closed-Convex-Halfspaces` (`coherence: 244 notes, 0 problems`).
