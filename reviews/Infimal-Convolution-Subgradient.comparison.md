# Fidelity Audit Comparison: `Infimal-Convolution-Subgradient`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@Ekeland` (Chapter I, §5, Definition 5.1) and `@brezisFunctionalAnalysisSobolev2010` (Exercise 1.23, pp. 26–27):
- **Standing assumptions**: $E$ is a real normed vector space with topological dual $E^*$.
- **Premises and quantifiers**: Let $f, g : E \to (-\infty, +\infty]$ be proper functions, let $x, y \in E$ be such that $f(y) < +\infty$, $g(x - y) < +\infty$, and $y$ attains the infimal convolution at $x$:
  $$(f \mathbin{\square} g)(x) = f(y) + g(x - y),$$
  and let $p \in E^*$.
- **Conclusion**:
  $$p \in \partial (f \mathbin{\square} g)(x) \iff p \in \partial f(y) \;\wedge\; p \in \partial g(x - y).$$

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Infimal-Convolution-Subgradient.md`) states that for proper $f, g : E \to [-\infty, +\infty]$, if $f(y) < \top$, $g(x - y) < \top$, and $(f \mathbin{\square} g)(x) = f(y) + g(x - y)$, then $p \in \partial (f \mathbin{\square} g)(x) \iff p \in \partial f(y) \wedge p \in \partial g(x - y)$.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/Calculus.lean` and `lean/AnalysisBase/Convex/Calculus.lean` declare `AnalysisBase.Convex.infConvolution_subgradient_at_minimizer`:
  ```lean
  theorem infConvolution_subgradient_at_minimizer {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : E → EReal)
      (hf : IsProper f) (hg : IsProper g) (x y : E) (p : StrongDual ℝ E)
      (hfy : f y < ⊤) (hgxy : g (x - y) < ⊤)
      (hmin : infConvolution f g x = f y + g (x - y)) :
      p ∈ subdifferential (infConvolution f g) x ↔
        p ∈ subdifferential f y ∧ p ∈ subdifferential g (x - y)
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - Under `hf : IsProper f`, `hg : IsProper g`, `hfy : f y < ⊤`, and `hgxy : g (x - y) < ⊤`, both $f(y)$ and $g(x - y)$ are finite reals, so $f(y) + g(x - y)$ is their finite real sum and `(infConvolution f g) x` is finite.
  - Thus all three subdifferentials (`subdifferential (infConvolution f g) x`, `subdifferential f y`, and `subdifferential g (x - y)`) are evaluated at points where the respective functions are finite.

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| `{E : Type*}` | `standing` | Ambient real normed space $E$ |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$ |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$ |
| `(f : E → EReal)` | `source` | First proper function $f$ |
| `(g : E → EReal)` | `source` | Second proper function $g$ |
| `(hf : IsProper f)` | `source` | Properness of $f$ |
| `(hg : IsProper g)` | `source` | Properness of $g$ |
| `(x : E)` | `source` | Point $x \in E$ where $f \mathbin{\square} g$ is evaluated |
| `(y : E)` | `source` | Minimizer $y \in E$ attaining the infimal convolution decomposition at $x$ |
| `(p : StrongDual ℝ E)` | `source` | Candidate subgradient $p \in E^*$ |
| `(hfy : f y < ⊤)` | `source` | Finiteness of $f$ at $y$ |
| `(hgxy : g (x - y) < ⊤)` | `source` | Finiteness of $g$ at $x - y$ |
| `(hmin : infConvolution f g x = f y + g (x - y))` | `source` | Attainment of $(f \mathbin{\square} g)(x)$ at $y$ |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: None (universal equivalence).
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Proper-Function`, `PASS`).
  - `AnalysisBase.Convex.infConvolution` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Infimal-Convolution`, `PASS`).
  - `AnalysisBase.Convex.subdifferential` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Subdifferential`, `PASS`).

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
