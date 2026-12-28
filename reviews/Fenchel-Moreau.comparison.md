# Fidelity Audit Comparison: `Fenchel-Moreau`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@brezisFunctionalAnalysisSobolev2010` (Theorem 1.10 / Proposition 1.9, pp. 13–14):
- **Standing assumptions**: $X$ is a real normed vector space with topological dual $X^*$.
- **Premises and quantifiers**: Let $f : X \to (-\infty, +\infty]$ be a convex lower semicontinuous function (equivalently, its epigraph $\{(x, t) \in X \times \mathbb{R} : f(x) \le t\}$ is closed and convex in $X \times \mathbb{R}$ and $f(x) \ne -\infty$ for all $x$).
- **Conclusion (Fenchel–Moreau / supremum of continuous affine minorants)**: For every $x \in X$, $f(x)$ is the supremum of $\varphi(x) + c$ over all $\varphi \in X^*$ and $c \in \mathbb{R}$ satisfying $\varphi(y) + c \le f(y)$ for all $y \in X$.

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Fenchel-Moreau.md`) states that for a real normed space $X$ and $f : X \to (-\infty, \infty]$ with closed convex epigraph $\{(x, t) \in X \times \mathbb{R} : f(x) \le t\}$, for every $x \in X$, $f(x)$ is the supremum of $\varphi(x) + c$ over continuous linear functionals $\varphi$ and reals $c$ with $\varphi + c \le f$ everywhere.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/Duality.lean` and `lean/AnalysisBase/Convex/Duality.lean` declare `AnalysisBase.Convex.eq_iSup_affine_minorants`:
  ```lean
  theorem eq_iSup_affine_minorants {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {f : X → EReal} (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
      (hclosed : IsClosed {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}) (hbot : ∀ x, f x ≠ ⊥) (x : X) :
      f x = ⨆ (φ : StrongDual ℝ X) (c : ℝ) (_ : ∀ y, ((φ y + c : ℝ) : EReal) ≤ f y),
        ((φ x + c : ℝ) : EReal)
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - The affine minorants $\varphi(y) + c$ are computed in $\mathbb{R}$ and coerced to `EReal`, avoiding any indeterminate `EReal` arithmetic.
  - Both the proper case and the degenerate $f \equiv \top$ case are handled cleanly.

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| `{X : Type*}` | `standing` | Ambient real normed space $X$ |
| `[NormedAddCommGroup X]` | `standing` | Normed additive group structure on $X$ |
| `[NormedSpace ℝ X]` | `standing` | Real normed vector space structure on $X$ |
| `{f : X → EReal}` | `source` | Extended-real function $f$ |
| `(hconv : Convex ℝ (setOf fun p : X × ℝ => f p.1 ≤ (p.2 : EReal)))` | `source` | Convexity of the epigraph of $f$ |
| `(hclosed : IsClosed (setOf fun p : X × ℝ => f p.1 ≤ (p.2 : EReal)))` | `source` | Closedness of the epigraph of $f$ (lower semicontinuity) |
| `(hbot : ∀ x, f x ≠ ⊥)` | `source` | Exclusion of the value $-\infty$, so $f : X \to (-\infty, +\infty]$ |
| `(x : X)` | `source` | Evaluation point $x \in X$ |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: None (universal identity).
- **Definitions in closure**: Uses Mathlib's `Convex`, `IsClosed`, `StrongDual`, `iSup`, and `EReal`. No project-defined structures are used.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
