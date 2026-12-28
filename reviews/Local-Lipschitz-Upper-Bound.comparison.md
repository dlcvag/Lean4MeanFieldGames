# Fidelity Audit Comparison: `Local-Lipschitz-Upper-Bound`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@Ekeland` (Chapter I, §2, Proposition 2.4, p. 12) and `@brezisFunctionalAnalysisSobolev2010` (Chapter 1):
- **Standing assumptions**: $E$ is a real normed vector space.
- **Premises and quantifiers**: Let $f : E \to (-\infty, +\infty]$ be a proper convex function, let $x \in E$, $r > 0$, and $M \in \mathbb{R}$, and suppose $f(y) \le M$ for all $y \in B(x, r)$.
- **Conclusion**: $f(y) < +\infty$ for all $y \in B(x, r)$, and there exists a Lipschitz constant $L \ge 0$ such that $f$ is $L$-Lipschitz on the smaller ball $B(x, r / 4)$.

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Local-Lipschitz-Upper-Bound.md`) states that a proper convex function $f \le M$ on $B(x, r)$ ($r > 0$) is finite on $B(x, r)$ and its real representative is Lipschitz on $B(x, r / 4)$.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/Subgradients.lean` and `lean/AnalysisBase/Convex/Subgradients.lean` declare `AnalysisBase.Convex.local_lipschitz_of_upper_bound`:
  ```lean
  theorem local_lipschitz_of_upper_bound {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
      (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
      (x : E) (r M : ℝ) (hr : 0 < r)
      (hb : ∀ y ∈ Metric.ball x r, f y ≤ (M : EReal)) :
      (∀ y ∈ Metric.ball x r, f y ≠ ⊤) ∧
        ∃ L : ℝ≥0, LipschitzOnWith L (fun y => (f y).toReal) (Metric.ball x (r / 4))
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - The first conjunct `∀ y ∈ Metric.ball x r, f y ≠ ⊤` together with `hf : IsProper f` ($f(y) \ne \bot$) guarantees that $f(y)$ is a finite real on $B(x, r)$ (and hence on $B(x, r / 4)$), so `(f y).toReal` is never a junk value on $B(x, r / 4)$.

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| `{E : Type*}` | `standing` | Ambient real normed space $E$ |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$ |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$ |
| `(f : E → EReal)` | `source` | Extended-real function $f$ |
| `(hf : IsProper f)` | `source` | Properness of $f$ |
| `(hc : ConvexOn ℝ (setOf fun x => f x < ⊤) (fun x => (f x).toReal))` | `source` | Convexity of $f$ on its effective domain |
| `(x : E)` | `source` | Center $x \in E$ of the ball |
| `(r : ℝ)` | `source` | Radius $r$ of the ball |
| `(M : ℝ)` | `source` | Real upper bound $M$ on $B(x, r)$ |
| `(hr : 0 < r)` | `source` | Positivity of radius $r > 0$ |
| `(hb : ∀ y ∈ Metric.ball x r, f y ≤ (M : EReal))` | `source` | Local upper bound hypothesis $f \le M$ on $B(x, r)$ |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: The Lipschitz constant $L \ge 0$ depends on $(f, x, r, M)$, matching the source.
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Proper-Function`, `PASS`).
  - Mathlib's `ConvexOn`, `Metric.ball`, `LipschitzOnWith`, `EReal.toReal`.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
