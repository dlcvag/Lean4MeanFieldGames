# Fidelity Audit Comparison: `Directional-Derivative`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@Ekeland` (Chapter I, §5.2, Lemma 5.1 and Proposition 5.2, pp. 21–23) and `@brezisFunctionalAnalysisSobolev2010` (Chapter 1):
- **Standing assumptions**: $E$ is a real normed vector space.
- **Premises and quantifiers**: Let $f : E \to (-\infty, +\infty]$ be a proper convex function, and let $x \in E$ be a point in the interior of $\operatorname{dom} f$ such that $f$ is finite and $L$-Lipschitz on an open ball $B(x, r)$ of radius $r > 0$.
- **Conclusion**: For every direction $v \in E$, the right-hand directional derivative
  $$p(v) := f'(x; v) = \lim_{t \to 0^+} \frac{f(x + t v) - f(x)}{t} \in \mathbb{R}$$
  exists and is finite. Moreover, $p : E \to \mathbb{R}$ is continuous, subadditive ($p(v + w) \le p(v) + p(w)$), positively homogeneous ($p(t v) = t p(v)$ for $t \ge 0$), satisfies $|p(v)| \le L \|v\|$ for all $v \in E$, and satisfies the global secant inequality $p(y - x) \le f(y) - f(x)$ for all $y \in \operatorname{dom} f$.

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Directional-Derivative.md`) states that for a proper convex function $f$ that is finite and $L$-Lipschitz on $B(x, r)$ ($r > 0$), all right directional derivatives exist and form a continuous sublinear functional $p : E \to \mathbb{R}$ satisfying $|p(v)| \le L \|v\|$ and $p(y - x) \le f(y) - f(x)$ for all $y \in \operatorname{dom} f$.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/Subgradients.lean` and `lean/AnalysisBase/Convex/Subgradients.lean` declare `AnalysisBase.Convex.directional_derivative_exists`:
  ```lean
  theorem directional_derivative_exists {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
      (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
      (x : E) (r : ℝ) (hr : 0 < r) (hfin : Metric.ball x r ⊆ {y | f y < ⊤})
      (L : ℝ≥0) (hL : LipschitzOnWith L (fun y => (f y).toReal) (Metric.ball x r)) :
      ∃ p : E → ℝ, Continuous p ∧
        (∀ v w, p (v + w) ≤ p v + p w) ∧
        (∀ (t : ℝ), 0 ≤ t → ∀ v, p (t • v) = t * p v) ∧
        (∀ v, |p v| ≤ (L : ℝ) * ‖v‖) ∧
        (∀ v, Filter.Tendsto
          (fun t : ℝ => ((f (x + t • v)).toReal - (f x).toReal) / t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (p v))) ∧
        (∀ y, f y < ⊤ → p (y - x) ≤ (f y).toReal - (f x).toReal)
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - Because `hf : IsProper f` ensures $f$ never takes the value $\bot$ and `hfin` ensures $f < \top$ on $B(x, r)$, `(f z).toReal` equals the actual finite real value of $f(z)$ at $z = x$, at $z = x + t \cdot v$ for all sufficiently small $t > 0$, and at every $y$ with $f(y) < \top$.
  - All properties of $p$ (continuity, subadditivity, non-negative homogeneity, $L$-norm bound, right-hand difference quotient limit, and global secant bound) are stated on the same witness $p$.

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| `{E : Type*}` | `standing` | Ambient real normed space $E$ |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$ |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$ |
| `(f : E → EReal)` | `source` | Extended-real function $f$ |
| `(hf : IsProper f)` | `source` | Properness of $f$ |
| `(hc : ConvexOn ℝ (setOf fun x => f x < ⊤) (fun x => (f x).toReal))` | `source` | Convexity of $f$ on its effective domain |
| `(x : E)` | `source` | Base point $x \in E$ |
| `(r : ℝ)` | `source` | Radius $r$ of the neighborhood around $x$ |
| `(hr : 0 < r)` | `source` | Positivity of radius $r > 0$ |
| `(hfin : Metric.ball x r ⊆ (setOf fun y => f y < ⊤))` | `source` | Finiteness of $f$ on the ball $B(x, r)$ |
| `(L : ℝ≥0)` | `source` | Local Lipschitz constant $L \ge 0$ |
| `(hL : LipschitzOnWith L (fun y => (f y).toReal) (Metric.ball x r))` | `source` | Local $L$-Lipschitz hypothesis on $B(x, r)$ |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: The directional derivative map $p : E \to \mathbb{R}$ depends on $f$ and $x$ and is quantified outside all directions $v, w$ and points $y$, matching the source.
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Proper-Function`, `PASS`).
  - Mathlib's `ConvexOn`, `LipschitzOnWith`, `Metric.ball`, `Continuous`, `Filter.Tendsto`, `nhdsWithin`, `EReal.toReal`.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
