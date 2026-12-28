# Fidelity Audit Comparison: `Interior-Lipschitz`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@Ekeland` (Chapter I, §2, Proposition 2.4 and Corollary 2.5, pp. 12–13) and `@brezisFunctionalAnalysisSobolev2010` (Chapter 1):
- **Standing assumptions**: $E$ is a real Banach space.
- **Premises and quantifiers**: Let $f : E \to (-\infty, +\infty]$ be a proper convex lower semicontinuous function ($f \in \Gamma_0(E)$), and let $x \in \operatorname{int}(\operatorname{dom} f)$.
- **Conclusion**: There exists a radius $r > 0$ and a constant $L \ge 0$ such that the ball $B(x, r)$ is contained in $\operatorname{dom} f$ and $f$ is $L$-Lipschitz on $B(x, r)$.

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Interior-Lipschitz.md`) states that on a Banach space $E$, any $f \in \Gamma_0(E)$ has a finite Lipschitz neighborhood at each point $x \in \operatorname{int}(\operatorname{dom} f)$.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/Subgradients.lean` and `lean/AnalysisBase/Convex/Subgradients.lean` declare `AnalysisBase.Convex.interior_locally_lipschitz`:
  ```lean
  theorem interior_locally_lipschitz {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : E → EReal) (hf : IsProper f)
      (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
      (hl : LowerSemicontinuous f) (x : E) (hx : x ∈ interior {y | f y < ⊤}) :
      ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ {y | f y < ⊤} ∧
        ∃ L : ℝ≥0, LipschitzOnWith L (fun y => (f y).toReal) (Metric.ball x r)
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - Under `hf : IsProper f` and `Metric.ball x r ⊆ {y | f y < ⊤}`, $f(y)$ is a finite real for every $y \in B(x, r)$, so `(f y).toReal` is never a junk value on $B(x, r)$.
  - Completeness (`[CompleteSpace E]`) is required so that the open set $\operatorname{int}(\operatorname{dom} f)$ is a Baire space, matching Corollary 2.5 of Ekeland & Temam.

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| `{E : Type*}` | `standing` | Ambient real Banach space $E$ |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$ |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$ |
| `[CompleteSpace E]` | `source` | Completeness of $E$ (Baire category hypothesis of Corollary I.2.5) |
| `(f : E → EReal)` | `source` | Extended-real function $f$ |
| `(hf : IsProper f)` | `source` | Properness of $f$ |
| `(hc : ConvexOn ℝ (setOf fun x => f x < ⊤) (fun x => (f x).toReal))` | `source` | Convexity of $f$ on its effective domain |
| `(hl : LowerSemicontinuous f)` | `source` | Lower semicontinuity of $f$ |
| `(x : E)` | `source` | Point $x \in E$ |
| `(hx : x ∈ interior (setOf fun y => f y < ⊤))` | `source` | Interiority hypothesis $x \in \operatorname{int}(\operatorname{dom} f)$ |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: The radius $r > 0$ and Lipschitz constant $L \ge 0$ depend on $f$ and $x$, matching the source.
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Proper-Function`, `PASS`).
  - Mathlib's `ConvexOn`, `LowerSemicontinuous`, `interior`, `Metric.ball`, `LipschitzOnWith`, `EReal.toReal`.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
