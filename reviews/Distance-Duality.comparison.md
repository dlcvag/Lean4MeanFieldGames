# Fidelity Audit Comparison: `Distance-Duality`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@brezisFunctionalAnalysisSobolev2010` (Chapter 1, Corollary 1.4 / Fenchel–Rockafellar duality applied to the distance function) and `@Ekeland` (Chapter III, §2, Remark 2.3):
- **Standing assumptions**: $E$ is a real Banach space (or normed vector space) with topological dual $E^*$.
- **Premises and quantifiers**: Let $C \subseteq E$ be a nonempty closed convex set and let $x \in E$.
- **Conclusion**: The distance $\operatorname{dist}(x, C) = \inf_{z \in C} \|x - z\|$ satisfies the dual maximization formula
  $$\operatorname{dist}(x, C) = \max_{\|p\| \le 1} \left( \langle p, x \rangle - \sup_{z \in C} \langle p, z \rangle \right),$$
  i.e., for all $q \in E^*$ with $\|q\| \le 1$, $\langle q, x \rangle - \sup_{z \in C} \langle q, z \rangle \le \operatorname{dist}(x, C)$, and there exists $p \in E^*$ with $\|p\| \le 1$ attaining equality.

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Distance-Duality.md`) states that for a nonempty closed convex set $C$ in a Banach space $E$, $\operatorname{dist}(x, C) = \max_{\|p\| \le 1} [p(x) - \sup_C p]$, with dual attainment.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/Calculus.lean` and `lean/AnalysisBase/Convex/Calculus.lean` declare `AnalysisBase.Convex.distance_dual_max`:
  ```lean
  theorem distance_dual_max {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (C : Set E) (hC : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) (x : E) :
      ∃ p : StrongDual ℝ E, ‖p‖ ≤ 1 ∧
        (Metric.infDist x C : EReal) = (p x : EReal) - (⨆ z ∈ C, (p z : EReal)) ∧
        ∀ q : StrongDual ℝ E, ‖q‖ ≤ 1 →
          (q x : EReal) - (⨆ z ∈ C, (q z : EReal)) ≤ (Metric.infDist x C : EReal)
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - Because `hC : C.Nonempty` is assumed, `Metric.infDist x C` is the true distance $\inf_{z \in C} \|x - z\|$ (not the empty-set junk value `0`), and `⨆ z ∈ C, (q z : EReal)` is bounded below by `(q z₀ : EReal) > ⊥` for $z_0 \in C$.
  - Since `(q x : EReal)` is finite, `(q x : EReal) - (⨆ z ∈ C, (q z : EReal))` is either a finite real (when $q$ is bounded above on $C$) or `⊥` (when $\sup_C q = +\infty$), avoiding any indeterminate `EReal` subtraction.
  - Both the upper bound for all $\|q\| \le 1$ and attainment at some $\|p\| \le 1$ are proved.

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| `{E : Type*}` | `standing` | Ambient real Banach space $E$ |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$ |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$ |
| `[CompleteSpace E]` | `standing` | Completeness of the Banach space $E$ |
| `(C : Set E)` | `source` | Subset $C \subseteq E$ |
| `(hC : C.Nonempty)` | `source` | Nonemptiness of $C$ |
| `(hcl : IsClosed C)` | `source` | Closedness of $C$ |
| `(hcv : Convex ℝ C)` | `source` | Convexity of $C$ |
| `(x : E)` | `source` | Point $x \in E$ whose distance to $C$ is computed |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: The dual maximizer $p \in E^*$ depends on $C$ and $x$, matching the source.
- **Definitions in closure**: Uses Mathlib's `StrongDual`, `Metric.infDist`, `Set.Nonempty`, `IsClosed`, `Convex`, and `EReal`. No project-defined bundles are used.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
