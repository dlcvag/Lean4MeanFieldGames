# Fidelity comparison: `Quantitative-Separation`

Verdict: PASS

## Step 2: Source premises and quantifiers (reconstructed before reading note or Lean)

In Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Section 1.2 (first geometric form of Hahn–Banach, Theorem 1.6, and strict separation of a closed convex set and a point/ball, Theorem 1.7), and Ekeland–Témam (1999), Chapter I:
- **Setting:** $E$ is a real normed vector space.
- **Premises:** $C \subset E$ is a nonempty closed convex set, $x \in E$, $r > 0$, and the open ball $B(x, r)$ is disjoint from $C$ ($B(x, r) \cap C = \emptyset$, i.e. $\operatorname{dist}(x, C) \ge r$).
- **Conclusion:** There exists a nonzero continuous linear functional $p \in E^* \setminus \{0\}$ separating $C$ and $x$ with quantitative margin $r \|p\|_{E^*}$:
  $$\sup_{y \in C} \langle p, y \rangle + r \|p\|_{E^*} \le \langle p, x \rangle.$$

## Comparison: Source vs. Note vs. Lean

- **Source vs. Note:** The note states: "If nonempty closed convex $C$ misses $B(x,r)$, $r>0$, some nonzero continuous $p$ satisfies $\sup_C p + r\Vert p\Vert \le p(x)$." This matches the quantitative Hahn–Banach separation corollary for a ball of radius $r > 0$ disjoint from a nonempty closed convex set $C$.
- **Note vs. Lean (`AnalysisBase.Convex.quantitative_strict_separation`):**
  The Lean theorem states:
  ```lean
  theorem quantitative_strict_separation {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      (C : Set E) (hC : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C)
      (x : E) (r : ℝ) (hr : 0 < r) (hdis : Disjoint (Metric.ball x r) C) :
      ∃ p : StrongDual ℝ E, p ≠ 0 ∧
        (⨆ y ∈ C, (p y : EReal)) + ((r * ‖p‖ : ℝ) : EReal) ≤ (p x : EReal)
  ```
  - Since $C$ is nonempty (`hC`), the indexed supremum `⨆ y ∈ C, (p y : EReal)` is strictly greater than $\bot$, and adding the coerced real `((r * ‖p‖ : ℝ) : EReal)` avoids any $\bot + \top$ extended-real arithmetic junk.
  - Challenge and library signatures match identically.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{E : Type*}` | `typing` | Carrier type of the normed space |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$ |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$ |
| `(C : Set E)` | `source` | Subset $C \subset E$ |
| `(hC : C.Nonempty)` | `source` | Nonemptiness of $C$ |
| `(hcl : IsClosed C)` | `source` | Closedness of $C$ |
| `(hcv : Convex ℝ C)` | `source` | Convexity of $C$ |
| `(x : E)` | `source` | Center of the ball $x \in E$ |
| `(r : ℝ)` | `source` | Radius $r \in \mathbb{R}$ |
| `(hr : 0 < r)` | `source` | Positivity of the radius $r > 0$ |
| `(hdis : Disjoint (Metric.ball x r) C)` | `source` | Disjointness $B(x, r) \cap C = \emptyset$ |

## Witness Dependency and Definition Closure Check

- **Theorem witness dependency:** The existential witness `p : StrongDual ℝ E` may depend on `E`, `C`, `x`, `r`, and the hypotheses, matching the source existential quantifier $\exists p \in E^* \setminus \{0\}$.
- **Definitions in closure:** Uses Mathlib's `Set.Nonempty`, `IsClosed`, `Convex`, `Disjoint`, `Metric.ball`, `StrongDual ℝ E`, and `EReal`. No project-defined structures or definitions appear in the signature.
- **Vacuity / junk values:** Hypotheses are non-vacuous and standard. As noted above, `hC : C.Nonempty` guarantees `⨆ y ∈ C, (p y : EReal) ≠ ⊥`, and `((r * ‖p‖ : ℝ) : EReal)` is finite, so addition in `EReal` is exact.

## Mechanical Checks (`mfg.py coherence`)

No mechanical warnings from `mfg.py coherence` apply to this note.
