# Fidelity comparison: `Subgradient-At-Continuity`

Verdict: PASS

## Step 2: Source premises and quantifiers (reconstructed before reading note or Lean)

In Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Section 1.4 (Remark after Proposition 1.10), and Ekeland and Témam (1999), *Convex Analysis and Variational Problems*, Chapter I, Section 5.2, Proposition 5.2:
- **Setting:** $X$ is a real normed vector space, $X^*$ its continuous dual.
- **Premises:** $U \subseteq X$ is an open convex subset, $f : U \to \mathbb{R}$ is a convex function, $x \in U$, and $f$ is continuous at $x$.
- **Conclusion:** There exists a continuous linear functional $\varphi \in X^*$ such that for all $y \in U$,
  $$f(x) + \langle \varphi, y - x \rangle \le f(y).$$

## Comparison: Source vs. Note vs. Lean

- **Source vs. Note:** The note states: "Let $X$ be a real normed space, let $U \subseteq X$ be open and convex, and let $f : U \to \mathbb{R}$ be convex. If $f$ is continuous at $x \in U$, then there is a continuous linear functional $\varphi$ on $X$ with $f(x) + \varphi(y - x) \le f(y)$ for all $y \in U$." This matches the source statement.
- **Note vs. Lean (`AnalysisBase.Convex.exists_subgradient_of_continuousAt`):**
  The Lean theorem states:
  ```lean
  theorem exists_subgradient_of_continuousAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {U : Set X} {f : X → ℝ} (hU : IsOpen U) (hf : ConvexOn ℝ U f) {x : X} (hx : x ∈ U)
      (hcont : ContinuousAt f x) :
      ∃ φ : StrongDual ℝ X, ∀ y ∈ U, f x + φ (y - x) ≤ f y
  ```
  - Because $U$ is open (`hU`) and $x \in U$ (`hx`), $U \in \mathcal{N}(x)$, so `ContinuousAt f x` for a total function `f : X → ℝ` depends only on the values of $f$ on $U$, matching continuity of $f : U \to \mathbb{R}$ at $x \in U$.
  - Mathlib's `ConvexOn ℝ U f` includes both `Convex ℝ U` and convexity of $f$ on $U$.
  - Challenge and library signatures match identically.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{X : Type*}` | `typing` | Carrier type of the normed space |
| `[NormedAddCommGroup X]` | `standing` | Normed additive group structure on $X$ |
| `[NormedSpace ℝ X]` | `standing` | Real normed vector space structure on $X$ |
| `{U : Set X}` | `source` | Subset $U \subseteq X$ |
| `{f : X → ℝ}` | `source` | Real-valued function $f$ |
| `(hU : IsOpen U)` | `source` | Openness of $U$ |
| `(hf : ConvexOn ℝ U f)` | `source` | Convexity of $U$ and of $f$ on $U$ |
| `{x : X}` | `source` | Point $x \in X$ |
| `(hx : x ∈ U)` | `source` | Membership $x \in U$ |
| `(hcont : ContinuousAt f x)` | `source` | Continuity of $f$ at $x$ |

## Witness Dependency and Definition Closure Check

- **Theorem witness dependency:** The existential witness `φ : StrongDual ℝ X` may depend on $X$, $U$, $f$, $x$, and the hypotheses, matching the source statement $\exists \varphi \in X^*$.
- **Definitions in closure:** Uses only Mathlib's `IsOpen`, `ConvexOn`, `ContinuousAt`, and `StrongDual ℝ X`. No project-defined definitions appear in the statement.
- **Vacuity / junk values:** All values are in $\mathbb{R}$, and since $U$ is open and contains $x$, `ContinuousAt f x` only inspects $f$ on a neighborhood of $x$ inside $U$, so values of $f$ outside $U$ cannot affect the hypothesis or conclusion.

## Mechanical Checks (`mfg.py coherence`)

No mechanical warnings from `mfg.py coherence` apply to this note.
