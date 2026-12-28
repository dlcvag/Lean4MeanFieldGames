# Fidelity comparison: `Subdifferential-Monotone`

Verdict: PASS

## Step 2: Source premises and quantifiers (reconstructed before reading note or Lean)

In Ekeland and Témam (1999), *Convex Analysis and Variational Problems*, Chapter I, Section 5.1, and Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*:
- **Setting:** $E$ is a real normed vector space, $E^*$ its continuous dual.
- **Premises:** $f : E \to \overline{\mathbb{R}}$, $x, y \in E$, $p \in \partial f(x)$, and $q \in \partial f(y)$.
- **Conclusion:** $\langle p - q, x - y \rangle \ge 0$. (No convexity or properness hypothesis on $f$ is required beyond $p \in \partial f(x)$ and $q \in \partial f(y)$, which already imply $f(x), f(y) \in \mathbb{R}$.)

## Comparison: Source vs. Note vs. Lean

- **Source vs. Note:** The note states: "If $p \in \partial f(x)$ and $q \in \partial f(y)$, then $(p-q)(x-y) \ge 0$; convexity is not needed." This matches the standard monotonicity of the subdifferential.
- **Note vs. Lean (`AnalysisBase.Convex.subdifferential_monotone`):**
  The Lean theorem states:
  ```lean
  theorem subdifferential_monotone {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal)
      (x y : E) (p q : StrongDual ℝ E)
      (hp : p ∈ subdifferential f x) (hq : q ∈ subdifferential f y) :
      0 ≤ (p - q) (x - y)
  ```
  - Challenge and library signatures match identically.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{E : Type*}` | `typing` | Carrier type of the normed space |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$ |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$ |
| `(f : E → EReal)` | `source` | Extended-real function $f : E \to \overline{\mathbb{R}}$ |
| `(x y : E)` | `source` | Points $x, y \in E$ |
| `(p q : StrongDual ℝ E)` | `source` | Continuous linear functionals $p, q \in E^*$ |
| `(hp : p ∈ subdifferential f x)` | `source` | $p$ is a subgradient of $f$ at $x$ |
| `(hq : q ∈ subdifferential f y)` | `source` | $q$ is a subgradient of $f$ at $y$ |

## Witness Dependency and Definition Closure Check

- **Theorem witness dependency:** Universal inequality `0 ≤ (p - q) (x - y)` with no existential witnesses.
- **Definitions in closure:**
  - `AnalysisBase.Convex.subdifferential` (`Subdifferential`, audited and passed): `{p : StrongDual ℝ E // f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ z, f x + (p (z - x) : EReal) ≤ f z}`.
- **Vacuity / junk values:** Since `subdifferential f x` and `subdifferential f y` include the guards `f x ≠ ⊥`, `f x ≠ ⊤`, `f y ≠ ⊥`, `f y ≠ ⊤`, both $f(x)$ and $f(y)$ are finite real numbers, avoiding any extended-real arithmetic junk.

## Mechanical Checks (`mfg.py coherence`)

No mechanical warnings from `mfg.py coherence` apply to this note.
