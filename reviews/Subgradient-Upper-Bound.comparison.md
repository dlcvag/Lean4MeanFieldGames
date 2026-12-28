# Fidelity comparison: `Subgradient-Upper-Bound`

Verdict: PASS

## Step 2: Source premises and quantifiers (reconstructed before reading note or Lean)

In Ekeland and Témam (1999), *Convex Analysis and Variational Problems*, Chapter I, Section 2.2, Proposition 2.5 and Section 5.2, Proposition 5.2 (and Brezis (2011), Section 1.4):
- **Setting:** $E$ is a real normed vector space, $E^*$ its continuous dual.
- **Premises:** $f : E \to \overline{\mathbb{R}}$ is a proper convex function, $x \in E$, $r > 0$, $M \in \mathbb{R}$, and $f(y) \le M$ for all $y \in B(x, r)$.
- **Conclusion:** $\partial f(x) \neq \emptyset$ (there exists a continuous linear functional $p \in \partial f(x)$).

## Comparison: Source vs. Note vs. Lean

- **Source vs. Note:** The note states: "Proper convex $f$ bounded above on a neighborhood of $x$ has a continuous subgradient at $x$; neither completeness nor lower semicontinuous is required." This matches the combination of Ekeland–Témam Propositions 2.5 and 5.2.
- **Note vs. Lean (`AnalysisBase.Convex.subdifferential_nonempty_of_upper_bound`):**
  The Lean theorem states:
  ```lean
  theorem subdifferential_nonempty_of_upper_bound {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
      (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
      (x : E) (r M : ℝ) (hr : 0 < r)
      (hb : ∀ y ∈ Metric.ball x r, f y ≤ (M : EReal)) :
      (subdifferential f x).Nonempty
  ```
  - Challenge and library signatures match identically.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{E : Type*}` | `typing` | Carrier type of the normed space |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$ |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$ |
| `(f : E → EReal)` | `source` | Extended-real function $f : E \to \overline{\mathbb{R}}$ |
| `(hf : IsProper f)` | `source` | Properness of $f$ |
| `hf.1 : ∀ x, f x ≠ ⊥` | `source` | Unpacked field of `IsProper`: $f$ never takes $-\infty$ |
| `hf.2 : ∃ x, f x ≠ ⊤` | `source` | Unpacked field of `IsProper`: $\operatorname{dom} f \neq \emptyset$ |
| `(hc : ConvexOn ℝ (setOf fun x => f x < ⊤) (fun x => (f x).toReal))` | `source` | Convexity of $f$ on $\operatorname{dom} f$ |
| `(x : E)` | `source` | Point $x \in E$ |
| `(r M : ℝ)` | `source` | Radius $r \in \mathbb{R}$ and upper bound $M \in \mathbb{R}$ |
| `(hr : 0 < r)` | `source` | Positivity of radius $r > 0$ |
| `(hb : ∀ y ∈ Metric.ball x r, f y ≤ (M : EReal))` | `source` | Upper bound $f(y) \le M$ on $B(x, r)$ |

## Witness Dependency and Definition Closure Check

- **Theorem witness dependency:** The existential subgradient $p \in \partial f(x)$ in `(subdifferential f x).Nonempty` may depend on $E$, $f$, $x$, $r$, $M$, and the hypotheses, matching $\partial f(x) \neq \emptyset$.
- **Definitions in closure:**
  - `AnalysisBase.Convex.IsProper` (`Proper-Function`, audited and passed): `(∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤)`.
  - `AnalysisBase.Convex.subdifferential` (`Subdifferential`, audited and passed): `{p : StrongDual ℝ E // f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y, f x + (p (y - x) : EReal) ≤ f y}`.
- **Vacuity / junk values:** On `{x // f x < ⊤}`, `hf.1` guarantees $f(x) \neq \bot$, so `(f x).toReal` is genuine and free of `EReal.toReal` junk values.

## Mechanical Checks (`mfg.py coherence`)

No mechanical warnings from `mfg.py coherence` apply to this note.
