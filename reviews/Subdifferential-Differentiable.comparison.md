# Fidelity comparison: `Subdifferential-Differentiable`

Verdict: PASS

## Step 2: Source premises and quantifiers (reconstructed before reading note or Lean)

In Ekeland and Témam (1999), *Convex Analysis and Variational Problems*, Chapter I, Section 5.3, Proposition 5.3:
- **Setting:** $E$ is a real normed vector space, $E^*$ its continuous dual.
- **Premises:** $f : E \to \mathbb{R} \cup \{+\infty\}$ is a proper convex function, $x \in \operatorname{int}(\operatorname{dom} f)$ is an interior point of its effective domain, and $f$ is Gâteaux (or Fréchet) differentiable at $x$ with derivative $p = f'(x) \in E^*$.
- **Conclusion:** The subdifferential $\partial f(x)$ is the singleton $\{p\}$.

## Comparison: Source vs. Note vs. Lean

- **Source vs. Note:** The note states: "At an interior-domain point where the real representative of proper convex $f$ has Fréchet derivative $p$, $\partial f(x) = \{p\}$." This matches Ekeland–Témam, Chapter I, Proposition 5.3 (specialized to Fréchet differentiability `HasFDerivAt`).
- **Note vs. Lean (`AnalysisBase.Convex.subdifferential_eq_singleton_of_hasFDerivAt`):**
  The Lean theorem states:
  ```lean
  theorem subdifferential_eq_singleton_of_hasFDerivAt {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
      (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
      (x : E) (hx : x ∈ interior {y | f y < ⊤}) (p : StrongDual ℝ E)
      (hd : HasFDerivAt (fun y => (f y).toReal) p x) :
      subdifferential f x = {p}
  ```
  - Because `hx : x ∈ interior {y | f y < ⊤}` and `hf.1 : ∀ y, f y ≠ ⊥`, $f$ takes finite real values on a neighborhood of $x$, so `(fun y => (f y).toReal)` agrees with $f$ on a neighborhood of $x$ and `HasFDerivAt` is never applied to `EReal.toReal` junk values at $\bot$ or $\top$.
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
| `(hc : ConvexOn ℝ (setOf fun x => f x < ⊤) (fun x => (f x).toReal))` | `source` | Convexity of $f$ on its effective domain |
| `(x : E)` | `source` | Evaluation point $x \in E$ |
| `(hx : x ∈ interior (setOf fun y => f y < ⊤))` | `source` | $x$ lies in the interior of $\operatorname{dom} f$ |
| `(p : StrongDual ℝ E)` | `source` | Continuous linear functional $p \in E^*$ |
| `(hd : HasFDerivAt (fun y => (f y).toReal) p x)` | `source` | Fréchet derivative of $f$ at $x$ is $p$ |

## Witness Dependency and Definition Closure Check

- **Theorem witness dependency:** The conclusion is an exact set equality `subdifferential f x = {p}` with no existential witnesses.
- **Definitions in closure:**
  - `AnalysisBase.Convex.IsProper` (`Proper-Function`, audited and passed): `(∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤)`.
  - `AnalysisBase.Convex.subdifferential` (`Subdifferential`, audited and passed): `{p : StrongDual ℝ E // f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y, f x + (p (y - x) : EReal) ≤ f y}`.
- **Vacuity / junk values:** As noted above, `hx` and `hf.1` ensure `(f y).toReal` is genuine in a neighborhood of $x$, so `HasFDerivAt` is non-vacuous and free of `EReal.toReal` junk values.

## Mechanical Checks (`mfg.py coherence`)

No mechanical warnings from `mfg.py coherence` apply to this note.
