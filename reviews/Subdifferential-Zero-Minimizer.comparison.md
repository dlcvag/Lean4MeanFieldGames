# Fidelity comparison: `Subdifferential-Zero-Minimizer`

Verdict: PASS

## Step 2: Source premises and quantifiers (reconstructed before reading note or Lean)

In Ekeland and Témam (1999), *Convex Analysis and Variational Problems*, Chapter I, Section 5.1, Equation (5.4):
- **Setting:** $E$ is a real normed vector space, $E^*$ its continuous dual.
- **Premises:** $f : E \to \overline{\mathbb{R}}$ is a proper function, and $x \in \operatorname{dom} f$ ($f(x) < +\infty$).
- **Conclusion:** $0 \in \partial f(x)$ if and only if $f(x) \le f(y)$ for all $y \in E$ (i.e., $x$ is a global minimizer of $f$ on $E$).

## Comparison: Source vs. Note vs. Lean

- **Source vs. Note:** The note states: "At a finite point of proper $f$, $0 \in \partial f(x)$ iff $x$ is a global minimizer." This matches Ekeland–Témam, Chapter I, Section 5.1, (5.4).
- **Note vs. Lean (`AnalysisBase.Convex.zero_mem_subdifferential_iff`):**
  The Lean theorem states:
  ```lean
  theorem zero_mem_subdifferential_iff {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal)
      (hf : IsProper f) (x : E) (hx : f x < ⊤) :
      (0 : StrongDual ℝ E) ∈ subdifferential f x ↔ ∀ y, f x ≤ f y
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
| `(x : E)` | `source` | Point $x \in E$ |
| `(hx : f x < ⊤)` | `source` | $x \in \operatorname{dom} f$ ($f(x) < +\infty$) |

## Witness Dependency and Definition Closure Check

- **Theorem witness dependency:** Logical equivalence (`↔`) with universal quantifier `∀ y, f x ≤ f y` and no existential witnesses.
- **Definitions in closure:**
  - `AnalysisBase.Convex.IsProper` (`Proper-Function`, audited and passed): `(∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤)`.
  - `AnalysisBase.Convex.subdifferential` (`Subdifferential`, audited and passed): `{p : StrongDual ℝ E // f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y, f x + (p (y - x) : EReal) ≤ f y}`.
- **Vacuity / junk values:** Since `hf.1 x` and `hx : f x < ⊤` ensure $f(x) \in \mathbb{R}$, `f x + (0 : EReal) = f x` is exact in `EReal` without $\bot + \top$ junk.

## Mechanical Checks (`mfg.py coherence`)

No mechanical warnings from `mfg.py coherence` apply to this note.
