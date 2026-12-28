# Fidelity comparison: `Subgradient-Interior`

Verdict: PASS

## Step 2: Source premises and quantifiers (reconstructed before reading note or Lean)

In Ekeland and Témam (1999), *Convex Analysis and Variational Problems*, Chapter I, Section 5.2, Proposition 5.2 and Corollary 2.5 (and Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Section 1.4):
- **Setting:** $E$ is a real Banach space (complete normed vector space).
- **Premises:** $f \in \Gamma_0(E)$ (i.e., $f : E \to \overline{\mathbb{R}}$ is proper, convex on $\operatorname{dom} f$, and lower semicontinuous), and $x \in \operatorname{int}(\operatorname{dom} f)$.
- **Conclusion:** $\partial f(x) \neq \emptyset$ (there exists a continuous linear functional $p \in \partial f(x)$).

## Comparison: Source vs. Note vs. Lean

- **Source vs. Note:** The note states: "On a Banach space, $f \in \Gamma_0$ has a subgradient at every point of $\operatorname{int} \operatorname{dom} f$." This matches Ekeland–Témam, Chapter I, Proposition 5.2 + Corollary 2.5.
- **Note vs. Lean (`AnalysisBase.Convex.subdifferential_nonempty_interior`):**
  The Lean theorem states:
  ```lean
  theorem subdifferential_nonempty_interior {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : E → EReal) (hf : IsProper f)
      (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
      (hl : LowerSemicontinuous f) (x : E) (hx : x ∈ interior {y | f y < ⊤}) :
      (subdifferential f x).Nonempty
  ```
  - Challenge and library signatures match identically.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{E : Type*}` | `typing` | Carrier type of the Banach space |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$ |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$ |
| `[CompleteSpace E]` | `source` | Completeness of $E$ (Banach space hypothesis) |
| `(f : E → EReal)` | `source` | Extended-real function $f : E \to \overline{\mathbb{R}}$ |
| `(hf : IsProper f)` | `source` | Properness of $f$ (part of $f \in \Gamma_0$) |
| `hf.1 : ∀ x, f x ≠ ⊥` | `source` | Unpacked field of `IsProper`: $f$ never takes $-\infty$ |
| `hf.2 : ∃ x, f x ≠ ⊤` | `source` | Unpacked field of `IsProper`: $\operatorname{dom} f \neq \emptyset$ |
| `(hc : ConvexOn ℝ (setOf fun x => f x < ⊤) (fun x => (f x).toReal))` | `source` | Convexity of $f$ on $\operatorname{dom} f$ (part of $f \in \Gamma_0$) |
| `(hl : LowerSemicontinuous f)` | `source` | Lower semicontinuity of $f$ (part of $f \in \Gamma_0$) |
| `(x : E)` | `source` | Evaluation point $x \in E$ |
| `(hx : x ∈ interior (setOf fun y => f y < ⊤))` | `source` | $x \in \operatorname{int}(\operatorname{dom} f)$ |

## Witness Dependency and Definition Closure Check

- **Theorem witness dependency:** The existential subgradient $p \in \partial f(x)$ in `(subdifferential f x).Nonempty` may depend on $E$, $f$, $x$, and the hypotheses, matching the source statement $\partial f(x) \neq \emptyset$.
- **Definitions in closure:**
  - `AnalysisBase.Convex.IsProper` (`Proper-Function`, audited and passed): `(∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤)`.
  - `AnalysisBase.Convex.subdifferential` (`Subdifferential`, audited and passed): `{p : StrongDual ℝ E // f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y, f x + (p (y - x) : EReal) ≤ f y}`.
- **Vacuity / junk values:** On `{x // f x < ⊤}`, `hf.1` guarantees $f(x) \neq \bot$, so `(f x).toReal` is genuine and free of `EReal.toReal` junk values.

## Mechanical Checks (`mfg.py coherence`)

No mechanical warnings from `mfg.py coherence` apply to this note.
