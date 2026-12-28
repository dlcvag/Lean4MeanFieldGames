# Fidelity comparison: `Sum-Rule`

Verdict: PASS

## Step 2: Source premises and quantifiers (reconstructed before reading note or Lean)

In Ekeland and Témam (1999), *Convex Analysis and Variational Problems*, Chapter I, Section 5.4, Propositions 5.6 and 5.7 (Moreau–Rockafellar subdifferential sum and composition rule):
- **Setting:** $E$ and $F$ are real Banach spaces (complete normed vector spaces), $A \in \mathcal{L}(E, F)$ with adjoint $A^* \in \mathcal{L}(F^*, E^*)$.
- **Premises:** $f \in \Gamma_0(E)$ and $g \in \Gamma_0(F)$ (proper, convex on their effective domains, and lower semicontinuous), the qualification condition holds ($\exists x_0 \in \operatorname{dom} f$ such that $Ax_0 \in \operatorname{dom} g$ and $g$ is continuous at $Ax_0$), and $x \in \operatorname{dom} f$ with $Ax \in \operatorname{dom} g$.
- **Conclusion:**
  $$\partial(f + g \circ A)(x) = \partial f(x) + A^* \partial g(Ax) = \{u + A^* q \mid u \in \partial f(x), \, q \in \partial g(Ax)\}.$$

## Comparison: Source vs. Note vs. Lean

- **Source vs. Note:** The note states: "Under the FR regularity hypotheses and the qualification condition, at every finite feasible $x$, $\partial(f+g\circ A)(x) = \{u+A^*q : u\in \partial f(x), q\in \partial g(Ax)\}$." This matches Ekeland–Témam, Chapter I, Propositions 5.6 and 5.7.
- **Note vs. Lean (`AnalysisBase.Convex.sum_comp_subdifferential`):**
  The Lean theorem states:
  ```lean
  theorem sum_comp_subdifferential {E F : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
      (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
      (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
      (hfl : LowerSemicontinuous f) (hgl : LowerSemicontinuous g)
      (A : E →L[ℝ] F)
      (hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))
      (x : E) (hfx : f x < ⊤) (hgx : g (A x) < ⊤) :
      subdifferential (fun z => f z + g (A z)) x =
        {p | ∃ u ∈ subdifferential f x, ∃ q ∈ subdifferential g (A x), p = u + q.comp A}
  ```
  - Here `q.comp A` represents $A^* q$.
  - Challenge and library signatures match identically.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{E F : Type*}` | `typing` | Carrier types of the Banach spaces |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$ |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$ |
| `[CompleteSpace E]` | `source` | Completeness of $E$ (FR regularity hypothesis) |
| `[NormedAddCommGroup F]` | `standing` | Normed additive group structure on $F$ |
| `[NormedSpace ℝ F]` | `standing` | Real normed vector space structure on $F$ |
| `[CompleteSpace F]` | `source` | Completeness of $F$ (FR regularity hypothesis) |
| `(f : E → EReal)` | `source` | Function $f : E \to \overline{\mathbb{R}}$ |
| `(g : F → EReal)` | `source` | Function $g : F \to \overline{\mathbb{R}}$ |
| `(hf : IsProper f)` | `source` | Properness of $f$ |
| `hf.1 : ∀ x, f x ≠ ⊥` | `source` | Unpacked field of `IsProper`: $f$ never takes $-\infty$ |
| `hf.2 : ∃ x, f x ≠ ⊤` | `source` | Unpacked field of `IsProper`: $\operatorname{dom} f \neq \emptyset$ |
| `(hg : IsProper g)` | `source` | Properness of $g$ |
| `hg.1 : ∀ y, g y ≠ ⊥` | `source` | Unpacked field of `IsProper`: $g$ never takes $-\infty$ |
| `hg.2 : ∃ y, g y ≠ ⊤` | `source` | Unpacked field of `IsProper`: $\operatorname{dom} g \neq \emptyset$ |
| `(hfc : ConvexOn ℝ (setOf fun x => f x < ⊤) (fun x => (f x).toReal))` | `source` | Convexity of $f$ on $\operatorname{dom} f$ |
| `(hgc : ConvexOn ℝ (setOf fun y => g y < ⊤) (fun y => (g y).toReal))` | `source` | Convexity of $g$ on $\operatorname{dom} g$ |
| `(hfl : LowerSemicontinuous f)` | `source` | Lower semicontinuity of $f$ |
| `(hgl : LowerSemicontinuous g)` | `source` | Lower semicontinuity of $g$ |
| `(A : E →L[ℝ] F)` | `source` | Continuous linear operator $A : E \to F$ |
| `(hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))` | `source` | Qualification condition |
| `(x : E)` | `source` | Evaluation point $x \in E$ |
| `(hfx : f x < ⊤)` | `source` | $x \in \operatorname{dom} f$ |
| `(hgx : g (A x) < ⊤)` | `source` | $Ax \in \operatorname{dom} g$ |

## Witness Dependency and Definition Closure Check

- **Theorem witness dependency:** The conclusion is an exact set equality for `subdifferential (fun z => f z + g (A z)) x`; for each $p$ in this set, the witnesses $u \in \partial f(x)$ and $q \in \partial g(Ax)$ depend on $p$ and the theorem's parameters, matching $\partial f(x) + A^* \partial g(Ax)$.
- **Definitions in closure:**
  - `AnalysisBase.Convex.IsProper` (`Proper-Function`, audited and passed): `(∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤)`.
  - `AnalysisBase.Convex.subdifferential` (`Subdifferential`, audited and passed): `{p : StrongDual ℝ E // f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y, f x + (p (y - x) : EReal) ≤ f y}`.
- **Vacuity / junk values:** Since $f$ and $g$ never take $\bot$, `f z + g (A z)` is never $\bot + \top$, and on the effective domains `(f x).toReal` and `(g y).toReal` are genuine real values.

## Mechanical Checks (`mfg.py coherence`)

No mechanical warnings from `mfg.py coherence` apply to this note.
