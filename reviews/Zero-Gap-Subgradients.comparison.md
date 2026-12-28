# Fidelity comparison: `Zero-Gap-Subgradients`

Verdict: PASS

## Step 2: Source premises and quantifiers (reconstructed before reading note or Lean)

In Ekeland and Témam (1999), *Convex Analysis and Variational Problems*, Chapter III, Section 4.1, Proposition 4.1:
- **Setting:** $E$ and $F$ are real normed vector spaces, $A \in \mathcal{L}(E, F)$ with adjoint $A^* \in \mathcal{L}(F^*, E^*)$.
- **Premises:** $f : E \to \overline{\mathbb{R}}$ and $g : F \to \overline{\mathbb{R}}$ are proper functions, $x \in \operatorname{dom} f$, $Ax \in \operatorname{dom} g$, $-A^* q \in \operatorname{dom} f^*$, and $q \in \operatorname{dom} g^*$.
- **Conclusion:**
  $$f(x) + g(Ax) + f^*(-A^* q) + g^*(q) = 0 \iff \bigl(-A^* q \in \partial f(x) \text{ and } q \in \partial g(Ax)\bigr).$$

## Comparison: Source vs. Note vs. Lean

- **Source vs. Note:** The note states: "For a primal/dual feasible pair, its zero Fenchel gap is equivalent to $-A^*q \in \partial f(x)$ and $q \in \partial g(Ax)$." This matches the extremality characterization in Ekeland–Témam, Chapter III, Proposition 4.1.
- **Note vs. Lean (`AnalysisBase.Convex.zero_gap_iff_subgradients`):**
  The Lean theorem states:
  ```lean
  theorem zero_gap_iff_subgradients {E F : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
      (A : E →L[ℝ] F) (x : E) (q : StrongDual ℝ F)
      (hfx : f x < ⊤) (hgx : g (A x) < ⊤)
      (hfp : conjugate f (-(q.comp A)) < ⊤) (hgp : conjugate g q < ⊤) :
      (f x + g (A x) + conjugate f (-(q.comp A)) + conjugate g q = 0) ↔
        (-(q.comp A) ∈ subdifferential f x ∧ q ∈ subdifferential g (A x))
  ```
  - Challenge and library signatures match identically.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{E F : Type*}` | `typing` | Carrier types of the normed spaces |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$ |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$ |
| `[NormedAddCommGroup F]` | `standing` | Normed additive group structure on $F$ |
| `[NormedSpace ℝ F]` | `standing` | Real normed vector space structure on $F$ |
| `(f : E → EReal)` | `source` | Primal function $f : E \to \overline{\mathbb{R}}$ |
| `(g : F → EReal)` | `source` | Primal function $g : F \to \overline{\mathbb{R}}$ |
| `(hf : IsProper f)` | `source` | Properness of $f$ |
| `hf.1 : ∀ x, f x ≠ ⊥` | `source` | Unpacked field of `IsProper`: $f$ never takes $-\infty$ |
| `hf.2 : ∃ x, f x ≠ ⊤` | `source` | Unpacked field of `IsProper`: $\operatorname{dom} f \neq \emptyset$ |
| `(hg : IsProper g)` | `source` | Properness of $g$ |
| `hg.1 : ∀ y, g y ≠ ⊥` | `source` | Unpacked field of `IsProper`: $g$ never takes $-\infty$ |
| `hg.2 : ∃ y, g y ≠ ⊤` | `source` | Unpacked field of `IsProper`: $\operatorname{dom} g \neq \emptyset$ |
| `(A : E →L[ℝ] F)` | `source` | Continuous linear map $A : E \to F$ |
| `(x : E)` | `source` | Primal point $x \in E$ |
| `(q : StrongDual ℝ F)` | `source` | Dual variable $q \in F^*$ |
| `(hfx : f x < ⊤)` | `source` | Primal feasibility $x \in \operatorname{dom} f$ |
| `(hgx : g (A x) < ⊤)` | `source` | Primal feasibility $Ax \in \operatorname{dom} g$ |
| `(hfp : conjugate f (-(q.comp A)) < ⊤)` | `source` | Dual feasibility $-A^* q \in \operatorname{dom} f^*$ |
| `(hgp : conjugate g q < ⊤)` | `source` | Dual feasibility $q \in \operatorname{dom} g^*$ |

## Witness Dependency and Definition Closure Check

- **Theorem witness dependency:** Logical equivalence (`↔`) with no existential witnesses.
- **Definitions in closure:**
  - `AnalysisBase.Convex.IsProper` (`Proper-Function`, audited and passed): `(∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤)`.
  - `AnalysisBase.Convex.conjugate` (`Fenchel-Conjugate`, audited and passed): `fun p => ⨆ x, (p x : EReal) - f x`.
  - `AnalysisBase.Convex.subdifferential` (`Subdifferential`, audited and passed): `{p : StrongDual ℝ E // f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y, f x + (p (y - x) : EReal) ≤ f y}`.
- **Vacuity / junk values:** Since $f$ and $g$ are proper and all four terms $f(x)$, $g(Ax)$, $f^*(-A^* q)$, $g^*(q)$ are $< \top$, all four terms are finite real numbers in `EReal`, avoiding any extended-real arithmetic junk.

## Mechanical Checks (`mfg.py coherence`)

No mechanical warnings from `mfg.py coherence` apply to this note.
