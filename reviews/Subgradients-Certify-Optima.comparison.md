# Fidelity comparison: `Subgradients-Certify-Optima`

Verdict: PASS

## Step 2: Source premises and quantifiers (reconstructed before reading note or Lean)

In Ekeland and Témam (1999), *Convex Analysis and Variational Problems*, Chapter III, Section 4.1, Proposition 4.1:
- **Setting:** $E$ and $F$ are real normed vector spaces, $A \in \mathcal{L}(E, F)$ with adjoint $A^* \in \mathcal{L}(F^*, E^*)$.
- **Premises:** $f : E \to \overline{\mathbb{R}}$ and $g : F \to \overline{\mathbb{R}}$ are proper functions, $x \in E$, $q \in F^*$, and the extremality/subgradient relations hold:
  $$-A^* q \in \partial f(x) \quad \text{and} \quad q \in \partial g(Ax).$$
- **Conclusion:** $x$ solves the primal problem $\inf_{z \in E} [f(z) + g(Az)]$, $q$ solves the dual problem $\sup_{q' \in F^*} [-f^*(-A^* q') - g^*(q')]$, and the primal and dual optimal values are equal:
  $$\inf_{z \in E} [f(z) + g(Az)] = \sup_{q' \in F^*} [-f^*(-A^* q') - g^*(q')].$$

## Comparison: Source vs. Note vs. Lean

- **Source vs. Note:** The note states: "Those two subgradient conditions imply primal and dual optimality and equality of the optimal values, without the qualification condition." This matches the sufficiency direction of Ekeland–Témam, Chapter III, Proposition 4.1.
- **Note vs. Lean (`AnalysisBase.Convex.subgradients_certify_optima`):**
  The Lean theorem states:
  ```lean
  theorem subgradients_certify_optima {E F : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
      (A : E →L[ℝ] F) (x : E) (q : StrongDual ℝ F)
      (hfx : -(q.comp A) ∈ subdifferential f x) (hgx : q ∈ subdifferential g (A x)) :
      (∀ z, f x + g (A x) ≤ f z + g (A z)) ∧
        (∀ q', -conjugate f (-(q'.comp A)) - conjugate g q' ≤
          -conjugate f (-(q.comp A)) - conjugate g q) ∧
        (⨅ z, f z + g (A z)) =
          (⨆ q', -conjugate f (-(q'.comp A)) - conjugate g q')
  ```
  - Here `q.comp A` represents $A^* q$.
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
| `(hfx : -(q.comp A) ∈ subdifferential f x)` | `source` | First subgradient condition $-A^* q \in \partial f(x)$ |
| `(hgx : q ∈ subdifferential g (A x))` | `source` | Second subgradient condition $q \in \partial g(Ax)$ |

## Witness Dependency and Definition Closure Check

- **Theorem witness dependency:** The conclusion consists of universal optimality inequalities and an equality of infimum and supremum, with no existential witnesses.
- **Definitions in closure:**
  - `AnalysisBase.Convex.IsProper` (`Proper-Function`, audited and passed): `(∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤)`.
  - `AnalysisBase.Convex.conjugate` (`Fenchel-Conjugate`, audited and passed): `fun p => ⨆ x, (p x : EReal) - f x`.
  - `AnalysisBase.Convex.subdifferential` (`Subdifferential`, audited and passed): `{p : StrongDual ℝ E // f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y, f x + (p (y - x) : EReal) ≤ f y}`.
- **Vacuity / junk values:** Since $f$ and $g$ are proper, $f(z) \neq \bot$, $g(Az) \neq \bot$, $f^*(-A^* q') \neq \bot$, and $g^*(q') \neq \bot$ everywhere, so neither $f(z) + g(Az)$ nor $-f^*(-A^* q') - g^*(q')$ ever encounters $\top + \bot$ or $\bot + \top$ in `EReal`.

## Mechanical Checks (`mfg.py coherence`)

No mechanical warnings from `mfg.py coherence` apply to this note.
