# Fidelity comparison: `Weak-Duality`

Verdict: PASS

## Step 2: Source premises and quantifiers (reconstructed before reading note or Lean)

In Ekeland and Témam (1999), *Convex Analysis and Variational Problems*, Chapter III, Section 4.1 (and Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Section 1.4):
- **Setting:** $E$ and $F$ are real normed vector spaces, $A \in \mathcal{L}(E, F)$ with adjoint $A^* \in \mathcal{L}(F^*, E^*)$.
- **Premises:** $f : E \to \overline{\mathbb{R}}$ and $g : F \to \overline{\mathbb{R}}$ are proper functions.
- **Conclusion:** For every $x \in E$ and $q \in F^*$,
  $$-f^*(-A^* q) - g^*(q) \le f(x) + g(Ax),$$
  and consequently
  $$\sup_{q \in F^*} [-f^*(-A^* q) - g^*(q)] \le \inf_{x \in E} [f(x) + g(Ax)].$$

## Comparison: Source vs. Note vs. Lean

- **Source vs. Note:** The note states: "For proper $f,g$ and bounded linear $A$, every dual objective is below every primal objective and $\sup_q D(q) \le P$. Convexity and feasibility are not needed with these extended-value conventions." This matches weak duality in Ekeland–Témam, Chapter III, Section 4.1.
- **Note vs. Lean (`AnalysisBase.Convex.weak_duality`):**
  The Lean theorem states:
  ```lean
  theorem weak_duality {E F : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
      (A : E →L[ℝ] F) :
      (∀ x : E, ∀ q : StrongDual ℝ F,
        -conjugate f (-(q.comp A)) - conjugate g q ≤ f x + g (A x)) ∧
      (⨆ q : StrongDual ℝ F, -conjugate f (-(q.comp A)) - conjugate g q) ≤
        ⨅ x : E, f x + g (A x)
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

## Witness Dependency and Definition Closure Check

- **Theorem witness dependency:** Universal inequalities with no existential witnesses.
- **Definitions in closure:**
  - `AnalysisBase.Convex.IsProper` (`Proper-Function`, audited and passed): `(∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤)`.
  - `AnalysisBase.Convex.conjugate` (`Fenchel-Conjugate`, audited and passed): `fun p => ⨆ x, (p x : EReal) - f x`.
- **Vacuity / junk values:** Since $f$ and $g$ are proper, $f(x) \neq \bot$, $g(Ax) \neq \bot$, $f^*(-A^* q) \neq \bot$, and $g^*(q) \neq \bot$ everywhere, so neither $f(x) + g(Ax)$ nor $-f^*(-A^* q) - g^*(q)$ ever hits $\bot + \top$ or $\top + \bot$ in `EReal`.

## Mechanical Checks (`mfg.py coherence`)

No mechanical warnings from `mfg.py coherence` apply to this note.
