# Fidelity Audit Comparison: `Optima-Subgradients`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@Ekeland` (Chapter III, §4, Proposition 4.1, extremality relations (4.19)–(4.20), pp. 60–61) and `@brezisFunctionalAnalysisSobolev2010` (Chapter 1, Remark 13, p. 16):
- **Standing assumptions**: $E$ and $F$ are real normed vector spaces with topological duals $E^*$ and $F^*$.
- **Premises and quantifiers**:
  - Let $f : E \to (-\infty, +\infty]$ and $g : F \to (-\infty, +\infty]$ be proper functions, and let $A : E \to F$ be a continuous linear operator.
  - Let $x \in E$ be a primal minimizer with $f(x) < +\infty$ and $g(A x) < +\infty$ ($f(x) + g(A x) \le f(z) + g(A z)$ for all $z \in E$).
  - Let $q \in F^*$ be a dual maximizer ($-f^*(-A^* q') - g^*(q') \le -f^*(-A^* q) - g^*(q)$ for all $q' \in F^*$).
  - Suppose strong duality holds: $\inf_{z \in E} \bigl( f(z) + g(A z) \bigr) = \sup_{q' \in F^*} \bigl( -f^*(-A^* q') - g^*(q') \bigr)$.
- **Conclusion**:
  $$-A^* q \in \partial f(x) \quad \text{and} \quad q \in \partial g(A x).$$

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Optima-Subgradients.md`) states that whenever the primal and dual optimal values agree, every finite primal minimizer $x$ paired with any dual maximizer $q$ satisfies $-A^* q \in \partial f(x)$ and $q \in \partial g(A x)$.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/Optimality.lean` and `lean/AnalysisBase/Convex/Optimality.lean` declare `AnalysisBase.Convex.optima_satisfy_subgradients_of_strong_duality`:
  ```lean
  theorem optima_satisfy_subgradients_of_strong_duality {E F : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
      (A : E →L[ℝ] F) (x : E) (q : StrongDual ℝ F)
      (hfx : f x < ⊤) (hgx : g (A x) < ⊤)
      (hmin : ∀ z, f x + g (A x) ≤ f z + g (A z))
      (hmax : ∀ q', -conjugate f (-(q'.comp A)) - conjugate g q' ≤
        -conjugate f (-(q.comp A)) - conjugate g q)
      (hstrong : (⨅ z, f z + g (A z)) =
        ⨆ q', -conjugate f (-(q'.comp A)) - conjugate g q') :
      -(q.comp A) ∈ subdifferential f x ∧ q ∈ subdifferential g (A x)
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - Under `hf : IsProper f` and `hg : IsProper g`, neither $f$, $g$, $f^*$, nor $g^*$ takes the value $\bot$, so all `EReal` sums and differences are free of indeterminate `⊤ + ⊥` cases.
  - Because $f(x) < \top$ and $g(A x) < \top$, the primal minimum $f(x) + g(A x)$ is a finite real, which by `hmin`, `hmax`, and `hstrong` forces both $f^*(-A^* q) < \top$ and $g^*(q) < \top$.

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| `{E : Type*}` | `standing` | Primal real normed space $E$ |
| `{F : Type*}` | `standing` | Target real normed space $F$ |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$ |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$ |
| `[NormedAddCommGroup F]` | `standing` | Normed additive group structure on $F$ |
| `[NormedSpace ℝ F]` | `standing` | Real normed vector space structure on $F$ |
| `(f : E → EReal)` | `source` | Primal functional $f : E \to (-\infty, +\infty]$ |
| `(g : F → EReal)` | `source` | Primal functional $g : F \to (-\infty, +\infty]$ |
| `(hf : IsProper f)` | `source` | Properness of $f$ |
| `(hg : IsProper g)` | `source` | Properness of $g$ |
| `(A : E →L[ℝ] F)` | `source` | Continuous linear operator $A : E \to F$ |
| `(x : E)` | `source` | Primal minimizer $x \in E$ |
| `(q : StrongDual ℝ F)` | `source` | Dual maximizer $q \in F^*$ |
| `(hfx : f x < ⊤)` | `source` | Finiteness of $f$ at $x$ |
| `(hgx : g (A x) < ⊤)` | `source` | Finiteness of $g$ at $A x$ |
| `(hmin : ∀ z, f x + g (A x) ≤ f z + g (A z))` | `source` | Primal optimality of $x$ |
| `(hmax : ∀ q', -conjugate f (-(q'.comp A)) - conjugate g q' ≤ -conjugate f (-(q.comp A)) - conjugate g q)` | `source` | Dual optimality of $q$ |
| `(hstrong : (⨅ z, f z + g (A z)) = ⨆ q', -conjugate f (-(q'.comp A)) - conjugate g q')` | `source` | Equality of primal and dual optimal values (strong duality) |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: None (universal implication).
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Proper-Function`, `PASS`).
  - `AnalysisBase.Convex.conjugate` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Fenchel-Conjugate`, `PASS`).
  - `AnalysisBase.Convex.subdifferential` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Subdifferential`, `PASS`).

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
