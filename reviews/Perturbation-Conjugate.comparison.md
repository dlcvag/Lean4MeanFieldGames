# Fidelity Audit Comparison: `Perturbation-Conjugate`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@Ekeland` (Chapter III, §4, equation (4.16), pp. 58–59) and `@brezisFunctionalAnalysisSobolev2010` (proof of Theorem 1.12, p. 15):
- **Standing assumptions**: $E$ and $F$ are real normed vector spaces with topological duals $E^*$ and $F^*$.
- **Premises and quantifiers**: Let $f : E \to (-\infty, +\infty]$ and $g : F \to (-\infty, +\infty]$ be proper functions, let $A : E \to F$ be a continuous linear operator, and let $q \in F^*$.
- **Conclusion**: The Fenchel conjugate of the perturbation value function $V(z) := \inf_{x \in E} \bigl( f(x) + g(A x + z) \bigr)$ at $q$ satisfies
  $$V^*(q) = f^*(-A^* q) + g^*(q).$$

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Perturbation-Conjugate.md`) states that for proper $f, g$ and a continuous linear $A : E \to F$, the perturbation value function $V(z) = \inf_{x \in E} [f(x) + g(A x + z)]$ has conjugate $V^*(q) = f^*(-A^* q) + g^*(q)$ for every $q \in F^*$.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/FenchelRockafellar.lean` and `lean/AnalysisBase/Convex/FenchelRockafellar.lean` declare `AnalysisBase.Convex.perturbation_conjugate`:
  ```lean
  theorem perturbation_conjugate {E F : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
      (A : E →L[ℝ] F) (q : StrongDual ℝ F) :
      conjugate (fun z : F => ⨅ x : E, f x + g (A x + z)) q =
        conjugate f (-(q.comp A)) + conjugate g q
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - Under `hf : IsProper f` and `hg : IsProper g`, `f x ≠ ⊥`, `g (A x + z) ≠ ⊥`, `conjugate f (-(q.comp A)) ≠ ⊥`, and `conjugate g q ≠ ⊥`, so neither `f x + g (A x + z)` nor `conjugate f (-(q.comp A)) + conjugate g q` can hit an indeterminate `⊤ + ⊥` sum.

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
| `(q : StrongDual ℝ F)` | `source` | Dual functional $q \in F^*$ |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: None (universal identity).
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Proper-Function`, `PASS`).
  - `AnalysisBase.Convex.conjugate` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Fenchel-Conjugate`, `PASS`).

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
