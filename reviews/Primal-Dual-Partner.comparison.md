# Fidelity Audit Comparison: `Primal-Dual-Partner`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@Ekeland` (Chapter III, §4, Theorem 4.1 and Proposition 4.1, pp. 59–61) and `@brezisFunctionalAnalysisSobolev2010` (Chapter 1, Remark 13, p. 16):
- **Standing assumptions**: $E$ and $F$ are real Banach spaces with topological duals $E^*$ and $F^*$.
- **Premises and quantifiers**:
  - Let $f : E \to (-\infty, +\infty]$ and $g : F \to (-\infty, +\infty]$ be proper convex lower semicontinuous functions ($f \in \Gamma_0(E)$, $g \in \Gamma_0(F)$).
  - Let $A : E \to F$ be a continuous linear operator.
  - Suppose the qualification condition holds: there exists $x_0 \in \operatorname{dom} f$ such that $g(A x_0) < +\infty$ and $g$ is continuous at $A x_0$.
  - Let $x \in E$ be a primal minimizer with $f(x) < +\infty$, $g(A x) < +\infty$, and $f(x) + g(A x) \le f(z) + g(A z)$ for all $z \in E$.
- **Conclusion**: There exists a dual functional $q \in F^*$ such that $-A^* q \in \partial f(x)$ and $q \in \partial g(A x)$.

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Primal-Dual-Partner.md`) states that under the Fenchel–Rockafellar regularity hypotheses and qualification condition, every finite primal minimizer $x$ has a dual partner $q \in F^*$ satisfying $-A^* q \in \partial f(x)$ and $q \in \partial g(A x)$.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/Optimality.lean` and `lean/AnalysisBase/Convex/Optimality.lean` declare `AnalysisBase.Convex.primal_minimizer_has_dual_partner`:
  ```lean
  theorem primal_minimizer_has_dual_partner {E F : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
      (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
      (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
      (hfl : LowerSemicontinuous f) (hgl : LowerSemicontinuous g)
      (A : E →L[ℝ] F)
      (hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))
      (x : E) (hfx : f x < ⊤) (hgx : g (A x) < ⊤)
      (hmin : ∀ z, f x + g (A x) ≤ f z + g (A z)) :
      ∃ q : StrongDual ℝ F,
        -(q.comp A) ∈ subdifferential f x ∧ q ∈ subdifferential g (A x)
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - Under `hf : IsProper f` and `hg : IsProper g`, neither $f$ nor $g$ takes the value $\bot$, so `(f z).toReal` and `(g y).toReal` are the true real values on $\operatorname{dom} f$ and $\operatorname{dom} g$, and `f z + g (A z)` has no indeterminate `⊤ + ⊥` sum.

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| `{E : Type*}` | `standing` | Primal real Banach space $E$ |
| `{F : Type*}` | `standing` | Target real Banach space $F$ |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$ |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$ |
| `[CompleteSpace E]` | `standing` | Completeness of $E$ |
| `[NormedAddCommGroup F]` | `standing` | Normed additive group structure on $F$ |
| `[NormedSpace ℝ F]` | `standing` | Real normed vector space structure on $F$ |
| `[CompleteSpace F]` | `standing` | Completeness of $F$ |
| `(f : E → EReal)` | `source` | Primal functional $f : E \to (-\infty, +\infty]$ |
| `(g : F → EReal)` | `source` | Primal functional $g : F \to (-\infty, +\infty]$ |
| `(hf : IsProper f)` | `source` | Properness of $f$ |
| `(hg : IsProper g)` | `source` | Properness of $g$ |
| `(hfc : ConvexOn ℝ (setOf fun x => f x < ⊤) (fun x => (f x).toReal))` | `source` | Convexity of $f$ on its effective domain |
| `(hgc : ConvexOn ℝ (setOf fun y => g y < ⊤) (fun y => (g y).toReal))` | `source` | Convexity of $g$ on its effective domain |
| `(hfl : LowerSemicontinuous f)` | `source` | Lower semicontinuity of $f$ |
| `(hgl : LowerSemicontinuous g)` | `source` | Lower semicontinuity of $g$ |
| `(A : E →L[ℝ] F)` | `source` | Continuous linear operator $A : E \to F$ |
| `(hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))` | `source` | Rockafellar continuity qualification condition |
| `(x : E)` | `source` | Primal minimizer $x \in E$ |
| `(hfx : f x < ⊤)` | `source` | Finiteness of $f$ at $x$ |
| `(hgx : g (A x) < ⊤)` | `source` | Finiteness of $g$ at $A x$ |
| `(hmin : ∀ z, f x + g (A x) ≤ f z + g (A z))` | `source` | Primal optimality of $x$ |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: The dual partner $q \in F^*$ depends on $(f, g, A, x)$, matching the source.
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Proper-Function`, `PASS`).
  - `AnalysisBase.Convex.subdifferential` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Subdifferential`, `PASS`).
  - Mathlib's `ConvexOn`, `LowerSemicontinuous`, `ContinuousAt`, `ContinuousLinearMap`, `StrongDual`.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
