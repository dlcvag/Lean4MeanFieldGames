# Fidelity Audit Comparison: `Fenchel-Rockafellar`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@Ekeland` (Chapter III, §4, Theorem 4.1 and Remark 4.2, pp. 59–61) and `@brezisFunctionalAnalysisSobolev2010` (Theorem 1.12, p. 15):
- **Standing assumptions**: $E$ and $F$ are real Banach spaces with topological duals $E^*$ and $F^*$.
- **Premises and quantifiers**:
  - Let $f : E \to (-\infty, +\infty]$ and $g : F \to (-\infty, +\infty]$ be proper convex lower semicontinuous functions ($f \in \Gamma_0(E)$, $g \in \Gamma_0(F)$).
  - Let $A : E \to F$ be a continuous linear operator with adjoint $A^* : F^* \to E^*$.
  - Suppose the qualification condition holds: there exists $x_0 \in \operatorname{dom} f$ such that $g$ is finite and continuous at $A x_0$.
  - Suppose the primal value $P := \inf_{x \in E} \bigl( f(x) + g(A x) \bigr) > -\infty$.
- **Conclusion (Fenchel–Rockafellar strong duality)**:
  The primal infimum $P$ is a finite real number $r \in \mathbb{R}$, equals the dual supremum
  $$\sup_{q' \in F^*} \bigl( -f^*(-A^* q') - g^*(q') \bigr) = r,$$
  and there exists a dual maximizer $q \in F^*$ with $f^*(-A^* q) < +\infty$, $g^*(q) < +\infty$, and $-f^*(-A^* q) - g^*(q) = r$.

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Fenchel-Rockafellar.md`) states Fenchel–Rockafellar duality for $f \in \Gamma_0(E)$, $g \in \Gamma_0(F)$ on Banach spaces $E, F$ under the continuity qualification condition and $P > -\infty$, concluding that $P$ is a finite real number equal to the dual supremum and attained at a dual maximizer $q \in F^*$ where both conjugates are finite.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/FenchelRockafellar.lean` and `lean/AnalysisBase/Convex/FenchelRockafellar.lean` declare `AnalysisBase.Convex.fenchel_rockafellar`:
  ```lean
  theorem fenchel_rockafellar {E F : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
      (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
      (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
      (hfl : LowerSemicontinuous f) (hgl : LowerSemicontinuous g)
      (A : E →L[ℝ] F)
      (hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))
      (hP : (⊥ : EReal) < ⨅ x, f x + g (A x)) :
      ∃ (r : ℝ) (q : StrongDual ℝ F),
        (⨅ x, f x + g (A x)) = (r : EReal) ∧
        conjugate f (-(q.comp A)) < ⊤ ∧ conjugate g q < ⊤ ∧
        -conjugate f (-(q.comp A)) - conjugate g q = (r : EReal) ∧
        (∀ q' : StrongDual ℝ F,
          -conjugate f (-(q'.comp A)) - conjugate g q' ≤ (r : EReal)) ∧
        (⨆ q' : StrongDual ℝ F,
          -conjugate f (-(q'.comp A)) - conjugate g q') = (r : EReal)
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - Under `hf : IsProper f` and `hg : IsProper g`, neither `f x` nor `g (A x)` is `⊥`, and neither `conjugate f` nor `conjugate g` is `⊥`. Thus `f x + g (A x)` and `-conjugate f (-(q'.comp A)) - conjugate g q'` never hit indeterminate `EReal` sums.
  - Furthermore, the conclusion explicitly asserts `conjugate f (-(q.comp A)) < ⊤ ∧ conjugate g q < ⊤` at the dual optimizer $q$, ensuring both terms in the dual objective are finite reals at the optimum.
  - Note that `q.comp A` is the continuous linear functional $x \mapsto q(A x)$, i.e., $A^* q$.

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
| `(hP : (⊥ : EReal) < ⨅ x, f x + g (A x))` | `source` | Finite lower bound on the primal infimum ($P > -\infty$) |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: The common primal-dual value $r \in \mathbb{R}$ and the dual maximizer $q \in F^*$ depend on $(f, g, A)$, matching the source.
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Proper-Function`, `PASS`).
  - `AnalysisBase.Convex.conjugate` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Fenchel-Conjugate`, `PASS`).
  - Mathlib's `ConvexOn`, `LowerSemicontinuous`, `ContinuousAt`, `ContinuousLinearMap`, `StrongDual`.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
