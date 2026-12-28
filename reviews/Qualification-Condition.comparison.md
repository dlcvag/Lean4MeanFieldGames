# Fidelity Audit Comparison: `Qualification-Condition`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@Ekeland` (Chapter I, §2, Corollary 2.5, p. 13, and Chapter III, §4, Remark 4.2, p. 60) and `@brezisFunctionalAnalysisSobolev2010` (Chapter 1, §1.4):
- **Standing assumptions**: $E$ is a real normed vector space and $F$ is a real Banach space.
- **Premises and quantifiers**: Let $f : E \to (-\infty, +\infty]$ be a proper function, let $g : F \to (-\infty, +\infty]$ be a proper convex lower semicontinuous function ($g \in \Gamma_0(F)$), and let $A : E \to F$ be a continuous linear operator.
- **Conclusion**: There exists $x \in \operatorname{dom} f$ such that $g$ is finite and continuous at $A x$ if and only if there exists $x \in \operatorname{dom} f$ such that $A x \in \operatorname{int}(\operatorname{dom} g)$.

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Qualification-Condition.md`) states that for $g \in \Gamma_0(F)$ on a Banach space $F$ and proper $f$ on $E$, the continuity qualification condition is equivalent to $A(\operatorname{dom} f) \cap \operatorname{int}(\operatorname{dom} g) \ne \emptyset$.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/FenchelRockafellar.lean` and `lean/AnalysisBase/Convex/FenchelRockafellar.lean` declare `AnalysisBase.Convex.continuity_qualification_iff`:
  ```lean
  theorem continuity_qualification_iff {E F : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
      (hgconv : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
      (hgl : LowerSemicontinuous g) (A : E →L[ℝ] F) :
      (∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x)) ↔
        ∃ x, f x < ⊤ ∧ A x ∈ interior {y | g y < ⊤}
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - Under `hg : IsProper g`, $g(y) \ne \bot$ everywhere, so `(g y).toReal` is the true finite value on $\{y \mid g y < \top\}$.
  - Only $F$ is required to be complete (`[CompleteSpace F]`), which is the exact Baire-space hypothesis needed for automatic continuity of $g$ on $\operatorname{int}(\operatorname{dom} g)$.

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| `{E : Type*}` | `standing` | Primal real normed space $E$ |
| `{F : Type*}` | `standing` | Target real Banach space $F$ |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$ |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$ |
| `[NormedAddCommGroup F]` | `standing` | Normed additive group structure on $F$ |
| `[NormedSpace ℝ F]` | `standing` | Real normed vector space structure on $F$ |
| `[CompleteSpace F]` | `source` | Completeness of $F$ (Baire category hypothesis of Corollary I.2.5) |
| `(f : E → EReal)` | `source` | Primal functional $f : E \to (-\infty, +\infty]$ |
| `(g : F → EReal)` | `source` | Target functional $g : F \to (-\infty, +\infty]$ |
| `(hf : IsProper f)` | `source` | Properness of $f$ |
| `(hg : IsProper g)` | `source` | Properness of $g$ |
| `(hgconv : ConvexOn ℝ (setOf fun y => g y < ⊤) (fun y => (g y).toReal))` | `source` | Convexity of $g$ on its effective domain |
| `(hgl : LowerSemicontinuous g)` | `source` | Lower semicontinuity of $g$ |
| `(A : E →L[ℝ] F)` | `source` | Continuous linear operator $A : E \to F$ |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: In both directions, the same $x \in \operatorname{dom} f$ witnesses both sides of the equivalence.
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Proper-Function`, `PASS`).
  - Mathlib's `ConvexOn`, `LowerSemicontinuous`, `ContinuousAt`, `interior`, `ContinuousLinearMap`, `EReal.toReal`.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
