# Fidelity Audit Comparison: `Perturbation-Supported`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@Ekeland` (Chapter III, §2, Theorem 2.1 and §4, Theorem 4.1, pp. 50–51, 59–60) and `@brezisFunctionalAnalysisSobolev2010` (proof of Theorem 1.12, p. 15):
- **Standing assumptions**: $E$ and $F$ are real normed vector spaces.
- **Premises and quantifiers**:
  - Let $f : E \to (-\infty, +\infty]$ and $g : F \to (-\infty, +\infty]$ be proper convex functions.
  - Let $A : E \to F$ be a continuous linear operator.
  - Suppose there exists $x_0 \in \operatorname{dom} f$ such that $g(A x_0) < +\infty$ and $g$ is continuous at $A x_0$.
  - Suppose the primal value $V(0) = \inf_{x \in E} \bigl( f(x) + g(A x) \bigr) > -\infty$.
- **Conclusion**: The perturbation value function $V(z) := \inf_{x \in E} \bigl( f(x) + g(A x + z) \bigr)$ is proper, convex on $\operatorname{dom} V$, and subdifferentiable at $0$ ($\partial V(0) \ne \emptyset$).

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Perturbation-Supported.md`) states that for proper convex $f, g$, a continuous linear $A : E \to F$, the qualification condition, and $P > -\infty$, $V(z) = \inf_x [f(x) + g(A x + z)]$ is proper, convex on its domain, and has a continuous linear subgradient at $0$.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/FenchelRockafellar.lean` and `lean/AnalysisBase/Convex/FenchelRockafellar.lean` declare `AnalysisBase.Convex.perturbation_proper_convex_supported`:
  ```lean
  theorem perturbation_proper_convex_supported {E F : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
      (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
      (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
      (A : E →L[ℝ] F)
      (hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))
      (hP : (⊥ : EReal) < ⨅ x, f x + g (A x)) :
      let V := fun z : F => ⨅ x : E, f x + g (A x + z)
      IsProper V ∧ ConvexOn ℝ {z | V z < ⊤} (fun z => (V z).toReal) ∧
        (subdifferential V 0).Nonempty
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - The first conjunct `IsProper V` proves $V(z) \ne \bot$ for all $z$, so on $\{z \mid V z < \top\}$, $V(z)$ is a finite real and `(V z).toReal` is never a junk value.
  - No lower semicontinuity or completeness is needed for this step because `ContinuousAt g (A x₀)` directly provides a local upper bound on $V$ near $0$.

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
| `(hfc : ConvexOn ℝ (setOf fun x => f x < ⊤) (fun x => (f x).toReal))` | `source` | Convexity of $f$ on its effective domain |
| `(hgc : ConvexOn ℝ (setOf fun y => g y < ⊤) (fun y => (g y).toReal))` | `source` | Convexity of $g$ on its effective domain |
| `(A : E →L[ℝ] F)` | `source` | Continuous linear operator $A : E \to F$ |
| `(hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))` | `source` | Qualification condition |
| `(hP : (⊥ : EReal) < ⨅ x, f x + g (A x))` | `source` | Finite lower bound on the primal value $V(0) > -\infty$ |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: The subgradient in `subdifferential V 0` depends on $(f, g, A)$, matching the source.
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Proper-Function`, `PASS`).
  - `AnalysisBase.Convex.subdifferential` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Subdifferential`, `PASS`).
  - Mathlib's `ConvexOn`, `ContinuousAt`, `ContinuousLinearMap`, `Set.Nonempty`, `EReal.toReal`.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
