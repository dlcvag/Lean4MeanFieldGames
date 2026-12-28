# Fidelity Audit Comparison: `Fenchel-Equality`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@Ekeland` (Chapter I, §5.1, Proposition 5.1, pp. 20–21) and `@brezisFunctionalAnalysisSobolev2010` (Chapter 1, §1.4 and Exercise 1.8):
- **Standing assumptions**: $E$ is a real normed vector space with topological dual $E^*$.
- **Premises and quantifiers**: Let $f : E \to (-\infty, +\infty]$ be a proper function, $x \in E$, and $p \in E^*$.
- **Conclusion (Fenchel's equality)**: $p \in \partial f(x)$ if and only if $f(x) + f^*(p) = \langle p, x \rangle$.

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Fenchel-Equality.md`) states that for a proper function $f : E \to [-\infty, +\infty]$ and all $x \in E$ and $p \in E^*$, $p \in \partial f(x) \iff f(x) + f^*(p) = p(x)$.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/Conjugate.lean` and `lean/AnalysisBase/Convex/Conjugate.lean` declare `AnalysisBase.Convex.fenchel_equality`:
  ```lean
  theorem fenchel_equality {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
      (x : E) (p : StrongDual ℝ E) :
      p ∈ subdifferential f x ↔ f x + conjugate f p = (p x : EReal)
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - Under `hf : IsProper f`, both `f x ≠ ⊥` and `conjugate f p ≠ ⊥` (`conjugate_ne_bot`), so `f x + conjugate f p` in `EReal` never hits the `⊤ + ⊥ = ⊥` convention; it equals the finite real `(p x : EReal)` if and only if both `f x` and `conjugate f p` are finite reals summing to `p x`.
  - Meanwhile, `subdifferential f x` requires `f x ≠ ⊥ ∧ f x ≠ ⊤`. Thus both sides of the equivalence properly guard against $f(x) = \top$.

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| `{E : Type*}` | `standing` | Ambient real normed space $E$ |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$ |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$ |
| `(f : E → EReal)` | `source` | Extended-real function $f$ |
| `(hf : IsProper f)` | `source` | Properness of $f$ |
| `(x : E)` | `source` | Point $x \in E$ |
| `(p : StrongDual ℝ E)` | `source` | Continuous linear functional $p \in E^*$ |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: None (universal equivalence).
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Proper-Function`, `PASS`).
  - `AnalysisBase.Convex.conjugate` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Fenchel-Conjugate`, `PASS`).
  - `AnalysisBase.Convex.subdifferential` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Subdifferential`, `PASS`).

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
