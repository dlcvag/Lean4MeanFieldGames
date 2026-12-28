# Fidelity Audit Comparison: `Inverse-Subgradient`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@Ekeland` (Chapter I, §5, Corollary 5.2, p. 21) and `@brezisFunctionalAnalysisSobolev2010` (Chapter 1, Exercise 1.8):
- **Standing assumptions**: $E$ is a real normed vector space with topological dual $E^*$ and canonical inclusion $J : E \to E^{**}$ into the bidual.
- **Premises and quantifiers**: Let $f : E \to (-\infty, +\infty]$ be a proper convex lower semicontinuous function ($f \in \Gamma_0(E)$), $x \in E$, and $p \in E^*$.
- **Conclusion (Legendre–Fenchel subgradient reciprocity)**:
  $$p \in \partial f(x) \iff J x \in \partial f^*(p).$$

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Inverse-Subgradient.md`) states that for $f \in \Gamma_0(E)$, $p \in \partial f(x) \iff J x \in \partial f^*(p)$.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/Biconjugation.lean` and `lean/AnalysisBase/Convex/Biconjugation.lean` declare `AnalysisBase.Convex.inverse_subgradient`:
  ```lean
  theorem inverse_subgradient {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
      (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
      (hl : LowerSemicontinuous f) (x : E) (p : StrongDual ℝ E) :
      p ∈ subdifferential f x ↔
        NormedSpace.inclusionInDoubleDual ℝ E x ∈ subdifferential (conjugate f) p
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - Under `hf`, `hc`, and `hl`, both $f$ and `conjugate f` are proper, and $f^{**}(J x) = f(x)$, so both subdifferential memberships reduce to Fenchel equality $f(x) + f^*(p) = p(x)$ with finite values.
  - `NormedSpace.inclusionInDoubleDual ℝ E x` is the canonical bidual evaluation map $p \mapsto p(x)$.

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| `{E : Type*}` | `standing` | Ambient real normed space $E$ |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$ |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$ |
| `(f : E → EReal)` | `source` | Extended-real function $f$ |
| `(hf : IsProper f)` | `source` | Properness of $f$ |
| `(hc : ConvexOn ℝ (setOf fun x => f x < ⊤) (fun x => (f x).toReal))` | `source` | Convexity of $f$ on its effective domain |
| `(hl : LowerSemicontinuous f)` | `source` | Lower semicontinuity of $f$ |
| `(x : E)` | `source` | Point $x \in E$ |
| `(p : StrongDual ℝ E)` | `source` | Continuous linear functional $p \in E^*$ |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: None (universal equivalence).
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Proper-Function`, `PASS`).
  - `AnalysisBase.Convex.conjugate` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Fenchel-Conjugate`, `PASS`).
  - `AnalysisBase.Convex.subdifferential` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Subdifferential`, `PASS`).
  - Mathlib's `ConvexOn`, `LowerSemicontinuous`, `NormedSpace.inclusionInDoubleDual`, `StrongDual`.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
