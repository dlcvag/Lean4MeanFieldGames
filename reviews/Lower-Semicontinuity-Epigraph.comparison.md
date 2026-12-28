# Fidelity Audit Comparison: `Lower-Semicontinuity-Epigraph`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@Ekeland` (Chapter I, §2.1, Proposition 2.1, p. 9) and `@brezisFunctionalAnalysisSobolev2010` (Chapter 1, §1.3, Lemma 1.2, p. 11):
- **Standing assumptions**: $E$ is a real normed vector space.
- **Premises and quantifiers**: Let $f : E \to (-\infty, +\infty]$ be a proper function.
- **Conclusion**: $f$ is lower semicontinuous on $E$ if and only if its real-height epigraph $\operatorname{epi} f = \{(x, r) \in E \times \mathbb{R} : f(x) \le r\}$ is closed in $E \times \mathbb{R}$.

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Lower-Semicontinuity-Epigraph.md`) states that for a proper function $f : E \to [-\infty, +\infty]$, lower semicontinuity is equivalent to closedness of the real-height epigraph $\{(x, r) \in E \times \mathbb{R} : f(x) \le r\}$.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/Interfaces.lean` and `lean/AnalysisBase/Convex/Interfaces.lean` declare `AnalysisBase.Convex.lowerSemicontinuous_iff_closed_real_epigraph`:
  ```lean
  theorem lowerSemicontinuous_iff_closed_real_epigraph {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f) :
      LowerSemicontinuous f ↔ IsClosed {z : E × ℝ | f z.1 ≤ (z.2 : EReal)}
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - The comparison `f z.1 ≤ (z.2 : EReal)` uses the order on `EReal` directly without `.toReal` coercion.

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| `{E : Type*}` | `standing` | Ambient real normed space $E$ |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$ |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$ |
| `(f : E → EReal)` | `source` | Extended-real function $f$ |
| `(hf : IsProper f)` | `source` | Properness of $f$ |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: None (universal equivalence).
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Proper-Function`, `PASS`).
  - Mathlib's `LowerSemicontinuous`, `IsClosed`, `EReal`.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
