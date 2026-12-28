# Fidelity Audit Comparison: `Fenchel-Young`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@Ekeland` (Chapter I, §4, equation (4.2), p. 16) and `@brezisFunctionalAnalysisSobolev2010` (Chapter 1, §1.4, p. 12):
- **Standing assumptions**: $E$ is a real normed vector space with topological dual $E^*$.
- **Premises and quantifiers**: Let $f : E \to (-\infty, +\infty]$ be a proper function, $x \in E$, and $p \in E^*$.
- **Conclusion (Fenchel–Young inequality)**:
  $$\langle p, x \rangle \le f(x) + f^*(p).$$

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Fenchel-Young.md`) states that for a proper function $f : E \to [-\infty, +\infty]$ and all $x \in E$ and $p \in E^*$, $p(x) \le f(x) + f^*(p)$.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/Conjugate.lean` and `lean/AnalysisBase/Convex/Conjugate.lean` declare `AnalysisBase.Convex.fenchel_young`:
  ```lean
  theorem fenchel_young {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
      (x : E) (p : StrongDual ℝ E) :
      (p x : EReal) ≤ f x + conjugate f p
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - Under `hf : IsProper f`, both `f x ≠ ⊥` and `conjugate f p ≠ ⊥`, so `f x + conjugate f p` in `EReal` is never `⊤ + ⊥` or `⊥ + ⊤`.
  - When either `f x = ⊤` or `conjugate f p = ⊤`, `f x + conjugate f p = ⊤`, and when both are finite reals, `f x + conjugate f p` is their real sum.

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

- **Existential witness dependencies**: None (universal inequality).
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Proper-Function`, `PASS`).
  - `AnalysisBase.Convex.conjugate` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Fenchel-Conjugate`, `PASS`).

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
