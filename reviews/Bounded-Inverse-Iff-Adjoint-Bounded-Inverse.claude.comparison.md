# Bounded-Inverse-Iff-Adjoint-Bounded-Inverse: Claude comparison

Verdict: PASS. The Lean is Friedman's Theorem 4.13.4 (p. 173). It has the same hypotheses: X Banach, Y only normed, T bounded. Bounded inverses are explicit two-sided inverses, not a totalized inverse. The Banach adjoint is Mathlib's `ContinuousLinearMap.precomp`, which is exactly Friedman's (T* y*)(x) = y*(Tx). The clause "(T⁻¹)* = (T*)⁻¹" is stated as: for a two-sided inverse S of T, an operator R is a two-sided inverse of T* if and only if R = S*. That says the same thing, and also says the inverse of T* is unique.

## Premises (from the source)

Source: A. Friedman, *Foundations of Modern Analysis*, Dover 1982, `literature/books/foundations/Friedman1982.pdf` (a scanned PDF with two printed pages per sheet; I read the image of printed pp. 172-173, PDF page 90). The bibliography key is in `bibliography/proposed.bib`, which is why the note's `sources` list is empty.

- Standing conventions: normed linear spaces over the real or complex field. B(X, Y) is the space of bounded linear operators. Definition 4.13.1 (p. 172): the adjoint T* : Y* -> X* is (T* y*)(x) = y*(Tx). This is the Banach adjoint, linear in both the real and the complex case.
- Theorem 4.13.4 (p. 173). Hypotheses: X is a Banach space, Y is a normed linear space, and T is in B(X, Y). Conclusion: T has a bounded inverse T⁻¹ with domain Y if and only if T* has a bounded inverse (T*)⁻¹ with domain X*, and in that case (T⁻¹)* = (T*)⁻¹.
- "Bounded inverse with domain Y" means a bounded two-sided inverse defined on all of Y. Completeness is assumed on X only.
- No constants.

## Comparison with the note and the Lean

Lean (`lean/AnalysisBase/FunctionalAnalysis/AdjointComplements.lean`) and challenge (`Challenges/AnalysisBase/FunctionalAnalysis/AdjointComplements.lean`, line 42) are the same statement, the one shown in the note's generated block.

- `T.precomp 𝕜 : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X` sends g to g ∘ T, which is Definition 4.13.1.
- First conjunct: there is S : Y →L X with S ∘ T = id_X and T ∘ S = id_Y, if and only if there is R : X* →L Y* with R ∘ T* = id_{Y*} and T* ∘ R = id_{X*}. This is the "if and only if" of the theorem, with bounded inverses on the full domains Y and X*.
- Second conjunct: for every two-sided inverse S of T and every R, R is a two-sided inverse of T* if and only if R = S* (`S.precomp 𝕜`). With the first conjunct, this gives (T*)⁻¹ = (T⁻¹)*. The "if" direction is the source's computation from Theorem 4.13.2. The "only if" direction is the uniqueness of two-sided inverses. So it is the source's "In that case (T⁻¹)* = (T*)⁻¹".
- Junk values: none. There is no `inverse` function with a junk value at non-invertible operators. Everything is explicit.
- Scalars: `RCLike 𝕜` is ℝ or ℂ, which matches Friedman's standing scalars.
- Completeness only on X, as in the source. The note's "Why it matters" says Y need not be complete, which is accurate.
- Note against Lean: the Statement lists both bullets as in the Lean. Fidelity cites Theorem 4.13.4, printed p. 173, which I checked on the page.
- Vacuity: T = id on any Banach space satisfies both sides. T = 0 between nonzero spaces satisfies neither. So the equivalence is not trivial.

| Binder or hypothesis | Classification | Why |
|---|---|---|
| `𝕜 : Type*`, `RCLike 𝕜` | standing | Friedman's scalars are real or complex |
| `X : Type*`, `NormedAddCommGroup X`, `NormedSpace 𝕜 X` | source | X a normed linear space |
| `CompleteSpace X` | source | X is a Banach space |
| `Y : Type*`, `NormedAddCommGroup Y`, `NormedSpace 𝕜 Y` | source | Y a normed linear space |
| `T : X →L[𝕜] Y` | source | T in B(X, Y) |
| `S : Y →L[𝕜] X` (both conjuncts) | source | the bounded inverse T⁻¹ with domain Y |
| `R : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y` (both conjuncts) | source | the bounded inverse (T*)⁻¹ with domain X* |
| `S.comp T = id`, `T.comp S = id` (second conjunct) | source | "in that case": S is T's inverse |

## Constants and witnesses

None. The witnesses S and R are existential in the first conjunct, as in the source, and the second conjunct pins R down as S*.

## Mechanical warnings

None. Only Mathlib definitions are used.
