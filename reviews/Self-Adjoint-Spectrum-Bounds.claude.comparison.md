# Audit of Self-Adjoint-Spectrum-Bounds (claude)

## Premises from the source (Brezis 2011, Prop. 6.9 and Cor. 6.10, printed p. 165)
H a real Hilbert space (H ≠ {0} tacitly), T bounded self-adjoint, m = inf_{|u|=1} (Tu,u), M = sup_{|u|=1} (Tu,u). Then sigma(T) ⊂ [m,M], m and M belong to sigma(T), and ||T|| = max(|m|,|M|). Spectrum of a real operator = {lambda in R : T - lambda I not bijective}.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| H, NormedAddCommGroup, InnerProductSpace R, CompleteSpace | source | real Hilbert space |
| Nontrivial H | typing | source tacit; on H = {0} the unit sphere is empty and Lean's inf/sup junk (0) would make the claim false, so it is needed and harmless |
| T : H →L[R] H | source | bounded operator |
| hT : IsSelfAdjoint T | source | T = T* |

## Note against source
Conclusions: spectrum R T ⊆ Icc m M ∧ m ∈ spectrum ∧ M ∈ spectrum ∧ ||T|| = max |m| |M|: exactly the three assertions of 6.9 and 6.10. Mathlib's spectrum R T = {mu | not IsUnit (algebraMap mu - T)}; for bounded operators on a Banach space, non-unit in the algebra of continuous operators is equivalent to non-bijective (open mapping), so it matches Brezis's definition. m, M are iInf/iSup of reals over the unit sphere (subtype of sphere 0 1), which is nonempty (Nontrivial), bounded (|<Tu,u>| <= ||T||): genuine inf/sup with no junk.

## Vacuity / junk values
Satisfiable (T = id on R: m = M = 1). No derivative, integral or division. Not a weak target: all three items proved together.

## Mechanical warnings
None.

Verdict: PASS
