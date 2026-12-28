# Report: BREZIS-COMPLEMENTS-2

## Summary

All three requested results from Brezis (*Functional Analysis, Sobolev Spaces and Partial
Differential Equations*, 2011), Chapter 11, Section 11.4, were inspected directly on the rendered
printed pages (`Brezis2011.pdf`, pp. 361–368) and stated and proved without `sorry` or nonstandard
axioms in `namespace AnalysisBase.FunctionalAnalysis`.

## What Was Stated and Proved

1. **Brezis Proposition 11.25 (printed p. 363) — `lean/AnalysisBase/FunctionalAnalysis/ComplexConvexDuality.lean`:**
   - `complexConjugate`: minimal definition of the complex Fenchel conjugate
     `φ*(f) = ⨆ x : E, ((f x).re : EReal) - φ x` on `StrongDual ℂ E`.
   - `complex_fenchel_moreau`: if `φ : E → EReal` on a complex normed space `E` satisfies
     `AnalysisBase.Convex.IsProper φ`, `ConvexOn ℝ {x | φ x < ⊤} (fun x => (φ x).toReal)`, and
     `LowerSemicontinuous φ`, then
     `complexConjugate (complexConjugate φ) (NormedSpace.inclusionInDoubleDual ℂ E x) = φ x`.
   - Proved by identifying `complexConjugate` with `AnalysisBase.Convex.conjugate` along
     `StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ)` and applying `AnalysisBase.Convex.fenchel_moreau`.

2. **Brezis Proposition 11.28 (printed p. 365) — `lean/AnalysisBase/FunctionalAnalysis/ComplexStampacchia.lean`:**
   - `existsUnique_complex_stampacchia`: for a continuous coercive sesquilinear form
     `a : H →L[ℂ] H →L⋆[ℂ] ℂ` (`0 < α`, `∀ u, α * ‖u‖ ^ 2 ≤ (a u u).re`), a nonempty closed
     real-convex set `K ⊆ H`, and `φ : StrongDual ℂ H`, there exists a unique `u ∈ K` with
     `∀ v ∈ K, (φ (v - u)).re ≤ (a u (v - u)).re`. Reduced to
     `AnalysisBase.Monotone.existsUnique_stampacchia` on `InnerProductSpace.rclikeToReal ℂ H` via
     the continuous `ℝ`-bilinear form `(u, v) ↦ (a u v).re`.
   - `complex_stampacchia_iff_eq_iInf`: proves the "Moreover" clause of Proposition 11.28 when
     `∀ v w : H, a v w = starRingEnd ℂ (a w v)`, establishing both unique attainment of
     `⨅ v : K, ((1 / 2 : ℝ) * (a v v).re - (φ v).re)` on `K` and equivalence with the variational
     inequality `(16)` (following the two-conjunct pattern of
     `exists_unique_norm_sub_eq_iInf_complex` in `ComplexHilbert.lean`).

3. **Brezis Proposition 11.33, last clause (printed p. 368) — `lean/AnalysisBase/FunctionalAnalysis/NumericalRangeConvex.lean`:**
   - `convex_numericalRange`: proves `Convex ℝ (numericalRange T)` (Toeplitz–Hausdorff) for
     `numericalRange` from `AnalysisBase.FunctionalAnalysis.NumericalRange`, via affine rescaling
     of `T` to `0` and `1`, explicit algebraic choice of a unit scalar `ω : ℂ` making the cross
     term `⟪f, S (ω • g)⟫_ℂ + ⟪ω • g, S f⟫_ℂ` real, linear independence of `f` and `ω • g`, and
     `intermediate_value_Icc`.

## What Mathlib and the Library Already Had

- **Mathlib:**
  - `StrongDual.extendRCLike`, `StrongDual.extendRCLikeₗᵢ`, and `StrongDual.re_extendRCLike_apply`
    (`Mathlib.Analysis.RCLike.Extend`, `Mathlib.Analysis.Normed.Module.RCLike.Extend`), providing
    the isometric isomorphism of Brezis Proposition 11.22.
  - `InnerProductSpace.rclikeToReal ℂ H`, equipping a complex Hilbert space with its underlying
    real Hilbert space structure.
  - `intermediate_value_Icc` for the real-valued quadratic quotient in Toeplitz–Hausdorff.
  - Mathlib did **not** contain a complex Fenchel–Moreau theorem, a complex Stampacchia theorem, or
    Toeplitz–Hausdorff convexity of the numerical range.
- **Lean4MFG library:**
  - `AnalysisBase.Convex.IsProper`, `AnalysisBase.Convex.conjugate`, and
    `AnalysisBase.Convex.fenchel_moreau` (`lean/AnalysisBase/Convex/Biconjugation.lean`).
  - `AnalysisBase.Monotone.existsUnique_stampacchia` (`lean/AnalysisBase/Monotone/Stampacchia.lean`).
  - `AnalysisBase.FunctionalAnalysis.numericalRange` (`lean/AnalysisBase/FunctionalAnalysis/NumericalRange.lean`).

## What Is Left

Nothing requested in `TASK.md` was left unproved or omitted.

## Formulation Notes / Minor Choices

- Completeness of `E` is omitted in `complex_fenchel_moreau` (matching `AnalysisBase.Convex.fenchel_moreau`
  and Brezis Section 11.4, where `E` is a normed space over `ℂ`), and `[CompleteSpace H]` is
  omitted in `convex_numericalRange` (matching `numericalRange` in `NumericalRange.lean`, since
  Toeplitz–Hausdorff is a two-dimensional algebraic/IVT argument). Both apply unchanged to Banach
  and Hilbert spaces.
- Brezis's sesquilinearity `(13)` and continuity `(14)` in Proposition 11.28 are bundled as
  `a : H →L[ℂ] H →L⋆[ℂ] ℂ` (continuous linear in the first slot, continuous conjugate-linear in
  the second, matching Mathlib's `innerSLFlip ℂ`), parallel to `H →L[ℝ] H →L[ℝ] ℝ` in
  `Stampacchia.lean`.
- In the Hermitian minimization formula of Proposition 11.28, `a(v, v)` is real under
  `a v w = starRingEnd ℂ (a w v)`; in Lean, `(a v v).re : ℝ` extracts that real value so that the
  infimum `⨅ v : K, ...` is taken in `ℝ`.

## Verification

- `lake build AnalysisBase.FunctionalAnalysis.ComplexConvexDuality AnalysisBase.FunctionalAnalysis.ComplexStampacchia AnalysisBase.FunctionalAnalysis.NumericalRangeConvex check_axioms`: passed.
- `lake exe check_axioms` on each module: `OK (33 declarations)`, `OK (29 declarations)`, and
  `OK (18 declarations)`.
- `python3 tools/mfg.py check`: `check_replay: OK (4317 declarations in 165 modules)`,
  `check_axioms: OK (4317 declarations)`, `coherence: 310 notes, 0 problems`.
