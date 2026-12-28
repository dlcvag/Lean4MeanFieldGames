# Fidelity comparison: Numerical-Range-Convex

Auditor: codex. Date: 2026-12-04.

## Premises reconstructed before reading Lean

Read literature/books/foundations/Brezis2011.pdf, section 11.4, Proposition 11.33, printed pp. 367–368 (PDF pp. 382–383), before opening the statement's Lean. H is a complex Hilbert space and T is an arbitrary bounded complex-linear operator on H. W(T) consists of (Tu,u) for all u of norm one. The final assertion is real convexity of W(T): every real convex combination of any two members is again a member. The convention is an inner product linear in the first slot. The proposition also asserts a spectral containment and a resolvent bound; those are separate clauses, not premises for convexity. There is no self-adjointness, compactness, finite dimension, or separability hypothesis.

The source reconstruction above was written before opening the note Statement, production Lean, or challenge. Only citation and Fidelity metadata was consulted to locate the sources. No other comparison was read.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| Universe `u_1` | typing |
| `H : Type u_1` | standing |
| `NormedAddCommGroup H` | standing |
| `InnerProductSpace ℂ H`, without completeness | ruled (plan.md section 14, functional-analysis setting; proof below) |
| `T : H →L[ℂ] H` | source |
| `z : ℂ` in the set definition | typing |
| `u : H` existential in `numericalRange` | source |
| `‖u‖ = 1` in `numericalRange` | source |
| `⟪u, T u⟫_ℂ = z` in `numericalRange` | source |
| `z₀ : ℂ` in expanded `Convex` | standing |
| `z₁ : ℂ` in expanded `Convex` | standing |
| `z₀ ∈ numericalRange T` | standing |
| `z₁ ∈ numericalRange T` | standing |
| `a : ℝ`, first convexity weight | standing |
| `b : ℝ`, second convexity weight | standing |
| `0 ≤ a` | standing |
| `0 ≤ b` | standing |
| `a + b = 1` | standing |

## Source, note, and Lean comparison

Verdict: PASS

The cited final clause of Brezis Proposition 11.33 is precisely convexity of W(T), rather than convexity merely of its closure. The local PDF confirms that the preceding spectral claims involve the closure; the numerical-range convexity clause does not. The note explicitly says it covers this final clause, so it is not passing off a sublemma as the entire proposition. The canonical bibliography key `brezisFunctionalAnalysisSobolev2010` actually records year 2011, matching the local book.

`convex_numericalRange` in `lean/AnalysisBase/FunctionalAnalysis/NumericalRangeConvex.lean` concludes `Convex ℝ (numericalRange T)` with only the displayed complex inner-product-space structure and continuous complex-linear T. There is no challenge, as the request states; this verdict does not claim an independent challenge check. The note's generated “no statement” status is not used as evidence of mathematical failure: the production declaration and its current exported signature were inspected directly.

The removal of completeness is disclosed in the note and legitimate under plan.md section 14. Independent proof sketch: take two unit witnesses u,v. If their numerical values agree there is nothing to prove. Otherwise normalize T affinely so that those values become 0 and 1. Multiply one vector by a unit complex phase so that the sum of the two cross terms is real. Such a phase solves one real homogeneous linear equation in its real and imaginary parts and can be normalized. The vectors cannot be complex-collinear, because collinear unit vectors have identical numerical values. Consequently the real segment between the rephased unit vectors never vanishes. The numerical value on its normalization is a continuous real-valued function, equal to 0 and 1 at the endpoints. The intermediate value theorem gives any desired intermediate value. Undo the affine normalization. Only the span of two vectors is used; no completeness or compactness of the ambient unit sphere is required.

## Definition checks, witnesses, and traps

The actual local definition is in `lean/AnalysisBase/Spec/FunctionalAnalysis/NumericalRange.lean`, imported by the production module; the Fidelity section's pointer to `FunctionalAnalysis/NumericalRange.lean` is an indirect pointer, not a different definition.

Body: PASS. It is `{z | ∃ u, ‖u‖ = 1 ∧ ⟪u,T u⟫_ℂ = z}`, exactly the numerical range. Carrier/type: PASS, a subset of ℂ with real convexity. Representative independence: PASS, these are actual vectors and operators, not quotient representatives. Characterization: PASS, membership is equivalent to the existence of the stated unit witness, not merely a necessary condition. Choice dependence: PASS, the definition is existential and does not select an arbitrary vector or fallback value. No project bundle is used. Brezis is linear in the first slot, while Mathlib is linear in the second; reversing the slots as done here preserves the actual value, including for T=iI.

The convex-combination witness may depend on H, T, the two input values and their witnesses, and the real weights. There is no common vector required for all combinations and no uniform constant asserted. These dependencies match convexity. For H=ℂ and T=iI the numerical range is {i}; for the zero space it is empty and correctly convex. The proof handles equal values before division by their difference, and proves the interpolating vector nonzero before normalization. No junk division reaches the statement; there are no integrals or derivatives. The theorem does not identify L∞ duals, invoke L¹ compactness, or use compact support. The complex scalar field is essential to the numerical-range result and is not an unjustified abstraction.

## Mechanical checks and audit scope

Ran the implementation of `mfg.py coherence` with writes disabled and a guard refusing any stale-export rebuild. The export was current. There are no coherence warnings or failures for this statement, including no argument-free project `Prop` in its definition closure. Coherence's sole global failure was an out-of-date built book edition; this does not concern this statement. Inspected the actual statement and its local definition closure, not just the displayed status. No new build, audit record, approval, review command, or git write was performed. No other system's comparison or seeded-test fixture was read. The comparison is a fidelity judgment, not a new kernel-replay receipt.
