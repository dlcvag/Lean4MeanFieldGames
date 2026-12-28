# Fidelity comparison: FGU-Sobolev-Gradient

Auditor: codex. Date: 2026-11-30.

## Source premises reconstructed before reading the note body or Lean

FGU paper §2.1 conventions (367) and solution definitions (261–303): on Tᵈ, the Sobolev derivative Du is the periodic weak gradient. For exponent p≥1, u and each component of Du belong to Lᵖ and for every smooth periodic test φ and coordinate i, ∫u ∂ᵢφ=−∫(Du)ᵢ φ. Integrals must exist. This must detect periodic boundary matching, not merely a weak derivative on the interior of a cube. The paper's application uses finite γ̄>1 and treats functions modulo a.e. equality.

Front matter was read to locate the cited sources; the note body, Lean and challenge were not opened until this reconstruction had been written. Other auditors’ comparisons and seeded-test fixtures were not consulted.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| p : ENNReal | source | Intended Sobolev range 1≤p≤∞; the Statement explicitly disclaims the total extension for p<1. |
| p≥1 (prose domain) | standing | The source Sobolev range; not a hidden Lean field. |
| d : ℕ | standing | Finite torus dimension in coordinate form. |
| u : Field d | source | Scalar function represented on the unit cube. |
| Du : Gradient d | source | Supplied vector field whose weak-gradient status is asserted. |
| function_memLp | source | u belongs to Lᵖ of the cube. |
| weak_deriv | source | Every component is the periodic weak partial derivative. |
| gradient_memLp | source | Every component belongs to Lᵖ of the cube. |
| i : Fin d in weak_deriv and gradient_memLp | source | Every spatial coordinate. |
| HasWeakDerivPer: MemLpPer 1 (Du · i) | source | Weak derivative belongs to L¹; follows from Lᵖ on this finite measure space when p≥1. |
| HasWeakDerivPer: ∀ φ, integral identity | source | Integration by parts against every smooth periodic test. |
| φ : Periodic.SmoothPeriodic d | source | Periodic smooth test in that identity. |
| φ.toFun | source | Scalar Euclidean test function. |
| φ.smooth | source | C∞ regularity, not analyticity. |
| φ.periodic | source | Integer-lattice periodicity of every test. |
| k : Fin d → ℤ in IsPeriodic | standing | Every integer shift. |
| x in IsPeriodic and the integral | source | All coordinate points / integration variable. |
| Point/Field/Gradient and cubeMeasure aliases | typing | Unbundled coordinates and restricted volume; no hidden fields. |
| unit cube Q=[0,1)ᵈ | ruled | docs/SPEC_CHANGES.md, 11 November 2026 submission adoption; the torus representation is justified below. |

## Comparison and checks

Source → note: the note expressly identifies the source periodic W¹,p condition only for p≥1 and explains the supplied-gradient witness. Note → Lean: `Spec/Definitions.lean:79` has exactly `function_memLp`, `weak_deriv`, `gradient_memLp`; `.mk` takes those same fields with no extra hypothesis. `HasWeakDerivPer` at line 73 requires the derivative's L¹ membership and ∫Duᵢ φ=−∫u ∂ᵢφ. It uses all globally smooth periodic tests, not only tests vanishing near the cube boundary.

- Body: PASS on the mathematical domain stated in the note.
- Carrier/type: PASS, finite-dimensional coordinate gradients, including p=∞. Componentwise Lᵖ is equivalent to vector Lᵖ in either Euclidean or sup norm, by finite-dimensional norm bounds.
- Representatives: PASS, every condition is invariant under a.e. equality of u and Du on Q. Values off Q are irrelevant. Exact periodicity of those input functions is unnecessary: their cube restrictions periodize to torus representatives.
- Characterization: PASS for p≥1, with the following independent proof. Since Q has measure 1, u,Duᵢ∈Lᵖ imply L¹. Smooth periodic φ and all its first partials are bounded on the closed cube, so both products in the identity are integrable. Periodize the cube restrictions of u,Du; for any compactly supported smooth Euclidean test, periodize that test by a locally finite lattice sum and use the identity on Q. This yields the distributional derivative identity for the periodic extensions. Conversely a torus Sobolev function gives exactly these periodic integration-by-parts identities. This proves the adopted cube representation and the matching-face condition, not just interior cube regularity.
- Arbitrary choice/junk: PASS for the explicitly stated range. No derivative is chosen for u: Du is an input, identified uniquely a.e. by the weak identities. The smooth-test `fderiv` is genuine. The Statement explicitly warns that p<1 does not imply u∈L¹ and can admit junk-integral witnesses; it does not call that extension W¹,p.

A useful boundary test is d=1,u(x)=x on [0,1),Du=1: the constant periodic test φ=1 would require 1=0, so the nonperiodic boundary jump is correctly rejected. Constants with Du=0 pass. This is a definition of regularity with a witness, not an existence theorem or an assumed conclusion. There is no misuse of compact support on a restricted measure, no L∞ duality assertion, and no weak compactness claim.

Verdict: PASS

## Mechanical checks

`mfg.py coherence` emitted no warning for this statement, including no argument-free `Prop` in its closure. It reported stale generated book editions and unrelated task warnings. Those files were not changed. This is a fidelity audit from source and declarations, not a new build or audit record.
