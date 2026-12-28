# Fidelity comparison: FGU-Solution-Regularity

Auditor: codex. Date: 2026-11-30.

## Source premises reconstructed before reading the note body or Lean

FGU main theorems (315–328), definitions of solution (261–303), and eq:gamma (488–493): for growth α>1, β>0, m≥0 almost everywhere and m∈L^(β+1)(Tᵈ), u∈W^(1,α(β+1)/β)(Tᵈ). A supplied vector Du must be the periodic weak gradient and have the same integrability exponent as u. This is regularity only, not the MFG equations. No mass-one condition is a premise of this regularity predicate; the transport equation enforces mass in actual solutions.

Front matter was read to locate the cited sources; the note body, Lean and challenge were not opened until this reconstruction had been written. Other auditors’ comparisons and seeded-test fixtures were not consulted.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| α : ℝ | source | Source growth constant; mathematical interpretation restricted to α>1 in the Statement. |
| β : ℝ | source | Source growth constant; mathematical interpretation restricted to β>0. |
| α>1 (prose domain) | standing | Growth-assumption range supplied by the paper theorems. |
| β>0 (prose domain) | standing | Positive density-growth exponent. |
| m : Field d | source | Density representative. |
| density_memLp | source | m∈L^(β+1)(Q). |
| density_nonneg | source | m≥0 for cube-almost every x. |
| sobolev_gradient | source | HasSobolevGradient at γ̄=α(β+1)/β. |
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

The exact body is `Spec/Definitions.lean:233–236`, and `.mk` introduces exactly `density_memLp`, `density_nonneg`, `sobolev_gradient`. The latter's three fields and the weak-test closure are all inventoried above. No Hamiltonian, energy identity, normalization or assumed PDE is hidden in the bundle.

Source → note: the paper's three main theorem conclusions have m∈L^β̄, u∈W¹,γ̄ and m≥0. Specifying the weak gradient as an additional input is equivalent to giving that Sobolev condition with its gradient witness; it does not assert existence by itself. Note → Lean: `ENNReal.ofReal` is applied to β+1 and α(β+1)/β, and nonnegativity is almost everywhere on the half-open cube, not everywhere on the ambient coordinate space.

- Body: PASS, exact conjunction of the source regularity and density sign.
- Carrier/type: PASS in the stated α>1,β>0 regime; both converted exponents are finite and >1. The note expressly describes arbitrary-real parameters outside that range as a non-Sobolev total extension.
- Representatives: PASS, all fields depend only on cube a.e. classes. Global pointwise periodicity and pointwise positivity are not added.
- Characterization: PASS. Independently, on this unit-volume cube L^p⊆L¹ for p≥1. The periodic weak-test identities then have integrable terms. To recover torus Sobolev regularity, periodize u and Du and periodize any compactly supported Euclidean test by its finite lattice sum over Q; the resulting identities are precisely the distributional gradient relations. Conversely a torus Sobolev function restricts to a triple satisfying the fields. Finite-dimensional componentwise Lᵖ equals vector Lᵖ. This is the proof of equivalence for the recorded cube representation, not an appeal to other audits.
- Arbitrary choice/junk: PASS on the stated domain. No quotient representative is chosen inside the predicate. β>0 prevents division-by-zero exponents; both exponents >1 prevent the nonintegrable-function weak-derivative pathology. Arbitrary α,β do not enjoy that guarantee, and this is already visible in the Statement.

For α=2,β=1,m=1,u=0,Du=0 all fields hold. Negative constant m fails density_nonneg. A cube-affine u with nonmatching opposite-face values fails periodic integration by parts. There is intentionally no mass-one clause: regularity alone does not imply it. No claim is made that these fields alone make every nonlinear MFG test integrand integrable; Hamiltonian and potential hypotheses are still needed for that distinct result. No compactness, L∞ duality or density theorem is smuggled into this definition.

Verdict: PASS

## Mechanical checks

`mfg.py coherence` emitted no warning for this statement, including no argument-free `Prop` in its closure. It reported stale generated book editions and unrelated task warnings. Those files were not changed. This is a fidelity audit from source and declarations, not a new build or audit record.
