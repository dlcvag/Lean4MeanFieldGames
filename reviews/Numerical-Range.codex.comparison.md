# Fidelity comparison: Numerical-Range

Auditor: codex. Date: 2026-11-30.

## Source premises reconstructed before reading the note body or Lean

Brezis §11.4 p.367: complex Hilbert space H, bounded linear T:H→H, W(T)={(Tu,u): ||u||=1}. The scalar-product convention on p.364 is linear in the first slot. Thus in Lean's conjugate-linear-first convention this must be ⟨u,Tu⟩. No closure or convex hull occurs in the definition. Completeness is unnecessary for defining this set; the same formula in an inner product space is meaningful and includes the Hilbert-space case. In the zero space the unit sphere and numerical range are empty.

Front matter was read to locate the cited sources; the note body, Lean and challenge were not opened until this reconstruction had been written. Other auditors’ comparisons and seeded-test fixtures were not consulted.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| H : Type* | typing | Carrier for the complex inner product space. |
| NormedAddCommGroup H | standing | Normed additive structure of the source Hilbert space. |
| InnerProductSpace ℂ H | ruled | plan.md section 14 permits the inner-product setting without completeness; proof sketch below. |
| T : H →L[ℂ] H | source | Bounded/continuous complex-linear operator. |
| z : ℂ | typing | Set-membership variable. |
| u : H | source | Existential unit vector producing z. |
| ‖u‖ = 1 | source | Unit sphere, not unit ball. |
| ⟪u,T u⟫ = z | source | Source scalar-product value after changing slot convention. |

## Comparison and checks

Source → note: the scalar-product convention is checked against Brezis p.364, not inferred from notation. Brezis is linear in the first slot, so `(Tu,u)` on p.367 is exactly Lean's conjugate-linear-first `⟪u,Tu⟫`. Note → Lean: `AnalysisBase/Spec/FunctionalAnalysis/NumericalRange.lean:30` uses the existential unit vector and equality, without a closure or convex hull.

- Body: PASS, the set of unit-vector values is exact.
- Carrier/type: PASS. Section 14 generalization proof: forming this set uses only an inner product and a continuous linear map, no limits or completeness. Restricting the definition to a Hilbert space recovers Brezis verbatim. Its identified use is the library's numerical-range convexity theorem.
- Representatives: PASS, all data are actual vectors/operators; changing a syntactic representative of the same vector does not change inner product or norm. No quotient choice is made.
- Characterization: PASS, both directions of membership are the displayed existential; it is neither the spectral set nor its closure.
- Arbitrary choice/junk: PASS, an existential set definition chooses no vector. In the zero space the unit sphere is empty, correctly giving the empty range.

Test the sign with H=ℂ and T=i·id: the definition gives {i}, agreeing with Brezis, not {−i}. There is no hidden finite-dimension assumption. The spectrum motivation needs the usual Banach/Hilbert hypotheses when used as a theorem; this definition asserts no spectral theorem by itself.

Verdict: PASS

## Mechanical and scope checks

`python3 tools/mfg.py coherence` printed no warning for this statement, including no argument-free `Prop` warning. It exited 1 because the two generated book editions are stale; its other warnings concern unrelated tasks. No build or audit-record command was run. No assertion of new kernel checking is made. The compact-support/density, L∞ duality, target-space and L¹ weak-compactness traps do not introduce a hidden premise here; any relevant special case is discussed above.
