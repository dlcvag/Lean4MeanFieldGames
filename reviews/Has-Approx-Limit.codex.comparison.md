# Fidelity comparison: Has-Approx-Limit

Auditor: codex. Date: 2026-11-30.

## Source premises reconstructed before reading the note body or Lean

Evans–Gariepy, Definition 1.27, §1.7.2 p.56: for f:Rⁿ→Rᵐ, x∈Rⁿ and l∈Rᵐ, l is an approximate limit iff for every ε>0 the density of {y:|f(y)−l|≥ε} in B(x,r) tends to zero as r decreases to zero through positive radii. Lebesgue measure and Euclidean balls are standing conventions. No continuity or integrability is assumed; this is a density condition. Changing f on a null set changes none of these ratios.

Front matter was read to locate the cited sources; the note body, Lean and challenge were not opened until this reconstruction had been written. Other auditors’ comparisons and seeded-test fixtures were not consulted.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| n : ℕ | standing | Euclidean source dimension, with its zero-dimensional convention discussed below. |
| m : ℕ | standing | Euclidean target dimension. |
| f : ℝⁿ → ℝᵐ | source | Arbitrary map in Definition 1.27; not assumed measurable. |
| x : ℝⁿ | source | Point of approximate convergence. |
| l : ℝᵐ | source | Candidate approximate limit. |
| ε : ℝ | source | Universally quantified tolerance. |
| 0 < ε | source | Positive tolerances only. |
| r : ℝ tending through r>0 | source | Positive-radius limit. |
| y in the bad set; ε ≤ ‖f y − l‖ | source | Threshold and ball membership exactly specify the numerator. |

## Comparison and checks

Source → note: Definition 1.27 has the same tolerance quantifier and non-strict bad-set inequality. The note explicitly describes closed balls and outer measure, so it does not silently require measurability of f. Open versus closed balls has no effect: their difference is a sphere of volume zero for positive radius in positive dimension. In dimension zero both balls contain the singleton for r>0.

Note → Lean: `AnalysisBase/Spec/Lp/Approximate.lean:33` uses `volume (closedBall x r ∩ {y | ε ≤ ‖f y-l‖}) / volume (closedBall x r)` in ENNReal, `𝓝[>] 0` as the radius filter and `𝓝 0` as target. It neither takes r→0 from the negative side nor divides by radius rather than ball volume.

- Body: PASS, exact density-zero predicate.
- Carrier/type: PASS, finite-dimensional Euclidean source/target and ENNReal density are appropriate.
- Representatives: PASS, replacing f on a Lebesgue null set changes no outer measure in a numerator; hence the property is a.e.-representative invariant, at every x.
- Characterization: PASS, finite positive ball volume makes ENNReal convergence the usual real-ratio convergence. No extra regularity assumption is hidden.
- Arbitrary choice/junk: PASS, for every r>0 the denominator is positive and finite, also in dimension zero (mass 1). Neither 0/0 nor ∞/∞ contributes to the limit.

For f≡l all ratios vanish; for f≡v≠l choose ε=‖v−l‖/2 and all ratios are 1. In dimension zero the definition reduces to l=f(x), rather than becoming vacuous. This is a definition, not an existence claim about all approximate limits.

Verdict: PASS

## Mechanical and scope checks

`python3 tools/mfg.py coherence` printed no warning for this statement, including no argument-free `Prop` warning. It exited 1 because the two generated book editions are stale; its other warnings concern unrelated tasks. No build or audit-record command was run. No assertion of new kernel checking is made. The compact-support/density, L∞ duality, target-space and L¹ weak-compactness traps do not introduce a hidden premise here; any relevant special case is discussed above.
