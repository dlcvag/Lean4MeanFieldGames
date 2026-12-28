# Fidelity comparison: Hilbert-Schmidt-Compact

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Source read: Brezis 2011, Comment 2 and Theorem 6.12, printed p. 169 (PDF p. 184), with measure-space conventions p. 89 (PDF p. 104). A real sigma-finite measure space is the standing Lp setting. For K∈L2(Ω×Ω), the map u↦∫K(x,y)u(y)dy is Hilbert–Schmidt and therefore compact; conversely every Hilbert–Schmidt operator has a unique L2 kernel. The comment defines the HS condition using one Hilbert basis of a separable Hilbert space and says it is basis independent. Any stronger all-bases/nonseparable assertion must be justified; a forward-only statement must disclose the omitted converse.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Ω | typing | Underlying measure-space carrier. |
| MeasurableSpace Ω | standing | Brezis Chapter 4, p. 89. |
| μ | standing | General measure in the same convention. |
| SigmaFinite μ | standing | Explicit convention on p. 89. |
| K | source | Kernel and integral operator of Theorem 6.12. |
| hK | source | Kernel and integral operator of Theorem 6.12. |
| T | source | Kernel and integral operator of Theorem 6.12. |
| u | source | Kernel and integral operator of Theorem 6.12. |
| x in AE identity | source | Kernel and integral operator of Theorem 6.12. |
| w | ruled | Plan.md section 14: arbitrary-basis/nonseparable extension; proof below. |
| b | ruled | Plan.md section 14: arbitrary-basis/nonseparable extension; proof below. |
| i | ruled | Plan.md section 14: arbitrary-basis/nonseparable extension; proof below. |
| y in the kernel formula | source | Integration over the second variable of K. |

## Comparison and checks

Verdict: PASS

The note, production declaration and independent challenge agree. No project-defined structure or opaque predicate enters the statement. Coherence printed no warning or failure for this note. The note expressly states that only the forward part of 6.12 is covered and does not claim the converse or uniqueness. The witnesses have the correct order: one T for K, valid for every u and every basis. Fubini gives L2 rows almost everywhere and Cauchy–Schwarz makes each row product integrable. Squaring and integrating gives ||T||≤||K||2. Approximation of K in product L2 by finite sums of rectangle kernels gives finite-rank operator approximations and compactness. For every finite orthonormal family, Bessel applied to the rows followed by integration bounds ∑||Tb_i||² by ||K||²; bounded nonnegative finite sums give Summable for an arbitrary basis index set, including nonseparable L2. This supplies the independent section 14 proof for the disclosed generalization. The construction is AE-invariant in both K and u. K=0 and the rank-one K=1 on a probability space establish satisfiability. The operator norm bound is exactly one, independent of u and the chosen basis; no hidden dimension constant appears.
