# Fidelity comparison: Ascoli-Arzela

Auditor: claude (Anthropic family), 2026-11-22.

## What changed since the earlier audit

The earlier audit passed the statement and recommended the label. The note now carries `restates_mathlib: "BoundedContinuousFunction.arzela_ascoli₂"`, so I checked the claim against the proof. It holds, with a remark on the name (below). The fidelity pass stands.

## Source premises, reconstructed before reading the Lean

Source read today: Brezis (2011), Theorem 4.25 (Ascoli-Arzelà) with equation (21), printed p. 111 (PDF 126, text layer; PDF = printed + 15). C(K) is the space of real-valued continuous functions on a compact metric space K with the sup norm. Assumptions: H a bounded subset of C(K) and uniformly equicontinuous: for every ε > 0 there is one δ > 0 such that d(x_1, x_2) < δ implies abs(f(x_1) - f(x_2)) < ε for all f in H. Conclusion: the closure of H in C(K) is compact. No proof is printed (references only). K may be empty and H may be empty.

## Statement and Lean

The Statement: K a compact metric space, H a subset of C(K, R), with M such that norm f ≤ M for all f in H, and (21); then the closure of H is compact. The Lean `isCompact_closure_of_bounded_equicontinuous`: `[MetricSpace K] [CompactSpace K] (H : Set C(K, ℝ)) (hbd : ∃ M, ∀ f ∈ H, ‖f‖ ≤ M) (heq : ∀ ε > 0, ∃ δ > 0, ∀ f ∈ H, ∀ x y, dist x y < δ → |f x - f y| < ε) : IsCompact (closure H)`. The sup norm and the topology of `C(K, ℝ)` for compact K agree (Mathlib's normed group structure); heq has the uniform quantifier order of (21).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| K with MetricSpace K | source | A metric space K. |
| CompactSpace K | source | K compact. |
| H : Set C(K, ℝ) | source | A subset of C(K), real valued. |
| hbd : some M bounds the norm of every f in H | source | H is a bounded subset of C(K); also true for the empty set. |
| heq : uniform equicontinuity (21) | source | Formula (21), with δ independent of f, x and y. |
| Conclusion: closure of H is compact | source | The book's conclusion, closure in the sup-norm topology. |

## The restates_mathlib claim

Opened: `lean/AnalysisBase/FunctionalAnalysis/AscoliArzela.lean` (the solution module named in the challenge json) and `Mathlib/Topology/ContinuousMap/Bounded/ArzelaAscoli.lean`. Mathlib's `arzela_ascoli` states: for a compact subset s of β, a set A of bounded continuous functions α →ᵇ β with all values in s and `Equicontinuous` (pointwise at each point, uniformly in A), the closure of A is compact; `arzela_ascoli₂` is the version with A closed. The note's theorem is this for β = R, transported along the isometry `C(K, ℝ) ≃ᵢ (K →ᵇ ℝ)`: the norm bound M gives values in the compact interval of radius M, and (21) gives `Equicontinuous` (uniform equicontinuity implies it; on compact K the two are equivalent). The proof applies `arzela_ascoli₂` to `closure H` after showing that bound and equicontinuity pass to the closure (`Equicontinuous.closure'`, `closure_minimal`), then pulls compactness back along the isometry. So the result is Mathlib's Arzelà-Ascoli theorem for real-valued functions on compact K restated in the book's form; the claim is accepted. The nearest Mathlib statement is `arzela_ascoli` (the closure version); the proof uses `arzela_ascoli₂` because it handles the closure itself. Either name is acceptable, and I suggest `arzela_ascoli` as the one a reader will look for. Not a failure.

## Traps

- Junk values: none. For empty K the space C(K, R) is a point; the statement is trivially true, as in the source (no non-emptiness assumed).
- Vacuity: satisfiable (a single function, a Lipschitz family) and falsifiable (the family x^n on [0, 1] is bounded and not equicontinuous, with non-compact closure).
- Topology: the closure is in the sup-norm topology, as in the source.
- Readability: the Statement defines everything; the Proof idea paragraph has a garbled sentence about the empty family with M < 0 that does not affect the Statement.

Verdict: PASS

Reasons: Source, note and Lean state the same theorem with the same hypotheses and topology, and the `restates_mathlib` claim is correct: the proof is Mathlib's Arzelà-Ascoli theorem for bounded continuous functions applied through the isometry with C(K, R).
