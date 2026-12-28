# Fidelity comparison: Lipschitz-Weak-Gradient

Auditor: codex. Sources and premises recorded before opening the Lean declaration or challenge; no other comparison consulted.

## Source reconstruction (premises first)

Evans–Gariepy (2015), literature/books/foundations/EvansGariepy2015.pdf, Theorem 3.2 (p.104) and Theorem 4.5 with its proof (pp.155–156). Fix a Euclidean dimension n and a real-valued function u on Rⁿ. For every finite Lipschitz bound L≥0, if |u(x)−u(y)|≤L|x−y| for all x,y, then u is differentiable almost everywhere; its derivative has operator norm ≤L and its Euclidean gradient has norm ≤L there. The weak partial derivatives are obtained by difference quotients and integration against compactly supported C¹ tests. Thus u and its weak gradient are locally integrable, with no global L¹ or global boundedness assumption on u. All test functions and coordinate indices are universally quantified. Classical derivatives are identified with weak ones only almost everywhere.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : ℕ | standing | Finite Euclidean dimension; zero dimension is harmless. |
| L : ℝ≥0 | source | Finite nonnegative Lipschitz bound. |
| u : EuclideanSpace ℝ (Fin n) → ℝ | source | Real-valued function on the whole Euclidean space. |
| hu : LipschitzWith L u | source | The stated global Lipschitz inequality. |
| x in the a.e. differentiability conclusion | source | Lebesgue-a.e. point. |
| x in local-integrability and norm-bound conclusions | source | Points of Rⁿ with Euclidean gradient. |
| i : Fin n | source | Each coordinate direction. |
| φ : Rⁿ → ℝ | source | Arbitrary test function. |
| ContDiff ℝ 1 φ | source | C¹ regularity. |
| HasCompactSupport φ | source | Compact support in Rⁿ. |
| x in both integrals | typing | Bound integration variable. |

No project-defined structure or predicate is used. `NNReal` carries the nonnegative real bound, and `WithLp.toLp 2` equips the gradient coordinates with their Euclidean norm.

## Source → note → Lean

Read the actual declaration at `lean/AnalysisBase/Sobolev/LipschitzWeak.lean:76` and challenge line 27. Their signatures agree, and each of the note's four clauses is present. In particular the norm bound concerns the whole Euclidean gradient, not a separate coordinate bound or a supremum norm; there is no spurious factor depending on n.

The secondary citation was also checked in the local Evans2010 PDF (Unicode-normalized extraction): §5.8.2 Theorem 4, printed p.294, is phrased on a bounded smooth domain, and the following local remark is on p.295. The standalone whole-space assertion here is supported directly by Evans–Gariepy Theorems 3.2 and 4.5, without importing the bounded-domain assumptions of Evans's different formulation. Evans §5.8.3, Theorems 5–6, pp.295–296 explicitly identifies the classical and weak derivatives a.e. The theorem does not claim u∈W^{1,∞}(Rⁿ) globally: affine u is an essential test case.

Proof sketch independent of the Lean proof: Lipschitz continuity gives local integrability. Rademacher yields differentiability a.e.; the derivative norm is ≤L, hence the Riesz gradient norm is ≤L. Absolute continuity along coordinate lines and Fubini give integration by parts against C¹ compactly supported tests. On a compact neighborhood of their support both u and the gradient are integrable, and the test function and its first derivatives are bounded. Thus both products are genuinely integrable.

The explicit first conjunct blocks abuse of `fderiv`'s zero value at nondifferentiability points. `ContDiff ℝ 1 φ` makes the test derivative genuine everywhere. At the exceptional null set, choosing zero derivatives does not alter the weak identity. Global compact support suffices because the ambient domain is all Rⁿ; the missing-domain-support trap does not arise. Constants u witness L=0; u(x)=a·x+b witnesses the sharp bound L=‖a‖, including unbounded u. For n=0 the gradient is the unique zero vector and coordinate tests have empty index set, consistently with zero-dimensional calculus.

There is no new constant or chosen gradient witness: the asserted gradient is the explicitly defined a.e. classical one and the bound is the input L. The scalar codomain and Euclidean domain settle the vector-target issue. No duality or L¹ weak compactness claim appears. This is the intended forward regularity theorem rather than a weak substitute.

Verdict: PASS — all four mathematical conclusions are faithfully stated, with genuine derivatives and integrable weak pairings.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this target or an argument-free project `Prop` in its statement closure. Its two failures were the pre-existing generated book and ledger being out of date; five open-task warnings concerned other notes. No audit/approval command or writing Git command was run. This is a fidelity review of the source, current Lean text and challenge where present, not a new kernel replay. No other system's comparison was read.
