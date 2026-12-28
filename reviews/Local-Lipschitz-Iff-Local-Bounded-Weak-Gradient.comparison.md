# Fidelity comparison: Local-Lipschitz-Iff-Local-Bounded-Weak-Gradient

Auditor: codex. Sources and premises recorded before opening the Lean declaration or challenge; no other comparison consulted.

## Source reconstruction (premises first)

Evans–Gariepy (2015), literature/books/foundations/EvansGariepy2015.pdf, §4.2.3, Theorem 4.5, pp.155–156, under Chapter 4's open-domain convention. For any open U⊆Rⁿ and real function f, local Lipschitz continuity is equivalent to membership in W_loc^{1,∞}(U). Sobolev functions are identified almost everywhere; the converse must therefore assert a locally Lipschitz representative, not continuity of every representative. Local essential boundedness concerns f as well as its weak first derivatives on each relatively compact subset. Constants may depend on the subset and f. No connectedness, convexity, boundedness, smooth boundary, or global Lipschitz constant is required. The converse uses interior balls and mollification.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : ℕ | standing | Euclidean dimension. |
| U : Set Rⁿ | source | Domain. |
| hU : IsOpen U | standing | Open-domain convention in Chapter 4. |
| u : Rⁿ → ℝ | source | A representative; values outside U are irrelevant. |
| ∃ v : Rⁿ → ℝ | source | Locally Lipschitz representative. |
| LocallyLipschitzOn U v | source | Local Lipschitz regularity on U. |
| u =ᵐ[volume.restrict U] v | standing | Sobolev representatives are identified a.e. on the domain. |
| LocallyIntegrableOn u U volume | source | Local L¹ part of weak Sobolev regularity. |
| ∃ g : Rⁿ → Rⁿ | source | Weak gradient witness. |
| LocallyIntegrableOn g U volume | source | Weak derivatives are locally integrable. |
| K : Set Rⁿ | source | Every compact subdomain set. |
| K ⊆ U | source | Interior-domain localization. |
| IsCompact K | source | Compact localization. |
| ∃ L : ℝ≥0 | source | Local bound, allowed to depend on K and g. |
| ∀ᵐ x ∂volume.restrict K, ‖g x‖≤L | source | Essential boundedness on K. |
| i : Fin n | source | Every coordinate. |
| φ : Rⁿ → ℝ | source | Every test function. |
| ContDiff ℝ 1 φ | source | C¹ tests. |
| HasCompactSupport φ | source | Compact support. |
| tsupport φ ⊆ U | source | Support compactly contained in the open domain. |
| x in the two test integrals | typing | Bound integration variable. |

No project-defined bundles occur. The local regularity predicates are upstream Mathlib definitions, not hidden hypotheses on u or U.

## Source → note → Lean

The actual theorem at `lean/AnalysisBase/Sobolev/LipschitzWeak.lean:465` and challenge line 61 have identical signatures. The note prints the explicit local integrability/gradient formulation in that signature. It correctly asks for an a.e.-equal representative v, rather than claiming that an arbitrary representative is locally Lipschitz. For example, changing the zero function at one point in positive dimension leaves the right side true but destroys pointwise continuity of u; the existential v handles this.

Evans–Gariepy Theorem 4.5 is exactly the local equivalence. The secondary local citation was checked in literature/books/foundations/Evans2010.pdf, printed p.295, Remark following §5.8.2 Theorem 4. It does not impose boundary regularity or boundedness. The statement's apparent omission of local boundedness of u is legitimate, not a weaker target: locally integrable u with locally bounded weak gradient has a locally Lipschitz representative, hence u is locally essentially bounded. To see this without assuming the conclusion, mollify on a ball whose closure lies in U. The gradient bound on a slightly larger ball gives a uniform Lipschitz estimate; the L¹ bound fixes the additive constants through averages. A subsequence converges uniformly on smaller balls to v with v=u a.e. Overlap representatives coincide by continuity and equality a.e., so they patch. Compact subsets admit finite subcovers. Conversely, local Lipschitz representatives have the required gradients by the global theorem applied on slightly larger compact neighborhoods and a Lipschitz extension.

Both integrals are over all Rⁿ, but their integrands vanish outside `tsupport φ`, a compact subset of U. For C¹ tests the derivative support is contained in that topological support. Local integrability times bounded smooth factors therefore gives global integrability of both products, independent of arbitrary values of u and g outside U. Thus neither a zero Bochner-integral default nor `fderiv`'s zero fallback can satisfy the target spuriously. `tsupport φ ⊆ U` explicitly blocks the known compact-support trap.

Witness dependence is correct: v and g depend on u,U,n; each L is chosen after K, so it need not be uniform over U. The note makes no global bound claim. U=∅ is legitimately trivial; constants on any U and affine functions provide nonempty examples. At n=0 all functions on the singleton are locally Lipschitz, and the weak gradient has zero coordinates. The target is the full local equivalence, not just one implication. No assertion about (L∞)* or weak sequential compactness of L¹ occurs.

Verdict: PASS — the representative quantifier, local bounds and domain-supported tests preserve the full local Sobolev–Lipschitz equivalence.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this target or an argument-free project `Prop` in its statement closure. Its two failures were the pre-existing generated book and ledger being out of date; five open-task warnings concerned other notes. No audit/approval command or writing Git command was run. This is a fidelity review of the source, current Lean text and challenge where present, not a new kernel replay. No other system's comparison was read.
