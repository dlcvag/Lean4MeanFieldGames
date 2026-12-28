# Fidelity comparison: Superlinear-Growth

Auditor: codex. Date: 2026-11-30.

## Source premises reconstructed before reading the note body or Lean

Evans §3.3.2 p.120, (12): for L:Rⁿ→R, superlinear growth means L(q)/|q|→+∞ as |q|→∞. Equivalently, for every real M there exists R>0 such that every q with |q|≥R satisfies M|q|≤L(q). The radius may depend on M and L, never on q. Convexity is a separate condition (11), not part of growth. Values on bounded sets, including q=0, have no role.

Front matter was read to locate the cited sources; the note body, Lean and challenge were not opened until this reconstruction had been written. Other auditors’ comparisons and seeded-test fixtures were not consulted.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| n : ℕ | standing | Finite Euclidean dimension; the note explicitly includes n=0. |
| L : ℝⁿ → ℝ | source | Real-valued Lagrangian/function. |
| q : ℝⁿ in the limit | source | Unbounded-norm argument of L. |
| M : ℝ in the unfolded target filter | source | Every lower growth threshold. |
| R : ℝ in the unfolded source filter | source | There exists a radius depending on M and L. |
| ‖q‖ ≥ R | source | The eventual tail condition, uniformly for all such q. |

## Comparison and checks

Source → note: Evans (12) states this for L; (19), cited by the note, states the corresponding condition on H. Both are the same growth notion, separately from convexity. Note → Lean: `PDEBase/Spec/HamiltonJacobi/HopfLax.lean:40` is `Tendsto (fun q => L q / ‖q‖) (comap norm atTop) atTop`. Unfolding gives ∀M ∃R ∀q, R≤‖q‖ → M≤L(q)/‖q‖. The direction of comap and order filters is correct.

- Body: PASS, the intended uniform radial limit.
- Carrier/type: PASS, real functions on Euclidean space; no convexity or differentiability is built into growth.
- Representatives: PASS for pointwise functions. It is intentionally not a property of a.e. equivalence classes: changing values along an unbounded null sequence can destroy uniform growth.
- Characterization: PASS, increase R to max(R,1) to obtain the equivalent M‖q‖≤L(q) form. Conversely divide by a positive norm on that tail.
- Arbitrary choice/junk: PASS, the quotient at q=0 is never sampled eventually in positive dimension. No choice-dependent number is returned.

L(q)=‖q‖² passes; L≡0 fails in positive dimension with M=1. For n=0, the source filter is bottom and every function passes, as the Statement and Fidelity explicitly disclose. This is the mathematically empty infinity limit on a bounded one-point domain, not a hidden existential witness. The radius may depend on L and M, never on q. Superlinearity alone does not guarantee attainment without a lower-semicontinuity condition; the linked Hopf–Lax application additionally assumes convexity.

Verdict: PASS

## Mechanical and scope checks

`python3 tools/mfg.py coherence` printed no warning for this statement, including no argument-free `Prop` warning. It exited 1 because the two generated book editions are stale; its other warnings concern unrelated tasks. No build or audit-record command was run. No assertion of new kernel checking is made. The compact-support/density, L∞ duality, target-space and L¹ weak-compactness traps do not introduce a hidden premise here; any relevant special case is discussed above.
