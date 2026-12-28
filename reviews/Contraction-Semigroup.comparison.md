# Fidelity comparison: Contraction-Semigroup

Auditor: codex. Date: 2026-11-28.

## Source premises recorded before note body and Lean

Source: literature/books/foundations/Evans2010.pdf, section 7.4.1(a), printed pp. 434–435, equations (4)–(7). X is a real Banach space. S(t) is a bounded linear operator for every t>=0, S(0)=identity, S(t+s)=S(t)S(s), and every orbit is continuous on [0,infinity). In addition, for every t>=0 the operator norm is at most one, equivalently norm(S(t)x)<=norm(x) for every x. Equality at t=0 is allowed. No strict contraction, compactness or differentiability is assumed.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason / scope |
|---|---|---|
| X : Type* | ruled | plan.md section 14 functional analysis: normed rather than Banach space; proof sketch below. |
| [NormedAddCommGroup X] | typing | Normed additive structure. |
| [NormedSpace ℝ X] | standing | Real scalars as in Evans. |
| S : ℝ → X →L[ℝ] X | typing | A total-time representation of the source family on nonnegative times. |
| map_zero : S 0 = id | source | Equation (4). |
| map_add | source | Equation (5), equality of bounded linear maps. |
| t : ℝ in map_add | source | First nonnegative time. |
| s : ℝ in map_add | source | Second nonnegative time. |
| 0 ≤ t in map_add | source | Time restriction. |
| 0 ≤ s in map_add | source | Time restriction. |
| strong_continuous | source | Equation (6), continuity on the entire closed half-line. |
| u : X in strong_continuous | source | Every initial vector, not one vector or operator-norm continuity. |
| t : ℝ in the orbit map | source | Variable of continuity on [0,∞). |
| toIsC0Semigroup : IsC0Semigroup S | source | Inherited bundle: all three fields and their binders are expanded above. |
| norm_le_one | source | Equation (7): operator norm <= 1. |
| t : ℝ in norm_le_one | source | Every time. |
| 0 ≤ t in norm_le_one | source | Bound is required on the closed nonnegative half-line. |
| IsContractionSemigroup.mk fields | typing | The inherited bundle and norm_le_one, with no further constraints. |

## Comparison and checks

Source → note → Lean: `lean/AnalysisBase/Spec/TimeSpaces/Semigroup.lean` packages exactly the listed identities and strong continuity; constructor arguments are the same displayed fields. The source formula on printed p. 435 was visually checked: time is nonnegative, including zero, and the contraction inequality is non-strict. Equality of bounded linear maps is equivalent to the source's equality on every vector. The commuted product need not be a separate field: interchange s and t and use addition commutativity.

Definition verdicts: body PASS; carrier PASS with the disclosed normed-space generalization; representative independence PASS; characterization PASS; arbitrary-choice check PASS. Two total-time families agreeing for t>=0 satisfy the predicate together regardless of their negative-time values. No orbit value is chosen by the definition; proof fields add no mathematical data.

Generalization proof sketch under plan.md section 14: the three semigroup clauses use only bounded linear maps, composition and continuity, all defined on a normed space without completeness. Restricting a semigroup on a Banach space to an invariant normed subspace preserves all three clauses. Conversely, for a Banach carrier the displayed clauses are literally Evans's. Thus the generalized predicate is meaningful, with identified use for the project's normed-space operator interface; no completeness-dependent generation theorem is claimed here. S(t)=identity witnesses the predicate even on an incomplete space such as finitely supported sequences with the l2 norm.

No integral, derivative or inverse appears in this predicate. Strong continuity includes continuity from the right at zero; there is no hidden continuity at negative times. This is a definition, not a weakened Hille–Yosida theorem. The compact-support, scalar-duality, target-completeness and L1 weak compactness traps impose no additional hypothesis on this definition.

For the additional clause, norm(S(t))<=1 is equivalent to norm(S(t)x)<=norm(x) for all x by the operator-norm characterization, without completeness. The identity semigroup has norm one on a nonzero space, showing why the inequality must not be strict; on the zero space its norm is zero. No interval endpoint is omitted. Uniform boundedness by one is an actual field here, not an inference from pointwise continuity on an incomplete carrier.

## Mechanical warnings and scope

Ran `python3 tools/mfg.py coherence` without `--write`: no warning for this note or its named declarations, including no no-argument `Prop` warning. The command reported two unrelated stale built book editions, five unrelated open-task warnings and an aggregate upstream-note backlog. This is a source/statement audit, not a fresh build or proof receipt. No challenge was assigned. No other auditor's comparison or audit fixture was read.

Verdict: PASS — the inherited semigroup axioms and non-strict operator-norm bound agree with Evans.
