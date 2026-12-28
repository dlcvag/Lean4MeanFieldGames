# Fidelity comparison: Scalar-Conservation-Law-Entropy-Condition

Auditor: codex. Source-premise reconstruction recorded before opening the target Lean or challenge. Only source locators/front matter were consulted to locate these passages; no other auditor comparison was read.

## Source premises and quantifiers (first pass)

Evans, literature/books/foundations/Evans2010.pdf, §3.4: real scalar conservation law u_t+(F(u))_x=0 on R×(0,infinity), initial datum g on R at t=0. The test identity (4), p.136, is ∫_0^∞∫_R [u v_t+F(u)v_x] dx dt + ∫_R g(x)v(x,0) dx=0 for every smooth compactly supported test function on the CLOSED half-plane. The solution is in L∞, hence measurable and essentially bounded; integrals have their usual Lebesgue meaning, and the initial condition is weak, not pointwise evaluation of u at t=0. Functions differing on null sets represent the same weak solution. Definition after (36), p.148: one global real constant C exists such that u(x+z,t)−u(x,t)≤C z/t for every x∈R,t>0,z>0. It is a condition on a chosen pointwise representative; unlike the weak identity, it is not invariant under arbitrary null-set changes. Requiring C≥0 is harmless since C can be increased. F is uniformly convex in the surrounding solution theory, but the inequality itself has no flux parameter.

## Comparison and verdict

Verdict: PASS — The existential constant, its uniform scope, and the positive-time/positive-increment inequality match Evans equation (36).

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Source correspondence / justification |
|---|---|---|
| u : ℝ → ℝ → ℝ | source | Chosen real-valued representative on space-time. |
| C : ℝ in ∃ | source | One global entropy constant, chosen before x,t,z. |
| 0≤C | ruled | plan.md section 14: equivalent normalization; replace any valid C by max(C,0), as proved below. |
| x : ℝ | source | Every spatial location. |
| t : ℝ | source | Every time tested. |
| z : ℝ | source | Every forward spatial increment. |
| 0<t | source | Positive time in (36). |
| 0<z | source | Positive spatial increment in (36). |

## Source against note; note against Lean

The actual body in Spec/Hyperbolic/ConservationLaw.lean is ∃C≥0, ∀x t z, t>0→z>0→u(x+z,t)−u(x,t)≤(C/t)z. This matches the Statement, including the universal dependence of C. It formalizes equation (36), not the distinct weaker estimate C(1+1/t)z appearing in equation (37)(ii). The Fidelity section correctly says only that (36) implies that weaker estimate.

Independent equivalence of the normalization: if a real C works, replace it by max(C,0). Since z/t>0, the right side increases, so all inequalities still hold. Conversely any nonnegative C is of course a real C. This uses section 14 only for a harmless readable equivalence, not to add regularity or a hidden solution assumption.

## Separate definition verdicts

- Body: PASS. It is the exact one-sided jump estimate, with ≤ rather than a strict inequality.
- Carrier/type: PASS. A predicate on actual functions, with no need to supply a flux parameter, differentiability or integrability just to state the estimate.
- Independence of representatives: PASS for its stated carrier, which is not an a.e. quotient. It is deliberately a pointwise condition, as (36) is. It is NOT invariant under arbitrary null-set modifications: changing zero to value one at (0,1) breaks the inequality by testing x=−z,t=1 and z→0+. It must not be silently descended to L∞ classes; the note makes no such descent.
- Characterization: PASS. It asks for exactly one uniform bound; it does not allow C to depend on x,t,z and does not claim to be the whole definition of an entropy solution.
- Arbitrary choice: PASS. No value is chosen by the definition. C is an existential bound, not an unevaluated inverse or default.

Nonvacuity: constant functions and spatially nonincreasing bounded profiles satisfy it with C=0; for rarefactions, a positive global C is allowed. All divisions are guarded by t>0. There are no derivatives or integrals. The condition is readable, and the dependency of the constant is exactly the source's. No project structures, no fixed zero-argument Prop and no other known trap occurs.

## Mechanical warnings and audit boundary

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because `docs/ledger.csv` is out of date. It printed unrelated proved/open-task warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, plus the aggregate notice that 388 upstream declarations have no note. It printed no warning for this target and no zero-argument Prop warning in this run. The source-level definition closure was independently inspected above; absence of a warning is not being substituted for that inspection, especially where exported formal status is stale.

This is a fidelity audit, not a fresh build or a new proof-check receipt. No build, audit/approve/review command, source edit, ledger rewrite, or git mutation was performed. No other auditor comparison or seeded-test answer was read. Only the requested comparison files were edited; the audit recorder owns version fingerprints and recording.
