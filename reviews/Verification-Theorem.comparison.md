# Fidelity comparison: Verification-Theorem

Auditor: codex (OpenAI). Date: 2026-11-29.

## Source premises and quantifiers

GPV §1.1.1, printed pp. 10–11, Theorem 1.1, checked in literature/books/GomesPimentelVoskanyan2016.pdf. For T>0 and an initial time t₀, u∈C¹(R^d×[t₀,T]) solves −u_t+H(x,D_xu,t)=0 with u(x,T)=u_T(x). L is uniformly convex in velocity, H=sup_v(−p·v−L), and u_T is bounded continuous. Controls range over L∞([t,T],R^d); trajectories satisfy x′=v, x(t)=x₀. Given a feedback trajectory and control v*(s)=−D_pH(x*(s),D_xu(x*(s),s),s), x*′=v*, conclude this control is optimal and u(x₀,t) is the value (infimum over all admissible controls). Equality with its cost and a lower bound for every other cost are both essential. Existence of a feedback trajectory is conditional, not supplied by the theorem.

This source reconstruction was written before opening the implementation or challenge. Citation-discovery searches had exposed excerpts of note prose; the mathematical reconstruction above is based on the source passages themselves. No other comparison or seeded fixture was read.

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d | standing | Finite Euclidean state dimension; d=0 is the scalar-time case. |
| L | source | Running cost. |
| H | source | Hamiltonian. |
| uT | source | Terminal cost. |
| u | source | Candidate classical value/subvalue function. |
| t₀ | source | Initial time of the solution cylinder. |
| T | source | Terminal horizon. |
| ht₀T | standing | Positive-length time cylinder, after a time translation. |
| hL_cont | ruled | plan.md section 7, owner's decision of 22 November 2026 on, Restricted statements and project lemmas: explicitly stated continuous-running-cost classical restriction in Statement and Fidelity. |
| q in hL_cont | typing | Tuple encoding of joint continuity. |
| hH_le | source | Pointwise Fenchel upper bound (1.7). |
| x in hH_le | source | Every state. |
| p in hH_le | source | Every momentum, not only the solution gradient. |
| v in hH_le | source | Every velocity. |
| s in hH_le | source | Every time. |
| s∈[t₀,T] in hH_le | source | Cylinder time domain. |
| hu_reg | source | Joint C¹ regularity on the closed cylinder. |
| x₀ | source | Arbitrary initial state. |
| t | source | Arbitrary start time. |
| ht | source | Start time belongs to [t₀,T]. |
| hH_att | source | Attainment asserted just after source (1.7). |
| x in hH_att | source | Every state. |
| p in hH_att | source | Every momentum. |
| s in hH_att | source | Every time. |
| s∈[t₀,T] in hH_att | source | Lifespan. |
| v witness in hH_att | source | A maximizer, allowed to depend on x,p,s. |
| hH_diff | standing | Momentum differentiability underlying source (1.8) and feedback law. |
| x in hH_diff | source | Every state. |
| p in hH_diff | source | Every momentum. |
| s in hH_diff | source | Every time in the cylinder. |
| s∈[t₀,T] in hH_diff | source | Every time in the cylinder. |
| hu_hj | source | Exact backward HJ equation. |
| x in hu_hj | source | Every state. |
| s in hu_hj | source | Every cylinder time. |
| s∈[t₀,T] in hu_hj | source | Every cylinder time. |
| hu_term | source | Terminal equality. |
| x in hu_term | source | Every terminal state. |
| xStar | source | Supplied feedback trajectory. |
| vStar | source | Supplied feedback control. |
| hxStar_init | source | Initial state. |
| hvStar_cont | ruled | plan.md section 7, owner's decision of 22 November 2026 on restricted statements: the Statement and Fidelity specify the continuous-control class. |
| hxStar_ode | ruled | plan.md section 7, owner's decision of 22 November 2026 on restricted statements: pointwise C¹ dynamics explicitly stated. |
| hvStar_fb | source | Feedback law (1.12), with negative momentum gradient. |
| s in hxStar_ode | source | Every time in feedback dynamics. |
| s∈[t,T] in hxStar_ode | source | Every time in feedback dynamics. |
| s in hvStar_fb | source | Every time in feedback identity. |
| s∈[t,T] in hvStar_fb | source | Every time in feedback identity. |
| x in competitor quantifier and cost sets | source | Every competing trajectory. |
| v in competitor quantifier and cost sets | source | Every competing control. |
| x t = x₀, in competitor clauses | source | Admissible initial state. |
| ContinuousOn v, in competitor clauses | ruled | plan.md section 7, owner's decision of 22 November 2026 on restricted statements: same explicitly documented continuous-control restriction. |
| HasDerivWithinAt x (v s), in competitor clauses | ruled | plan.md section 7, owner's decision of 22 November 2026 on restricted statements: same explicitly documented pointwise dynamics. |
| s in competitor dynamics | source | Every admissible time. |
| s∈[t,T] in competitor dynamics | source | Every admissible time. |
| J in both cost-set comprehensions | typing | Real cost being characterized, not an arbitrary optimizer. |
| J=integral+terminal cost | source | Definition of Bolza cost (1.6). |
| s in cost integrals | typing | Bound time variable. |

## Comparison and adversarial checks

The implementation at Control/Verification.lean:273 and challenge :75 agree through all four conclusion conjuncts. The note describes that same cost set, including initial condition, continuous control, and pointwise within-derivative ODE; it does not silently replace this set with the source L∞ cost set. This restriction is stated in Statement and Fidelity and is permitted by plan.md §7. It does not count as a formalization of the full measurable-control version. The assumptions do not construct a feedback solution: xStar,vStar are supplied, just as in the source conditional theorem.

The source Legendre relation is represented by its universal upper bound and attainment, rather than a possibly junk supremum. With momentum differentiability these imply that every attaining velocity is −∇pH: the function q↦H(x,q,s)+⟨q,v⟩+L(x,v,s) has minimum zero at the supplied p, so its gradient vanishes there. Thus the feedback velocity actually attains the Legendre maximum and the chain rule gives d/ds u(xStar(s),s)=−L(xStar(s),vStar(s),s). Integration and terminal equality prove the first conjunct. Applying the subsolution argument to every continuous-control competitor proves the second; the feedback pair witnesses membership for IsLeast and the universal lower bound gives its second component. This proves the final sInf identity without any empty-set or unbounded-below convention. This is the actual optimality/value conclusion, not just a one-sided bound.

Definition checks: the cost sets are explicit comprehensions with no project-defined bundles. IsLeast means membership and a lower bound, and sInf is only used together with that real minimum. The gradient is the Euclidean Riesz representative; hH_diff and hu_reg make both feedback gradients real derivatives. hu_reg plus t₀<T gives unique one-sided endpoint time derivatives. All running costs are continuous compositions on compact intervals and thus genuinely integrable. No spatial growth assumption is required for these finite continuous trajectories. t=T gives a zero running cost and terminal equality, even though the singleton ODE predicate is vacuous.

Witness dependence: the maximizer in hH_att may depend on x,p,s, but differentiability forces its velocity; no uniform optimizer is asserted. The selected feedback pair can depend on all the data, x₀,t. The minimum value is fixed as u(x₀,t), independent of the competitor; no uniform bound or feedback existence is claimed. Quadratic L=‖v‖²/2, H=‖p‖²/2, u=uT=0, xStar≡x₀ and vStar=0 give a nonvacuous instance in every dimension, including d=0. The regularity assumptions and scope are readable in ordinary control-theoretic language.

Verdict: PASS — the restricted continuous-control value theorem states both attainment and the universal lower bound, so the infimum is genuine.

Mechanical check: `python3 tools/mfg.py coherence` completed with 989 notes and 0 problems. Its five task-status warnings concern other notes; the aggregate notice of 388 undocumented upstream declarations is not a specific warning about this statement. No nullary-Prop warning was reported here. No build, audit-record command, or git write was performed.

Known traps: neither scalar L∞ duality nor L¹ weak sequential compactness is asserted. There is no compact-support/restricted-measure density claim. Euclidean target structure, integrability, endpoint derivatives and any infimum are checked above.
