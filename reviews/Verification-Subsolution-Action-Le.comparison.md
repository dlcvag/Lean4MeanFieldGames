# Fidelity comparison: Verification-Subsolution-Action-Le

Auditor: codex (OpenAI). Date: 2026-11-29.

## Source premises and quantifiers

GPV §1.1.1, printed pp. 10–11, equations (1.4)–(1.14), checked in literature/books/GomesPimentelVoskanyan2016.pdf. T>0, x∈R^d, controls v∈L∞([t,T],R^d), trajectory x′=v, x(t)=x₀. L is uniformly convex in v, H(x,p,s)=sup_v{−p·v−L(x,v,s)}, terminal cost u_T is bounded continuous. Given a classical C¹ solution u of −u_t+H(x,D_xu,t)=0 with terminal equality, the chain rule and Fenchel inequality give u(x₀,t)≤∫ₜᵀL(x(s),v(s),s)ds+u_T(x(T)) for every admissible control. The lower-bound argument itself only needs the Fenchel inequality, the PDE subsolution inequality, and terminal inequality; no maximizer or momentum differentiability is used. The source asserts this inside its verification proof, not as a separately numbered theorem for subsolutions.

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
| hu_sub | ruled | plan.md section 14 concrete PDE setting: relax equality to the subsolution inequality; direct proof below. |
| x in hu_sub | source | Every state. |
| s in hu_sub | source | Every time. |
| s∈[t₀,T] in hu_sub | source | Closed lifespan. |
| hu_term | ruled | plan.md section 14 concrete PDE setting: terminal inequality suffices, by the proof below. |
| x in hu_term | source | Every terminal state. |
| x:ℝ→ℝᵈ | source | Competitor trajectory, with unused off-interval values. |
| v:ℝ→ℝᵈ | source | Competitor control. |
| hx_init | source | Trajectory starts at x₀. |
| hv_cont | ruled | plan.md section 7, owner's decision of 22 November 2026 on restricted statements: continuous controls, explicitly distinguished from source L∞ controls in Statement and Fidelity. |
| hx_ode | ruled | plan.md section 7, owner's decision of 22 November 2026 on restricted statements: pointwise C¹ trajectory in place of the source absolutely-continuous/a.e. dynamics. |
| s in hx_ode | source | Every trajectory time in the classical restriction. |
| s∈[t,T] in hx_ode | source | Admissible interval. |
| s in the cost integral | typing | Time integration variable. |

## Comparison and adversarial checks

Inspected Control/Verification.lean:214 and challenge :39. Their signatures coincide with the note, with x,t order distinguished from the time-first viscosity definitions. There is no project bundle, no unproved existence principle, and no assumption of the desired cost inequality. The pointwise Fenchel bound and −u_t+H≤0 imply −L≤D_xu·v+u_t. Integrate the derivative of s↦u(x(s),s) from t to T and apply u(x(T),T)≤uT(x(T)). This proves the asserted bound, including the correct sign of the terminal-value equation. It also proves the generalized subsolution version independently of the source's exact PDE equality (plan.md section 14, concrete PDE setting).

Source scope: the note expressly identifies continuous controls and pointwise differentiable trajectories, whereas GPV uses L∞ controls. This is an admissible restricted case under plan.md §7; it does not prove the inequality for every measurable essentially bounded control as a Lean theorem. The title/Statement and Fidelity identify the classical restriction. Joint continuity of L supplies the integration step explicitly, rather than relying on an informal smooth-data convention. Convexity, attainment and momentum differentiability are unnecessary for this lower-bound result and are not secretly assumed. The conclusion has no unknown constant and holds for every admissible trajectory, so it is not merely an existence claim about a favorable control.

Junk checks: hu_reg and t₀<T make spatial gradients and within-time derivatives genuine, including at t₀,T. hx_ode gives continuity of x; together with hv_cont and hL_cont this gives a continuous, hence integrable, running cost on [t,T]. The derivative of the composite is continuous there as well. If t=T, the trajectory derivative on the singleton is unconstrained, but its integral is genuinely zero and hx_init makes the conclusion exactly hu_term at x₀. Off-interval representatives never affect the integral, derivatives within the interval, or endpoints. There is no infimum in this theorem.

A fully valid nonvacuity example is L(x,v,s)=‖v‖²/2, H(x,p,s)=‖p‖²/2, u=uT=0, a constant trajectory and v=0, with t₀=0,T=1. Fenchel's inequality is the nonnegativity of ‖p+v‖²/2. The note's own proposed L=H=0 example is incorrect in positive dimension: p=−e₁,v=e₁ violates hH_le, since 1≤0 is false. This erroneous illustrative witness does not make the theorem vacuous; the quadratic witness above establishes satisfiability. It should be corrected in the note separately. No source or Lean file was edited.

Verdict: PASS — the explicitly restricted classical-control result is the source lower-bound argument with valid inequality relaxations.

Mechanical check: `python3 tools/mfg.py coherence` completed with 989 notes and 0 problems. Its five task-status warnings concern other notes; the aggregate notice of 388 undocumented upstream declarations is not a specific warning about this statement. No nullary-Prop warning was reported here. No build, audit-record command, or git write was performed.

Known traps: neither scalar L∞ duality nor L¹ weak sequential compactness is asserted. There is no compact-support/restricted-measure density claim. Euclidean target structure, integrability, endpoint derivatives and any infimum are checked above.
