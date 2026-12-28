# Fidelity comparison: Riemann-Problem-Rarefaction-Solution

Auditor: codex. Source-premise reconstruction recorded before opening the target Lean or challenge. Only source locators/front matter were consulted to locate these passages; no other auditor comparison was read.

## Source premises and quantifiers (first pass)

Evans, literature/books/foundations/Evans2010.pdf, §3.4: real scalar conservation law u_t+(F(u))_x=0 on R×(0,infinity), initial datum g on R at t=0. The test identity (4), p.136, is ∫_0^∞∫_R [u v_t+F(u)v_x] dx dt + ∫_R g(x)v(x,0) dx=0 for every smooth compactly supported test function on the CLOSED half-plane. The solution is in L∞, hence measurable and essentially bounded; integrals have their usual Lebesgue meaning, and the initial condition is weak, not pointwise evaluation of u at t=0. Functions differing on null sets represent the same weak solution. Theorem 4(ii), pp.154–155: for every C² uniformly convex F and u_l<u_r, (56) gives the unique entropy solution; it is continuous on R×(0,infinity). A convexity modulus θ>0 with F″≥θ gives Lip(G)≤1/θ and the bound u(x+z,t)−u(x,t)≤z/(θt) for every x,t>0,z>0 (x itself arbitrary real). The constants depend on F through θ, not on x,t,z. Uniqueness is a.e., as in Theorem 3.

## Comparison and verdict

Verdict: PASS — The full claimed four-part conclusion is faithful, with a genuine inverse and a uniform Oleinik constant; source uniqueness is explicitly left out.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Source correspondence / justification |
|---|---|---|
| F : ℝ → ℝ | source | Scalar flux. |
| hF : ContDiff ℝ 2 F | source | Evans explicitly says C² on printed p.153. |
| θ : ℝ | source | Any uniform convexity modulus. |
| hθ : 0<θ | source | Strictly positive modulus. |
| hF″ : ∀z, θ≤deriv (deriv F) z | source | Global uniform convexity. |
| z in hF″ | source | Every real state, not just a chosen solution value. |
| u_l : ℝ | source | Left state. |
| u_r : ℝ | source | Right state. |
| hu : u_l<u_r | source | Expansive ordering in Theorem 4(ii). |
| p in ContinuousOn | typing | Product coordinate (x,t) on the open upper half-plane. |
| x in the explicit estimate | source | Every spatial point. |
| t in the explicit estimate | source | Every time. |
| z in the explicit estimate | source | Every forward increment. |
| 0<t in the explicit estimate | source | Positive-time restriction. |
| 0<z in the explicit estimate | source | Positive increment restriction. |
| IsIntegralSolution.F | source | Scalar flux. |
| IsIntegralSolution.g | source | Initial datum. |
| IsIntegralSolution.u | source | Candidate solution. |
| IsIntegralSolution.MemLp … ⊤ | source | Measurable and essentially bounded on the open positive-time half-plane. |
| IsIntegralSolution.v : ℝ×ℝ → ℝ | source | Every test function; its off-half-plane values do not enter the identity. |
| IsIntegralSolution.ContDiffOn ℝ 1 v {t≥0} | ruled | plan.md section 14: equivalent C¹ test class by extension and mollification; proof in the semantic checks. |
| IsIntegralSolution.IsCompact (closure {t≥0 ∧ v≠0}) | source | Compact support on the CLOSED half-plane, allowing tests at the initial boundary. |
| IsIntegralSolution.IntegrableOn (u v_t+F(u) v_x) {t>0} | source | The source Lebesgue integral must exist; explicitly prevents junk zero. |
| IsIntegralSolution.Integrable (g v(·,0)) | source | The initial pairing must also exist. |
| IsIntegralSolution.p : ℝ×ℝ in space-time integral | source | Integration over t>0 with product Lebesgue measure. |
| IsIntegralSolution.s : ℝ in time derivative | typing | Dummy argument defining the partial derivative v_t. |
| IsIntegralSolution.y : ℝ in space derivative | typing | Dummy argument defining the partial derivative v_x. |
| IsIntegralSolution.x : ℝ in initial integral | source | All spatial points at time zero. |
| IsIntegralSolution.p in support, domain and MemLp functions | typing | Dummy product coordinate; the sets are exactly the indicated half-planes. |
| SatisfiesEntropyCondition.u | source | The chosen explicit wave. |
| SatisfiesEntropyCondition.C | source | One uniform entropy constant. |
| SatisfiesEntropyCondition.0≤C | ruled | plan.md section 14: replace C by max(C,0); multiplying by positive z/t preserves the estimate. |
| SatisfiesEntropyCondition.x | source | Every spatial location. |
| SatisfiesEntropyCondition.t | source | Every time. |
| SatisfiesEntropyCondition.z | source | Every spatial increment. |
| SatisfiesEntropyCondition.0<t | source | Positive-time guard. |
| SatisfiesEntropyCondition.0<z | source | Forward-increment guard. |
| riemannInit.u_l | source | Left initial state. |
| riemannInit.u_r | source | Right initial state. |
| riemannInit.x | source | Spatial variable; the selected origin value is null-set irrelevant. |
| riemannRarefaction.F | source | Same flux. |
| riemannRarefaction.u_l | source | Same left state. |
| riemannRarefaction.u_r | source | Same right state. |
| riemannRarefaction.x | source | Spatial argument. |
| riemannRarefaction.t | source | Time argument; the theorem only observes t>0 in the weak/entropy/continuity statements. |
| fluxDerivInv.F | source | Same C² uniformly convex flux. |
| fluxDerivInv.y | source | Input to the genuine inverse of F′. |
| invFun preimage witness | typing | The unique preimage under the now-bijective F′, so choice has no mathematical effect. |

## Source against note; note against Lean

The target at lean/PDEBase/Hyperbolic/RiemannProblem.lean:525 states the four properties in the note: the integral equation with the step datum, entropy, continuity on the open upper half-plane, and the bound `(1/θ)/t*z` for all x,t>0,z>0 (x is arbitrary, only t and z are positive). No challenge is supplied. The Statement enumerates these properties without claiming uniqueness; Fidelity explicitly explains that Evans's uniqueness clause is omitted. Plan.md section 7, restricted statements decision of 22 November 2026, allows this honest partial result; it does not count as the entire Theorem 4(ii).

As in the shock note, the sentence saying the source assumes C∞ is inaccurate: printed p.153 expressly says C². This is an ancillary citation correction, not an excess hypothesis or a difference in the Statement. The positive θ is a quantified witness for the source's uniform convexity, and the theorem works for every such witness.

## Independent inverse and solution check

From F″≥θ>0 and C² regularity, for a<b the mean value theorem gives F′(b)−F′(a)≥θ(b−a). Thus F′ is injective, tends to ±infinity at the respective ends, and by continuity is onto R. Its inverse G is therefore uniquely determined, continuous, C¹ and 1/θ-Lipschitz. This proves that the `Function.invFun` used here cannot take an arbitrary preimage or fallback. Define the profile by clamping G to [u_l,u_r]. The thresholds F′(u_l)<F′(u_r) are strictly ordered and inverse values at the thresholds equal the two states. Hence the branches agree at the fan boundaries.

The profile is globally 1/θ-Lipschitz and bounded by the states. Composing with x/t gives continuity for t>0 and

`u(x+z,t)−u(x,t) ≤ (1/θ)·((x+z)/t−x/t) = z/(θt)`.

This controls increments crossing the sector boundaries too, not only increments inside the fan. It gives the entropy witness C=1/θ, independent of states, x,t,z except through the chosen lower curvature bound θ. The wave itself is independent of θ.

Inside the fan, differentiating F′(G(s))=s verifies u_t+F′(u)u_x=0. Outside, u is constant. Integration by parts away from t=0 gives the weak equation because continuous traces cancel the sector-boundary terms. As t decreases to zero, the bounded profile converges to the prescribed left/right states for each x≠0; dominated convergence on the compact support of each test supplies the initial pairing. This is the actual entropy integral solution, not just a profile identity.

## Definitions, vacuity and known traps

All project definitions in the conclusion are expanded in the table. There is no project structure hiding a hypothesis. The standalone rarefaction note's unrestricted cases/choice problem is inapplicable under this theorem's explicit convexity and ordering assumptions, which make the cases disjoint and the inverse unique. The theorem uses only t>0 in its bulk, entropy, continuity and explicit estimate; the initial datum is a separate function. Every denominator is nonzero where observed, and hF ensures classical first and second derivatives.

The weak-solution predicate explicitly guards both integrals with integrability. The bounded profile and continuous F on the compact state interval bound both u and F(u); compact C¹ tests therefore have genuine pairings. Extension across the time boundary and C¹ mollification justify equivalence with source smooth tests. The support reaches t=0 instead of being incorrectly confined to the open half-plane. No L¹ boundedness-to-weak-subsequence claim, erroneous dual representation or vector-target issue occurs.

Nonvacuity: F(s)=s²/2, θ=1, states 0,1 yield the continuous clipped profile, with the advertised estimate of slope 1/t. The witnesses and constants have exactly the permitted dependencies. The result is readable and proves all the properties it advertises, while leaving general a.e. entropy uniqueness open.

## Mechanical warnings and audit boundary

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because `docs/ledger.csv` is out of date. It printed unrelated proved/open-task warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, plus the aggregate notice that 388 upstream declarations have no note. It printed no warning for this target and no zero-argument Prop warning in this run. The source-level definition closure was independently inspected above; absence of a warning is not being substituted for that inspection, especially where exported formal status is stale.

This is a fidelity audit, not a fresh build or a new proof-check receipt. No build, audit/approve/review command, source edit, ledger rewrite, or git mutation was performed. No other auditor comparison or seeded-test answer was read. Only the requested comparison files were edited; the audit recorder owns version fingerprints and recording.
