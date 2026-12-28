# Fidelity comparison: Riemann-Problem-Shock-Solution

Auditor: codex. Source-premise reconstruction recorded before opening the target Lean or challenge. Only source locators/front matter were consulted to locate these passages; no other auditor comparison was read.

## Source premises and quantifiers (first pass)

Evans, literature/books/foundations/Evans2010.pdf, §3.4: real scalar conservation law u_t+(F(u))_x=0 on R×(0,infinity), initial datum g on R at t=0. The test identity (4), p.136, is ∫_0^∞∫_R [u v_t+F(u)v_x] dx dt + ∫_R g(x)v(x,0) dx=0 for every smooth compactly supported test function on the CLOSED half-plane. The solution is in L∞, hence measurable and essentially bounded; integrals have their usual Lebesgue meaning, and the initial condition is weak, not pointwise evaluation of u at t=0. Functions differing on null sets represent the same weak solution. Theorem 4(i), pp.153–154: for every C² uniformly convex F and states u_l>u_r, (54)–(55) give the unique entropy solution of the Riemann problem. The proof also gives strict Lax inequalities F′(u_r)<σ<F′(u_l). The wave is nonincreasing in x, so the one-sided entropy constant may be zero. Uniqueness is in the weak-solution/a.e. sense established by Theorem 3, not pointwise uniqueness of arbitrary representatives.

## Comparison and verdict

Verdict: PASS — The note faithfully states the existence/entropy/Lax part it claims; the omission of source uniqueness is explicit and allowed as restricted coverage.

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
| hu : u_r<u_l | source | Compressive ordering in Theorem 4(i). |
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
| riemannShock.F | source | Same flux. |
| riemannShock.u_l | source | Same left state. |
| riemannShock.u_r | source | Same right state. |
| riemannShock.x | source | Spatial argument. |
| riemannShock.t | source | Time argument; the theorem only observes t>0 in the weak/entropy/continuity statements. |

## Source against note; note against Lean

The actual theorem in lean/PDEBase/Hyperbolic/RiemannProblem.lean:470 matches the note: an integral solution with the specified initial datum, the one-sided entropy condition, and both strict Lax inequalities. There is no challenge. Evans Theorem 4(i) also states uniqueness, which this theorem does not conclude. The Statement only enumerates the three established properties, and Fidelity explicitly identifies the omitted uniqueness claim. This is permitted by plan.md section 7, restricted statements decision of 22 November 2026. It must not count as completion of the entire source theorem or of general entropy-solution uniqueness.

Citation correction: the note says Evans assumes C∞. The local source on printed p.153 explicitly says C² and uniform convexity. Lean's C² assumption matches the source exactly; it is not a regularity relaxation. This incorrect ancillary Fidelity sentence does not change the mathematical Statement's correct hypothesis or the verdict on it.

## Mathematical check and witnesses

Set σ=(F(u_l)−F(u_r))/(u_l−u_r). Since u_r<u_l, its denominator is strictly positive, and the Rankine–Hugoniot equation is an actual cancellation identity. For each t>0 the wave is a nonincreasing step, so the entropy estimate holds with C=0 for every x and every z>0. The mean value theorem gives c strictly between the states with F′(c)=σ; uniform convexity makes F′ strictly increasing, hence F′(u_r)<σ<F′(u_l). C=0 is uniform and depends on none of x,t,z. The explicit wave and speed depend only on F and the two states. θ is only a certificate of convexity, not part of the wave definition.

## Definitions, domain and junk-value checks

The project closure consists of IsIntegralSolution, SatisfiesEntropyCondition, riemannInit and riemannShock, all expanded above. There is no structure with hidden assumptions. The step's value on the moving line is u_r; that is compatible with the pointwise entropy condition and irrelevant to the integral equation. `MemLp` gives the right measurable essentially bounded carrier, and both weak pairings require integrability. The C¹ boundary tests are equivalent to smooth ones by extension/mollification; the bounded step and its two-valued flux make every pairing continuous for C¹ test convergence. Test derivatives are classical at t>0.

Although the standalone shock-definition note has an unrestricted t=0 wording problem, this theorem observes the wave only at positive time: `IsIntegralSolution` integrates the bulk for t>0 and uses a separate initial datum, and the entropy predicate also guards t>0. It never asserts a pointwise value of u at t=0. Thus the total definition's junk time extension cannot make this conclusion vacuous or false. C² ensures both derivatives of F used here are genuine.

The quadratic example F(s)=s²/2, θ=1, states 1,0 has σ=1/2 and strict slopes 0<1/2<1, witnessing all hypotheses. The conclusion supplies the actual solution, not an assumed-solution lemma. It deliberately stops short of uniqueness; no false pointwise uniqueness is claimed for null-set representatives. The standard support, duality and weak-convergence traps are either explicitly handled or absent.

## Mechanical warnings and audit boundary

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because `docs/ledger.csv` is out of date. It printed unrelated proved/open-task warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, plus the aggregate notice that 388 upstream declarations have no note. It printed no warning for this target and no zero-argument Prop warning in this run. The source-level definition closure was independently inspected above; absence of a warning is not being substituted for that inspection, especially where exported formal status is stale.

This is a fidelity audit, not a fresh build or a new proof-check receipt. No build, audit/approve/review command, source edit, ledger rewrite, or git mutation was performed. No other auditor comparison or seeded-test answer was read. Only the requested comparison files were edited; the audit recorder owns version fingerprints and recording.
