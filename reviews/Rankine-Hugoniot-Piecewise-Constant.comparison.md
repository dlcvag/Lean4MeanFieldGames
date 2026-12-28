# Fidelity comparison: Rankine-Hugoniot-Piecewise-Constant

Auditor: codex. Source-premise reconstruction recorded before opening the target Lean or challenge. Only source locators/front matter were consulted to locate these passages; no other auditor comparison was read.

## Source premises and quantifiers (first pass)

Evans, literature/books/foundations/Evans2010.pdf, §3.4: real scalar conservation law u_t+(F(u))_x=0 on R×(0,infinity), initial datum g on R at t=0. The test identity (4), p.136, is ∫_0^∞∫_R [u v_t+F(u)v_x] dx dt + ∫_R g(x)v(x,0) dx=0 for every smooth compactly supported test function on the CLOSED half-plane. The solution is in L∞, hence measurable and essentially bounded; integrals have their usual Lebesgue meaning, and the initial condition is weak, not pointwise evaluation of u at t=0. Functions differing on null sets represent the same weak solution. Pages 137–138 derive F(u_l)−F(u_r)=s′(t)(u_l−u_r) for a jump across x=s(t). For two constant states and an affine line x=x0+σt, the weak equation is equivalent to this algebraic jump identity, with the matching step initial datum at x0. States, speed and origin are arbitrary real numbers; equal states are allowed and then both jumps vanish. No convexity is needed for this identity; only the two flux values occur.

## Comparison and verdict

Verdict: PASS — The exact biconditional for a traveling step is faithful to the explicitly stated constant-state restriction; arbitrary values on the shock line are correctly ignored a.e.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Source correspondence / justification |
|---|---|---|
| F : ℝ → ℝ | ruled | plan.md section 14: arbitrary flux is allowed because only its two real state values occur; independent pairing calculation below. |
| g : ℝ → ℝ | source | Initial step datum. |
| u : ℝ → ℝ → ℝ | source | Candidate traveling wave. |
| u_l : ℝ | source | Left constant state. |
| u_r : ℝ | source | Right constant state. |
| x₀ : ℝ | source | Initial jump location. |
| σ : ℝ | source | Constant shock speed. |
| hg_l | ruled | plan.md section 7, restricted statements decision of 22 November 2026: constant left datum explicitly named in Statement and Fidelity. |
| x in hg_l | source | Every spatial point. |
| x<x₀ in hg_l | source | Left half-line. |
| hg_r | ruled | plan.md section 7, restricted statements decision of 22 November 2026: constant right datum. |
| x in hg_r | source | Every spatial point. |
| x₀<x in hg_r | source | Right half-line. |
| hu_l | ruled | plan.md section 7, restricted statements decision of 22 November 2026: constant left state across affine shock, not general piecewise C¹ flow. |
| x in hu_l | source | Every spatial point. |
| t in hu_l | source | Every time. |
| 0<t in hu_l | source | Positive-time domain. |
| x<x₀+σt in hu_l | source | Strictly left of shock line. |
| hu_r | ruled | plan.md section 7, restricted statements decision of 22 November 2026: constant right state across affine shock. |
| x in hu_r | source | Every spatial point. |
| t in hu_r | source | Every time. |
| 0<t in hu_r | source | Positive-time domain. |
| x₀+σt<x in hu_r | source | Strictly right of shock line. |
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

## Source against note; note against Lean

The actual target in lean/PDEBase/Hyperbolic/RankineHugoniot.lean:877 has precisely the Statement's four hypotheses and the biconditional `IsIntegralSolution F g u ↔ F u_l−F u_r=σ*(u_l−u_r)`. No challenge was supplied. The source establishes the jump identity for general piecewise smooth fields; the note's title, Statement and Fidelity all explicitly restrict to constant states and an affine line. This is an allowed stepping stone under plan.md section 7 (22 November decision), not a claim of full general Rankine–Hugoniot coverage.

## Independent proof and source-setting extension

Off the shock line, u is a two-valued measurable step representative; g is likewise a two-valued step off x₀. The line has two-dimensional Lebesgue measure zero (each time slice is a singleton), and the initial exceptional point has one-dimensional measure zero. Thus the given u,g are a.e. equal to bounded measurable representatives, even if their assigned values on those exceptional sets are unbounded or not Borel as functions. This is enough for `MemLp`/a.e. strong measurability and both integrals.

For an admissible v, substitute y=x−x₀−σt and integrate by parts in each half-plane. The resulting bulk-plus-initial pairing is

`[F(u_l)−F(u_r)−σ(u_l−u_r)] ∫_{t>0} v(x₀+σt,t) dt`.

The boundary at t=0 cancels with the initial integral. Both flux values are finite real numbers; nothing evaluates derivatives of F. This proves the valid extension to arbitrary flux functions under section 14. Sufficiency follows when the coefficient vanishes. Necessity follows by choosing a smooth nonnegative bump supported around a positive-time point on the line with positive trace integral. The tests are therefore rich enough to detect the coefficient. There is no division by the jump size.

## Definition closure and remaining checks

`IsIntegralSolution` was expanded in the table. It has no project bundle; its complete conjunction includes boundedness, both integrabilities and the identity. The C¹ test class is equivalent to the source's smooth tests by extension across t=0 and C¹ mollification on a fixed compact set; bounded u and the two-valued flux make the pairing continuous under this approximation. For t>0 all partial derivatives are classical. Compact support is on the closed half-plane and does not suppress the initial trace. Integrability is never inferred solely from a displayed equality.

Nonvacuity: F(s)=s²/2, states 1,0, x₀=0, σ=1/2 satisfy the jump equation; choosing σ=0 with these states violates it and the test calculation detects the failure. Equal states are allowed, and both sides of the jump equation are then zero; the constant wave genuinely solves the equation. No theorem constant or existential solution is hidden: all states, location and speed are arbitrary inputs, and both directions have exactly the same inputs. All operations are readable. No scalar-duality or L¹ compactness trap occurs.

## Mechanical warnings and audit boundary

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because `docs/ledger.csv` is out of date. It printed unrelated proved/open-task warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, plus the aggregate notice that 388 upstream declarations have no note. It printed no warning for this target and no zero-argument Prop warning in this run. The source-level definition closure was independently inspected above; absence of a warning is not being substituted for that inspection, especially where exported formal status is stale.

This is a fidelity audit, not a fresh build or a new proof-check receipt. No build, audit/approve/review command, source edit, ledger rewrite, or git mutation was performed. No other auditor comparison or seeded-test answer was read. Only the requested comparison files were edited; the audit recorder owns version fingerprints and recording.
