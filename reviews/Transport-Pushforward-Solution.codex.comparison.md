# Fidelity comparison: Transport-Pushforward-Solution

Auditor: codex. Scope: the requested statement and its defining predicates.

## Source premises reconstructed first

GPV, literature/books/GomesPimentelVoskanyan2016.pdf, §1.1.2, printed p. 11, (1.15)–(1.17), Proposition 1.2: b(x,t) is a Lipschitz vector field (the proposition explicitly says Lipschitz in x). For every initial x, Φ_t(x) is the flow with Φ_0(x)=x and dΦ_t(x)/dt=b(Φ_t(x),t). For every probability measure m₀ on R^d, m_t=(Φ_t)#m₀ is a probability measure, weakly continuous in t, and satisfies m_t+div(bm)=0 with initial m₀. The distributional identity is -∫₀ᵀ∫(φ_t+b·Dφ)dm_t dt=∫φ(x,0)dm₀ for smooth compactly supported tests in R^d×[0,T); thus tests vanish at terminal time. No density or absolute continuity of m₀ is assumed. The result constructs a solution from a flow, not existence or uniqueness of a flow.

These source premises were recorded before opening the target Lean or challenge and before reading the full note.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ | standing |
| m₀ : Measure R^d | source |
| IsProbabilityMeasure m₀; total mass one | source |
| b : R^d → ℝ → R^d | source |
| hb_cont : Continuous (uncurry b); jointly continuous field | ruled (plan.md section 7, disclosed global-flow setting) |
| Φ : ℝ → R^d → R^d; given global flow | ruled (plan.md section 7, disclosed global-flow setting) |
| hΦ_zero : ∀ x, Φ 0 x=x | source |
| hΦ_deriv : ∀ x t, HasDerivAt Φ(·,x) (b(Φ(t,x),t)) t | ruled (plan.md section 7, disclosed global-flow setting) |
| hΦ_cont : ∀ t, Continuous (Φ t) | standing |
| m : ℝ → Measure R^d; defined as m₀.map (Φ t) | source |
| t : ℝ in probability and differential conclusions | ruled (plan.md section 7, disclosed global-flow setting) |
| ψ : R^d → ℝ; arbitrary narrow-continuity test | standing |
| Continuous ψ | standing |
| ∃ C : ℝ, ∀ x, abs(ψ x) ≤ C | standing |
| C : ℝ; witness of boundedness, not an estimate constant | typing |
| φ : R^d → ℝ → ℝ in differential and distributional conclusions | source |
| ContDiff ℝ 1 (uncurry φ) | ruled (plan.md section 14; chain-rule proof below) |
| K : Set R^d; spatial support witness | source |
| IsCompact K | source |
| ∀ t, ∀ x ∉ K, φ x t=0 | source |
| T : ℝ in the distributional conclusion | ruled (plan.md section 7, disclosed global-flow setting) |
| ∀ x, φ x T=0; terminal boundary condition | source |
| x : R^d in flow and test hypotheses; all points | source |
| s,t : ℝ and x : R^d in integrals/derivatives | typing |

## Source against note and Lean

`lean/PDEBase/FokkerPlanck/TransportPushforward.lean:166` and its challenge have identical signatures, including the whole conclusion after the `let m`. The theorem proves all four items in the note: initial condition, probability mass, narrow continuity, a differentiable weak pairing with explicit integrability, and the integrated distributional identity.

The note openly replaces Lipschitz b and a finite-time flow by a given global flow with continuity of its time slices and a jointly continuous b. A general finite-time source flow is not automatically global: the applicability requires the global hypothesis stated in the note. That restriction is visible in the Statement and Fidelity, and is acceptable under plan.md section 7. No flow existence or uniqueness theorem is claimed by the formal target. The generalized C¹ test class and oriented integral for arbitrary real T are justified directly below, rather than attributed verbatim to GPV.

## Independent proof, witnesses and integrability

Since Φ_t is continuous it is measurable, so m₀.map Φ_t is a genuine push-forward, not the zero fallback for a nonmeasurable map. At t=0 this is the identity push-forward; measurability preserves probability mass. For bounded continuous ψ, ψ(Φ_t(x)) is continuous in t for each x and bounded by the same integrable constant under the probability measure m₀. Dominated convergence proves narrow continuity.

For a C¹ test φ, the chain rule gives the derivative of φ(Φ_t(x),t) as φ_t+D_xφ·b, evaluated at (Φ_t(x),t). Outside the compact spatial support K the function and its first derivatives vanish: K is closed, so each outside point has a neighborhood disjoint from K. On K times any compact time interval, continuity bounds this derivative by a uniform constant. Therefore differentiation under the integral is justified with respect to m₀, regardless of whether the inverse image of K under Φ_t is compact. Changing variables gives the stated differential identity and integrability of each spatial integrand.

The same bounds and dominated convergence show its right-hand side is continuous in t, hence integrable over any finite time interval. The fundamental theorem of calculus and φ(·,T)=0 give the displayed minus sign. For T<0, Lean's interval integral is oriented, as is the note's ∫₀ᵀ notation; for T=0 both sides are zero by the terminal condition. The source's smooth compactly supported tests are included by extension from the time half-cylinder. This argument explains the lower C¹ requirement without adding an unproved analytic hypothesis.

There is no uniform PDE estimate constant or existential solution selected in the conclusion. The boundedness witness C for each ψ and compact support witness K for each φ are local to those tests. Φ and m₀ are chosen before forming m; the conclusion is universal over tests and times. No project-defined structure or Prop-valued bundle occurs in the signature; `IsProbabilityMeasure` is the standard total-mass-one class.

## Vacuity, definitions, readability and traps

Take b=0 and Φ_t=id, with m₀ a Dirac mass, or b a constant vector and Φ_t(x)=x+tb. These satisfy every assumption, including for singular measures m₀. Thus the theorem is not a statement only about densities disguised as measures. The explicit `HasDerivAt` and `Integrable` conclusions rule out junk values. No inverse, reciprocal or nonintegrable norm is used.

The support condition is actual vanishing outside a fixed compact subset of R^d for every time, not `HasCompactSupport` for a restricted measure. No L¹ weak compactness, scalar-dual representation or infinite-dimensional target-space assumption occurs. The claim is a genuine weak solution with initial trace, not just conservation of total mass.

## Mechanical checks

`mfg.py coherence` reported stale built book/status editions and 475 upstream declarations without notes, with no target-specific zero-argument Prop warning. This was a read-only statement audit, not a new Lean build. No other auditor's comparison was read.

Verdict: PASS — all asserted solution properties and integrability follow for the explicitly given global flow, with source differences disclosed.

Validation: `mfg.py audit-form` checked this comparison after the final edits.
