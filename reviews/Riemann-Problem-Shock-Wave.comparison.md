# Fidelity comparison: Riemann-Problem-Shock-Wave

Auditor: codex. Source-premise reconstruction recorded before opening the target Lean or challenge. Only source locators/front matter were consulted to locate these passages; no other auditor comparison was read.

## Source premises and quantifiers (first pass)

Evans, literature/books/foundations/Evans2010.pdf, §3.4: real scalar conservation law u_t+(F(u))_x=0 on R×(0,infinity), initial datum g on R at t=0. The test identity (4), p.136, is ∫_0^∞∫_R [u v_t+F(u)v_x] dx dt + ∫_R g(x)v(x,0) dx=0 for every smooth compactly supported test function on the CLOSED half-plane. The solution is in L∞, hence measurable and essentially bounded; integrals have their usual Lebesgue meaning, and the initial condition is weak, not pointwise evaluation of u at t=0. Functions differing on null sets represent the same weak solution. Equations (54)–(55), pp.153–154: assume F is C² and uniformly convex and u_l>u_r; σ=(F(u_l)−F(u_r))/(u_l−u_r), and u(x,t)=u_l when x/t<σ, u_r when x/t>σ, for all x∈R,t>0. The shock-line value can be assigned either trace without changing the integral solution. The denominator is nonzero in this regime; no assertion about t≤0 is made.

## Comparison and verdict

Verdict: FAIL — The Statement defines a function for every real time using ordinary x/t, but never states a zero-denominator convention or limits the formula to t>0. The source only defines the wave for positive time.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Source correspondence / justification |
|---|---|---|
| F : ℝ → ℝ | source | Flux used in the Rankine–Hugoniot slope. |
| u_l : ℝ | source | Left state. |
| u_r : ℝ | source | Right state. |
| x : ℝ | source | Spatial coordinate. |
| t : ℝ | typing | Ambient total-function input; the mathematical source restricts its wave formula to t>0, a restriction missing from Statement. |

## Source against note; note against Lean

The actual body of `riemannShock` in lean/PDEBase/Spec/Hyperbolic/ConservationLaw.lean is the stated comparison of `x/t` with `(F u_l−F u_r)/(u_l−u_r)`. Source equations (54)–(55) require positive time and u_l>u_r. The note's Fidelity section acknowledges totalization and the source regime, but its Statement gives the formula as a real-valued function on all R×R without saying what division by zero means. Plan.md section 7, decision of 22 November 2026, requires the Statement itself to make any relied-upon Lean junk convention explicit. This is not remedied by guarding a different theorem's later use.

Concrete boundary counterexample: take F(s)=s²/2, u_l=1, u_r=0, t=0. Lean has x/0=0 and shock speed 1/2, so `riemannShock F 1 0 x 0=1` for every x. Ordinary x/t has no real value there. At x=1 this extension also differs from the Riemann initial datum 0. This does NOT refute the positive-time shock solution theorem, whose initial condition is weak. It demonstrates the failure to characterize the displayed all-time mathematical function without an unstated totalization. For equal states the speed is additionally 0/0, although both branches then coincide.

## Separate definition verdicts

- Body: PASS on the source domain t>0,u_l>u_r; FAIL as an unqualified ordinary-real formula for all declared inputs, because division may be undefined mathematically.
- Carrier/type: FAIL for the Statement's unqualified R×R formula. Lean's total-function carrier is legitimate implementation machinery, but the mathematical statement needs either a domain restriction or an explicit extension rule.
- Independence of representatives: PASS. Inputs are actual scalar functions and numbers, not quotient representatives. Either trace assigned on the shock ray yields the same weak solution; Lean explicitly chooses the right trace.
- Characterization: PASS for the source's positive-time compressive shock; FAIL for the unrestricted wording. The separate theorem correctly supplies convexity and state ordering.
- Arbitrary choice: FAIL at t=0 as an unstated junk-value extension; there is no Classical.choose and no arbitrary selection on the genuine positive-time domain.

A corrected note can keep this Lean definition: state the source formula only for t>0 with distinct states and describe the total extension separately, or explicitly include Lean's division convention in the Statement. No source or Lean edits are made here. Positive-time nonvacuity is witnessed by the same quadratic flux: the shock travels with speed 1/2. No integral or derivative appears in the body, and the singularities are precisely the two denominators inventoried above. No theorem claims pointwise initial equality, so the counterexample must not be misreported as a false proof of the PDE theorem.

## Mechanical warnings and audit boundary

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because `docs/ledger.csv` is out of date. It printed unrelated proved/open-task warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, plus the aggregate notice that 388 upstream declarations have no note. It printed no warning for this target and no zero-argument Prop warning in this run. The source-level definition closure was independently inspected above; absence of a warning is not being substituted for that inspection, especially where exported formal status is stale.

This is a fidelity audit, not a fresh build or a new proof-check receipt. No build, audit/approve/review command, source edit, ledger rewrite, or git mutation was performed. No other auditor comparison or seeded-test answer was read. Only the requested comparison files were edited; the audit recorder owns version fingerprints and recording.
