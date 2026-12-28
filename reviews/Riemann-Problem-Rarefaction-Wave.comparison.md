# Fidelity comparison: Riemann-Problem-Rarefaction-Wave

Auditor: codex. Source-premise reconstruction recorded before opening the target Lean or challenge. Only source locators/front matter were consulted to locate these passages; no other auditor comparison was read.

## Source premises and quantifiers (first pass)

Evans, literature/books/foundations/Evans2010.pdf, §3.4: real scalar conservation law u_t+(F(u))_x=0 on R×(0,infinity), initial datum g on R at t=0. The test identity (4), p.136, is ∫_0^∞∫_R [u v_t+F(u)v_x] dx dt + ∫_R g(x)v(x,0) dx=0 for every smooth compactly supported test function on the CLOSED half-plane. The solution is in L∞, hence measurable and essentially bounded; integrals have their usual Lebesgue meaning, and the initial condition is weak, not pointwise evaluation of u at t=0. Functions differing on null sets represent the same weak solution. Equation (56), pp.154–155: F is C² uniformly convex, u_l<u_r, and G=(F′)^−1 is the genuine inverse on R (uniform convexity makes F′ strictly increasing onto R). For all t>0,x∈R the wave is u_l below x/t=F′(u_l), G(x/t) between F′(u_l) and F′(u_r), and u_r above. The adjoining values agree at both boundaries. This definition presupposes a genuine inverse, not an unconstrained choice or a zero fallback. No t≤0 behavior is specified.

## Comparison and verdict

Verdict: FAIL — Without the source’s convexity/order/time regime, the note’s piecewise cases can overlap with incompatible values, and its inverse can depend on arbitrary choice. The Statement does not characterize the total Lean function as written.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Source correspondence / justification |
|---|---|---|
| F : ℝ → ℝ | source | Source flux, whose C² uniform convexity is missing from the Statement of this definition. |
| u_l : ℝ | source | Left state; source orders u_l<u_r. |
| u_r : ℝ | source | Right state. |
| x : ℝ | source | Spatial coordinate. |
| t : ℝ | typing | Ambient time argument; source formula is only for t>0. |
| fluxDerivInv.F | source | Same flux. |
| y in fluxDerivInv/Function.invFun | source | Input to the inverse of F′ in the source regime. |
| z in the preimage choice | typing | Implementation witness chosen from {z : deriv F z=y}, unique only when deriv F is injective. |

## Source against note; note against Lean

The actual `riemannRarefaction` body in Spec/Hyperbolic/ConservationLaw.lean uses ordered nested `if`s: first test x/t<deriv F u_l, else test x/t<deriv F u_r, else u_r. `fluxDerivInv` unfolds to `Function.invFun (deriv F)`; Mathlib/Logic/Function/Basic.lean:521 chooses a preimage if one exists and an arbitrary element otherwise. The linked inverse note honestly describes this choice function. Nevertheless this target's Statement gives an unqualified mathematical piecewise definition for arbitrary F and states, with no precedence convention for overlapping cases.

Concrete counterexample, entirely at positive time and with a smooth flux: F(s)=−s²/2, u_l=0, u_r=1, x=−1/2, t=1. Then F′(u_l)=0 and F′(u_r)=−1. The Statement's first condition x/t<0 and third condition x/t≥−1 both hold, but demand the different values 0 and 1. Lean picks 0 because its first branch wins. Thus the mathematical piecewise formula fails to define a single function under its advertised quantifiers. This example is excluded by Evans's uniform convexity assumption, but not by the note's Statement.

Choice counterexample: F(s)=s³/3, states 0 and 2, x=t=1. The fan branch is active since 0≤1<4. The equation F′(z)=z²=1 has preimages ±1, so the value chosen by `invFun` need not be the nonnegative inverse branch joining these states. The definition's body genuinely depends on an arbitrary choice outside the uniform-convexity regime. In addition, at t=0 the displayed division is not an ordinary real operation although Lean assigns x/0=0.

## Separate definition verdicts

- Body: PASS under F∈C², F″≥θ>0, u_l<u_r and t>0; FAIL as a transcription of the unrestricted piecewise Statement (explicit overlap counterexample above).
- Carrier/type: FAIL as a mathematical rarefaction for every arbitrary real flux and all real times. The total Lean carrier needs a stated mathematical domain and extension convention.
- Independence of representatives: PASS in the limited sense that no quotient representative is used; equality of F gives equality of the Lean expression. This does not resolve arbitrary inverse choice.
- Characterization: FAIL globally. The source means a continuous fan using a unique inverse. For uniform convexity, F′ is strictly increasing onto R, the branch thresholds are ordered, and endpoint inverse values are the states; in that regime the expression does characterize the source wave.
- Arbitrary choice: FAIL globally through `Function.invFun`, with genuine multiple-preimage example above; PASS in the source regime because the preimage is unique and t is nonzero.

The separate rarefaction-solution theorem restores all necessary hypotheses and uses positive times, so this finding does not refute that theorem. A repair should make the mathematical Statement's regime explicit and distinguish it from the total implementation. Nonvacuity in the good regime: F(s)=s²/2 and states 0,1 yield the clipped profile min(1,max(0,x/t)) for t>0. No integral is in this definition; the relevant known traps are unguarded `deriv`, totalized division, inverse choice, and unordered case boundaries. There is no hidden project structure.

## Mechanical warnings and audit boundary

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because `docs/ledger.csv` is out of date. It printed unrelated proved/open-task warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, plus the aggregate notice that 388 upstream declarations have no note. It printed no warning for this target and no zero-argument Prop warning in this run. The source-level definition closure was independently inspected above; absence of a warning is not being substituted for that inspection, especially where exported formal status is stale.

This is a fidelity audit, not a fresh build or a new proof-check receipt. No build, audit/approve/review command, source edit, ledger rewrite, or git mutation was performed. No other auditor comparison or seeded-test answer was read. Only the requested comparison files were edited; the audit recorder owns version fingerprints and recording.
