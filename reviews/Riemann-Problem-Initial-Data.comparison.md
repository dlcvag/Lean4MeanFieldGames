# Fidelity comparison: Riemann-Problem-Initial-Data

Auditor: codex. Source-premise reconstruction recorded before opening the target Lean or challenge. Only source locators/front matter were consulted to locate these passages; no other auditor comparison was read.

## Source premises and quantifiers (first pass)

Evans, literature/books/foundations/Evans2010.pdf, §3.4: real scalar conservation law u_t+(F(u))_x=0 on R×(0,infinity), initial datum g on R at t=0. The test identity (4), p.136, is ∫_0^∞∫_R [u v_t+F(u)v_x] dx dt + ∫_R g(x)v(x,0) dx=0 for every smooth compactly supported test function on the CLOSED half-plane. The solution is in L∞, hence measurable and essentially bounded; integrals have their usual Lebesgue meaning, and the initial condition is weak, not pointwise evaluation of u at t=0. Functions differing on null sets represent the same weak solution. Equation (53), p.153: for two constant real states u_l≠u_r, g(x)=u_l for x<0, and u_r for x>0. The value at x=0 does not affect the weak problem. Equal states naturally give the constant datum. No flux parameter enters this definition.

## Comparison and verdict

Verdict: PASS — The function is exactly the source’s step datum with an explicit harmless value at the origin.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Source correspondence / justification |
|---|---|---|
| u_l : ℝ | source | Left state. |
| u_r : ℝ | source | Right state; allowing equality gives the constant datum. |
| x : ℝ | source | Every spatial point. |

## Source against note; note against Lean

The body in lean/PDEBase/Spec/Hyperbolic/ConservationLaw.lean is `if x < 0 then u_l else u_r`, exactly the Statement. Equation (53) leaves x=0 unspecified; the note openly selects u_r there. Dropping the source discussion's u_l≠u_r convention simply includes the constant datum; the case-split formula remains well defined and carries no additional solution claim. No challenge was requested for this definition.

## Separate definition verdicts

- Body: PASS. The two branches are disjoint and exhaustive, and the strict/weak endpoints match the note.
- Carrier/type: PASS. Real states and a real spatial input give the expected real-valued measurable bounded datum.
- Independence of representatives: PASS. No quotient or representative is an input. The selected origin value is immaterial to all Lebesgue initial pairings; replacing it by any real number changes no weak initial datum.
- Characterization: PASS. This is the single-jump initial profile itself, not a predicate merely compatible with a step.
- Arbitrary choice: PASS. The right trace at zero is explicit. No Classical.choose, derivative fallback or division occurs.

Nonvacuity: states (1,0) produce an actual jump and equal states produce a constant. Each value depends only on the two states and x. There is no hidden structure, smoothness, convexity or flux assumption to audit. Readability and source scope are appropriate; no weak-target issue or known analytic trap arises.

## Mechanical warnings and audit boundary

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because `docs/ledger.csv` is out of date. It printed unrelated proved/open-task warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, plus the aggregate notice that 388 upstream declarations have no note. It printed no warning for this target and no zero-argument Prop warning in this run. The source-level definition closure was independently inspected above; absence of a warning is not being substituted for that inspection, especially where exported formal status is stale.

This is a fidelity audit, not a fresh build or a new proof-check receipt. No build, audit/approve/review command, source edit, ledger rewrite, or git mutation was performed. No other auditor comparison or seeded-test answer was read. Only the requested comparison files were edited; the audit recorder owns version fingerprints and recording.
