# Fidelity comparison: Wave-Duhamel-Formula-1D

Auditor: codex. Date: 2026-11-29.

## Source premises and quantifiers — recorded before reading Lean

Evans, literature/books/foundations/Evans2010.pdf, §2.4.2, printed pp. 80–81 (PDF 96–97), (39)–(43), especially Example (i), checked in the page image. The scalar wave equation has speed one on R×(0,∞); zero initial position and velocity; prescribed sufficiently smooth forcing f. For every x∈R and t≥0 the forced response is (1/2)∫_0^t∫_{x−t+s}^{x+t−s} f(y,s) dy ds, equivalently (43) after changing time variable. This is the inhomogeneous contribution alone; arbitrary initial data require adding the homogeneous solution. Classical integrals require local integrability; no assertion about nonintegrable forcing is made. Theorem 4 has n≥2 and must not be misquoted as its n=1 case: the actual one-dimensional formula is in Example (i).

Verdict: FAIL

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| f : ℝ→ℝ→ℝ | source | Forcing function, but the source uses admissible integrable/smooth forcing; that restriction is missing here. |
| x : ℝ | source | Arbitrary spatial point. |
| t : ℝ | typing | Ambient extension to all real times; Evans interprets the formula for t≥0. |
| s in the outer integral | source | Time of forcing, integrated from 0 to t. |
| y in the inner integral | source | Spatial point in the backward light cone. |

The integral body is correct on the source’s admissible domain, but the Statement accepts every real-valued f without integrability or an explicit convention for nonintegrable integrands. The conditional integrability observation in Fidelity is not a hypothesis of the Statement. Under plan.md §7, a Statement that is mathematical only by an unstated zero-integral convention fails.

## Source against note; note against Lean

`waveDuhamel` is now in `lean/PDEBase/Spec/Hyperbolic/Wave.lean:40`. Its body exactly implements the printed double integral, including the factor ½, time ordering and bounds x±(t−s). The note correctly identifies the n=1 Example (i), not a nonexistent n=1 instance of Theorem 4. The source formula describes the forced response with zero initial data on nonnegative time. The note’s mathematical Statement removes all conditions on f; its Why-it-matters text describes it as solving the PDE. The source does not assert this for arbitrary f. `waveDuhamel_intervalIntegrable` in `lean/PDEBase/Hyperbolic/WaveDuhamel.lean:531` does supply both integrability conclusions when f is continuous on the half-space and t≥0, but those hypotheses are absent from this definition note’s Statement. No challenge is attached.

## Counterexample

Let f(y,s)=1/abs(y) for y≠0 and f(0,s)=0, for every s. At x=0,t=1, for every 0≤s<1 the inner integral runs over [−(1−s),1−s] and diverges to +∞ as an ordinary nonnegative integral. Its real Bochner integral in Lean is instead 0 because the integrand is not integrable. At s=1 the interval is degenerate and also gives 0. Thus `waveDuhamel f 0 1 = 0`, whereas the source integral has no finite real value (extended value +∞). This directly witnesses the unstated totalization; it is not a contradiction to Lean’s definition.

## Separate definition judgments

- Body: PASS on integrable data; the factors, variables and orientation are correct.
- Carrier/type: FAIL as a source-reading definition on all f and all real times without stating the total-integral convention; it promises a real-valued ordinary formula even for the counterexample.
- Independence of representatives: PASS; inputs are actual functions, with the usual integral invariance under the relevant almost-everywhere equalities. No quotient representative is chosen.
- Characterization: FAIL on the stated unrestricted carrier; it does not characterize Evans’s forced wave response there.
- Arbitrary choice/junk: FAIL in the note; Lean’s deterministic zero fallback is present but not disclosed in the Statement. There is no Classical.choose in the formula and division is only by 2.

Nonvacuity on admissible data is easy: f=0 gives zero, and f=1 gives u(x,t)=t²/2 for t≥0. No constants or witnesses can depend on hidden data. This is legitimately a definition rather than a PDE theorem, so it need not itself prove the wave equation; it does need to specify the domain or totalization of its integral. The compact-support, L∞ duality, vector-space and weak-L¹ compactness traps are absent. A repair would put sufficient integrability/continuity and physical-time conditions in the Statement, or explicitly describe the totalized formula and confine its PDE interpretation to admissible data.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` printed no warning for this statement or its project definition closure, including no argument-free `Prop` warning. It exited 1 on two unrelated missing notes (`Box-C1-Poincare-Wirtinger-Top`, `Interval-C1-Poincare-Top`), with five unrelated paper/task status warnings and an aggregate notice of 388 upstream declarations lacking notes. No other comparison or seeded-test fixture was read. This audit did not rebuild Lean or record an audit.
