# Fidelity comparison: Wave-Half-Line-Formula

Auditor: codex. Date: 2026-11-29.

## Source premises and quantifiers — recorded before reading Lean

Evans, literature/books/foundations/Evans2010.pdf, §2.4.1, printed p. 69 (PDF 85), (9)–(10), following g∈C²,h∈C¹ on p. 68. Speed one; x>0,t>0; wave equation u_tt−u_xx=0; initial position g and velocity h; fixed boundary u(0,t)=0; g(0)=h(0)=0. Odd reflection gives (g(x+t)+g(x−t))/2+(1/2)∫_{x−t}^{x+t}h for x>t, and (g(x+t)−g(t−x))/2+(1/2)∫_{t−x}^{t+x}h for x<t. Matching on x=t needs g(0)=0. Evans explicitly notes the solution is not C² unless g″(0)=0. The printed formula specifies open physical subregions, not arbitrary real x,t or nonintegrable data.

Verdict: FAIL

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| g : ℝ→ℝ | source | Initial displacement; source compatibility at 0 is not imposed in this Statement. |
| h : ℝ→ℝ | source | Initial velocity; source regularity/integrability is not imposed in this Statement. |
| x : ℝ | typing | Ambient coordinate; source’s physical domain is x≥0. |
| t : ℝ | typing | Ambient coordinate; source’s physical time is t≥0. |
| t≤x in the branch condition | source | Correct extension of the x>t branch; agreement of the branches needs g(0)=0. |
| y in each interval integral | source | Initial spatial coordinate. |

The two algebraic branches match Evans, but the unrestricted mathematical Statement has no integrability condition or total-integral convention. Its interpretation as a boundary-compatible solution additionally needs compatibility conditions. These omissions make the source fidelity fail, while leaving the Lean definition internally consistent.

## Source against note; note against Lean

Read `lean/PDEBase/Spec/Hyperbolic/Wave.lean:67`. The signs, x+t and t−x reflected arguments, limits of integration, factor ½ and branch t≤x all agree with the note. Evans gives smooth compatible data and the physical half-line; the note explicitly describes its extension to all x,t in Fidelity, but its Statement still writes ordinary integrals for completely arbitrary h. The companion integrability theorem at `lean/PDEBase/Hyperbolic/WaveHalfLine.lean:196` requires h continuous on [0,∞) and x,t≥0. It cannot establish unconditional well-definedness of the ordinary integrals claimed in this Statement. No challenge is attached.

## Counterexamples

Take g=0 and h(y)=1/abs(y−2) for y≠2, with h(2)=0. At x=2,t=1 the first branch integrates h over [1,3]. The ordinary nonnegative integral diverges, while Lean’s real interval integral defaults to 0, so `waveHalfLine g h 2 1 = 0`. The formula’s declared real-valuedness for arbitrary inputs therefore depends on an unstated junk convention.

Even with perfectly smooth data g≡1,h≡0, the two branches produce u=1 for t≤x and u=0 for x<t. It jumps across x=t and gives u(0,0)=1. This refutes an unconditional continuous Dirichlet-solution reading of Why it matters. Fidelity correctly mentions g(0)=0 for matching across the ray, but the Statement does not impose it; Evans also assumes h(0)=0 and notes g″(0)=0 is needed for C² regularity. This second example is about the solution interpretation, not a false branch identity.

## Separate definition judgments

- Body: PASS as the displayed piecewise expression; correct on the admissible source region.
- Carrier/type: FAIL as an ordinary real-integral definition for arbitrary g,h. Its explicitly mentioned ambient x,t extension alone is not the problem.
- Independence of representatives: PASS for actual input functions; no quotient or representative choice occurs. Point values of g are deliberately used.
- Characterization: FAIL as an unconditional source solution formula; the two examples isolate integrability and boundary compatibility.
- Arbitrary choice/junk: FAIL for the undisclosed zero fallback in the integrals. Branch selection at x=t is deterministic; on g(0)=0 the two branches agree. Division is only by 2; no Classical.choose is used.

For compatible nontrivial data g(x)=x,h=0, the formula equals x on x,t≥0 and solves the fixed-boundary equation; thus the valid regime is nonempty. No hidden constants or witnesses occur. This definition need not prove the PDE itself, but its Statement must distinguish a source solution formula from a totalized arbitrary-data expression. The other known traps of §7 do not apply.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` printed no warning for this statement or its project definition closure, including no argument-free `Prop` warning. It exited 1 on two unrelated missing notes (`Box-C1-Poincare-Wirtinger-Top`, `Interval-C1-Poincare-Top`), with five unrelated paper/task status warnings and an aggregate notice of 388 upstream declarations lacking notes. No other comparison or seeded-test fixture was read. This audit did not rebuild Lean or record an audit.
