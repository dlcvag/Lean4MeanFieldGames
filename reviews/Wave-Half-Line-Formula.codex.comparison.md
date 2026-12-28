# Wave-Half-Line-Formula

## Source premises

Evans 2010 p. 69 (9)–(10) assumes zero boundary displacement and initial displacement g and velocity h on the positive ray with g(0) = h(0) = 0. For every x,t ≥ 0 take half the sum of endpoint displacements and the velocity integral from x−t to x+t when x ≥ t. For x ≤ t subtract the reflected displacement and integrate from t−x instead. The integrals must exist.

| Binder or hypothesis | Classification |
|---|---|
| g initial displacement | source |
| h initial velocity | source |
| x real position | source |
| t real time | source |
| y velocity integration variable | source |

Verdict: PASS

Body PASS. In lean/PDEBase/Spec/Hyperbolic/Wave.lean both factors are halves. Odd reflection changes the displacement sign and cancels velocity contributions up to t−x in the second sector. On x = t the first value minus the second is g(0), zero under Evans’s hypotheses.

Carrier PASS. The note identifies the total real extension and both compatibility conditions. Representatives PASS. Only nonnegative arguments matter in the quadrant, with pointwise displacement and a.e. invariant velocity integrals. Characterization PASS. At t = 0 one recovers g and at x = 0, t > 0 both differences vanish. Taking g(x) = x and h = 0 gives x throughout. Agreement alone gives no continuity for discontinuous g, as the note correctly illustrates.

Choice PASS. The tie rule is explicit and immaterial for compatible data. Continuous h on the ray guarantees integrability of the selected branch by waveHalfLine_intervalIntegrable. The note’s pole at 2 in [1,3] genuinely triggers the documented zero fallback outside that regime. No arbitrary representative or choice is used.

The statement is readable in the stated conventions. No additional support, duality, weak compactness or target-space assumption enters. No statement-specific warning from mfg.py coherence. Its two failures concern stale book editions.
