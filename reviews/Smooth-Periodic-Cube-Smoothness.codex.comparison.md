# Smooth-Periodic-Cube-Smoothness

## Source premises

The local proposal docs/proposals/TORUS-CUBE-BRIDGE.md allows every natural dimension including zero, sup coordinates on [0,1)^d and normalized torus measure with section in (0,1]^d. For every smooth real periodic Euclidean test the coordinate pullback is smooth globally, to every finite order.

| Binder or hypothesis | Classification |
|---|---|
| d natural | source |
| φ smooth periodic test | source |
| φ.toFun real function on Euclidean space | source |
| φ.smooth globally C∞ | source |
| φ.periodic invariant under every integer translation | source |
| x arbitrary real tuple | source |

Verdict: PASS

Brezis2011.pdf §9.1 supplies Sobolev background only. The local proposal, note, lean/AnalysisBase/Domains/CubeTorus.lean and corresponding CubeTorus challenge agree. In lean/AnalysisBase/Spec/Domains/Torus.lean the three fields above exhaust the bundle. Constants work even in dimension zero. The inverse of PiLp.continuousLinearEquiv 2 ℝ takes sup coordinates to Euclidean coordinates by toLp 2. Composition with φ.smooth gives global ContDiff at the image of natural infinity, meaning all finite orders. Periodicity identifies the test class even though this step only needs smoothness. No pointwise default derivative, witness or bound replaces the required regularity.

The statement is readable in the stated conventions. No additional support, duality, weak compactness or target-space assumption enters. No statement-specific warning from mfg.py coherence. Its two failures concern stale book editions.
