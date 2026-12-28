# Smooth-Periodic-Cube-Periodicity

## Source premises

The local proposal docs/proposals/TORUS-CUBE-BRIDGE.md allows every natural dimension including zero, sup coordinates on [0,1)^d and normalized torus measure with section in (0,1]^d. For every smooth real periodic Euclidean test, every integer vector k and every coordinate point x, changing coordinates preserves the translation identity pointwise.

| Binder or hypothesis | Classification |
|---|---|
| d natural | source |
| φ smooth periodic test | source |
| φ.toFun real function on Euclidean space | source |
| φ.smooth globally C∞ | source |
| φ.periodic invariant under every integer translation | source |
| k integer vector | source |
| x arbitrary real tuple | source |
| i coordinate of the cast | source |

Verdict: PASS

Brezis2011.pdf §9.1 supplies Sobolev background only. The local proposal, note, lean/AnalysisBase/Domains/CubeTorus.lean and corresponding CubeTorus challenge agree. In lean/AnalysisBase/Spec/Domains/Torus.lean the three fields above exhaust the bundle. Constants work even in dimension zero. The exact pointwise target follows because toLp 2 preserves addition and the coordinatewise real cast of k is the shift in IsPeriodic. Negative integers and points outside the cube are included. Smoothness is inherited from the requested test class. No quotient representatives, exceptional sets, constants or witnesses enter.

The statement is readable in the stated conventions. No additional support, duality, weak compactness or target-space assumption enters. No statement-specific warning from mfg.py coherence. Its two failures concern stale book editions.
