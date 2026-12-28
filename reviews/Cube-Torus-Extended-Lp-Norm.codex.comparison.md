# Cube-Torus-Extended-Lp-Norm

## Source premises

The local proposal docs/proposals/TORUS-CUBE-BRIDGE.md allows every natural dimension including zero, sup coordinates on [0,1)^d and normalized torus measure with section in (0,1]^d. For every normed additive commutative group E, every coordinate function f and every extended p from zero through infinity, the extended norms agree without measurability or periodicity.

| Binder or hypothesis | Classification |
|---|---|
| d natural | source |
| E target type | source |
| NormedAddCommGroup E | source |
| f arbitrary coordinate function | source |
| p extended nonnegative exponent | source |
| i cube coordinate | source |

Verdict: PASS

Brezis2011.pdf §9.1 supplies Sobolev background only. The local proposal, note, lean/AnalysisBase/Domains/CubeTorus.lean and corresponding CubeTorus challenge agree. The section evaluates f at its (0,1]^d coordinates. Product Haar probability pushes forward to restricted volume there, equal to the stated Ico restriction since finitely many faces are null. In dimension zero both spaces are singletons. No pointwise seam identity is needed. The measurable embedding transports a.e. strong measurability both ways. Pinned Mathlib LpSeminorm/Defs.lean tests that condition first, returning infinity on failure even at zero exponent. Otherwise zero gives zero, infinity gives essential supremum and intermediate powers use the lower integral. Thus the note’s nonmeasurable case means failure of that a.e. condition. Constant real one gives one for all positive exponents. No completeness, finite norm, witness or adjustable factor is assumed.

The statement is readable in the stated conventions. No additional support, duality, weak compactness or target-space assumption enters. No statement-specific warning from mfg.py coherence. Its two failures concern stale book editions.
