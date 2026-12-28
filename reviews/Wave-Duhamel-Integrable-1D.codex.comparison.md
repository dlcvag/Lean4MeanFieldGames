# Wave-Duhamel-Integrable-1D

## Source premises

Evans 2010 pp. 80–81 (39)–(43), Example (i), takes zero initial data in one dimension. For each real x and positive t, each s from 0 to t gives velocity f(·,s) and spatial endpoints x ± (t−s). The local integrability claim in docs/proposals/WAVE-1D-COMPLEMENTS.md §9 assumes joint continuity on the closed future half-plane. Require existence of every inner integral and the outer integral, also at t = 0.

| Binder or hypothesis | Classification |
|---|---|
| f real forcing in space then time | source |
| x real position | source |
| t real time | source |
| s time integration variable | source |
| y spatial integration variable | source |
| hf joint continuity on closed future half-plane | source |
| p space-time pair | source |
| ht nonnegative time | source |
| s belongs to closed interval from zero to t | source |

Verdict: PASS

Evans2010.pdf p. 80 gives (41) and p. 81 supplies the one-dimensional example. Theorem 4 there concerns n ≥ 2. The note correctly identifies a separate local result. Both lean/PDEBase/Hyperbolic/WaveDuhamel.lean and its challenge require precisely continuity on univ ×ˢ Ici 0 and assert both clauses. Each slice is continuous on a compact interval. On the compact cone, uniform continuity and boundedness imply continuity of the integral as its endpoints move. Thus even the outer integrand uses genuine inner integrals everywhere on Icc 0 t. At s = t or t = 0 a collapsed interval gives genuine zero. Unit forcing gives inner value 2(t−s). No witness, constant or a.e. exception is introduced. This fully certifies integrability independently of the PDE.

The statement is readable in the stated conventions. No additional support, duality, weak compactness or target-space assumption enters. No statement-specific warning from mfg.py coherence. Its two failures concern stale book editions.
