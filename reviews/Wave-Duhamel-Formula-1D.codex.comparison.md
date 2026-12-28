# Wave-Duhamel-Formula-1D

## Source premises

Evans 2010 pp. 80–81 (39)–(43), Example (i), takes zero initial data in one dimension. For each real x and positive t, each s from 0 to t gives velocity f(·,s) and spatial endpoints x ± (t−s). Take arbitrary real forcing for which the displayed integrals exist. Average the inner integral with factor one half, then integrate in s.

| Binder or hypothesis | Classification |
|---|---|
| f real forcing in space then time | source |
| x real position | source |
| t real time | source |
| s time integration variable | source |
| y spatial integration variable | source |

Verdict: PASS

Body PASS. In lean/PDEBase/Spec/Hyperbolic/Wave.lean the time integral encloses the spatial one and division by two matches the display immediately before (43). Substituting t−s gives (43). Formula (41) starts on p. 80 and the example is on p. 81.

Carrier PASS. The note explicitly extends to all real times and curried real functions. Representatives PASS. Inputs are pointwise functions, with no quotient lift. Characterization PASS. The formula determines every value and gives t²/2 for unit forcing at nonnegative times, including zero initial displacement. The definition alone makes no classical regularity claim.

Choice PASS. No arbitrary selection occurs. Joint continuity on the future half-plane guarantees both integrals by waveDuhamel_intervalIntegrable. Outside that regime the stated zero fallback is real, as the note’s reciprocal singularity at zero makes every positive-radius inner integral diverge at x = 0. This extension carries no solution claim.

The statement is readable in the stated conventions. No additional support, duality, weak compactness or target-space assumption enters. No statement-specific warning from mfg.py coherence. Its two failures concern stale book editions.
