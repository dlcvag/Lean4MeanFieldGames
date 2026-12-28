# Claude audit of Torus-Gradient-Parseval

## Premises (source first)
On T^d = (R/Z)^d with normalized Haar measure, u in W^{1,2} real-valued, weak derivatives g_j. Fourier coefficients with respect to e^{2 pi i k.x}: the weak derivative has coefficient 2 pi i k_j u^(k). Parseval gives sum_j ||g_j||_2^2 = 4 pi^2 sum_k |k|^2 |u^(k)|^2. (Evans 5.8.5 Thm 8(ii) is contextual; the identity is a first-order periodic energy identity.)

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N | source |  |
| u : W1p d 2 (real, graph of weak gradient) | source |  |

## Source against note / Lean
Left side: sum over i of the squared L^2 norms of the weak-derivative classes, not the max graph norm. Right side: 4 pi^2 times a tsum over k in Z^d of (sum k_i^2) |mFourierCoeff of the real value cast to C|^2. Mathlib's mFourierCoeff on UnitAddTorus uses the standard character exp(2 pi i k.x) with Haar probability measure, matching. The series is summable (the note states it proves HasSum before tsum), so no divergent-tsum default enters (and both sides are finite since g_j in L^2). Truth: weak derivatives against smooth periodic tests give g_j^(k) = 2 pi i k_j u^(k) by testing with characters (which are smooth periodic), then Parseval for each g_j. True with factor 4 pi^2. d = 0: both sides 0.

## Vacuity / junk
No junk values: coefficients are integrals of L^2 functions on a probability space; tsum is of a summable nonneg family.

Verdict: PASS
