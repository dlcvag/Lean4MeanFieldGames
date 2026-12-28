# Audit of BV-Sobolev-Inequality (claude)

## Premises from the source (Evans-Gariepy 2015, Thm 5.10(i))
f in BV(R^n), n>=2 (range of the GNS inequality, Thm 4.8, at exponent one): ||f||_{L^{1*}(R^n)} <= C1 ||Df||(R^n), with C1 depending only on n. BV(R^n) = L^1 with finite variation (Def 5.1).

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| d, hd : 2 <= d | standing | n>=2 of the Sobolev inequality at exponent one |
| C1 > 0 chosen before f | source | depends only on d; positivity harmless |
| f : E d -> R | typing | ambient representative |
| MemBV univ f (integrable and variation < top) | source | f in BV(R^n) |

## Note against source
Same setting, exponent 1* = d/(d-1) (ENNReal arithmetic is correct for d>=2), same global hypothesis. RHS is the divergence-test supremum, which is the source's definition of ||Df||(R^n) (Def 5.1; representation theorem not needed). Nothing restricted or lost.

## Vacuity / junk values
Hypotheses satisfiable (f=0, constants on bounded sets are examples in the note on Bounded-Variation; here f=0). Variation uses the approved definition with genuine C^1 tests (no fderiv junk), integrability is part of MemBV so pairings are real integrals. eLpNorm is extended-valued, no integral junk.

## Theorem checks
Constant depends on d only. Not a weak target: it is the actual statement of Theorem 5.10(i).

## Mechanical warnings
None (no argumentless Prop in the closure).

Verdict: PASS
