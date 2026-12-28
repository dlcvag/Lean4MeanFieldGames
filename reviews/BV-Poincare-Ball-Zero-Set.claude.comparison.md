# Audit of BV-Poincare-Ball-Zero-Set (claude)

## Premises from the source (Evans-Gariepy 2015, Thm 5.10(iii))
f in BV_loc(R^n), n>=2, 0<alpha<=1; B = B(x,r) any ball; if L^n({f=0} ∩ B)/L^n(B) >= alpha then ||f||_{L^{1*}(B)} <= C3 ||Df||(B^0), with C3 depending only on n, alpha. Standing: x, r, f quantified after the constant.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| d, hd : 2 <= d | source | n>=2 of Thm 5.10 / exponent 1* |
| alpha, hα_pos, hα_le | source | 0<alpha<=1 |
| C3 > 0, chosen before x, r, f | source | constant depends only on d, alpha; positivity is harmless (can be enlarged) |
| x, r, 0 < r | source | ball B(x,r) |
| f : E d -> R, LocallyIntegrableOn f (ball x r) | typing | follows from source's BV_loc; weaker than source |
| variation (ball x r) f < top | source | ||Df||(B^0) finite, implied by BV_loc; weaker than source |
| alpha * vol(B) <= vol(B ∩ {f=0}) | source | volume-ratio condition cleared of denominators (vol(B) finite positive) |

## Note against source
Lean uses open ball for norm and zero set; sphere is null, so no change. Hypotheses are weaker than the source (local integrability on B and finite variation on B only), so the statement is stronger; no restriction. Exponent d/(d-1) in ENNReal with d>=2 equals d/(d-1) correctly (truncated subtraction harmless). Conclusion is the source's inequality with ENNReal.ofReal C3 * variation.

## Vacuity / junk values
Hypotheses are satisfiable (e.g. f=0 on the ball: variation 0, zero set full). Variation is the approved definition (Bounded-Variation, approved), which uses real C^1 tests with genuine differentiability, so no fderiv junk; the integrals are over a locally integrable f against bounded compactly supported test fields, genuinely integrable. eLpNorm is extended-valued, so no integral junk. Volume of zero set is outer measure, no measurability junk issue (f is a.e.-strongly measurable on B by local integrability).

## Theorem checks
Constant depends only on d, alpha (quantified before x, r, f): matches source. Not a weak target: it is the actual theorem 5.10(iii) with the extended-value norm.

## Mechanical warnings
No Prop-valued argumentless definitions in the closure.

Verdict: PASS
