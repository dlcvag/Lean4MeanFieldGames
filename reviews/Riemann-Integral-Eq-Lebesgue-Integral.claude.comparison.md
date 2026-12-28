# Claude audit of Riemann-Integral-Eq-Lebesgue-Integral

## Premises (source first)
Friedman, Foundations of Modern Analysis, Thm 2.11.2: a Riemann-integrable function on [a,b] (bounded) is Lebesgue integrable on [a,b] and the two integrals agree. a < b real, f : [a,b] -> R.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| a b : R, hab : a < b | source | nondegenerate compact interval; also needed so the one-dimensional box is a legitimate Box |
| f : R -> R | source |  |
| hf : BoxIntegral.Integrable on the box [a,b] in Fin 1 -> R with IntegrationParams.Riemann and the volume additive map, applied to x -> f (x 0) | source | Riemann integrability; Mathlib's Riemann parameters give constant-mesh tagged partitions with tags in the box, i.e. the classical Riemann sums |

## Source against note / Lean
Conclusion: IntegrableOn f (Icc a b) volume and BoxIntegral.integral = lintegral-free Bochner integral over Icc a b. The source's boundedness is automatic from Riemann integrability and omitted (a harmless weakening of the hypothesis list, since it is implied). Own check that no junk enters: hypothesis gives genuine Riemann integrability, so BoxIntegral.integral is the genuine value (else it defaults to 0), and the conclusion also asserts Lebesgue integrability, so the right side is genuine. True by the standard Lebesgue criterion (bounded and a.e. continuous).

## Vacuity
Hypotheses are satisfiable (continuous f). No division, no fderiv.

## Weak targets
Full statement including integrability.

Verdict: PASS
