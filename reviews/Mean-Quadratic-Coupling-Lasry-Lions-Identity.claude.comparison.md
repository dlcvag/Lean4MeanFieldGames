# Audit of Mean-Quadratic-Coupling-Lasry-Lions-Identity (claude, claude-audit-3)

Fingerprint taken first: ead2ecb0eb6b43a50670fbbd4ca389a1cea039c24c960d0583a791adc0733b74

## Premises from the source
GPV (1.22), §1.1.5, p. 13 defines the Lasry-Lions pairing for a coupling F(x,m): the integral over R^d of [F(x,m1)-F(x,m2)](m1-m2) dx, for m1, m2 in P(R^d). The source states a monotonicity condition (that the pairing is positive for m1 != m2), not any evaluation of the pairing for a quadratic mean coupling. So no source prints this identity: it is a project lemma (tag `project-lemma` present, and the Fidelity section says so plainly). Bardi (MR2928378) is not in `literature/`, so its pages are unchecked, and the note says so; it is named only as context for the LQ setting, and the note does not claim Bardi prints this identity. The note takes the coupling F(x,m) = (kappa/2)|x - mean(m)|^2, which is an instance of the pairing integrand, with m1, m2 allowed to be signed L^1 functions of integral 1 (a generalization of P(R^d), recorded in the Fidelity section).

## Proof sketch (project lemma)
Write a = mean(m1), b = mean(m2). Pointwise, |x-a|^2 - |x-b|^2 = -2<x, a-b> + |a|^2 - |b|^2. So the integrand is
-kappa <a-b, x(m1-m2)(x)> + (kappa/2)(|a|^2-|b|^2)(m1-m2)(x).
Each term is integrable: x m_i(x) and m_i are integrable, and <a-b, .> is a bounded linear functional. Integrating, the second term gives (|a|^2-|b|^2)(1-1) = 0, and the first, by commuting the bounded functional <a-b,.> with the Bochner integral, gives -kappa <a-b, a-b> = -kappa |a-b|^2. No second moment is needed. Hence the statement is true as written, for signed integrands and all real kappa.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N | typing | dimension of R^d; d = 0 gives a trivial true case |
| kappa : R | source | the coupling coefficient of the LQ coupling in the note; any real kappa, so the sign tension is covered |
| m1, m2 : R^d -> R | typing | densities as real functions; signed allowed, a generalization the proof sketch shows true (unit integral and integrable first moment are all that is used); no nonnegativity needed |
| hm1, hm2 : Integrable | source | L^1 (GPV m in P(R^d)); needed for the pairing integrals to be genuine |
| h1_1, h1_2 : integral = 1 | source | unit mass (probability measures in GPV 1.22) |
| hxm1, hxm2 : x m_i(x) integrable | source | finite first moment, so that the empirical mean (the argument of the coupling) is a genuine Bochner integral and not the junk value 0 |
| bar_m1, bar_m2 (let-bindings) | typing | abbreviations for the first moments, defined by genuine integrals thanks to hxm |
| conclusion: integrability of the product | typing | proved, so the integral is not a junk 0; it is a conclusion, not a hypothesis |

## Checks
- Vacuity: hypotheses are satisfiable (a Gaussian density and a translate of it, or m1 = m2 an indicator of a unit-volume cube).
- Junk values: the integrals of m_i and x m_i are assumed integrable, so are genuine; the pairing integral's integrability is proved as part of the conclusion, so the equality is not true by the 0-fallback.
- Constants: none; the conclusion depends only on kappa and the two means.
- Weak target: this is a project lemma, not a stand-in for a source theorem; the note does not present it as GPV's result.
- Previous objections (Fidelity section) are answered: the project-lemma status is stated, the unchecked Bardi pages are disclosed, and the generalization to signed densities is stated.

Verdict: PASS
