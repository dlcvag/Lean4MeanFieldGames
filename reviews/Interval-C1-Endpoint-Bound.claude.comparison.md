# Audit of Interval-C1-Endpoint-Bound (claude)

## Premises from the source
No printed source states this inequality. Brezis (2011), Thm 8.8, estimate (5), p. 212, is only the embedding ||u||_infty <= C ||u||_{W^{1,p}}; the note says plainly that the displayed endpoint estimate with explicit constants is proved here and is not the printed formula. So this is a project lemma (plan.md sec. 7, ruling of 22 Nov 2026), audited by the proof sketch below. (Maintainer remark: I did not see a project-lemma tag in the note's front matter; I cannot edit it.)

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| a, b, hab : a < b | ruled | project lemma; nondegenerate bounded interval, needed for (b-a)^{-1} and the claim (decided by the owner, plan.md section 7 / section 14) |
| p, hp : 1 <= p (real, finite) | ruled | project lemma; the exponent endpoint p = infinity is a different statement (sup norm) and is omitted for a stated reason (the displayed inequality has a finite power) (decided by the owner, plan.md section 7 / section 14) |
| u : R -> R, hu : ContDiffOn R 1 u (Icc a b) | ruled | project lemma; C^1 on the closed interval (within derivative), which is what the proof uses (decided by the owner, plan.md section 7 / section 14) |

## Proof sketch (the statement is true)
For t in [a,b], u(a) = u(t) - int_a^t u', so |u(a)| <= |u(t)| + int_[a,b] |u'| (FTC for ContDiffOn on Icc, with u' the within derivative, equal to deriv u on (a,b)). By (x+y)^p <= 2^{p-1}(x^p + y^p) and Jensen/Holder, (int|u'|)^p <= (b-a)^{p-1} int |u'|^p, so |u(a)|^p <= 2^{p-1}(|u(t)|^p + (b-a)^{p-1} int |u'|^p). Integrating in t over [a,b] and dividing by b-a gives the stated inequality, with the integrals Lebesgue over Icc; deriv u agrees a.e. with the continuous within derivative, so the integrals are genuine (integrable, finite).

## Note against source
Not a theorem of the source; the note states so. Statement is the endpoint evaluation at the left endpoint a only (the right endpoint is symmetric), which is what the note claims.

## Vacuity / junk values
Satisfiable (u = 0 gives 0 <= 0; u = 1). Integrals are of continuous (a.e.) functions on a compact interval, so integrable; the endpoint values of deriv u are measure zero and do not matter. No fderiv junk entering (the C^1 hypothesis on the interval makes deriv u the true derivative on (a,b)). Powers real, with |.|^p >= 0.

## Mechanical warnings
None.

Verdict: PASS
