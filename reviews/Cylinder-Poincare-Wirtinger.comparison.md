# Fidelity comparison: Cylinder-Poincare-Wirtinger

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: the Fidelity section now says the formal domain is the unit spatial torus times (0, T), that neither source states the displayed formula or constants, and that Brezis allows p = infinity while this theorem requires finite p. Nothing says why p = infinity is excluded, and the note is not tagged. The earlier objection stands.

## Source premises (reconstructed before reading the Lean)

Evans, Section 5.8.1, Theorem 1 (Poincare's inequality), printed p. 290 (PDF 305, page image read): U bounded, connected, open, C^1 boundary, 1 <= p <= infinity, constant C(n, p, U). Brezis, Comments on Chapter 9, 3(A) (Poincare-Wirtinger), printed p. 312 (PDF 327, read): connected open set of class C^1, 1 <= p <= infinity, same conclusion with the mean. Both include p = infinity; neither prints a periodic space-time statement or explicit constants.

## The definitions used

Cylinder = (0, T) x T^d with Lebesgue measure on (0, T) times Haar probability on T^d (mass T); `SobolevGraph d T p` is the closed subspace of the product of copies of L^p of the cylinder measure cut out by weak relations: time derivative against periodic C^1 tests vanishing at t = 0 and t = T, spatial derivatives against periodic C^1 tests with no face condition; `valueMap`, `timeDerivativeMap`, `spaceDerivativeMap` are the components. The setting is allowed by plan.md section 14 (Sobolev spaces on space-time cylinders).

## Binder table (cylinder_poincare_wirtinger)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : N | typing | Spatial dimension; d = 0 reduces to a time interval, included. |
| T, hT : 0 < T | standing | The cylinder is a nonempty domain and the printed mean divides by T. |
| p, Fact (1 <= p) | source | 1 <= p in both sources. |
| hp_top : p != top | excess | Both sources state 1 <= p <= infinity and the cylinder estimate is true at p = infinity (sketch below). The Fidelity section only says "this theorem requires finite p". Plan.md section 14 (Endpoints) requires a reason or the case. |
| u : SobolevGraph d T p | ruled | A change of setting from a bounded C^1 domain to the periodic cylinder, allowed by plan.md section 14 (The setting). |
| the mean (1/T) times the integral of the value over the cylinder | source | Evans's average over U; the measure has mass T. |
| the factor (d + 1) and the weight T on the time derivative | ruled | Explicit nonoptimal constant in place of C(n, p, U): a stronger conclusion, true by the sketch; plan.md section 14 (The setting). |
| the components value, time derivative, spatial derivatives | ruled | The periodic analogue of Du; plan.md section 14 (The setting). |
| conclusion eLpNorm (value - mean) p <= (d + 1) (T norm g_t + sum of norms g_i) | source | The Poincare-Wirtinger inequality. |

## Truth and the endpoint (own sketch)

Let m(t) be the spatial mean of f(t, .). f - mean = (f - m) + (m - mean of m). Spatial part: with A_k the average in the k-th torus variable (an L^p contraction for all 1 <= p <= infinity), f - m = sum of A_1...A_(k-1)(f - A_k f); on the unit circle the L^p norm of h - average <= L^p norm of h' (Jensen). So the norm of f - m is <= the sum of the norms of g_i. Time part: m' is the spatial mean of g_t, so the L^p(0,T) norm of m' is <= the cylinder norm of g_t (Jensen); on (0, T) the norm of m - mean <= T times the norm of m' (Hölder, Tonelli); the torus has mass 1. Total <= T norm g_t + sum of norm g_i <= (d + 1)(...). All steps hold for p = infinity with sup bounds in place of Hölder. d = 0 included.

## Traps

- Junk values: the value is an L^p class on a finite measure, so its integral is genuine; T^(-1) is defined because T > 0; eLpNorm is a genuine L^p norm; representatives do not matter. None.
- Vacuity: no. Mathlib restatement: no.

Verdict: FAIL

Reasons: (1) the endpoint p = infinity, stated in both sources and true here, is omitted with no reason; (2) the note says neither source states the formula, so it is a project result citing sources for something they do not say, but it lacks the tag `project-lemma` and does not say plainly that no source prints it. Smallest fix: prove p = infinity (sketch above) or give the reason, and add the tag with a sentence "no printed source on the periodic cylinder; derived from the spatial Poincare-Wirtinger lemma and the one-dimensional estimate".
