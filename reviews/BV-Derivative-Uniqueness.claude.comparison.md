# Fidelity comparison: BV-Derivative-Uniqueness

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: the earlier FAIL was a documentation failure (the Fidelity section presented Theorem 5.1 as the source of a uniqueness result it does not contain); the note now says plainly that it is a project lemma derived from Theorem 5.1, that Theorem 5.1 asserts existence only, and carries the tag `project-lemma`. The earlier objection no longer stands.

## Source premises (reconstructed before reading the Lean)

Evans and Gariepy, revised edition; offset PDF = printed + 16. Theorem 5.1 (Structure Theorem), printed pp. 194 to 195 (PDF 210 to 211): for f in BV_loc(U), U open, there EXIST a Radon measure mu on U and sigma with abs sigma = 1 mu-a.e. such that the integral of f div phi = minus the integral of phi dot sigma dmu for phi in C^1_c(U; R^n). Existence only; the notation on p. 196 writes the measure as the derivative measure. No uniqueness statement appears on pp. 194 to 197 (confirmed in the earlier audit).

## The definition used (lean/AnalysisBase/Spec/BoundedVariation/Basic.lean)

`HasBVGradient Omega u D`: u integrable on Omega, the total variation of D on the whole space is finite, the variation of D on the complement of Omega is 0, and for every scalar C^1 test phi with compact support in Omega: phi is D-integrable and, for each coordinate i, u times the i-th partial derivative of phi is integrable on Omega and the integral over Omega equals minus the i-th coordinate of the integral of phi dD. This is the linked note BV-Derivative; the Statement's wording agrees with it.

## Binder table (gradient_unique)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : N | typing | Dimension. |
| Omega, hOmega : IsOpen Omega | ruled | Project lemma, decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). Openness is also necessary: for a non-open Omega, tests supported in Omega do not see the boundary (Omega a ball minus a point: mass at the point is invisible), so uniqueness fails. |
| u : E d -> R | typing | The function. |
| D D' : VectorMeasure (E d) (E d) | typing | The two representing measures. |
| hD, hD' : HasBVGradient Omega u (.) | ruled | Project lemma, same decision; integrability, finite mass, no mass outside Omega and the identity against scalar tests are the content of the linked definition. |
| conclusion D = D' | ruled | Project lemma, same decision; derived, not printed. |

## Proof sketch (required for a project lemma)

Let Delta = D - D'. It is a finite vector (R^d-valued) Borel measure with variation at most the sum of the two, so abs Delta (complement of Omega) = 0, and for every C^1 function phi with compact support in Omega and every i, the integral of phi dDelta_i = 0 (subtract the two identities; the left sides are the same). Each Delta_i is a finite signed Borel measure on R^d. C^1_c(Omega) is uniformly dense in C_c(Omega) (mollify; supports stay in a fixed compact subset of Omega), and the integral against Delta_i is continuous for the uniform norm (finite variation), so the integral of f dDelta_i = 0 for all f in C_c(Omega). On the open set Omega (locally compact, sigma-compact, metric) every finite Borel measure is regular, so by the uniqueness part of the Riesz representation theorem Delta_i restricted to Omega is 0. Outside Omega, Delta_i vanishes because abs Delta of the complement is 0. Hence Delta_i = 0 for all i, so D = D'.

## Traps

- Junk values: none relied on; every integrability clause is an explicit field, so default values of integrals cannot witness the relation.
- Vacuity: D = D' = 0 for u = 0 satisfies the hypotheses (the linked note's example).
- Mathlib restatement: no.
- Readability: the Statement says "in the sense of [[BV-Derivative]]", and the linked note gives all fields in LaTeX; the summary says "finite vector measures vanishing outside the set", consistent with it.

Verdict: PASS

Reasons: a tagged project lemma with a plain Fidelity statement (existence in Theorem 5.1, uniqueness derived here), a correct proof sketch, and a statement true as written.
