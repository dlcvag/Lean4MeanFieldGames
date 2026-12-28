# Fidelity comparison: Torus-Sobolev-Exponent-Monotonicity

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: the earlier FAIL was a citation of a Brezis page (p. 264) that does not contain the inclusion; the Fidelity section now says plainly that this is a project lemma with no printed source, and the note carries the tag `project-lemma`. The earlier objection no longer stands.

## Source premises

None printed. I re-read Brezis, Section 9.1, printed p. 264 (PDF 279) in the earlier audit: it contains the H^1 scalar product, Proposition 9.1 and Remarks 1 to 4, and no inclusion of W^{1,p} in W^{1,q}. The note's own Fidelity section agrees. The statement is a project lemma, judged by its mathematics.

## The definitions used (read in lean/AnalysisBase/Spec/Sobolev/Torus.lean)

`Torus.W1p d p` is the submodule of L^p(T^d) times (L^p(T^d))^d (product max norm) cut out as the intersection, over coordinates i and smooth periodic tests phi, of the kernels of the functional (value, gradient) mapped to the pairing of g_i with phi plus the pairing of u with the i-th derivative of phi, the pairings taken against the bounded test functions as elements of L^{p'} (p' the conjugate exponent; the tests are bounded and the measure is a probability measure). `value` and `gradient i` are the projections. No hidden hypothesis in the structure beyond the weak-derivative relation.

## Binder table (torus_sobolev_mono_exponent)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : N | ruled | Project lemma, decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas); any dimension, d = 0 is a point and the gradient statement is empty. |
| p q, Fact (1 <= p), Fact (1 <= q) | typing | To form the two spaces. |
| hqp : q <= p | ruled | Project lemma, same decision; exponents 1 <= q <= p <= infinity. |
| u : Torus.W1p d p | ruled | Project lemma, same decision. |
| there is v : Torus.W1p d q | ruled | Project lemma, same decision. |
| norm v <= norm u | ruled | Project lemma, same decision; constant 1 for the max norm of the linked note. |
| value v = value u almost everywhere w.r.t. torusMeasure d | ruled | Project lemma, same decision. |
| for all i, gradient i v = gradient i u almost everywhere | ruled | Project lemma, same decision. |

Constants and witnesses: v depends on u; the norm constant is 1, independent of everything.

## Proof sketch (required for a project lemma)

The torus measure is a probability measure, so for q <= p the L^p class of any function is also an L^q class and norm in L^q <= norm in L^p (Holder / Jensen; `eLpNorm_le_eLpNorm_of_exponent_le`). Take v = the pair (value u, gradient u) viewed in the larger space L^q x (L^q)^d; its max norm is at most that of u. The weak-derivative relations defining W1p d q are the same integral identities, paired against bounded smooth tests, which lie in every L^{r}; so they hold for v exactly because they hold for u. For p = infinity and q = 1 the test pairing is against bounded functions, still well defined. Hence v is in W^{1,q}(T^d) with the same a.e. value and gradient components.

## Traps

- Junk values: none; membership in W1p d q includes the weak-derivative relation, so v is genuinely a Sobolev function.
- Vacuity: W1p d p is inhabited (0, smooth periodic functions).
- Mathlib restatement: no.
- Readability finding: the Statement uses the norm of W^{1,p}(T^d) without defining it; it is defined in the linked note Torus-Sobolev-Space.

Verdict: PASS

Reasons: a tagged project lemma with a plain Fidelity statement, a correct proof sketch and a statement true as written, with no junk values.
