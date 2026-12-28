# Fidelity audit (claude) of StrictConvexOn-Of-Fderiv-StrictMono

## Premises from the source (read before the Lean)

Ekeland and Temam (1999), Chapter I, section 5.2. V is a real (Hausdorff) locally convex space with dual V*. Definition I.5.2 (printed p. 23): F : V -> R is Gateaux-differentiable at u if the one-sided directional derivative F(u; v) = lim_{lambda -> 0+} (F(u + lambda v) - F(u))/lambda exists for every v and equals <v, u*> for some u* in V*; u* = F(u) is the Gateaux differential. Proposition I.5.4 (printed pp. 24-25): for F Gateaux-differentiable on a convex A in V, "F convex over A" iff F(v) >= F(u) + <F(u), v - u> for all u, v in A (5.12 iff 5.13), and "F strictly convex over A" iff the same with strict inequality for u != v ((5.14 iff 5.15)). Proposition I.5.5 (printed pp. 25-26): F Gateaux-differentiable on convex A is convex iff F is monotone, <u1 - u2, F(u1) - F(u2)> >= 0 (5.20). The converse half argues with phi(lambda) = F(u + lambda(v - u)), phi differentiable with phi'(lambda) = <v - u, F(u + lambda(v - u))>, increasing, hence convex. All variables u, v, u1, u2 are universally quantified over the points of the domain; A is a standing convex set; F is real valued. The source prints NO statement that strict monotonicity of F gives strict convexity. The source quantifies (5.20) over V although A is the stated domain; this is a typographical looseness only.

## Note and Lean

Lean: AnalysisBase.Convex.strictConvexOn_of_fderiv_strictMono, (hs : Convex R s) (hf : forall x in s, HasFDerivAt f (df x) x) (hmono : forall x in s, forall y in s, x != y -> 0 < (df x - df y) (x - y)) : StrictConvexOn R s f, over a real NormedAddCommGroup with NormedSpace R. The challenge Challenges/AnalysisBase/Convex/StrictMonotoneGradient.lean states the same signature word for word (with sorry), and the Lean file's signature matches. The note Statement matches binder by binder: E real normed, s convex, f : E -> R, df : E -> E* with Frechet derivative df(x) at every x in s, strict positivity for distinct points, conclusion strictly convex on s. The note Fidelity section says plainly that no source prints the statement, calls it a project lemma, carries the tag project-lemma, and describes Definition I.5.2, Proposition I.5.4 (strict part, 5.14 iff 5.15) and Proposition I.5.5 (5.20, converse via phi) accurately against pp. 23-26. It cites the source only for the argument of I.5.5's converse half, which is what the page shows (phi is differentiable with increasing derivative, hence convex), adapted with strict inequalities. It states that the hypothesis (Frechet at every point, normed space) is stronger than the source's Gateaux setting and claims nothing for merely Gateaux functions. This is honest.

| Binder or hypothesis | Classification |
|---|---|
| E, NormedAddCommGroup E, NormedSpace R E (real normed space) | ruled (plan.md section 14, The setting; project lemma, plan.md section 7; source has a real locally convex space, so this is a restriction to a normed space, covered by the proof sketch below) |
| s : Set E | source (the domain A of Propositions I.5.4, I.5.5) |
| hs : Convex R s | source (A convex, standing in I.5.4 and I.5.5) |
| f : E -> R | source (F into R) |
| df : E -> E ->L[R] R | typing (the explicit witness for the differential F; replaces totalized fderiv) |
| hf : forall x in s, HasFDerivAt f (df x) x | ruled (plan.md section 7, project lemma; Frechet derivative in place of the source's Gateaux differential, a stronger hypothesis, so the statement is a special case of the Gateaux setting) |
| hmono : forall x in s, forall y in s, x != y -> 0 < (df x - df y) (x - y) | source (strict version of (5.20); the strict inequality and the x != y are the strict analogue, project lemma) |
| conclusion StrictConvexOn R s f | source (strict convexity over A, (5.14)) |

No row is excess.

## Constants and witnesses

The conclusion depends on nothing but s and f: no constants, no choice of df beyond the hypothesis (df is determined on s by f, being the Frechet derivative). No uniform modulus of strict monotonicity is required, which is correct since only pointwise strict increase of g' is needed.

## Proof sketch (my own)

Fix x != y in s and a, b > 0 with a + b = 1; need f(a x + b y) < a f(x) + b f(y). Put gamma(t) = y + t(x - y) and g = f o gamma on [0,1]. By convexity of s, gamma(t) in s for t in [0,1], so by the chain rule HasFDerivAt gives HasDerivAt g (df(gamma t)(x - y)) t, in particular g is continuous on [0,1] and differentiable on (0,1). For t1 < t2 in (0,1), gamma(t2) - gamma(t1) = (t2 - t1)(x - y) != 0 and hmono at (gamma t2, gamma t1) gives (df(gamma t2) - df(gamma t1))((t2 - t1)(x - y)) > 0; dividing by t2 - t1 > 0 gives g'(t2) > g'(t1). So g' is strictly increasing on (0,1). A continuous function on [0,1] differentiable inside with strictly increasing derivative is strictly convex (mean value theorem; Mathlib StrictMonoOn.strictConvexOn_of_deriv). Hence g(a*1 + b*0) < a g(1) + b g(0) since 0 != 1, i.e. f(a x + b y) < a f(x) + b f(y). The statement is true, as written, for every real normed space; it is the Frechet analogue of the I.5.5 converse. Note the proof does not need completeness or Riesz.

## Vacuity and junk values

Hypotheses are satisfiable: f(x) = ||x||^2/2 on a Hilbert space with df(x) = <x, .> satisfies hf and hmono (df(x) - df(y))(x - y) = ||x - y||^2 > 0. Also s = empty or a singleton makes hmono vacuous and the conclusion true, which is harmless. No junk: HasFDerivAt with an explicit witness is used rather than fderiv, so the totalized fderiv = 0 default cannot be exploited; no integrals, no division. The Statement reads as mathematics without a hidden Lean convention. Readability: good, generality (normed space, explicit df) is justified by being the base lemma for the inner-product and coordinate variants used by the paper challenges.

## Weak target and restriction

It is not a stand-in for a source theorem; it is a project lemma and explicitly says so. It does not count toward coverage of Proposition I.5.4 or I.5.5.

Verdict: PASS
