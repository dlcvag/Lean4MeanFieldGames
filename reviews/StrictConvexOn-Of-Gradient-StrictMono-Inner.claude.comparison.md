# Fidelity audit (claude) of StrictConvexOn-Of-Gradient-StrictMono-Inner

## Premises from the source (read before the Lean)

Ekeland and Temam (1999), Chapter I, section 5.2. V is a real (Hausdorff) locally convex space with dual V*. Definition I.5.2 (printed p. 23): F : V -> R is Gateaux-differentiable at u if the one-sided directional derivative F(u; v) = lim_{lambda -> 0+} (F(u + lambda v) - F(u))/lambda exists for every v and equals <v, u*> for some u* in V*; u* = F(u) is the Gateaux differential. Proposition I.5.4 (printed pp. 24-25): for F Gateaux-differentiable on a convex A in V, "F convex over A" iff F(v) >= F(u) + <F(u), v - u> for all u, v in A (5.12 iff 5.13), and "F strictly convex over A" iff the same with strict inequality for u != v ((5.14 iff 5.15)). Proposition I.5.5 (printed pp. 25-26): F Gateaux-differentiable on convex A is convex iff F is monotone, <u1 - u2, F(u1) - F(u2)> >= 0 (5.20). The converse half argues with phi(lambda) = F(u + lambda(v - u)), phi differentiable with phi'(lambda) = <v - u, F(u + lambda(v - u))>, increasing, hence convex. All variables u, v, u1, u2 are universally quantified over the points of the domain; A is a standing convex set; F is real valued. The source prints NO statement that strict monotonicity of F gives strict convexity. The source quantifies (5.20) over V although A is the stated domain; this is a typographical looseness only.

## Note and Lean

Lean: AnalysisBase.Convex.strictConvexOn_of_gradient_strictMono_inner {E} [NormedAddCommGroup E] [InnerProductSpace R E] {s} (hs : Convex R s) {f : E -> R} {g : E -> E} (hf : forall x in s, HasFDerivAt f (innerSL R (g x)) x) (hmono : forall x in s, forall y in s, x != y -> 0 < inner R (g x - g y) (x - y)) : StrictConvexOn R s f. It equals the challenge signature in Challenges/AnalysisBase/Convex/StrictMonotoneGradient.lean. innerSL R (g x) is v -> inner (g x) v, matching the note's Df(x)(v) = <g(x), v>. The note Statement agrees binder by binder, and correctly remarks that completeness is not needed because g is a hypothesis (no Riesz representation). The Fidelity section says no source prints the statement, is tagged project-lemma, describes Definition I.5.2 and Propositions I.5.4 and I.5.5 accurately (pp. 23-26 checked), cites I.5.5 only for the converse argument with phi, and states the Frechet-versus-Gateaux strengthening. The inner-product restriction is named in the title and Statement.

| Binder or hypothesis | Classification |
|---|---|
| E, NormedAddCommGroup E, InnerProductSpace R E (real inner product space) | ruled (plan.md section 14, The setting, general Banach/inner-product space with an identified use; project lemma, plan.md section 7; a restriction of the source's locally convex V) |
| s : Set E | source (domain A) |
| hs : Convex R s | source (A convex) |
| f : E -> R | source (F into R) |
| g : E -> E | typing (Riesz-style representative of the differential F) |
| hf : forall x in s, HasFDerivAt f (innerSL R (g x)) x | ruled (plan.md section 7, project lemma; Frechet derivative in place of Gateaux, stronger hypothesis; the pairing realized by the inner product) |
| hmono : forall x in s, forall y in s, x != y -> 0 < inner R (g x - g y) (x - y) | source (strict version of (5.20), pairing <u, u*> written as the inner product; project lemma) |
| conclusion StrictConvexOn R s f | source (strict convexity over A, (5.14)) |

No row is excess.

## Constants and witnesses

Conclusion depends on s and f only; no constants, g is determined on s by f up to the representation.

## Proof sketch (my own)

Set T(x) = innerSL R (g x), a continuous linear functional with T(x)(v) = <g x, v>. Then (T x - T y)(x - y) = <g x, x - y> - <g y, x - y> = <g x - g y, x - y> > 0 for x != y in s. So T is a strictly monotone Frechet derivative of f on s in the normed space E, and the base argument applies: with gamma(t) = y + t(x - y) and h = f o gamma, h is continuous on [0,1], h'(t) = T(gamma t)(x - y), and for t1 < t2 in (0,1) the hypothesis at gamma(t2), gamma(t1) (distinct, in s by convexity) gives (T(gamma t2) - T(gamma t1))((t2 - t1)(x - y)) > 0, so h' is strictly increasing; hence h is strictly convex on [0,1] and f(a x + b y) < a f(x) + b f(y). True as stated; completeness is not used.

## Vacuity and junk values

Satisfiable: f(x) = (1/2)||x||^2 with g = id gives innerSL x = derivative and <x - y, x - y> = ||x - y||^2 > 0. If E is trivial, s has at most one point and the statement is vacuously true; harmless. No fderiv totalization (explicit witness), no integrals, no division by zero. Readability: standard, the Riesz-gradient form on an inner product space, with a use in the Hilbert-space material.

## Weak target

A project lemma, specialization of the normed-space lemma; not presented as the source's result; no coverage claim.

Verdict: PASS
