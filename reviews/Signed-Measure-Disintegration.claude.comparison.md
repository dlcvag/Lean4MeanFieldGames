# Fidelity audit (claude, claude-audit-2): Signed-Measure-Disintegration

## Premises (from the source, before the Lean)

No source prints this statement: the note carries the tag project-lemma and its Fidelity section says plainly that it is a project lemma, citing Ambrosio-Fusco-Pallara Theorem 2.28 and Bogachev Vol. II Section 10.4 only as comparisons (neither is claimed to state it, and neither is in literature/). It is therefore compared against standard mathematics and its own statement. Standard background: (a) a finite signed measure mu has a Hahn-Jordan decomposition and mu = s |mu| with s a measurable function of values plus or minus 1; (b) a finite positive measure rho on T x X with T standard Borel disintegrates along the projection to X: rho(dt,dx) = kappa(x,dt) lambda(dx), lambda the X-marginal, kappa a Markov kernel (Bogachev Thm 10.4.x; Mathlib condKernel, no assumption on the measurable space X); (c) Radon-Nikodym for a finite lambda dominated by a sigma-finite eta.

## Proof sketch (own)

Let rho = |mu| (finite positive), lambda = snd_# |mu| (finite, absolutely continuous with respect to eta), kappa the Markov kernel with rho(dt,dx) = kappa(x,dt) lambda(dx), r a real-valued version of d lambda / d eta (an eta-integrable nonnegative function since lambda is finite and eta sigma-finite), s the sign function with mu = s |mu|. Define nu_x(A) = r(x) times the integral over A of s(t,x) kappa(x,dt). For each x this is a finite signed measure (bounded by r(x) kappa(x,.)); since |s| = 1 its total variation is r(x) kappa(x,.), so |nu_x|(T) = r(x) and |nu_x|(A) = r(x) kappa(x,A). Measurability of x to nu_x(A) and of x to |nu_x|(A) follows from measurability of r and of the kernel integrals; eta-integrability of x to nu_x(A) holds because |nu_x(A)| is at most r(x). The integral of |nu_x|(T) over eta equals the integral of r d eta = lambda(X) = |mu|(T x X). Finally mu(A x B) = the integral of 1_A(t) 1_B(x) s d|mu| = the integral over B of (integral over A of s(t,x) kappa(x,dt)) lambda(dx) = the integral over B of nu_x(A) eta(dx), since lambda = r eta. When T is empty all measures vanish. All five items of the statement are therefore true as stated, with X any measurable space and no uniqueness claim.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| T measurable space with StandardBorelSpace | standing | Standard hypothesis of disintegration theorems (the fibre is standard Borel); used through the kernel of the swapped measure |
| X measurable space (no topology) | standing | No hypothesis needed on the base for disintegration along the projection; the sketch above uses none |
| mu : SignedMeasure (T x X) | standing | Finite real-valued signed measure (finiteness is part of Mathlib's SignedMeasure type, as the Fidelity section notes) |
| eta sigma-finite on X | standing | Needed for the Radon-Nikodym derivative of the marginal |
| hmu: the second-coordinate marginal of the total variation of mu is absolutely continuous with respect to eta | standing | Needed so the fibre densities can be taken with respect to eta; without it the claimed mass equality fails |

## Theorem verdicts

Conclusion items: measurability of x to nu_x(A), measurability of x to |nu_x|(A) in the extended nonnegative reals, eta-integrability of x to nu_x(A), integrability of x to |nu_x|(T) with integral |mu|(T x X), and the rectangle identity mu(A x B) = integral over B of nu_x(A) d eta. The constants and witnesses: the family nu_x is existentially quantified, which is the correct form (the disintegration is unique only up to null sets, and the note says uniqueness is not asserted). Junk values: the Bochner integrals are of integrable functions whose integrability is proved in earlier conjuncts; the real total variation uses toReal of a finite value; no division. Vacuity: mu = 0 and nu = 0 satisfy it; nontrivial examples exist (product measures). The statement matches the challenge. No argument-free Prop.

Verdict: PASS
