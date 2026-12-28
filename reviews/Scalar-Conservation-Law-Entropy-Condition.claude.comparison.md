# Fidelity audit (claude, claude-audit-2): Scalar-Conservation-Law-Entropy-Condition

## Premises (from the source, before the Lean)

Evans, PDE, 2nd ed., Section 3.4.3a, Lemma (one-sided jump estimate) and Definition (printed p. 148, page read as an image; PDF page 164): for the Lax-Oleinik solution there is a constant C such that u(x+z,t) - u(x,t) is at most (C/t) z for all t greater than 0 and x, z in R with z greater than 0 (equation (36)); "We call inequality (36) the entropy condition." The constant C is existentially quantified. (The related condition (37)(ii) on p. 149, with C(1 + 1/t) z for some C at least 0 and a.e. x, z, t, is the weaker form used in the definition of an entropy solution.)

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| u : R to R to R (function of x and t) | source | The function whose one-sided estimate (36) is asserted |
| C real with 0 at most C, chosen before x, t, z | source | The constant C of (36); sign restriction harmless because the inequality with any C implies it with max(C,0) when t, z are positive (C/t z at most max(C,0)/t z) |
| x real, t greater than 0, z greater than 0 | source | All t greater than 0, x in R, z greater than 0 of (36) |

## Definition verdicts

- Body: there exists C at least 0 such that for all x, t, z with t positive and z positive, u(x+z,t) - u(x,t) is at most C/t times z. This is exactly (36), including the quantifier order (C independent of x, t, z) and the pointwise (everywhere, not a.e.) range.
- Carrier: a predicate on functions R to R to R.
- Representatives: the source states (36) for all points of a specific u defined by the Lax-Oleinik formula; the predicate for an arbitrary u is the pointwise statement. It does not mention almost-everywhere equivalence, which is consistent with the book's definition for the pointwise-defined solution. (For an entropy solution defined as a class, the book's (37)(ii) is the a.e. form; the note does not claim to be that.)
- Characterizes the source's meaning: yes, it is the book's own defining inequality (36), strictly stronger than (37)(ii) (it implies it with the same C, since C/t at most C(1 + 1/t)), as the note says.
- Arbitrary choices: none.

## Vacuity and junk values

Satisfiable by u = 0 (C = 0); not trivially true (u(x,t) = x violates it for large t... precisely, u(x+z,t) - u(x,t) = z is at most C z / t fails for t greater than C). Division by t occurs only with t positive, so no division by zero junk. No derivatives or integrals; no argument-free Prop.

Verdict: PASS
