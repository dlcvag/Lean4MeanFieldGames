# Fidelity audit (claude, claude-audit-2): Yosida-Approximation

## Premises (from the source, before the Lean)

Brezis 2011, Section 7.1, Definition (printed p. 182, text read): for a maximal monotone operator A (H a Hilbert space) and every lambda greater than 0, set J_lambda = (I + lambda A)^{-1} and A_lambda = (1/lambda)(I - J_lambda); J_lambda is the resolvent and A_lambda the Yosida approximation (regularization) of A; J_lambda has norm at most 1 (Proposition 7.1(c)). The definition is therefore for A maximal monotone and lambda positive; A_lambda is a bounded linear operator on H (a difference of bounded operators, scaled).

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| H real normed inner product space | typing | The source takes H Hilbert and A maximal monotone; the formula needs neither completeness nor monotonicity to typecheck, and the note says the theorems restore them |
| A : H to H partial linear map (LinearPMap) | source | The unbounded linear operator A |
| lambda real (any real, not only positive) | typing | The Lean definition is a total function of lambda; the source's range is lambda greater than 0; all uses assume 0 less than lambda or take limits through positive values (stated in the note and in the Spec file) |
| J_lambda = monotoneResolvent A lambda | source | The resolvent of A; defined by the companion definition (two-sided continuous inverse when it exists and lambda is positive, junk value 0 otherwise) |

## Definition verdicts

- Body: A_lambda = lambda^{-1} times (identity minus J_lambda) as a continuous linear map H to H. This is the book's formula for lambda greater than 0 and A maximal monotone (where J_lambda is the genuine resolvent, proved by the companion theorem of Proposition 7.1).
- Carrier: continuous linear maps of H, as in the source (J_lambda is bounded by 1 so A_lambda is bounded).
- Representatives: none (operators are not classes).
- Characterizes: yes in the source's range; outside it (A not maximal monotone, or lambda not positive) the Lean value is a junk extension: J_lambda takes the value 0 by the companion definition, so A_lambda is lambda^{-1} times the identity, and at lambda = 0 real inversion gives 0. The note says the second convention (value 0 at lambda = 0) and links the resolvent note, which states the first (value 0 when no continuous two-sided inverse exists). The Spec file states plainly that the definition is meaningful only for maximal monotone A and positive lambda and that every theorem assumes 0 less than lambda or filters through positive values. The convention is therefore disclosed and confined; no claim of the note depends on the junk branch.
- Arbitrary choices: the resolvent uses Classical.choose, but of a uniquely determined operator (two continuous two-sided inverses coincide), so there is no real choice.

## Vacuity and junk values

Hypotheses: none beyond the data. The only junk values are those above (inverse of 0, resolvent 0 off its domain of definition), disclosed. No integrals, derivatives; the Spec definitions are predicates or functions with arguments, no argument-free Prop.

Verdict: PASS
