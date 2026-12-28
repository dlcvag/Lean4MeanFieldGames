# Fidelity audit (claude, claude-audit-2): Monotone-Linear-Operator

## Premises (from the source, before the Lean)

Brezis 2011, Section 7.1, Definition (printed p. 181, text read): an unbounded linear operator A : D(A) in H to H, with H a Hilbert space, is monotone if (Av, v) is at least 0 for every v in D(A). The domain D(A) is a linear subspace, not assumed dense or closed.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| H real normed inner product space | typing | The source takes H Hilbert; completeness is not used in this definition and is restored on the theorems (the note says so); weaker typeclass gives the same predicate on every Hilbert space |
| A : H partial linear map on H (LinearPMap) | source | Unbounded linear operator with domain D(A) |
| v ranging over the subtype D(A) | source | For every v in D(A) |

## Definition verdicts

- Body: for every v in A.domain, 0 is at most the real inner product of A v with v. Exactly the source's inequality; evaluation is on the subtype so there is no out-of-domain junk.
- Carrier: Prop on partial linear maps H to H over the reals, matching an unbounded linear operator.
- Representatives: not applicable.
- Characterizes the source's meaning: yes (monotone equals the stated sign condition; it is not a mere consequence). Real inner product, as in Brezis.
- Arbitrary choices: none.

## Vacuity and junk values

The zero operator and the identity satisfy it, and a non-monotone operator (minus the identity on a nonzero H) violates it, so the predicate is neither trivially true nor false. No fderiv, integral or division. No argument-free Prop.

Verdict: PASS
