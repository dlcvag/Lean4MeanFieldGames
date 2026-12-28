# Fidelity audit (claude, claude-audit-2): Lagrangian-Perturbation

## Premises (from the source, before the Lean)

Ekeland and Temam 1999, Chapter VI, Section 4.1, eqs. (4.1)-(4.2), printed p. 182 (PDF page 197, read). Setting: V and V* on one side, Y and Y* on the other, locally convex spaces in duality; A subset of V, B subset of Y*; L(u,p*) real valued on A x B (Chapter VI, Section 1). Definition: Phi(u,p) = +infinity if u is not in A, for all p; Phi(u,p) = Sup over p* in B of [ pairing of p and p* plus L(u,p*) ] for u in A, all p in Y. Equation (4.2) as printed omits the subscript p* in B under Sup, which is a typographical omission; the intended range is B (the surrounding text and Lemma 4.2 use B).

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| V : Type | typing | The source's V is a locally convex space, but the definition uses no structure on V |
| Y real normed space | typing | The source takes Y in duality with Y*; the project fixes the pair (Y, continuous dual). The formula is unchanged, nothing in the definition is weakened or strengthened |
| A : Set V | source | The set A of the source |
| B : Set (StrongDual Y) | source | The set B in Y* of the source |
| L : V to StrongDual Y to Real | source | Real-valued Lagrangian; values off A x B are never read by the definition |
| u : V, p : Y | source | Arguments of Phi |

## Definition verdicts

- Body: for u in A it is the EReal supremum over p* in B of the real number pStar p + L u pStar, cast to EReal; for u not in A it is top. This is exactly (4.1)-(4.2).
- Carrier: V to Y to EReal, matching Phi : V x Y to the extended reals (curried).
- Independent of representatives: not applicable.
- Characterizes the source's meaning: yes, it is the source's formula; the empty supremum when B is empty and u in A is bottom, the standard convention for Sup over an empty set in the extended reals, consistent with the source's use of Sup.
- Arbitrary choices: none; the classical decidability of membership u in A is only a typing device.

## Vacuity and junk values

No hypotheses beyond the data. No fderiv, integral or division. The only convention is the empty EReal supremum, which is the usual one and is disclosed in the note. No argument-free Prop in the closure.

## Note against Lean

The Statement's Phi is the Lean definition. The Fidelity section correctly records the omitted subscript in the printed (4.2) and the reason L is a total real-valued function. The note states Y is a normed space with its continuous dual, which is a specialization of the source's dual pair; the formula and the definition's meaning are unchanged and the note states the setting plainly.

Verdict: PASS
