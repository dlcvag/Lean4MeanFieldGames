# Fidelity comparison: Lax-Milgram-Energy-Minimizer

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note or the Lean

Source: Brezis (2011), Corollary 5.8 (Lax-Milgram), equations (17) and (18), printed p. 140 (PDF p. 155). Standing setting of Chapter 5: H is a real Hilbert space. Premises: a(u, v) is a continuous, coercive bilinear form on H (coercive: a(v, v) >= alpha |v|^2 for some alpha > 0); phi in H'. Conclusion (17): there is a unique u in H with a(u, v) = <phi, v> for all v. Additionally, if a is symmetric, u is characterized by (18): u in H and (1/2)a(u, u) - <phi, u> = min over v in H of (1/2)a(v, v) - <phi, v>. "Characterized" means: the solution of (17) is exactly the minimizer, i.e. u solves (17) iff u is a minimizer.

## Binder table (lax_milgram_energy_minimizer)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| H, NormedAddCommGroup H, InnerProductSpace R H | source | Real inner-product space. |
| CompleteSpace H | source | Hilbert. |
| a : H ->L[R] H ->L[R] R | source | Continuous bilinear form (continuity of a bilinear map on a Banach space is equivalent to separate and to joint continuity, so this is the book's "continuous bilinear form"). |
| ha : IsCoercive a | source | Mathlib: exists C > 0 with C ||u|| ||u|| <= a u u: the book's coercivity. |
| hsym : forall u v, a u v = a v u | source | "if a is symmetric". |
| phi : StrongDual R H | source | phi in H'. |
| Conclusion 1: exists unique u, forall v, a u v = phi v | source | Brezis (17). |
| Conclusion 2: forall u, (forall v, a u v = phi v) iff (forall v, 1/2 a u u - phi u <= 1/2 a v v - phi v) | source | Brezis (18): "u characterized by" minimality, written as an iff. The inequality for all v is exactly "attains the minimum over H". |

## Constants and witnesses

The unique solution u is a witness; no constants. Matches.

## Traps

- Junk values: none (no division by a variable, no integral, no sSup; the 1/2 is a literal). The minimum is expressed by an inequality, not an `iInf`, so there is no junk-sInf issue.
- Vacuity: H = R with a(u,v) = uv and any phi is an instance. Not vacuous.
- Restriction of class: none. Brezis's Corollary also has a non-symmetric part (17 alone), which the note says is covered by Mathlib/another declaration; this declaration includes (17) and (18), and (18) needs symmetry in the book too. Nothing of the printed corollary is dropped (the non-symmetric existence-uniqueness is the first conjunct, here proved under the symmetry hypothesis; the unsymmetric case is a different declaration, which the note names).
- Extra hypotheses: none.
- Statement stands alone: yes. "Coercive" has no constant named in the Statement; that is standard terminology (a(v,v) >= alpha |v|^2, alpha > 0) and is not an undefined symbol, but a one-line definition would help. All in LaTeX. True as mathematics with no Lean convention.
- restates_mathlib: no. The existence-uniqueness comes from Mathlib's `IsCoercive.continuousLinearEquivOfBilin`, but the energy-minimization equivalence is a genuine additional argument of about 30 lines.

Verdict: PASS

Reasons: the Lean statement is Brezis Corollary 5.8 in the symmetric case, with the book's quantifiers; Statement, Lean and source agree.
