# Fidelity comparison: C0-Dual-Is-L1

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Lean

Source read: Brezis (2011), Proposition 11.19, printed p. 359 (PDF p. 374, page image inspected), together with Section 11.3 setup on printed pp. 357-358 (PDF pp. 372-373): c_0 is the space of real sequences tending to 0 with the sup norm, l^1 the absolutely summable real sequences with the sum norm; Holder's inequality (5) on p. 357 holds for p = infinity, p' = 1. Sequences are indexed from 1.

Proposition 11.19: for every phi in (c_0)* there is a unique u in l^1 with <phi, x> = sum_k u_k x_k for all x in c_0; moreover ||u||_1 = ||phi||_{(c_0)*}. The proof is an adaptation of 11.18 using that finitely supported rational sequences are dense in c_0. The converse (every u in l^1 defines a bounded functional of norm at most ||u||_1 via (5)) is not printed in 11.19 but is the content of Holder's inequality (5) used in 11.18, and the book uses (c_0)* = l^1 in 11.21.

## Binder and hypothesis table

The statement has no hypotheses; the table lists the bound variables and the components of the existentially quantified equivalence.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| T : StrongDual R (ZeroAtInftyContinuousMap N R) ≃ₗᵢ[R] lp (fun _ => R) 1: carrier c_0 as `ZeroAtInftyContinuousMap N R` | standing | N is discrete, so every function is continuous, and `cocompact N = atTop`, so "zero at infinity" is "tends to 0". The norm is the sup norm. This is the book's c_0 (indexing from 0). |
| T carrier target l^1 as `lp (fun _ => R) 1` | standing | The space of absolutely summable real sequences with the sum norm, Brezis's l^1. |
| T linear (additive and homogeneous) | standing | Follows from the printed uniqueness of u (u depends linearly on phi); standard. |
| T isometric (norm_map) | source | "||u||_1 = ||phi||_{(c_0)*}". |
| T bijective (the equivalence's inverse) | standing | Surjectivity is not printed in 11.19; it is Holder's inequality (5) with p = infinity, printed on p. 357, plus the book's use of (c_0)* = l^1 in 11.21. The Lean claim is stronger than the printed one and true. |
| phi : StrongDual R c_0 (universal) | source | "any phi in (c_0)*". |
| x : c_0 (universal) | source | "for all x in c_0". |
| phi x = tsum n, (T phi) n * x n | source | The representation <phi, x> = sum u_k x_k with u = T phi. |
| Uniqueness of u | source | Not asserted in the Lean text but a consequence of it: if u' also represents phi, test on the unit vectors e_n (which lie in c_0) to get u'_n = phi(e_n) = (T phi)_n. So the Lean statement implies the printed one. |

## Constants and witnesses

The conclusion is an existence statement for the single map T, which may depend on nothing (no parameters). The book gives, for each phi, the unique u = (phi(e_k)); T is that assignment, so it matches.

## Traps

- Junk `tsum`: `tsum` is 0 when the series is not summable. Here (T phi) is in l^1 and x is bounded (sup norm finite), so |(T phi)_n x_n| <= ||x|| |(T phi)_n| and the series is absolutely summable. The junk branch cannot occur, so the equation is the genuine one. Not vacuous: the equation is non-trivial (it pins T).
- `sSup`/`eLpNorm`/`finrank`: none occur.
- Topology: the dual is the strong dual (operator norm), the book's (c_0)*, not weak-star.
- Restriction: none. The real scalars and both spaces are exactly the book's. The Lean states more (isometric linear bijection) than 11.19 prints, all true.
- Extra hypotheses: none.
- Mathlib restatement: no (Mathlib has no `c_0`-dual theorem); no `restates_mathlib`.
- Standalone Statement: symbols are defined; the `T phi` notation is explained; fine. The Statement says "Banach space c_0" without naming the norm; it is the sup norm, standard.
- Fidelity section: accurate (11.19 on p. 359; indexing from 0 noted).

Verdict: PASS

The Lean conclusion implies the printed representation, uniqueness and norm equality, and adds surjectivity, which is the standard converse with Holder's inequality (5); no hypothesis is added and no junk branch of `tsum` can occur.
