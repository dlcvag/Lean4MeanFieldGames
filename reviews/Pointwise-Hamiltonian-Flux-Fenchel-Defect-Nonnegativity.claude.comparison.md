# Fidelity audit (claude, claude-audit-2): Pointwise-Hamiltonian-Flux-Fenchel-Defect-Nonnegativity

## Premises (from the source, before the Lean)

Gomes and Ricciardi (literature/papers/GomesRicciardi2026/final_version.tex, key gomesTimeDependentFirstOrder2024), in the proof that minimizers give solutions: with L the Lagrangian of H in the convention L(x,v) = sup over p of (-v.p - H(x,p)), the integrand of the duality gap is m times delta, delta = L(x, w/m) + H(x, grad v) + (w/m).grad v, and "by the Fenchel-Young inequality delta is at least 0; since m is at least 0, m delta is nonnegative" (read near the end of the proof of the converse direction, around lines 2111-2112 of the extracted tex). The perspective functional of Definition 2.4 is m L(x, w/m) on m greater than 0, 0 at (0,0) and plus infinity otherwise. Ekeland and Temam, Chapter I, Section 4, Proposition 4.1: the Fenchel (Young) inequality f(u) + f*(u*) at least <u,u*> (printed p. 18; the same standard fact). The note writes the same quantity with the opposite sign convention: L_note(v) = sup over q of (<v,q> - H(q)) and Phi(m,w) = m L_note(-w/m), which equals the paper's m L(w/m) since L_paper(v) = L_note(-v). So the statement is the pointwise Fenchel-Young inequality multiplied by m: for m at least 0 and finite Phi, 0 at most m H(p) + Phi(m,w) + <w,p>.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| E real inner product space (not assumed finite dimensional or complete) | ruled | Source has R^d; section 14 allows a general space where no geometry enters and the use is identified (the potential MFG formulations on bounded domains); the proof below is purely algebraic and works on any real inner product space |
| H : E to R, no convexity or growth | ruled | Source H is convex with growth; the inequality needs none of this (it is the definition of the supremum); section 14 generalization, proof below |
| m real with 0 at most m | source | m is a density, m at least 0 |
| w, p in E | source | Flux w and momentum p (the gradient of a test function) |
| hpersp : Phi(m,w) less than +infinity | source | Phi finite, which is the condition under which the gap integrand is finite (L(x,w/m) in L^1(m) in the paper) |

## Proof sketch (own, for the ruled rows)

If m = 0, finiteness forces w = 0 (otherwise Phi = +infinity) and Phi(0,0) = 0, so all three terms vanish. If m is greater than 0: set v = -w/m; by definition of the supremum, L_note(v) is at least <v,p> - H(p), a finite real, so L_note(v) is not minus infinity; finiteness of m L_note(v) rules out plus infinity, so L_note(v) = r is real, and r at least <-w/m, p> - H(p). Multiplying by m greater than 0: m r at least -<w,p> - m H(p), i.e. 0 at most m H(p) + m r + <w,p>. This is the claim.

## Verdicts

Statement true as written; constants none. Junk values: toReal of an extended real is evaluated only on a finite value (shown above: not bottom, not top) so it is the genuine value; the division m^{-1} is only evaluated for m greater than 0; no integrals or fderiv. Vacuity: E = R, H(p) = p^2/2, m = 1, w = -1, p = 1 (Phi = L(1) = 1/2 so the sum is 1/2 - 1 + 1/2 ... the defect value is nonnegative), and the case m = 0, w = 0. Convention check: the note's L_note(-w/m) matches the paper's L(w/m) as shown, so the statement is the paper's pointwise Fenchel-Young step. perspective and hamiltonianLagrangian are definitions in the Spec file with arguments (no argument-free Prop).

Verdict: PASS
