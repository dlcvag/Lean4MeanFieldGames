# Claude audit of Box-Gauss-Green

## Premises (source first)
Evans PDE App. C.2 Thm 1(ii)/Thm 2: for a C^1 field F on the closure of a domain, int_U div F = int_{dU} F.nu dS. Here the domain is a coordinate box B = prod [a_j,b_j] (a box analogue; boxes have corners, so not a literal C^1-boundary domain). F in C^1 up to the boundary; the boundary integral becomes the sum over coordinate faces of upper-face minus lower-face integrals of F_i. a <= b, equal endpoints allowed.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| n : N (ambient dimension n+1, n=0 allowed) | standing | dimension convention |
| a b : Fin (n+1) -> R | source |  |
| hle : a <= b | source | box nonempty/possibly degenerate |
| F : (Fin (n+1) -> R) -> Fin (n+1) -> R | source |  |
| hF : forall x in Icc a b, ContDiffAt R 1 F x | standing | project convention expressing C^1 of the closed box as C^1 on an ambient neighbourhood; for a box this is equivalent to Evans's C^1(closure) by the standard reflection extension, so it costs no generality in substance |

## Source against note / Lean
Statement: integral over the closed box of sum_i (fderiv F x)(e_i)_i equals the sum over i of upper minus lower face integrals, faces via insertNth/succAbove on Icc (a o succAbove) (b o succAbove). This is exactly Mathlib's divergence theorem with empty exceptional set; the identity is the classical coordinate Gauss-Green. Upper-minus-lower orientation equals the outward normal signs for nondegenerate boxes. Nothing weakened beyond the stated neighbourhood-regularity convention; no excess hypotheses.

## Vacuity / junk
hF gives genuine derivatives at box points, so fderiv is not a junk 0; integrands are continuous on a compact box, so integrals are genuine. Degenerate cases (collapsed side, n=0) are true degenerate cases. Hypotheses satisfiable (any smooth F).

## Weak targets
The full identity, not a lemma standing in for it.

Verdict: PASS
