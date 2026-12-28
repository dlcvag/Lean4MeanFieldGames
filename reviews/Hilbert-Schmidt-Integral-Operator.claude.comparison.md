# Fidelity audit (claude, claude-audit-2): Hilbert-Schmidt-Integral-Operator

## Premises (from the source, before the Lean)

Friedman 1982, Problem 4.4.9 (printed p. 138): for measure spaces (X, mu), (Y, nu) and a kernel K in L^2(X x Y, mu x nu), the operator (Af)(x) = integral of K(x,y) f(y) d nu(y) maps L^2(Y, nu) into L^2(X, mu) and is bounded. Section 6.9, eq. (6.9.1) (printed p. 237) uses the same integral operator on L^2(Omega), complex scalars. The product measure mu x nu and Fubini presuppose sigma-finite factors (the standing convention of the book's product-measure chapter). Quantifiers: K is fixed first, then f ranges over L^2(nu); the output is an a.e.-class and the bound is the L^2 norm of K times the L^2 norm of f.

## Note against source

Nothing restricted. The note adds sigma-finiteness (needed for the product measure) and allows real or complex scalars (generalization of the printed complex case, harmless; the real case is the same proof). The front matter lists no `sources`, but the Fidelity section cites Friedman and the cited problem does state the boundedness of this operator, so the citation is accurate.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| X, Y with MeasurableSpace | source | The measure spaces (X, mu), (Y, nu) of Problem 4.4.9 |
| mu, nu measures | source | The measures of the problem |
| SigmaFinite mu, SigmaFinite nu | standing | Convention for product measures and Fubini; the problem is only meaningful with it |
| RCLike scalar field | typing | Uniform treatment of R and C; the source uses complex scalars in 6.9 |
| K : X x Y -> scalar | source | The kernel K(x,y) |
| hK : MemLp K 2 (mu.prod nu) | source | K in L^2(X x Y, mu x nu) |
| f : Lp 2 nu (argument of the operator) | source | f in L^2(Y, nu) |

## Definition verdicts

- Body: the operator sends f to the class of x -> integral over y of K(x,y) f(y); proved linear (map_add, map_smul) and bounded by norm of the L^2 class of K (hilbertSchmidtLinearMap_bound), then packaged with mkContinuous. Correct.
- Carrier: Lp 2 nu to Lp 2 mu as a continuous linear map over the scalars. Correct.
- Well defined on classes: the integral for a fixed x depends only on f as a nu-a.e. class, so changing the representative of f changes nothing; changing the representative of K changes slices only on a mu-null set of x (Fubini), so the output class is unchanged. The output class is built with toLp of an explicitly proved MemLp function.
- Characterizes the source's meaning: yes, it is exactly the integral operator; it is the only candidate with that pointwise a.e. formula.
- Arbitrary choices: none. Junk integral values occur only at x where the slice K(x, .) is not in L^2(nu), a mu-null set (kernel_slice_memLp_ae); on all other x the integrand is integrable (section_integrable_and_inner), so the Bochner integral is the true integral. No Classical.choose beyond toLp.

## Vacuity, junk values, traps

Hypotheses are satisfiable (K = 0, or any bounded kernel on finite measure spaces). Division by zero and fderiv do not appear. Integral junk values are confined to a null set as above, and the Statement says integrability holds a.e., so it is read as mathematics without a hidden Lean convention. No scalar-duality or compactness trap is involved. No mechanical coherence warning applies (no argument-free Prop in the closure).

## Note against Lean

The Statement's norm bound is the Lean bound, with norm of K the L^2 norm of hK.toLp K. The auxiliary lemmas listed are all in the Spec file and correct as stated.

Verdict: PASS
