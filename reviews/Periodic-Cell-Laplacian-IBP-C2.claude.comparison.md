# Fidelity audit (claude, claude-audit-2): Periodic-Cell-Laplacian-IBP-C2

## Premises (from the source, before the Lean)

The note's source is Gomes, Pimentel and Voskanyan 2016, Chapter 1, Section 1.1.5, Theorem 1.3 (printed p. 13, text read). That proof integrates by parts on the torus (it multiplies the equations by u-tilde and m-tilde and "integrates by parts"), but the book does not state Green's first identity as a lemma; the note's Fidelity says exactly this ("standard periodic Green's first identity ... used in" Theorem 1.3). So this is a standard-mathematics statement, compared against standard mathematics: for u in C^2(R^d) and v in C^1(R^d), both Z^d-periodic, the integral over the unit cell of (Laplacian of u) v equals minus the integral over the cell of the sum of d_i u d_i v. Proof: each term d_i(d_i u v) integrates to zero over the cell (periodic, continuous, fundamental theorem of calculus in x_i plus Fubini on the cube, the boundary terms cancel by periodicity), and d_i(d_i u v) = d_i d_i u v + d_i u d_i v; sum over i.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| d natural number | source | Dimension of the torus T^d |
| u, v : R^d to R | source | The periodic functions of the identity |
| IsPeriodic u, IsPeriodic v (invariance under integer lattice translations) | source | Z^d-periodicity, the torus setting of the book |
| ContDiff 2 u | source | u of class C^2 (needed for the Laplacian, classical) |
| ContDiff 1 v | source | v of class C^1 (a C^1 test function suffices) |

## Theorem verdicts

- Conclusion: integral over the half-open cell (0,1]^d of spatialLaplacian u times v equals minus the integral of the sum of partialDeriv i u times partialDeriv i v. The integral over (0,1]^d versus [0,1]^d is the same (boundary null). Both integrands are continuous on the compact closure of the cell hence integrable, so no integral junk. d = 0: the cell is the whole one-point space, both sides are 0.
- Definitions used: spatialLaplacian is the sum of d_i d_i u by partialDeriv defined as the Frechet derivative in the i-th direction; for ContDiff 2 u these are the genuine classical derivatives everywhere, so no fderiv junk; IsPeriodic is lattice invariance; euclideanCell is the half-open unit cell.
- Constants and witnesses: none. Vacuity: u, v constant satisfy the hypotheses, and non-constant examples exist (sines). No argument-free Prop in the closure.
- The statement is the classical Green identity on the torus, not a weak target.

Verdict: PASS
