# Fidelity comparison (codex)

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/Tran2021/chapter1-HJ.tex:1264–1345`, section
“Introduction to the classical Bernstein method,” equations `Lec7-Cvarepsilon`,
`Lec7-u-0`, and `Lec7-coercivity of H`.
The ambient space is finite-dimensional real Euclidean space R^n. Space x and
momentum p range independently over all R^n. H(x,p) is real valued and C^2
jointly. For every R>0, H and D_p H are bounded and uniformly continuous on
R^n × B(0,R); bounds and continuity moduli may depend on R and H, not x or p
inside the strip. The coercivity condition means: for every real threshold M
there is a radius R such that every x and every p with |p| sufficiently large
satisfy H(x,p)^2/2 + D_x H(x,p)·p > M. The radius is uniform in x and in the
direction of p. The Euclidean gradient is the vector representing the derivative
covector by the inner product.

The initial datum u_0 is C^2 on R^n with finite C^2 norm (function, gradient,
and Hessian all bounded). For each epsilon>0 the equation is
u_t + H(x,D_x u) = epsilon Delta_x u for all x and t>0, with
u(x,0)=u_0(x). The source describes the solution as smooth enough with bounded
gradient, initially possibly depending on epsilon. Its estimate theorem takes
epsilon in (0,1) and gives one constant independent of epsilon and of (x,t)
on R^n × [0,infinity). Differentiation in time and space and the parabolic
comparison principle are used in the proof. The source does not at this point
print separate definitions named heat regular, closed solution, or global
solution; any such bundles must be identified as auxiliary encodings and their
extra regularity accounted for, not attributed verbatim to the source.

## Binder and field inventory

| Binder or hypothesis | Classification |
|---|---|
| n : Nat; Eucl n = EuclideanSpace R (Fin n) | standing |
| hjPhi.H : Eucl n → Eucl n → R | source |
| hjPhi.x : Eucl n | source |
| hjPhi.p : Eucl n | source |
| IsCoercivePhi.H | source |
| every threshold N : R | source |
| exists radius R : R | source |
| hypothesis 0 ≤ R | typing |
| every x : Eucl n, uniformly in x | source |
| every p : Eucl n | source |
| hypothesis R ≤ norm p | source |

## Comparison

`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:62` and `:67` match the note's
formula and quantifiers. Direction (p,0) differentiates position, not momentum.
The real coefficient is 1/2, and H is squared. R may depend on H,N,n, never x
or the direction of p. Non-strict inequalities recover the strict limit by
increasing N and the radius. Taking infimum over x is encoded without using
an infimum of an unbounded set in R.

The source assumes H is smooth. The note expressly discloses totalization:
outside differentiability, fderiv is zero. It does not pretend this implies
smoothness. On the source domain the formula is precisely D_xH·p.

## Separate definition verdicts

- Body: PASS for hjPhi and IsCoercivePhi.
- Carrier/type: PASS, real functions on finite-dimensional Euclidean space.
- Representative independence: PASS, pointwise functions, no quotient.
- Characterization: PASS on the source smooth domain; the nonsmooth extension
  is explicitly disclosed, not claimed to be a classical derivative.
- Arbitrary choice/junk: PASS on that domain. Outside it the deterministic zero
  fallback exists and is explicitly acknowledged by the note.

Nonvacuity: in positive dimension H=norm(p)^2 gives Phi=norm(p)^4/2, so choosing
R large proves coercivity. H=0 fails with N=1 and arbitrarily large p.
Boundary qualification: at n=0 all vectors have norm zero; R=1 makes the tail
empty, so every H is coercive. The note's illustrative assertion that H=0 is
not coercive needs the usual positive-dimensional reading, just as the
quadratic-in-x counterexample in Bounded-Hamiltonian does. The definition and
main quantified Statement agree even at n=0; this observation does not
invalidate their equivalence. Coherence printed no note-specific finding.


## General checks and mechanical output

These are definitions, not existence or estimate theorems. No challenge is
listed. Naming a solution class does not prove existence or uniqueness.
No integrals, compact-support identification, L-infinity dual identification,
weak L1 compactness or infinite-dimensional vector target occur. Those known
traps are inapplicable. None of these predicates is an argument-free Prop.

`mfg.py coherence` was run without `--write`: it reported a stale ledger and
missing coverage for generated constructors, but no argument-free Prop warning.
All relevant constructor fields are expanded in this comparison. Such coverage
findings do not introduce hidden mathematical assumptions. The comparison was
checked with `mfg.py audit-form`; no audit records were changed.

Verdict: PASS
