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
| covector ℓ : Eucl n →L[R] R | standing |
| map_add′: every covectors a,b, additivity | typing |
| map_smul′: every scalar c and covector a, homogeneity | typing |
| mkContinuous bound 1 and its inequality for every ℓ | typing |

## Comparison

The note cites no external source and explicitly describes a packaging of
Mathlib; Tran identifies covectors and gradients. Independently reconstruct
this map as v = sum_i ℓ(e_i)e_i. Expansion in the orthonormal basis proves
inner(v,w)=ℓ(w). Pairing the difference of two candidate vectors with itself
proves uniqueness. The formula proves linearity and norm preservation.

`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:53` uses the inverse of
`InnerProductSpace.toDual`, then `LinearMap.mkContinuous`. I checked the pinned
`Mathlib/Analysis/InnerProductSpace/Dual.lean:136`: toDual is the surjective
linear isometry associated to inner product. Over R its conjugate linearity
is real linearity. mkContinuous does not change its values.

## Separate definition verdicts

- Body: PASS, inverse Riesz map.
- Carrier/type: PASS, full continuous real dual of Euclidean space.
- Representative independence: PASS, no representative choices.
- Characterization: PASS by the basis formula and uniqueness above.
- Arbitrary choice/junk: PASS; the noncomputable inverse has a unique value.
  Internal choice cannot affect it. No derivative appears in this definition.

The bound is at most 1, correctly including norm 0 for n=0. The zero covector
maps to zero; coordinate evaluation maps to its basis vector. In the note's
application to differentiable f, fderiv is genuine and Riesz converts it to the
gradient. Coherence printed no finding specific to this note.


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
