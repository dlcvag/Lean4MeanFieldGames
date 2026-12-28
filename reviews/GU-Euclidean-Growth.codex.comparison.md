# GU-Euclidean-Growth — independent fidelity audit

## Premises reconstructed from the paper

I checked the registry hash of `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex`
(v1, available under the main checkout). Problem 1 and §§2.1–2.2, lines
200–205, 498–505, 525–527 and 602–622, give the following setting.

Fix a spatial dimension $d$, a positive finite horizon $T$, and Lebesgue
measure on $Q=(0,T)\times\mathbb T^d$. Take a Lebesgue measurable real
Hamiltonian on $Q\times\mathbb R^d\times[0,\infty)$. At almost every $z=(t,x)$,
$H_z$ and its actual momentum gradient are continuous jointly in $(p,m)$,
including $m=0$. The continuous nonnegative initial distribution and
$C^1$ terminal cost of the problem do not occur in these bounds.
Monotonicity is a separate assumption.

Fix real $a=\alpha>1$, $b=\beta>1$. Write $b'=b/(b-1)$, $s=(a-1)/a$,
$k=a(b-1)/b$, $M=m^{b-1}$, $P=|p|_2$. Assumption 2 requires some
uniform $C>0$ and nonnegative $V\in L^{b'}(Q)$, normalized by $V\ge1$
a.e. and $\int_Q V^{b'}\le C$. For a.e. $z$, simultaneously for every
$p\in\mathbb R^d$ and $m\ge0$, one has

- $H_z(0,m)\le -M/C+CV_z$,
- $|D_pH_z(p,m)|_2\le C(P^{a-1}+m^{s(b-1)}+V_z^s)$,
- $H_z(p,m)\ge P^a/C-C(M+V_z)$.

The constant can be increased uniformly (§2.1). The source uses ordinary
Euclidean lengths. Its growth conditions do not themselves state a theorem
converting to a different norm.

Each of Assumptions 3–6 (lines 640–665, 712–721) adds its own bound to
Assumption 2 with the same data. The following points are quantified
successively a.e. in $Q$, before all momenta and all nonnegative densities
where present. Put $e=1-1/C$.

1. At $z$, $|H_z(p,m)-H_z(p,0)|\le C(P^k+M+V_z)$.
2. At $z,w$, $|H_z(p,0)-H_w(p,0)|\le C(P^k+V_z+V_w)$ for all $p$.
3. There is one nondecreasing $R:[0,\infty)\to[1,\infty)$ such that at
   $z,w$, $|H_z(p,m)-H_w(p,0)|\le CR(m)(P^a+V_z+V_w)^e$.
4. At $z,w,y$, $|H_z(p,m)-H_w(p,0)-H_y(0,m)|\le
   C(P^k+M+V_z+V_w+V_y)^e$.

Verdict: PASS

The five predicates give the bounds in the paper with the indicated
normalizations postponed. The note expressly requires Assumption 2 when
using any of 3–6. This qualification matters because the last four Lean
structures encode the additional inequalities alone.

## Binders and fields

E2 through E6 denote, in order, `EuclideanPowerGrowth`,
`EuclideanNoDensityHighOrder`, `EuclideanNoTimeSpaceHighOrder`,
`EuclideanHighestOrderFree` and `EuclideanJointHighOrderFree`.
Shared parameters are listed once with their scope. The field rows also
give the proof arguments of the corresponding `.mk` constructors.

| Binder or hypothesis | Classification |
|---|---|
| Implicit natural dimension d throughout | standing |
| euclNorm argument p in Point d | source |
| Sum index i in Fin d | typing |
| T real, allowing the empty cylinder as well | ruled (plan.md section 14, concrete cylinder estimates) |
| H, scalar field in z, p and m, used throughout | standing |
| DpH, vector field in z, p and m, supplied to basic growth | standing |
| C, common constant in E2–E6 | source |
| α, common momentum exponent in E2–E6 | source |
| β, density exponent in E2, E3, E4, E6 | source |
| V, common real space-time field in E2–E6 | source |
| E2.C_pos, C positive | source |
| E2.one_lt_α, α greater than one | source |
| E2.one_lt_β, β greater than one | source |
| E2.V_memLp, exponent β/(β−1) on Q | source |
| E2.V_nonneg, V nonnegative a.e. on Q | source |
| E2.upper, H at zero momentum | source |
| E2.gradient_upper, Euclidean gradient estimate | source |
| E2.lower, Euclidean coercivity estimate | source |
| E3.bound, change from m to zero | source |
| E4.bound, change of point at zero density | source |
| E5.exists_bound, one modulus and the two-point estimate | source |
| E5 existential R on the nonnegative half-line | source |
| E5 monotonicity on that half-line | source |
| E5 nonnegativity there | source |
| E5 inequality with exponent 1−1/C and multiplier C R(m) | source |
| E6.bound, three-point remainder | source |
| z, first a.e. point in each pointwise field | source |
| z′, second a.e. point for bounds 4 and 5 | source |
| zb, second a.e. point for bound 6 | source |
| zt, third a.e. point for bound 6 | source |
| p, every momentum in gradient, lower and bounds 3–6 | source |
| m, every density in basic bounds, 3, 5, 6 and modulus sign bounds | source |
| 0 ≤ m in each such quantifier, including vacuum | source |
| First argument of modulus monotonicity in [0,∞) | source |
| Second argument of modulus monotonicity in [0,∞) | source |
| Order of those two arguments in monotonicity | source |

## Source, note and Lean

The bibliography key `gomesExistenceStructureFirstOrder2026` identifies
arXiv:2606.28378. All five labels in Fidelity occur at the cited assumptions.
In particular lines 609–616 require only nonnegativity and membership for
the input potential, and line 660 starts with a nonnegative modulus.
The paper then works with normalized data. The note extracts the earlier
conditions and postpones normalization, as its summary says. This also
lets one start the deviation estimates with an unnormalized potential.
Every normalized source witness is covered. Conversely the sufficiency
lemma gives normalized estimates with one enlarged constant. There is
no claim of equality for each fixed choice of constants.

I compared `examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Supplementary.lean:45–91`
with the note and the identical block in
`examples/GomesUcer2026/Challenges/Papers/GomesUcer2026/Supplementary.lean:452–498`.
There is no independent theorem target for this definition. The three
E2 estimates have separate a.e. quantifiers. Intersecting their finitely
many full-measure sets with the sign condition recovers exactly the common
set of the paper. No exceptional set may depend on $p$ or $m$.
E3–E6 use the indicated one, two, two and three nested a.e. quantifiers.
In E5 the existential is outside both points. Its formula has no explicit
$b$, so the omitted parameter imposes no change on the shared E2 data.

## Definition checks

**Bodies — pass.** The finite sum of squares under the nonnegative square
root gives $P$, including zero for an empty sum. E2 uses that length on
both sides of the gradient estimate, the exponent $s(b-1)$ on density,
and $P^a/C$ in the lower bound. E3 and E4 have $P^k$ and differ in exactly
the zero-density evaluations and potential terms displayed above. E5
raises the full sum with $P^a$, leaving $CR(m)$ outside. E6 subtracts
both terms, with zero momentum only in the last, and raises the whole
sum containing $P^k$, $M$ and three potentials. Each constructor takes
exactly its listed fields.

**Carriers — pass.** `Point d` is a real coordinate vector. The ambient
maximum norm does not enter the square-root formula. All five structures
are predicates on supplied data. Witnessing E2 for some $C,V$ at fixed
$a,b$ expresses the paper's existential requirement. Problem 1 supplies
regularity separately, in particular `ProblemSetting.hasFDerivAt_H_p`
in `Spec/Definitions.lean`. These estimates can be checked on two given
functions without deducing differentiability. Extending functions off
the half-open unit cell, to negative densities or outside the time
interval costs nothing since these values are never required. This
proves the same interpretation for arbitrary supplied fields. For
$T\le0$ the cylinder is empty, the a.e. bounds are automatic, $V$ has
zero seminorm and a constant modulus works. The scalar conditions of
E2 persist. No genuine positive horizon is removed.

**Representatives — pass.** Restricted volume on the half-open cell
models torus Lebesgue measure. Changing $V$ on a null set leaves
`MemLp` and every bound unchanged by avoiding that set at each point.
For $H,D_pH$ the analogous statement requires agreement outside one
exceptional set of points for all arguments. Merely agreeing a.e. in
the product with momentum and density would lose evaluations at zero.
There is no such quotient. The modulus is pointwise on the half-line.

**Characterization — pass in the stated scope.** The note describes E2
together with each chosen additional bound. The supplementary theorem
requires E2 and reuses its parameters in every antecedent. E3 alone,
for example, holds for $H=0$, $a=b=2$, $C=V=1$, whereas the upper
bound of E2 fails for $m>1$. The note and the Lean docstrings distinguish
the additional bounds from the full assumptions. No equation, solution
existence claim or implication among the deviations is being substituted.

**Choice and junk values — pass.** There is no selected representative,
default derivative, integral fallback or choice of a particular modulus.
The denominator $b-1$ is positive, as are $a,b,C$. Thus the conjugate
exponent survives `ENNReal.ofReal` unchanged. The power bases are
nonnegative a.e. On a nonempty cylinder take one good $z$ and compare
the two bounds at $p=0$. Since $M$ is unbounded, $(1/C-C)M\le2CV_z$
forces $C\ge1$. Thus $0\le e<1$. At $e=0$ the power is the constant
one, including at a zero base as explicitly described in Fidelity.
Normalized source bases in E5 and E6 are strictly positive. Using the
bare predicates outside E2 could expose totalized arithmetic, but no
such interpretation is required here.

## Nonvacuity, readability and mechanical checks

Take $T=1$, $d=2$, $a=b=C=2$, $V=1/2$ and $H_z(p,m)=P^2-m$ with
actual gradient $2p$. The basic bounds follow from $2P\le
2(P+\sqrt m+\sqrt{V_z})$ and the scalar inequalities above. The
absolute deviations are $m,0,m,0$ in order. In E5 take $R(m)=1+m$
on the half-line, since its powered base is at least one. All four
conditions therefore hold together on a positive-measure cylinder.
The estimates are readable finite-dimensional inequalities. No support,
duality or weak compactness principle is used, and the vector target is
explicitly finite-dimensional.

`mfg.py coherence` gave no disguised-theorem or other statement warning.
It reported that `book/Papers/GomesUcer2026/GU-Euclidean-Growth.tex`
does not match the note. The generated text lacks the note's explicit
requirement that 3–6 are additional to 2. This is a material difference
for readers of that copy. The verdict concerns the current note and Lean.
