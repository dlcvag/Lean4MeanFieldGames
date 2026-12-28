# GU-Euclidean-Growth-Suffices — independent fidelity audit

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

Assumptions 3–6 (lines 640–665, 712–721) use the same growth data.
For successive a.e. points and then all momenta and densities, they
bound respectively the changes in density at fixed point, in point at
zero density, in both point and density (with a single nondecreasing
factor $R(m)\ge1$), and the remainder after subtracting the zero-density
and zero-momentum values at two other points. None is a prerequisite
of Assumption 2. A change of norm for basic growth must keep both
exponents and use one constant for all three estimates and the moment.

Verdict: PASS

The target converts basic growth and all four additional bounds with a
single new set of data, without an extra premise on the input. This is a
project lemma, identified as such in both the tags and Fidelity. The cited
paper supplies the two normalizations and the estimates being compared.
The quotation about adding a constant begins at line 616, just before
the cited lines 618–623 containing the normalized bounds. The corresponding
statement for $R$ is at line 665. The paper does not print this lemma.

## Binders and fields

E2 through E6 denote, in order, `EuclideanPowerGrowth`,
`EuclideanNoDensityHighOrder`, `EuclideanNoTimeSpaceHighOrder`,
`EuclideanHighestOrderFree` and `EuclideanJointHighOrderFree`.
Shared parameters are listed once with their scope. The field rows also
give the proof arguments of the corresponding `.mk` constructors.
N2 through N6 denote the corresponding `Hypothesis…` structures
with the maximum norm. Their common parameters are the same $d,T,H,D_pH$,
with the gradient implicit in N3–N6. The four latter structures are
indexed by the very same N2 witness.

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
| h, the E2 hypothesis for those inputs | source |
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
| Existential hpow of type N2, chosen before the four implications | ruled (docs/SPEC_CHANGES.md, 26 December 2026, GomesUcer2026) |
| N2.C, the new uniform constant | source |
| N2.α, momentum exponent | source |
| N2.β, density exponent | source |
| N2.V, normalized potential | source |
| N2.hC, positive output constant | source |
| N2.hα, exponent greater than one | source |
| N2.hβ, exponent greater than one | source |
| N2.V_memLp, conjugate exponent on Q | source |
| N2.V_ge_one, a.e. lower bound one | source |
| N2.V_integral_le, conjugate moment at most the new constant | source |
| N2.H_zero_momentum_upper, normalized upper bound | source |
| N2.DpH_upper, maximum norm gradient estimate | ruled (docs/SPEC_CHANGES.md, 26 December 2026, GomesUcer2026) |
| N2.H_lower, maximum norm coercivity estimate | ruled (docs/SPEC_CHANGES.md, 26 December 2026, GomesUcer2026) |
| C ≤ hpow.C | standing |
| hpow.α = α | source |
| hpow.β = β | source |
| hpow.V equals the field z ↦ V z + 1 | ruled (docs/SPEC_CHANGES.md, 26 December 2026, GomesUcer2026) |
| E3 antecedent at original data | source |
| N3.bound, normalized density deviation | ruled (docs/SPEC_CHANGES.md, 26 December 2026, GomesUcer2026) |
| E4 antecedent at original data | source |
| N4.bound, normalized two-point deviation | ruled (docs/SPEC_CHANGES.md, 26 December 2026, GomesUcer2026) |
| E5 antecedent at original data | source |
| Nonempty N5, existence of a normalized witness | typing |
| N5.R, the output modulus | source |
| N5.R_monotone, nondecreasing on the half-line | source |
| N5.R_ge_one, normalized there | source |
| N5.bound, normalized deviation with new exponent | ruled (docs/SPEC_CHANGES.md, 26 December 2026, GomesUcer2026) |
| E6 antecedent at original data | source |
| N6.bound, normalized three-point remainder | ruled (docs/SPEC_CHANGES.md, 26 December 2026, GomesUcer2026) |
| hpow parameter in each of N3, N4, N5, N6, fixing all shared data | source |
| z in the pointwise field equality and the moment integral | typing |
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

## Source and scope

The bibliography key `gomesExistenceStructureFirstOrder2026` matches
arXiv:2606.28378. The labels for basic growth and deviations refer to
the statements at lines 608–622, 640–646, 648–655, 659–665 and 712–721.
Using $V\ge0$ and $R\ge0$ before normalization includes all the paper's
normalized inputs. The lemma also covers deviations already valid for
such unnormalized data. Section 2.1 permits enlargement of constants.
The proof below checks the direction of that operation for the powered
bounds, where simply increasing an exponent on a base below one could
otherwise give a smaller right side.

The paper works with an actual gradient. This lemma transports estimates
on two given fields, so no regularity, periodicity, derivative identity,
monotonicity of the Hamiltonian or boundary data are needed. The same
calculation applies to arbitrary fields and to zero-dimensional momentum
space, where both lengths vanish. This generality lets the comparison
apply directly to the estimates used with Problem 1. It supplies no
missing hypotheses of that problem.

## Note against challenge and solution

In `examples/GomesUcer2026` I compared
`Challenges/Papers/GomesUcer2026/Supplementary.lean:557–566` with
`lean/Papers/GomesUcer2026/Supplementary.lean:100–110`. The signatures
agree, including the implicit dimension, and the target is listed in
`Challenges/Papers/GomesUcer2026/Supplementary.json`. The solution invokes
`exists_powerGrowth_of_euclidean_aux` in `SupplementNorms.lean:125`.
The Euclidean definitions match `Spec/Supplementary.lean:45–91` and the
normalized definitions match both `Spec/Definitions.lean` and the main
challenge. In particular no positive-dimension instance or lower bound
on $C$ other than positivity is inherited from another theorem.

E2 is the only growth premise. The output is a full N2 record. It fixes
the potential by function equality everywhere and fixes the exponents
by equality. Each of four independent implications then takes the
original Euclidean bound to its normalized counterpart for that record.
N3 compares $H_z(p,m)$ with $H_z(p,0)$ and N4 compares $H_z(p,0)$ with
$H_w(p,0)$. Both use the power $k$. N5 compares $H_z(p,m)$ with
$H_w(p,0)$ using power $a$ inside the sum. N6 subtracts $H_w(p,0)$
and $H_y(0,m)$ from $H_z(p,m)$ and uses power $k$ inside the sum with
$M$ and all three potentials. N5 and N6 use $1-1/C'$ on the entire
sum. All zero inputs, the order of the a.e. quantifiers and the
universal momentum and density scopes are preserved. The finite
intersection of the E2 full-measure sets is still full. No null set
has to be chosen after fixing a momentum or a density.

**Witness dependence.** For every $d,T,H,D_pH,C,a,b,V$ satisfying E2,
the witness may depend on these data and the proof of E2. It precedes
every optional hypothesis. In fact $C'$ needs only $C,d,a$ and the
$b'$ moment of $V+1$ on this cylinder. It is independent of every
evaluation point, $p,m$ and the optional modulus. N5 is a data type,
so `Nonempty` requires a real witness including all three proofs
about its function. The function can depend on the input modulus
when E5 is supplied and is uniform in the points and momentum.
No estimate asks for a dimension-independent constant or demands
preservation of the old $R$. These dependencies agree with the note
and the paper's uniformity convention.

## Independent proof sketch

Write $W=V+1$, $N=\|p\|_\infty$, $K=(d+1)^a$ and take
$$
 I=\int_Q W^{b'},\qquad C'=CK+I+1.
$$
The cylinder has finite measure. Therefore $W\in L^{b'}$, $W\ge1$
a.e., and $I$ is finite and nonnegative. Thus $C'\ge CK\ge C$,
$C'\ge1$ and $I\le C'$. On a null cylinder all the a.e. clauses are
automatic, and a constant one suffices for the modulus. Otherwise
choose one point where the E2 bounds hold for every density. At zero
momentum they imply $(1/C-C)M\le2CV_z$. Sending $m$ to infinity gives
$C\ge1$ since $b>1$ and $V_z$ is finite.

The finite sum of squares gives $N\le P\le(d+1)N$, so
$P^r\le K N^r$ for $r=a-1,k,a$. In the upper bound at zero momentum
$-M/C$ increases with $C$ and $CV_z\le C'W_z$. In the lower bound
$N^a/C'\le P^a/C$ and the subtracted term increases. For the gradient,
the output length is bounded by the input Euclidean length. Each term
on the old right is bounded by $K$ times the corresponding new term
before the prefactor, since $s>0$. This also proves the two unpowered
deviation estimates, at each relevant point outside the null sets.

For 5 and 6 let $X$ be the old base, $Y$ the corresponding new base.
Then $0\le X\le KY$, $Y\ge1$ and $0\le e=1-1/C\le e'=1-1/C'<1$.
Consequently
$$
 X^e\le (KY)^e=K^eY^e\le K Y^{e'}.
$$
This includes $e=0$ with the zeroth power equal to one, as specified
in the input note. Multiplying by $C$ absorbs $K$ into $C'$. For 5,
replace $R$ by $R+1$, which remains nondecreasing and is at least one
on the required half-line. This proves all four conclusions together.

## Integrity of the comparison

- **Definitions and representatives.** The half-open cell with restricted
  volume represents the flat torus for these estimates. Finite coordinate
  vectors carry the maximum norm, while `euclNorm` computes the square
  root of the sum of squares. Changes to $V$ on null sets preserve the
  bounds point by point a.e. and the moment. For a different representative
  the required output is exactly that representative plus one. Changes to
  the other fields outside a common full set of space-time points also do
  not matter. Values of $R$ for negative densities are immaterial.
- **Junk and endpoints.** Positivity excludes division by zero and
  truncation of the conjugate exponent. The sign hypotheses and the
  argument for $C$ justify the powers even at vacuum. The moment involves
  an integrable function by `MemLp` and a.e. positivity. No default
  derivative, arbitrary representative or choice of an undefined value
  proves a bound. No endpoint allowed by the source is excluded.
- **Nonvacuity.** With $T=1$, $d=2$, $a=b=C=2$, $V=1/2$ and
  $H_z(p,m)=P^2-m$, the gradient is $2p$ and the E2 inequalities hold.
  The four absolute deviations are $m,0,m,0$. Take $R(m)=1+m$ for
  $m\ge0$ in E5. Its base is at least one. All antecedents hold at
  once, and $p=(1,1)$ distinguishes the two norms.
- **Readability and strength.** These are explicit cylinder estimates
  with a finite-dimensional vector target. There is no support, duality
  or weak compactness argument. The lemma proves the advertised direction
  for every optional bound. One nuance in “Why it matters” is that the
  extra conclusion of `weak_exists` in `MainTheorems.lean:448` is
  conditional on N3 for the chosen record. The N3 implication here
  supplies precisely that premise from E3. The resulting regularity
  depends only on the exponents among the growth data.
- **Mechanical check.** `mfg.py coherence` printed no statement warning
  or nullary proposition warning. It reported a mismatch for
  `book/Papers/GomesUcer2026/GU-Euclidean-Growth-Suffices.tex`.
  That copy still conditions 5 and 6 on $C\ge1$ or $V\ge1$ a.e.
  The current note, challenge and solution omit this redundant condition.
  The nonempty and null cylinder cases above justify its removal.
