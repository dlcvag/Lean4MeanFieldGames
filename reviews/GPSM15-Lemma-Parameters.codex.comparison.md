# Fidelity audit: GPSM15-Lemma-Parameters

## Source reconstruction (written before reading the statement or Lean)

Checked `literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex`,
lines 515–538, Lemma `techlemma` and following threshold remark, and the
referenced constraints in section 10 (lines 1663–1764, 1776–1786,
1891–1894). Bibliography: `gomesTimeDependentMeanFieldGames2015`.
The lemma fixes a spatial dimension d>2 and the Hamiltonian exponent gamma.
The PDE standing assumptions include alpha>0 (A4, line 423) and
1+1/(d+1)<gamma<2 (lines 483,491); the subsequent algebraic remark explicitly
uses only 1<gamma<2. The lemma asserts that there exists alpha_(gamma,d)
STRICTLY ABOVE the displayed rational expression R(d,gamma), such that for
each positive alpha below that threshold, auxiliary parameters can be chosen.
They include beta0 in [1,d/(d-2)), theta>1, nu,zeta,lambda in [0,1],
a=(alpha+1)/(1-nu),
b=d(alpha+1)beta0 theta/((alpha+1)d nu+theta beta0(d-2)(1-nu)),
p>d/2, r=p(d(theta-1)+2)/(2p-d),
(b/a)((a-alpha)/alpha)>d/2;
1/ptilde=(1-zeta)/((1+1/alpha)d/(d-2))+zeta/(b/alpha),
1/rtilde=(1-zeta)/(1+1/alpha)+zeta/(a/alpha),
ptilde(rtilde-1)/rtilde>d/2;
1/(2(gamma-1)r)=lambda/gamma+(1-lambda)/F,
1/(2(gamma-1)p)=lambda/gamma+(1-lambda)/G,
F/gamma=a/alpha, G/gamma=b/alpha.
The two closing exponents must be strictly less than 1:
(1-lambda)(gamma-1)(4zeta-gamma zeta)/(2-gamma) times
r nu alpha(1-1/theta)/(beta0(theta-1)), and the same product with
(2+gamma zeta)/gamma replacing (4zeta-gamma zeta)/(2-gamma).
All auxiliary parameters may depend on d,gamma,alpha; the threshold depends
only on d,gamma. The following remark asserts R(d,gamma)>2/(d-2)
for every d>2 and 1<gamma<2. No PDE solution is a premise of these purely
algebraic assertions. The nu=1 endpoint makes a infinite rather than a
finite real quotient; a finite-real transcription must handle this explicitly.

Verdict: PASS

This passes as the explicitly disclosed restricted result alpha<T, not as
formalization of the full printed Lemma 2.1. Its restriction is stated in
the Statement and explained precisely in Fidelity. The owner selected
Theorems A and B (rather than the stronger Theorem C) in the recorded
19 November update in `docs/drafts/2026-11-18-gpsm-lemma-2-1.md`, section 8.
The actual theorem at solution `ParameterLemma.lean:689`, its standalone
challenge, and the note match. The complete source lemma remains stronger.

## Binder and definition inventory

No project-defined structure or bundle occurs. `Admissible` is an
existential conjunction; every witness and every constituent is listed
below to expose its full content. The equation labels refer to the source
reconstruction above, with published equation numbers checked against the
local PDF `LPDE_A_903574.pdf`.

| Binder or hypothesis | Classification |
|---|---|
| Theorem `d : ℝ` | ruled (plan.md section 14, scalar algebra generalization; independent sketch below) |
| Theorem `γ : ℝ` | source |
| Theorem `α : ℝ` | source |
| `hd : 2 < d` | source |
| `hγ₁ : 1 < γ`, extending below the PDE's stronger A7 lower bound | ruled (plan.md section 14, scalar algebra generalization; sketch below) |
| `hγ₂ : γ < 2` | standing |
| `hα : 0 < α` | standing |
| `h : α < threshold d γ` | ruled (plan.md section 7, disclosed restricted cases; owner decision recorded in docs/drafts/2026-11-18-gpsm-lemma-2-1.md section 8) |
| `threshold` parameter `d : ℝ` | ruled (plan.md section 14, scalar algebra generalization) |
| `threshold` parameter `γ : ℝ` | source |
| `Admissible` parameter `d : ℝ` | ruled (plan.md section 14, scalar algebra generalization) |
| `Admissible` parameter `γ : ℝ` | source |
| `Admissible` parameter `α : ℝ` | source |
| Existential `β₀ : ℝ`, included in the auxiliary choices | ruled (owner decision recorded in docs/drafts/2026-11-18-gpsm-lemma-2-1.md section 8, Theorem A) |
| Existential `lam : ℝ` | source |
| Existential `ζ : ℝ` | source |
| Existential `υ : ℝ` | source |
| Existential `θ : ℝ` | source |
| Existential `a : ℝ` | source |
| Existential `b : ℝ` | source |
| Existential `r : ℝ` | source |
| Existential `r' : ℝ` | source |
| Existential `p : ℝ` | source |
| Existential `p' : ℝ` | source |
| Existential `F : ℝ` | source |
| Existential `G : ℝ` | source |
| `1 ≤ β₀` | standing |
| `β₀ < d / (d - 2)` | standing |
| `0 ≤ υ` | source |
| `υ < 1` (finite a, replacing the undefined endpoint) | ruled (owner decision recorded in docs/drafts/2026-11-18-gpsm-lemma-2-1.md section 8, Theorem A) |
| `1 < θ` | source |
| Equation (36) for b | source |
| Equation (36) for a | source |
| `d / 2 < p` | source |
| Equation (37) for r | source |
| Equation (38), `d/2 < (b/a)((a-α)/α)` | source |
| `0 ≤ ζ` | source |
| `ζ ≤ 1` | source |
| Equation (39), `d/2 < p'((r'-1)/r')` | source |
| Equation (40) for `1/p'` | source |
| Equation (41) for `1/r'` | source |
| `0 ≤ lam` | source |
| `lam ≤ 1` | source |
| Equation (42), reciprocal time interpolation | source |
| Equation (43), reciprocal space interpolation | source |
| Equation (45), `F/γ = a/α` | source |
| Equation (46), `G/γ = b/α` | source |
| Equation (49), first closing exponent strictly below 1 | source |
| Equation (50), second closing exponent strictly below 1 | source |

## Source against note; note against Lean

The source requires some alpha_star>T and feasibility for every positive
alpha<alpha_star. The target only proves feasibility for alpha<T and does
not quantify alpha_star at all. The note explicitly acknowledges this,
and the recorded owner decision selects precisely this smaller target.
Section 7 allows such disclosed stepping stones. This pass must not count
as coverage of the stronger source lemma. In particular alpha=T is not
claimed; the note explains the proof's boundary obstruction and the
separate perturbation needed to reach T and beyond, and says that stronger
argument is not formalized. This is a recorded, disclosed unfinished scope,
not a claim that the mathematical endpoint is false.

The source's beta0 is a selectable interpolation exponent from section 10,
whose estimates are available for every beta0 in [1,d/(d-2)). The printed
lemma omits it from its witness list. The note discloses its existential
reading and the recorded Theorem A makes that choice explicit. No claim
of witnesses uniform in a preassigned beta0 is made. The finite-real
condition υ<1 also avoids an undefined source quotient. It does not remove
a finite admissible tuple: with the Lean fallback at υ=1 equation (36)
would force a=0, and (38) would have left side 0, contradicting d/2>1.
The parameter lemma needs no PDE solution or Hamiltonian hypotheses.

`threshold d γ` is the printed rational expression in precisely that
argument order; the prose writes T(γ,d). The challenge's `threshold` and
`Admissible` bodies were compared against the solution's Spec definitions
and are identical. Every equation in the note's linked admissibility
definition matches the source labels and the actual conjunction. In
particular the first closing numerator is 4ζ-γζ as in the printed
condition, not the different expression in a proof display (already
recorded in the misprint list). Both closing inequalities are strict.
There is no assumed `Admissible` premise, hidden claim of feasibility,
or argument-free Prop in the target's local statement closure.

## Independent proof sketch for the generalized algebraic statement

The following verifies that real d and the larger gamma range cause no
problem; it is not an appeal to compilation. Set c=2(γ-1)/γ in (0,1),
ρb=2(2-γ)/(γ(4-γ)) in (0,1), and A=α(d-2).

If A<2, take β₀=1, lam=ζ=υ=0, θ=2(α+1)/(cαd),
a=α+1, b=d(α+1)/(d-2), r=a/(cα), p=b/(cα),
r'=a/α, p'=b/α, F=γa/α, G=γb/α. Then θ>1 because
α(cd-2)<α(d-2)<2. Direct cancellation verifies all equalities;
(38) and (39) both reduce to A<2, and both closing exponents are zero.

For A≥2, set lam=0 and ζ=1 and seek positive ρ<ρb and σ>0. Write
W=d-2+dρ and set a=1/σ, b=d/(σW), r=a/(cα), p=b/(cα),
r'=a/α, p'=b/α, F=γa/α, G=γb/α,
υ=1-(α+1)σ, θ=2/(cαdσ)-ρ, β₀=υ/(θρσ).
Substitution turns the two closing exponents into
γ(4-γ)ρ/(2(2-γ)) and (2+γ)ρ/2, both <1 for ρ<ρb.
The remaining requirements reduce to

* 0<σ<min(2/(αd(1+ρ)),1/(α+1));
* σ((d-2)(α+1)-dρ²)>d-2-2ρ/(cα);
* σ(d(α+1)-dρ²)≤d-2ρ/(cα).

These are ordinary scalar inequalities. If cA/2<ρb, choose ρ=cA/2
and σ=1/(d(α+1)). The middle right side is zero; the final right side
is 2 and its left side is at most 1. The remaining strict inequalities
follow from ρ<1 and A≥2.

Otherwise put
q(ρ)=2d(1/c-1)ρ²+d(2/c-α(d-2))ρ-(d-2)(α(d-2)-2).
Expanding the printed quotient gives
q(ρb)=(d-2)(d(1+ρb)-2)(T-α)>0.
Since q(0)≤0, choose ρ<ρb sufficiently close to ρb with q(ρ)>0;
then 2ρ<cA. Let
L=(d-2-2ρ/(cα))/((d-2)(α+1)-dρ²),
U=2/(αd(1+ρ)), and
V=(d-2ρ/(cα))/(d(α+1)-dρ²).
The denominators are positive: A≥2 implies
(d-2)(α+1)≥d>dρ². Cross multiplication gives L<U from q(ρ)>0.
It also gives L<V and L<1/(α+1) from cαdρ<2(α+1).
For completeness that last bound follows from q(ρ)≥0: set
N=2(d-2)-2dρ²+2dρ(1+ρ)/c, so α≤N/((d-2)(d(1+ρ)-2)).
If c dρ≤2 it is immediate. Otherwise the identity

2(d-2)(d(1+ρ)-2)-(c dρ-2)N
=2d[(d-2)(1-ρ²)(1+ρ(1-c))
    +2ρ((1-ρ)+(1-c)((1+ρ)/c-ρ²))] > 0

proves it. Thus 0<L<min(U,V,1/(α+1)), and an interior σ supplies
all witnesses. Every equality and sign argument above works for real d>2
and all 1<γ<2. This justifies the section 14 classifications without
pretending the source's geometric dimension was already real.
All thirteen witnesses depend only on d,γ,α; there is no epsilon,
solution-dependent quantity, or uniformity assertion hidden in the result.

## Vacuity, junk values, and definition verdicts

At d=3, γ=3/2, α=1, the threshold is 346/135. Exact rational substitution
checks the tuple
(β₀,lam,ζ,υ,θ,a,b,r,r',p,p',F,G)
=(1,0,0,0,2,2,6,3,2,9,6,3,9)
against every constituent of `Admissible`. Thus both the hypotheses and
conclusion have concrete nondegenerate examples.

For all allowed d,γ,α and all admissible witnesses, α,d-2,γ,γ-1,2-γ,
β₀,θ,θ-1,1-υ and 2p-d are strictly positive. The denominator of b
is positive, giving a≥α+1>α and b>0. In fact a≥α+1>1 and
b>1, since 1/b is the convex combination of
(d-2)/(d(α+1)) and 1/(θβ₀), both less than 1. From (38),
(b/α)(1-α/a)>d/2, hence b/α>d/2>1. Consequently F=γa/α>1,
G=γb/α>1, p>d/2>1, and
r=[p/(2p-d)](d(θ-1)+2)>(d(θ-1)+2)/2>1.
Equation (41) has right side a convex combination of α/(α+1) and α/a,
both in (0,1); therefore r'>1. Equation (40) has a positive right side,
so p'>0; (39) then forces p'>d/2>1. In particular no unspoken Lebesgue
exponent range is violated even though the definition does not repeat
these derived lower bounds. None of the reciprocal equations can be
satisfied using a zero or negative fallback.

For `threshold`, the denominator is
(d-2)(4-γ)(γ-1)γ[d(4+2γ-γ²)-2γ(4-γ)]>0,
since 4+2γ-γ²>4 and 2γ(4-γ)<8. Its body, carrier, representative
independence, exact characterization, and absence of arbitrary choice all
PASS on the theorem's domain; the dependency note explicitly explains its
zero-division convention outside that domain.
For `Admissible`, body: PASS (all the designated algebraic constraints);
carrier/type: PASS (real scalar exponents, with the recorded finite-a
interpretation); representative independence: PASS (no quotient);
characterization: PASS on the stated d,γ,α domain under the disclosed
beta0 reading; arbitrary choice: PASS (existential witnesses, not a
choice-defined predicate). No fderiv, integral, or analytic norm occurs.
The usual compact-support, L-infinity-duality, vector-target, and L1
compactness traps do not arise. The long predicate is readable through
its equation-by-equation dependency note. The omitted stronger source
threshold is explicitly accounted for above, rather than hidden by the
predicate's name.

## Mechanical warnings and verification limits

The read-only coherence command warned:
`GPSM15-Lemma-Parameters is proved, but task GPSM15-PARAMETER-LEMMA is open`.
That concerns task bookkeeping, not any assumption of the theorem. It
printed no argument-free Prop warning for this statement; `Admissible`
has three explicit real arguments and a fully expanded existential body.
The global failures concerned stale built book/status editions, plus a
global notice of 422 missing upstream notes. No record or generated file
was changed. This audit checked actual signatures, definitions, source
constraints, and exact example arithmetic; it did not run a new build,
challenge checker, or kernel replay.
