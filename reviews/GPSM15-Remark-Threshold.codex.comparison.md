# Fidelity audit: GPSM15-Remark-Threshold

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

The displayed inequality following Lemma 2.1, the note, the actual solution
wrapper at `ParameterLemma.lean:694`, and the challenge agree. The only
mathematical enlargement is allowing real d>2, independently justified
below. In particular the inequality concerns the printed rational lower
bound T, not the unspecified larger number alpha_(gamma,d).

## Binder inventory

| Binder or hypothesis | Classification |
|---|---|
| `d : ℝ` | ruled (plan.md section 14, scalar algebra generalization; proof below) |
| `γ : ℝ` | source |
| `hd : 2 < d` | source |
| `hγ₁ : 1 < γ` | source |
| `hγ₂ : γ < 2` | source |
| `threshold` argument `d : ℝ` | ruled (plan.md section 14, scalar algebra generalization) |
| `threshold` argument `γ : ℝ` | source |

There are no project structures, bundled hypotheses, additional implicit
parameters, witnesses, or unspecified constants.

## Source against note; note against Lean

The source at lines 527–532 explicitly uses 1<γ<2 even though its PDE
assumptions elsewhere impose a smaller range. The note preserves both
strict endpoints and says in Fidelity that d is real. `threshold d γ`
uses the reverse argument order from the prose's T(γ,d), but each call
supplies the correct arguments. The rational numerator and denominator
match the source term by term. The challenge and Spec copies of
`threshold` were compared programmatically and are identical.

## Independent proof and junk-value check

Put s=4+2γ-γ² and D=d s-2γ(4-γ). Then s>4 and
2γ(4-γ)<8, hence D>4d-8>0. Rewriting the printed denominator gives
(d-2)(4-γ)(γ-1)γD, a strictly positive number. Expansion over this common
denominator gives

T-2/(d-2) = 2d(2-γ)²s / [γ(d-2)(4-γ)(γ-1)D] > 0.

This algebra uses d>2, not integrality of d, and holds throughout 1<γ<2.
It independently verifies the real-dimension generalization allowed by
plan.md section 14: it is a scalar algebraic lemma used for the paper's
exponent choices, not a claim about geometry in a nonintegral dimension.

Thus neither division by d-2 nor the threshold denominator uses Lean's
zero-division fallback. At d=3, γ=3/2 exact rational arithmetic gives
T=346/135>2, showing satisfiability. The endpoints d=2 and γ=1 are poles;
at γ=2, T=2/(d-2), so the strict conclusion fails. Omitting these endpoints
is mathematically necessary for this assertion. It claims no limiting
uniform gap as γ tends to 2.

## Definition review and remaining traps

For `threshold`, body: PASS (the printed quotient); carrier/type: PASS
(real scalar arithmetic, generalized d explicitly acknowledged);
representative independence: PASS (no quotient representatives);
characterization: PASS (exact formula, not an arbitrary number below a
valid range); arbitrary choice: PASS on the theorem's domain (no choice,
no fallback). Outside that domain Lean totalizes division; the dependency
note `GPSM15-Threshold` explicitly discloses this, including d=2. The theorem
never uses such values. There is no integral, derivative, function-space
duality, compact-support condition, vector-valued completeness requirement,
or L1 compactness assertion. The result is readable and is exactly the
source's threshold remark, not a weaker proxy for it.

## Mechanical warnings and verification limits

The read-only coherence command emitted the warning that this proved result's
`GPSM15-THRESHOLD-REMARK` task is still open. That is a task-status inconsistency, not a hidden
hypothesis or an unproved proposition being assumed. It emitted no
argument-free Prop warning for this statement. The global failures were
stale built book and status editions; the global upstream-note backlog was
422. None was changed. I checked the actual source and challenge text;
this audit does not claim a fresh compilation, kernel replay, or challenge
run. The note's existing formal-evidence label is distinct from this
fidelity verdict.
