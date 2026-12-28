# Fidelity audit: GPSM16-Lemma-Parameters

## Source reconstruction (written before reading the statement or Lean)

Checked `literature/papers/GomesPimentelSanchezMorgado2016/super-April2015.tex`,
Lemma `techlemma`, lines 1303–1321, and definitions at lines 439–450;
bibliography key `gomesTimedependentMeanfieldGames2016a`.
For every spatial dimension d>2, real mu with 0≤mu<1, and real alpha with
0<alpha<2/(d(1+mu)-2), there exist beta0,theta,thetatilde,nu,nutilde with
1≤beta0<d(1+mu)/(d(1+mu)-2), theta,thetatilde>1, and nu,nutilde in [0,1].
Here alpha>0 is the standing A4 assumption (lines 333–337), not printed
again in the lemma. Define r(theta)=(d(theta-1)+2)/2,
beta(nu,theta)=theta beta0/(theta+nu-theta nu),
p(nu,theta)=beta(nu,theta)/alpha. The witnesses must satisfy
p(nu,theta)>d, p(nutilde,thetatilde)>d/2, and
2(1+mu)alpha/((1-mu)beta0) times
(r(theta)nu/theta+r(thetatilde)nutilde/thetatilde)<1.
Witnesses depend only on d,mu,alpha; no PDE solution, regularization epsilon,
or prior witness is quantified as a hypothesis. mu=0 is explicitly included.
All denominators are positive under the displayed ranges: in particular
theta+nu-theta nu=theta(1-nu)+nu≥1.

Verdict: PASS

The note, actual theorem at
`examples/GomesPimentelSanchezMorgado2016/lean/Papers/GomesPimentelSanchezMorgado2016/ParameterLemma.lean:149`,
and standalone challenge reproduce Lemma 7.2's complete parameter conclusion.
The standing alpha>0 assumption is explicit, mu=0 remains included, and the
real-dimension extension is valid by the independent argument below.

## Binder and constraint inventory

No project-defined structures, bundles, or predicates occur; all formulas
are expanded in the target. Conclusion witnesses and constraints are listed
too, so no quantifier or range is hidden in the long conjunction.

| Binder or hypothesis | Classification |
|---|---|
| `d : ℝ` | ruled (plan.md section 14, scalar algebra generalization; proof below) |
| `μ : ℝ` | source |
| `α : ℝ` | source |
| `hd : 2 < d` | source |
| `hμ₀ : 0 ≤ μ` | source |
| `hμ₁ : μ < 1` | source |
| `hα₀ : 0 < α` | standing |
| `hα : α < 2 / (d * (1 + μ) - 2)` | source |
| Existential `β₀ : ℝ` | source |
| Existential `θ : ℝ` | source |
| Existential `θ' : ℝ` | source |
| Existential `υ : ℝ` | source |
| Existential `υ' : ℝ` | source |
| `1 ≤ β₀` | source |
| `β₀ < d * (1 + μ) / (d * (1 + μ) - 2)` | source |
| `1 < θ` | source |
| `1 < θ'` | source |
| `0 ≤ υ` | source |
| `υ ≤ 1` | source |
| `0 ≤ υ'` | source |
| `υ' ≤ 1` | source |
| `d < θ * β₀ / (θ + υ - θ * υ) / α` | source |
| `d / 2 < θ' * β₀ / (θ' + υ' - θ' * υ') / α` | source |
| Closing exponent `2(1+μ)α/((1-μ)β₀) * (r υ/θ + r' υ'/θ') < 1`, with expanded r,r' | source |

## Source against note; note against Lean

The source lemma omits alpha>0 locally; A4 supplies it. For alpha<0 the
positive beta numerator would give p<0, and at alpha=0 ordinary p is
undefined (Lean p=0). Thus it would be incorrect to remove this standing
assumption. Conversely no Hamiltonian, density, regularized solution,
or additional PDE assumption has been imported into this scalar result.

The primed parameters denote the tilded source parameters, not derivatives.
Left-associated division `(θ*β₀/(θ+υ-θ*υ))/α` equals the note's quotient
by `(θ+υ-θ*υ)*α`. The factor 2(1+μ), the denominator 1-μ, both terms of
the closing exponent, and both distinct lower bounds p>d and p'>d/2 are
present. Theorem 2.1's additional p>1 follows because d>2, and p'>1 follows
from d/2>1. There is no missing extra constraint.

## Independent proof, witness dependence, and real d

Set M=1+μ in [1,2), w=α(dM-2) in (0,2), and fix θ'=2. We need choose
θ>1 and υ,υ' in [0,1] satisfying
(θ+υ-θυ)w<Mθ and (υ+υ')w<2-M. Three choices prove these directly:

* If w≤2-M, take θ=2, υ=1/2, υ'=1/4. The first left side is 3w/2<2M,
  since w≤2-M≤M and M>0; the second is 3w/4<2-M.
* If 2-M<w≤M, put B=2-M, θ=2, υ=B/(2w), υ'=B/(4w).
  The first left side is 2w-B/2<2M; the second is 3B/4<B.
* If M<w<2, put t=w+2-2M>0, υ=t/(2w), υ'=(2-w)/(4w),
  θ=1+t/(2-w). Both υ and υ' lie in (0,1).
  The first inequality is θ(M-w+υw)>υw, where
  M-w+υw=(2-w)/2 and θ(2-w)/2=(2-w+t)/2>t/2=υw.
  The second left side is (w+6-4M)/4<2-M because w<2.

Let K=dM/(dM-2)>1. Choose lambda<1 sufficiently close to 1 and set
β₀=K lambda. At lambda=1 the first inequality above gives p>d.
For p', its denominator θ'+υ'-θ'υ'≤θ', hence
p'≥dM/w>d/2. Also r(θ)/θ≤d/2 and r(θ')/θ'≤d/2 for d>2, so the
closing exponent at lambda=1 is at most
w(υ+υ')/(2-M)<1. All bounds are strict and continuous in lambda;
we may choose lambda in (1/K,1) close enough to 1 to preserve them and
obtain 1<β₀<K. This proves the full conclusion for every real d>2,
including μ=0. It uses no integer counting, so section 14 permits the
scalar extension. All five witnesses depend only on d,μ,α; there is no
claim of uniform choices in those parameters and no dependence on epsilon,
a PDE solution, or an outside quantified variable.

## Vacuity, definitions, endpoints, and known traps

An exact rational witness is d=3, μ=0, α=1/4, β₀=2, θ=θ'=2,
υ=υ'=0. Then p=p'=8, β₀<3, and the closing exponent is 0<1.
The hypotheses and every conclusion constraint are satisfiable.
For all allowed witnesses, dM-2>0, β₀≥1, θ,θ'>1, 1-μ>0,
α>0, and θ+υ-θυ=θ(1-υ)+υ≥1 (likewise primed).
No zero denominator is possible; r and r' exceed 1. These are actual
finite real exponents. There is no fallback, derivative, integral,
quotient representative, or arbitrary `Classical.choose` in the statement.
The inlined r and p definitions have correct bodies, real carriers,
representative independence, exact source characterization, and no
choice dependence on the stated domain.

The endpoints υ=0,1, υ'=0,1 and μ=0 are retained. μ=1 and α=0 cause
singular denominators and do not give the stated inequalities. d>2 and
the strict upper bound on α are exactly those of this printed lemma;
this note does not present it as a maximal classification of the algebraic
feasible set. It proves the entire printed parameter conclusion, not the
paper's PDE existence theorem. The usual compact-support, L-infinity dual,
vector-space target, and L1 weak-convergence traps are inapplicable.
The proof misprints in the source (including the proof's μ>0) are already
listed in `paper_registry/misprints/GomesPimentelSanchezMorgado2016.md`;
none was silently used to narrow the statement.

## Mechanical warnings and verification limits

The read-only coherence command emitted the warning that this proved result's
`GPSM16-PARAMETER-LEMMA` task is still open. That is a task-status inconsistency, not a hidden
hypothesis or an unproved proposition being assumed. It emitted no
argument-free Prop warning for this statement. The global failures were
stale built book and status editions; the global upstream-note backlog was
422. None was changed. I checked the actual source and challenge text;
this audit does not claim a fresh compilation, kernel replay, or challenge
run. The note's existing formal-evidence label is distinct from this
fidelity verdict.
