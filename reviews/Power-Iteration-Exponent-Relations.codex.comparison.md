# Fidelity comparison: Power-Iteration-Exponent-Relations

Source premises reconstructed before opening the Lean or challenge

Source: GPV, *Regularity Theory for Mean-Field Game Systems* (2016),
`literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 4; bibliography key
`GPV` checked in `bibliography/mfgv10_nn.bib`. The chapter opening, printed p. 35,
fixes the unit torus, a smooth drift b, a finite time interval [0,T], and the
forward equation m_t + div(bm) = Δm. Unless weak solutions are explicitly
mentioned, solutions are positive and smooth. Initial data are smooth,
nonnegative, and have mass one. Space integrals use torus volume. These are
standing assumptions, not extra information inferred from the Lean.

Section 4.4.2, pp. 42–43: d>2, θ>1, β_n>1, β_{n+1}=θβ_n; choose 1<q<d/(d−2). Solve 1/(qβ_{n+1})=κ/β_n+(d−2)(1−κ)/(dβ_{n+1}) to obtain (4.23). It gives 0<κ<1. Define p=q/(q−1), r=1/κ, rprime=1/(1−κ); each exceeds one and 1/p+1/q=1, rκ=1, rprime(1−κ)=1. The identity itself only needs β_n>0.

Source reconstruction recorded before statement inspection. Only citation-location searches in notes preceded it; no other audit comparison was consulted.

## Audit result

Verdict: PASS

All three note items match their respective Lean declarations. The first is an
equivalence for arbitrary real κ and only q>1 (it correctly does not require
the upper q bound there); the second adds that bound to prove 0<κ<1; the
third assumes both equations of (4.26) and proves all five stated conclusions.
The book prints the interpolation relation and κ formula and uses these
positivities in the following Young argument, so these are explicit algebraic
consequences of the cited source, not an unrelated unsourced theorem.

Independent algebra: clear qβnext with βnext=θβn>0 to get
κ q((θ−1)d+2)=d−q(d−2). This proves the equivalence for every βn>0,
justifying that generalization under plan.md section 14. For the bounds, the
right side is positive by q<d/(d−2); the denominator is positive, and its
difference from the numerator is d(qθ−1)>0. In item 3, conjugacy yields
1/p=1−1/q>0, hence p>0 even in Lean's total field (p=0 cannot satisfy it),
and p=q/(q−1)>d/2>1. Also r=1/κ>1 and
1/r+(1−κ)=1. The other reciprocal exceeds one because 0<1−κ<1.

There are no constants or existential choices; every result is determined by
the input exponents. No integral or derivative occurs. Nonzero denominators
are justified by the inequalities, not by Lean's zero-inverse convention.
The simultaneous witness d=3,θ=2,q=2,βn=1,βnext=2,κ=1/10,p=2,r=10
checks both algebra and nonvacuity. These are the intended exponent facts,
with readable real-number hypotheses and no hidden bundle.

Inspection: `vault/PDEBase/FokkerPlanck/Power-Iteration-Exponent-Relations.md`, its Statement and Fidelity sections, and the following actual declarations:

- `lean/PDEBase/FokkerPlanck/PowerIteration.lean:112` and `Challenges/PDEBase/FokkerPlanck/PowerIteration.lean:28`: `powerIteration_kappa_eq`.
- `lean/PDEBase/FokkerPlanck/PowerIteration.lean:150` and `Challenges/PDEBase/FokkerPlanck/PowerIteration.lean:38`: `powerIteration_kappa_bounds`.
- `lean/PDEBase/FokkerPlanck/PowerIteration.lean:170` and `Challenges/PDEBase/FokkerPlanck/PowerIteration.lean:47`: `powerIteration_exponents_valid`.

Their signatures match after whitespace normalization; this includes every hypothesis and conclusion, not merely theorem names. No new challenge check was run.

Binder inventory for `powerIteration_kappa_eq` (repeated local dummy names have the indicated role at every occurrence):

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `θ : ℝ` | source |
| `q : ℝ` | source |
| `βn : ℝ` | source |
| `βnext : ℝ` | source |
| `κ : ℝ` | source |
| `hd : 2 < (d : ℝ)` | source |
| `hθ : 1 < θ` | source |
| `hq : 1 < q` | source |
| `hβn : 0 < βn` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hβnext : βnext = θ * βn` | source |

Binder inventory for `powerIteration_kappa_bounds` (repeated local dummy names have the indicated role at every occurrence):

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `θ : ℝ` | source |
| `q : ℝ` | source |
| `κ : ℝ` | source |
| `hd : 2 < (d : ℝ)` | source |
| `hθ : 1 < θ` | source |
| `hq1 : 1 < q` | source |
| `hq2 : q < (d : ℝ) / ((d : ℝ) - 2)` | source |
| `hκ : κ = ((d : ℝ) + 2 * q - (d : ℝ) * q) / (q * ((θ - 1) * (d : ℝ) + 2))` | source |

Binder inventory for `powerIteration_exponents_valid` (repeated local dummy names have the indicated role at every occurrence):

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `θ : ℝ` | source |
| `q : ℝ` | source |
| `κ : ℝ` | source |
| `p : ℝ` | source |
| `r : ℝ` | source |
| `hd : 2 < (d : ℝ)` | source |
| `hθ : 1 < θ` | source |
| `hq1 : 1 < q` | source |
| `hq2 : q < (d : ℝ) / ((d : ℝ) - 2)` | source |
| `hκ : κ = ((d : ℝ) + 2 * q - (d : ℝ) * q) / (q * ((θ - 1) * (d : ℝ) + 2))` | source |
| `hpq : 1 / p + 1 / q = 1` | source |
| `hrκ : r * κ = 1` | source |

Definitions: only ordinary real arithmetic and finite natural dimension occur in these signatures. There are no project-defined structures or bundled hypotheses to unfold; real inverses are safe for the reasons above.

Mechanical warnings: `mfg.py coherence` was run without `--write`. It reported
no warning for this statement or its local definition closure, including no
argument-free Prop assumption. Its only two failures were stale built book and
status editions; it also reported the project-wide upstream-note inventory.
These do not certify mathematical fidelity and were not repaired in this audit.

Readability and known traps: real scalar functions and finite-dimensional
Euclidean vectors have their standard meanings. There is no claim about the
dual of L-infinity, weak sequential compactness from an L1 bound, or compact
support relative to a restricted measure. There is no unspecified vector-valued
Banach-space hypothesis. Any weak-target limitation is discussed explicitly
above. This is a statement audit, not a new kernel replay or build.

Validation: checked with `mfg.py audit-form`. No audit/approval/review record was
made, and no other system's comparison was read.
