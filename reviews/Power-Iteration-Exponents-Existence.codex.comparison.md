# Fidelity comparison: Power-Iteration-Exponents-Existence

Source premises reconstructed before opening the Lean or challenge

Source: GPV, *Regularity Theory for Mean-Field Game Systems* (2016),
`literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 4; bibliography key
`GPV` checked in `bibliography/mfgv10_nn.bib`. The chapter opening, printed p. 35,
fixes the unit torus, a smooth drift b, a finite time interval [0,T], and the
forward equation m_t + div(bm) = Δm. Unless weak solutions are explicitly
mentioned, solutions are positive and smooth. Initial data are smooth,
nonnegative, and have mass one. Space integrals use torus volume. These are
standing assumptions, not extra information inferred from the Lean.

Remark 4.16, p. 43: for d>2, p>d/2 and r>2p/(2p−d), there exist θ,q>1 satisfying (4.22), (4.23), (4.26), with κ supplied by (4.23). These choices depend only on d,p,r; q is forced by conjugacy and θ by rκ=1.

Source reconstruction recorded before statement inspection. Only citation-location searches in notes preceded it; no other audit comparison was consulted.

## Audit result

Verdict: PASS

The source, note and Lean agree: given d>2, p>d/2 and
r>2p/(2p−d), choose θ,q,κ with θ>1, 1<q<d/(d−2), the stated κ formula,
conjugacy and rκ=1. The additional witness κ merely names the formula from
(4.23); it introduces no arbitrary solution-dependent constant.

Independent construction: set q=p/(p−1) and
θ=1+[r(2p−d)/p−2]/d; set κ=1/r. The input inequalities give p>1,
2p−d>0, r>1, θ>1 and the strict q range. Substitution gives
κ=(d+2q−dq)/(q((θ−1)d+2)), and both equations in (4.26).
Thus the witnesses depend only on d,p,r, as the source requires. The strict
r threshold is necessary for θ>1 with that formula; at equality θ=1.

The example d=3,p=2,r=10 gives θ=2,q=2,κ=1/10. Every division is by a
positive number under the assumptions; no totalized-zero arithmetic or
vacuity is used. There are no project-defined bundles, derivatives or integrals
in this statement, and it proves exactly the source's existence claim.

Inspection: `vault/PDEBase/FokkerPlanck/Power-Iteration-Exponents-Existence.md`, its Statement and Fidelity sections, and the following actual declarations:

- `lean/PDEBase/FokkerPlanck/PowerIteration.lean:215` and `Challenges/PDEBase/FokkerPlanck/PowerIteration.lean:57`: `powerIteration_exponents_exist`.

Their signatures match after whitespace normalization; this includes every hypothesis and conclusion, not merely theorem names. No new challenge check was run.

Binder inventory for `powerIteration_exponents_exist` (repeated local dummy names have the indicated role at every occurrence):

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `p : ℝ` | source |
| `r : ℝ` | source |
| `hd : 2 < (d : ℝ)` | source |
| `hp : (d : ℝ) / 2 < p` | source |
| `hr : 2 * p / (2 * p - (d : ℝ)) < r` | source |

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
