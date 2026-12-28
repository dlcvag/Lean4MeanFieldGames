# Fidelity comparison: Fokker-Planck-Divergence-Holder-Step

Source premises reconstructed before opening the Lean or challenge

Source: GPV, *Regularity Theory for Mean-Field Game Systems* (2016),
`literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 4; bibliography key
`GPV` checked in `bibliography/mfgv10_nn.bib`. The chapter opening, printed p. 35,
fixes the unit torus, a smooth drift b, a finite time interval [0,T], and the
forward equation m_t + div(bm) = Δm. Unless weak solutions are explicitly
mentioned, solutions are positive and smooth. Initial data are smooth,
nonnegative, and have mass one. Space integrals use torus volume. These are
standing assumptions, not extra information inferred from the Lean.

Theorem 4.11 proof, pp. 39–40, (4.13)–(4.14): for d>2, β_n≥0 below 2/(d−2), set β_{n+1}=2(β_n+1)/d and q_n=d(β_{n+1}+1)/(d−2). Interpolate the 2β_{n+1}+1 moment between moments β_n+1 and q_n. The high-moment power is β_{n+1}+1 and the low-moment factor before inserting its bound is explicit. This is a fixed-time inequality for a nonnegative smooth density.

Source reconstruction recorded before statement inspection. Only citation-location searches in notes preceded it; no other audit comparison was consulted.

## Audit result

Verdict: PASS

The note and Lean state the unabsorbed Hölder inequality behind (4.14), with
its low-moment factor explicit. The source's induction bound is not assumed
because it is not yet substituted. The formula remains true without the
source's upper bound β_n<2/(d−2), without periodicity and mass normalization,
and for continuous nonnegative functions. These are useful generalizations
under plan.md section 14, justified independently as follows. Put B=βnext.
Write m^(2B+1)=m^B m^(B+1) and apply Hölder with exponents d/2 and d/(d−2).
Since Bd/2=βn+1, its right side is exactly the two moments in the target.
Continuity on the compact closed cell provides their integrability; no PDE,
Sobolev regularity, or hidden density condition is needed.

The numerical factor is exactly one, independent of all data. d>2 makes both
Hölder exponents positive and conjugate and every displayed denominator
nonzero; βn≥0 implies B>0, so powers at m=0 are legitimate continuous powers.
There is no derivative or junk integral. The nonzero constant m=2 gives equality
(and m=0 is also admissible). For d=3,βn=0,B=2/3 both sides are 2^(7/3).
This is a genuine interpolation step explicitly labeled as such, not the
full divergence-integrability theorem.

Inspection: `vault/PDEBase/FokkerPlanck/Fokker-Planck-Divergence-Holder-Step.md`, its Statement and Fidelity sections, and the following actual declarations:

- `lean/PDEBase/FokkerPlanck/DivergenceBound.lean:368` and `Challenges/PDEBase/FokkerPlanck/DivergenceBound.lean:62`: `fokker_planck_divergence_holder_step`.

Their signatures match after whitespace normalization; this includes every hypothesis and conclusion, not merely theorem names. No new challenge check was run.

Binder inventory for `fokker_planck_divergence_holder_step` (repeated local dummy names have the indicated role at every occurrence):

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `βn : ℝ` | source |
| `βnext : ℝ` | source |
| `hd : 2 < (d : ℝ)` | source |
| `hβn : 0 ≤ βn` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hβnext : βnext = (2 / (d : ℝ)) * (βn + 1)` | source |
| `m : EuclideanSpace ℝ (Fin d) → ℝ` | source |
| `hm_cont : Continuous m` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hm_nonneg : ∀ x, 0 ≤ m x` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| local spatial binder x (including hypotheses, conclusions and integrals) | standing |
| local spatial dummy y in any derivative, where present | typing |
| euclideanCell coordinate binder i and conditions 0<x_i≤1 | standing |

Definition checks (dependencies, not separate definition targets):
`AnalysisBase.Domains.euclideanCell` is exactly {x : R^d : 0<x_i≤1 for all i}
(`lean/AnalysisBase/Spec/Domains/Torus.lean:43`), with ordinary Euclidean volume.
Its body and carrier pass; its volume is one, including the empty product when d=0.
It is a concrete set with no representative choice or fallback. Where periodicity
occurs, `IsPeriodic` means invariance under every integer vector, not compact
support (`lean/AnalysisBase/Spec/Domains/Torus.lean:27`). Its body, type,
characterization and independence of representatives pass. It has no fields
beyond its displayed universal condition and no arbitrary choice.

No additional project structure or bundle occurs in these signatures. The periodicity predicate, when used, is fully expanded above; a reference to the note Smooth-Periodic-Function does not insert a SmoothPeriodic structure binder into these theorems.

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
