# Fidelity comparison: Fokker-Planck-Power-Interpolation

Source premises reconstructed before opening the Lean or challenge

Source: GPV, *Regularity Theory for Mean-Field Game Systems* (2016),
`literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 4; bibliography key
`GPV` checked in `bibliography/mfgv10_nn.bib`. The chapter opening, printed p. 35,
fixes the unit torus, a smooth drift b, a finite time interval [0,T], and the
forward equation m_t + div(bm) = Δm. Unless weak solutions are explicitly
mentioned, solutions are positive and smooth. Initial data are smooth,
nonnegative, and have mass one. Space integrals use torus volume. These are
standing assumptions, not extra information inferred from the Lean.

Lemma 4.14 proof, p. 42, (4.24): smooth nonnegative unit-mass density; d>2, θ>1, β_n>1, β_{n+1}=θβ_n, 1<q<d/(d−2), κ=(d+2q−dq)/(q((θ−1)d+2)). Its q moment at exponent β_{n+1} is bounded by the β_n moment to θκ times the critical Sobolev moment to (d−2)(1−κ)/d. Pure Hölder does not require mass one or periodicity.

Source reconstruction recorded before statement inspection. Only citation-location searches in notes preceded it; no other audit comparison was consulted.

## Audit result

Verdict: PASS

The note and Lean are precisely the Hölder calculation (4.24), before any
Sobolev inequality. Dropping smoothness, periodicity and unit mass, and allowing
βn>0 rather than βn>1, is disclosed and justified under plan.md section 14:
let B=θβn, S=dB/(d−2), and κ as stated. Direct algebra gives
1/(qB)=κ/βn+(1−κ)/S. Equivalently qθκ+q(1−κ)(d−2)/d=1.
Apply Hölder to m^(qB) factored into powers of m^βn and m^S, with these
positive reciprocal exponents, and raise to 1/q. The resulting factors are
exactly (∫m^βn)^(θκ) and (∫m^S)^((d−2)(1−κ)/d), as in Lean.
This proof works even for βn<1; it does not invoke a false Banach-norm
interpolation theorem for a quasi-norm.

The coefficient is one, independent of m. Under the source's strict q range,
0<κ<1 and all denominators are positive. All powers have positive exponents;
continuity of nonnegative m on the compact closed cell makes their integrals
finite, including when m vanishes. There is no derivative fallback. The
constant m=c>0 gives equality c^B on both sides. This is explicitly an
interpolation step, not a substitute for Lemma 4.14's Sobolev estimate.

Inspection: `vault/PDEBase/FokkerPlanck/Fokker-Planck-Power-Interpolation.md`, its Statement and Fidelity sections, and the following actual declarations:

- `lean/PDEBase/FokkerPlanck/PowerIteration.lean:549` and `Challenges/PDEBase/FokkerPlanck/PowerIteration.lean:137`: `fokker_planck_power_interpolation`.

Their signatures match after whitespace normalization; this includes every hypothesis and conclusion, not merely theorem names. No new challenge check was run.

Binder inventory for `fokker_planck_power_interpolation` (repeated local dummy names have the indicated role at every occurrence):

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
| `hq1 : 1 < q` | source |
| `hq2 : q < (d : ℝ) / ((d : ℝ) - 2)` | source |
| `hβn : 0 < βn` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hβnext : βnext = θ * βn` | source |
| `hκ : κ = ((d : ℝ) + 2 * q - (d : ℝ) * q) / (q * ((θ - 1) * (d : ℝ) + 2))` | source |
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
