# Fidelity comparison: Relative-Entropy-Interpolation

Source premises reconstructed before opening the Lean or challenge

Source: GPV, *Regularity Theory for Mean-Field Game Systems* (2016),
`literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 4; bibliography key
`GPV` checked in `bibliography/mfgv10_nn.bib`. The chapter opening, printed p. 35,
fixes the unit torus, a smooth drift b, a finite time interval [0,T], and the
forward equation m_t + div(bm) = Δm. Unless weak solutions are explicitly
mentioned, solutions are positive and smooth. Initial data are smooth,
nonnegative, and have mass one. Space integrals use torus volume. These are
standing assumptions, not extra information inferred from the Lean.

Lemma 4.24, p. 47: m>0 and ρ solve the same equation, ρ=θm. For q=pr/(r+p−1)>1 and r>1, ∫ρ^q≤C∫θ^pm+C∫m^r. The proof chooses 0<a<1, p=q/a and r=(q−a)/(1−a), and uses the pointwise Young bound with C=1. Nonnegative densities are the standing meaning here; the inequality alone needs no PDE.

Source reconstruction recorded before statement inspection. Only citation-location searches in notes preceded it; no other audit comparison was consulted.

## Audit result

Verdict: PASS

The note and Lean give the source proof's pointwise Young consequence with
constant one and then integrate. Its standing p>1 and nonnegative density
reading are confirmed by (4.36), (4.40)–(4.42) and the recorded deviation
GPV-4-24-STANDING in `paper_registry/GomesPimentelVoskanyan2016.toml:15`.
The note explicitly drops the PDE, periodicity, strict positivity and smoothness;
the generalization is permitted by plan.md section 14 and independently
verified by the calculation below. Parameters a,q,p,r are all explicit, and
p=q/a>1, r=(q−a)/(1−a)>1 imply q=pr/(r+p−1).

For X=θ^p m and Y=m^r, nonnegativity and the exponent equations give
ρ^q=X^aY^(1−a)≤aX+(1−a)Y≤X+Y. This remains valid at zero values, since
all relevant exponents are positive. Integrate on the cell. No PDE or mass
normalization is needed. This proof supplies the independent check of the
broader regularity class, rather than treating a removed hypothesis as harmless
without argument.

The numerical coefficient is exactly one, independent of all functions and
parameters. Continuous m,θ and their product ρ are bounded on the compact
closed cell, so the integrals are genuine. The only denominators a and 1−a
are positive; no quotient ρ/m is actually formed at m=0. m=θ=ρ=1 with
(a,q,p,r)=(1/2,2,4,3) is a witness. This is the full interpolation inequality
with the source's intended signs/exponent ranges, not an assumed conclusion.

Inspection: `vault/PDEBase/FokkerPlanck/Relative-Entropy-Interpolation.md`, its Statement and Fidelity sections, and the following actual declarations:

- `lean/PDEBase/FokkerPlanck/RelativeEntropyIntegral.lean:454` and `Challenges/PDEBase/FokkerPlanck/RelativeEntropyIntegral.lean:93`: `relativeEntropy_interpolation_le`.

Their signatures match after whitespace normalization; this includes every hypothesis and conclusion, not merely theorem names. No new challenge check was run.

Binder inventory for `relativeEntropy_interpolation_le` (repeated local dummy names have the indicated role at every occurrence):

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `a : ℝ` | source |
| `q : ℝ` | source |
| `p : ℝ` | source |
| `r : ℝ` | source |
| `ha0 : 0 < a` | source |
| `ha1 : a < 1` | source |
| `hq : 1 < q` | source |
| `hp_eq : p = q / a` | source |
| `hr_eq : r = (q - a) / (1 - a)` | source |
| `m : EuclideanSpace ℝ (Fin d) → ℝ` | source |
| `ρ : EuclideanSpace ℝ (Fin d) → ℝ` | source |
| `θ : EuclideanSpace ℝ (Fin d) → ℝ` | source |
| `hm_cont : Continuous m` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hθ_cont : Continuous θ` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hm_nonneg : ∀ x, 0 ≤ m x` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hθ_nonneg : ∀ x, 0 ≤ θ x` | standing |
| `hρ_eq : ∀ x, ρ x = θ x * m x` | source |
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
