# Fidelity comparison: Fokker-Planck-Entropy-Fisher-Bound

Source premises reconstructed before opening the Lean or challenge

Source: GPV, *Regularity Theory for Mean-Field Game Systems* (2016),
`literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 4; bibliography key
`GPV` checked in `bibliography/mfgv10_nn.bib`. The chapter opening, printed p. 35,
fixes the unit torus, a smooth drift b, a finite time interval [0,T], and the
forward equation m_t + div(bm) = Δm. Unless weak solutions are explicitly
mentioned, solutions are positive and smooth. Initial data are smooth,
nonnegative, and have mass one. Space integrals use torus volume. These are
standing assumptions, not extra information inferred from the Lean.

Corollary 4.7, p. 37: positive smooth solution, positive initial probability density. Terminal entropy plus (1/2)∫₀ᵀ∫|Dm|²/m is at most (1/2)∫₀ᵀ∫|b|²m plus initial entropy. Coefficients are universal; no arbitrary solution-dependent constant is needed.

Source reconstruction recorded before statement inspection. Only citation-location searches in notes preceded it; no other audit comparison was consulted.

## Audit result

Verdict: PASS

The Statement and Lean match the unnumbered inequality of Corollary 4.7:
terminal entropy plus ∫∫|Dm|²/(2m) is bounded by one half of the drift energy
plus initial entropy. The summary's phrase “half the integrated Fisher
information ∫∫|Dm|²/(2m)” is redundant wording, but the Statement and Lean
unambiguously contain just one factor 1/2. The Lean docstring incorrectly calls
this inequality (4.11); the note explicitly corrects the locator, and (4.11)
is the Dirac-data problem. This is a citation-label defect, not a formula defect.

The note discloses dropping normalization and reducing smoothness. Independent
proof for the plan.md section 14 generalization: entropy differentiation gives
E′=∫b·Dm−∫|Dm|²/m. Weighted Young gives
b·Dm≤(1/2)|b|²m+|Dm|²/(2m); integrate in time. Neither mass one nor dimension
enters. Constants are exactly 1/2 and do not depend on m,b,T,d.

There is no division-by-zero or logarithm fallback: m>0 and compactness give a
strict positive lower bound on the closed cell times [0,T]. Joint C1 regularity
controls first derivatives, all energy integrands are continuous there, and
the time integrals are finite. The interval integral from 0 to T is the usual
positive-oriented integral because T>0. m=1,b=0 is admissible; the positive
nonconstant heat solution used above also satisfies the hypotheses and has
positive Fisher information. This is a full entropy estimate in the disclosed
regularity class.

Inspection: `vault/PDEBase/FokkerPlanck/Fokker-Planck-Entropy-Fisher-Bound.md`, its Statement and Fidelity sections, and the following actual declarations:

- `lean/PDEBase/FokkerPlanck/IntegrabilityEstimates.lean:215` and `Challenges/PDEBase/FokkerPlanck/IntegrabilityEstimates.lean:29`: `fokker_planck_entropy_fisher_bound`.

Their signatures match after whitespace normalization; this includes every hypothesis and conclusion, not merely theorem names. No new challenge check was run.

Binder inventory for `fokker_planck_entropy_fisher_bound` (repeated local dummy names have the indicated role at every occurrence):

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `T : ℝ` | standing |
| `hT : 0 < T` | standing |
| `m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | source |
| `b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)` | source |
| `hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T)` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t))` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t))` | standing |
| `hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t)` | source |
| `hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T)` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t))` | standing |
| `hpde : ∀ x, ∀ t ∈ Set.Icc 0 T, derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t + ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x = ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x` | source |
| local spatial binder x (including hypotheses, conclusions and integrals) | standing |
| local spatial dummy y in any derivative, where present | typing |
| local spatial dummy z in iterated derivatives, where present | typing |
| coordinate summation binder i : Fin d | typing |
| local time binder t (each occurrence) | standing |
| membership hypothesis t∈[0,T] (each occurrence) | source |
| local time dummy s in derivatives or integrals | typing |
| IsPeriodic integer-vector binder k : Fin d → Z | standing |
| IsPeriodic base-point binder x | standing |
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

`partialDeriv i f x` is `fderiv ℝ f x (EuclideanSpace.single i 1)`
(`lean/AnalysisBase/Spec/Domains/Torus.lean:31`). Its body and Euclidean carrier
pass and its characterization as the ordinary coordinate derivative holds here
because the relevant slices are differentiable. Mathlib's Euclidean gradient is
the same derivative under the Riesz identification. These functions have a zero
fallback outside differentiability; the hypotheses here exclude that fallback.
`derivWithin` uses [0,T], on which within-derivatives are unique, including at either endpoint,
when T>0; it does not assert any derivative of an arbitrary exterior extension.
There is no quotient-representative or arbitrary-witness dependency in these
operators on this regularity class.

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
