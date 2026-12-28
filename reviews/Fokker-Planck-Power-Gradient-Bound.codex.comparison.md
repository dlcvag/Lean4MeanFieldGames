# Fidelity comparison: Fokker-Planck-Power-Gradient-Bound

Source premises reconstructed before opening the Lean or challenge

Source: GPV, *Regularity Theory for Mean-Field Game Systems* (2016),
`literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 4; bibliography key
`GPV` checked in `bibliography/mfgv10_nn.bib`. The chapter opening, printed p. 35,
fixes the unit torus, a smooth drift b, a finite time interval [0,T], and the
forward equation m_t + div(bm) = Δm. Unless weak solutions are explicitly
mentioned, solutions are positive and smooth. Initial data are smooth,
nonnegative, and have mass one. Space integrals use torus volume. These are
standing assumptions, not extra information inferred from the Lean.

Proposition 4.8, pp. 37–38, considers the solution with a Dirac initial condition (4.11). For every 0<α<1 there is a positive constant independent of the solution controlling ∫₀ᵀ∫|D(ρ^(α/2))|² by 1+∫₀ᵀ∫|b|²ρ^α. Remark 4.9 uses smooth probability-density approximations and a subsequent limit. A statement for only smooth positive initial data is a stepping stone, not the singular-initial-data theorem.

Source reconstruction recorded before statement inspection. Only citation-location searches in notes preceded it; no other audit comparison was consulted.

## Audit result

Verdict: PASS

This is the explicitly disclosed smooth positive approximation estimate of
Remark 4.9, not a claim to prove the Dirac-initial-data case of Proposition 4.8.
The Statement names classical positive solutions and unit initial mass, and the
Fidelity section explicitly says the passage to the Dirac datum is absent.
That restriction is allowed by plan.md section 7. The regularity assumptions
are weaker than the book's smoothness and suffice by the following argument.

Let A=∫∫|D(m^(α/2))|², B=∫∫|b|²m^α, and E(t)=∫m^α.
Mass conservation and concavity give 0≤E(t)≤1. The power identity is
E(T)−E(0)=4(1−α)A/α − 2(1−α)∫∫m^(α/2)b·D(m^(α/2)).
Young bounds the last term in absolute value by
2(1−α)A/α + α(1−α)B/2. Hence
A≤α/(2(1−α)) + α²B/4. Taking a positive constant at least both
coefficients proves the generalization under plan.md section 14.

Lean chooses C before d,T,m,b, so the promised dependence only on α is genuine;
the proof sketch also shows it. It matches the two appearances of the same C
in the note. The strict range 0<α<1 is the concave-power range used in the
source; α=1 loses that dissipation argument. There are no time-zero Dirac
expressions or fictitious powers of a measure in this statement.
All integrands are continuous on the compact closed cell times [0,T], since
m>0 and its first derivatives are continuous. Thus no derivative/integral
fallback is involved. m=1,b=0 with any dimension and T>0 is an admissible
unit-mass witness. Nonconstant positive heat solutions make A positive.

Inspection: `vault/PDEBase/FokkerPlanck/Fokker-Planck-Power-Gradient-Bound.md`, its Statement and Fidelity sections, and the following actual declarations:

- `lean/PDEBase/FokkerPlanck/IntegrabilityEstimates.lean:345` and `Challenges/PDEBase/FokkerPlanck/IntegrabilityEstimates.lean:59`: `fokker_planck_power_gradient_bound`.

Their signatures match after whitespace normalization; this includes every hypothesis and conclusion, not merely theorem names. No new challenge check was run.

Binder inventory for `fokker_planck_power_gradient_bound` (repeated local dummy names have the indicated role at every occurrence):

| Binder or hypothesis | Classification |
|---|---|
| `α : ℝ` | source |
| `hα0 : 0 < α` | source |
| `hα1 : α < 1` | source |
| C : R, existential and positive, before d,T,m,b | source |
| d : N after C | standing |
| T : R after C | standing |
| 0<T after C | standing |
| m : R^d × R → R, universally quantified after the output constant | source |
| b : R^d × R → R^d, universally quantified after the output constant | source |
| joint C1 regularity of m on R^d × [0,T], including the initial time | ruled (plan.md section 7, disclosed smooth-data restriction; section 14 for reduced differentiability) |
| C2 regularity of each spatial slice of m | ruled (plan.md section 14; generalization independently proved in this comparison) |
| integer periodicity of m at every time | standing |
| strict positivity of m at every x and every time | standing |
| joint C1 regularity of b on R^d × [0,T] | ruled (plan.md section 14; generalization independently proved in this comparison) |
| integer periodicity of b at every time | standing |
| classical PDE at every x and t∈[0,T] | source |
| initial mass integral equals one | standing |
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
