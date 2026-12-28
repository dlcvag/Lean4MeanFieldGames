# Fidelity comparison: Relative-Entropy-Power-Identity

Source premises reconstructed before opening the Lean or challenge

Source: GPV, *Regularity Theory for Mean-Field Game Systems* (2016),
`literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 4; bibliography key
`GPV` checked in `bibliography/mfgv10_nn.bib`. The chapter opening, printed p. 35,
fixes the unit torus, a smooth drift b, a finite time interval [0,T], and the
forward equation m_t + div(bm) = Δm. Unless weak solutions are explicitly
mentioned, solutions are positive and smooth. Initial data are smooth,
nonnegative, and have mass one. Space integrals use torus volume. These are
standing assumptions, not extra information inferred from the Lean.

Lemma 4.23, p. 47, with Section 4.5 standing assumptions and p>1 from (4.36): positive reference solution m, second density ρ, common drift, ρ=θm. The weighted moment satisfies d/dt∫θ^pm=−Cp∫|D(θ^(p/2))|²m, hence is nonincreasing. Cp=4(p−1)/p>0. Positive θ avoids the singular chain-rule issue at its zeros, but source densities can be nonnegative.

Source reconstruction recorded before statement inspection. Only citation-location searches in notes preceded it; no other audit comparison was consulted.

## Audit result

Verdict: PASS

Both declarations match the two parts of the note: the time-integrated identity
from zero to every t∈[0,T], and its upper bound by the initial value. The source
prints a differential identity; joint C2 regularity and positivity make the
energy continuous, so the integrated identity for all t and the differential
identity are equivalent by the fundamental theorem of calculus. The explicit
coefficient is 4(p−1)/p and depends only on p, as required.

The note explicitly assumes θ>0 and discloses that the printed lemma does not
state it. Its Statement names that restriction, so it is permitted by plan.md
section 7 as the positive-ratio version. It does not cover a ratio vanishing at
the initial time. Reducing source smoothness to joint C2 for m,θ and joint C1
for b, and dropping normalization, is valid under section 14: differentiate
θ^pm, insert the two equations and the product/chain rules, obtaining
∂t(θ^pm)=Δ(θ^pm)−div(bθ^pm)−p(p−1)θ^(p−2)|Dθ|²m.
Integrate on the periodic cell and use
p(p−1)θ^(p−2)|Dθ|²=4(p−1)|D(θ^(p/2))|²/p.
Time integration yields the target. The nonnegative dissipation gives its
second declaration. No step requires mass one.

ρ is not assumed globally C2 separately, but equality ρ=θm on the entire
closed cylinder gives precisely its spatial derivatives and its within-time
derivatives there. Arbitrary extensions outside that cylinder cannot affect
the target. m,θ have positive minima on each compact closed space-time cell;
all integrands are continuous and integrable and no derivative/power fallback
enters. At t=0 the Ioc integral is genuinely zero. For d≥1, m=1,b=0 and
θ=ρ=1+(1/2)exp(−4π²t)cos(2πx₁) give positive nonconstant densities and
strictly decreasing p entropy. Constant m=θ=ρ=1 works in every dimension.

Inspection: `vault/PDEBase/FokkerPlanck/Relative-Entropy-Power-Identity.md`, its Statement and Fidelity sections, and the following actual declarations:

- `lean/PDEBase/FokkerPlanck/RelativeEntropyIntegral.lean:110` and `Challenges/PDEBase/FokkerPlanck/RelativeEntropyIntegral.lean:27`: `relativeEntropy_rpow_integral_identity`.
- `lean/PDEBase/FokkerPlanck/RelativeEntropyIntegral.lean:399` and `Challenges/PDEBase/FokkerPlanck/RelativeEntropyIntegral.lean:63`: `relativeEntropy_rpow_integral_le`.

Their signatures match after whitespace normalization; this includes every hypothesis and conclusion, not merely theorem names. No new challenge check was run.

Binder inventory for `relativeEntropy_rpow_integral_identity` (repeated local dummy names have the indicated role at every occurrence):

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `T : ℝ` | standing |
| `p : ℝ` | source |
| `hT : 0 < T` | standing |
| `hp : 1 < p` | source |
| `m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | source |
| `ρ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | source |
| `θ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | source |
| `b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)` | source |
| `hm : ContDiffOn ℝ 2 m (Set.univ ×ˢ Set.Icc 0 T)` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hθ : ContDiffOn ℝ 2 θ (Set.univ ×ˢ Set.Icc 0 T)` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T)` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t))` | standing |
| `hθ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => θ (x, t))` | standing |
| `hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t))` | standing |
| `hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t)` | source |
| `hθ_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < θ (x, t)` | ruled (plan.md section 7, Restricted statements and project lemmas; disclosed restriction) |
| `hρ_eq : ∀ x, ∀ t ∈ Set.Icc 0 T, ρ (x, t) = θ (x, t) * m (x, t)` | source |
| `hm_pde : ∀ x, ∀ t ∈ Set.Icc 0 T, derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t + ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x = ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => AnalysisBase.Domains.partialDeriv i (fun z => m (z, t)) y) x` | source |
| `hρ_pde : ∀ x, ∀ t ∈ Set.Icc 0 T, derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t + ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * ρ (y, t)) x = ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => AnalysisBase.Domains.partialDeriv i (fun z => ρ (z, t)) y) x` | source |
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

Binder inventory for `relativeEntropy_rpow_integral_le` (repeated local dummy names have the indicated role at every occurrence):

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `T : ℝ` | standing |
| `p : ℝ` | source |
| `hT : 0 < T` | standing |
| `hp : 1 < p` | source |
| `m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | source |
| `ρ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | source |
| `θ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | source |
| `b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)` | source |
| `hm : ContDiffOn ℝ 2 m (Set.univ ×ˢ Set.Icc 0 T)` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hθ : ContDiffOn ℝ 2 θ (Set.univ ×ˢ Set.Icc 0 T)` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T)` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t))` | standing |
| `hθ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => θ (x, t))` | standing |
| `hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t))` | standing |
| `hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t)` | source |
| `hθ_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < θ (x, t)` | ruled (plan.md section 7, Restricted statements and project lemmas; disclosed restriction) |
| `hρ_eq : ∀ x, ∀ t ∈ Set.Icc 0 T, ρ (x, t) = θ (x, t) * m (x, t)` | source |
| `hm_pde : ∀ x, ∀ t ∈ Set.Icc 0 T, derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t + ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x = ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => AnalysisBase.Domains.partialDeriv i (fun z => m (z, t)) y) x` | source |
| `hρ_pde : ∀ x, ∀ t ∈ Set.Icc 0 T, derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t + ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * ρ (y, t)) x = ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => AnalysisBase.Domains.partialDeriv i (fun z => ρ (z, t)) y) x` | source |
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
