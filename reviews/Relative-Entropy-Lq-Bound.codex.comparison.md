# Fidelity comparison: Relative-Entropy-Lq-Bound

Source premises reconstructed before opening the Lean or challenge

Source: GPV, *Regularity Theory for Mean-Field Game Systems* (2016),
`literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 4; bibliography key
`GPV` checked in `bibliography/mfgv10_nn.bib`. The chapter opening, printed p. 35,
fixes the unit torus, a smooth drift b, a finite time interval [0,T], and the
forward equation m_t + div(bm) = Δm. Unless weak solutions are explicitly
mentioned, solutions are positive and smooth. Initial data are smooth,
nonnegative, and have mass one. Space integrals use torus volume. These are
standing assumptions, not extra information inferred from the Lean.

Corollary 4.25, p. 47: m>0 and ρ solve the same forward equation with ρ=θm; exponents are from (4.41)–(4.42). An initial bound on ∫θ^pm and a uniform-in-time L^r bound on m imply a uniform-in-time bound on ∫ρ^q. It follows by nonincrease of the weighted p moment and Lemma 4.24. With raw moment bounds C1,C2, the final bound can be C1+C2.

Source reconstruction recorded before statement inspection. Only citation-location searches in notes preceded it; no other audit comparison was consulted.

## Audit result

Verdict: PASS

The note and Lean accurately combine the positive-ratio entropy estimate with
Lemma 4.24. They disclose joint C2 regularity, θ>0, and the raw moment bound
C₂ in place of an unspecified L-infinity-in-time norm. For continuous moment
functions on [0,T], an almost-everywhere uniform bound extends to every time,
so this formulation does not lose the source's time quantifiers. C₁,C₂ need
not have separate positivity hypotheses: the positive integrals being bounded
already force them to be positive whenever the premises are satisfiable.

The θ>0 restriction is named in the Statement and Fidelity section and is
permitted by plan.md section 7. Under the concrete regularity generalization
of section 14, the product/PDE calculation gives
∫θ(t)^p m(t)≤∫θ(0)^p m(0), since p=q/a>1 and the dissipation is nonnegative.
Pointwise Young gives ρ^q≤θ^p m+m^r, hence integrating yields the exact
constant C₁+C₂, uniformly for every t. It depends only on the two prescribed
bounds, not on the time, solution, dimension or drift. The equations imply the
regularity of ρ within the cylinder via ρ=θm; a separate global extension
assumption is unnecessary.

All moment integrands are continuous on the compact closed cell, and the
underlying dissipation is continuous on the closed space-time cell because
m,θ>0. No integral, power, or derivative fallback is used. a>0 and 1−a>0
exclude zero denominators. Take m=θ=ρ=1,b=0,C₁=C₂=1 and a=1/2,q=2,p=4,r=3
for a simultaneous witness; nonconstant positive heat ratios also apply.
This is a genuine uniform Lq bound, not a bound chosen after observing t.

Inspection: `vault/PDEBase/FokkerPlanck/Relative-Entropy-Lq-Bound.md`, its Statement and Fidelity sections, and the following actual declarations:

- `lean/PDEBase/FokkerPlanck/RelativeEntropyIntegral.lean:515` and `Challenges/PDEBase/FokkerPlanck/RelativeEntropyIntegral.lean:109`: `relativeEntropy_rho_lp_bound`.

Their signatures match after whitespace normalization; this includes every hypothesis and conclusion, not merely theorem names. No new challenge check was run.

Binder inventory for `relativeEntropy_rho_lp_bound` (repeated local dummy names have the indicated role at every occurrence):

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `T : ℝ` | standing |
| `a : ℝ` | source |
| `q : ℝ` | source |
| `p : ℝ` | source |
| `r : ℝ` | source |
| `C₁ : ℝ` | source |
| `C₂ : ℝ` | source |
| `hT : 0 < T` | standing |
| `ha0 : 0 < a` | source |
| `ha1 : a < 1` | source |
| `hq : 1 < q` | source |
| `hp_eq : p = q / a` | source |
| `hr_eq : r = (q - a) / (1 - a)` | source |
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
| `hinit : (∫ x in AnalysisBase.Domains.euclideanCell d, (θ (x, 0)) ^ p * m (x, 0)) ≤ C₁` | source |
| `hm_Lr : ∀ t ∈ Set.Icc 0 T, (∫ x in AnalysisBase.Domains.euclideanCell d, (m (x, t)) ^ r) ≤ C₂` | source |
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
