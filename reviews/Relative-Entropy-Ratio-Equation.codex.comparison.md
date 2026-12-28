# Fidelity comparison: Relative-Entropy-Ratio-Equation

Source premises reconstructed before opening the Lean or challenge

Source: GPV, *Regularity Theory for Mean-Field Game Systems* (2016),
`literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 4; bibliography key
`GPV` checked in `bibliography/mfgv10_nn.bib`. The chapter opening, printed p. 35,
fixes the unit torus, a smooth drift b, a finite time interval [0,T], and the
forward equation m_t + div(bm) = Δm. Unless weak solutions are explicitly
mentioned, solutions are positive and smooth. Initial data are smooth,
nonnegative, and have mass one. Space integrals use torus volume. These are
standing assumptions, not extra information inferred from the Lean.

Lemma 4.22, p. 46: smooth common drift, positive m solving (4.31), ρ solving (4.32), ρ=θm. Then θ_t+(b−2Dm/m)·Dθ=Δθ. For convex C² φ, the composed equation adds −φ″(θ)|Dθ|² on the right; convexity is unnecessary for the equality. The power specialization p>1 needs positive θ for an unrestricted classical real-power chain rule; this must be disclosed if imposed.

Source reconstruction recorded before statement inspection. Only citation-location searches in notes preceded it; no other audit comparison was consulted.

## Audit result

Verdict: PASS

The three declarations correspond exactly to (4.34), (4.35), (4.36), with the
same sign −2Dm/m in the drift and negative chain-rule defect on the right.
The note discloses the Euclidean pointwise formulation without periodicity,
C2/C1 regularity in place of smoothness, removal of convexity in the identity,
and every real p for the positive-ratio specialization. The θ>0 condition in
item 3 is plainly stated and its restriction is permitted by plan.md section 7.
The remaining generalizations are valid concrete calculus under section 14.

Independent proof: expand the PDE for ρ=θm. Subtract θ times the equation for
m to obtain m(θ_t+b·Dθ−Δθ)=2Dm·Dθ. Divide by m>0.
Apply the ordinary twice differentiable chain rule to get
Δφ(θ)=φ′(θ)Δθ+φ″(θ)|Dθ|², and the analogous first derivative identities.
No convexity, periodicity, normalization or spatial integration is used.
For φ(z)=z^p, positivity of θ puts its values in the open smooth domain of
the real power for every real p, including zero and negative p. Thus the
larger p range is real mathematics rather than totalized-power arithmetic.

There is no existential constant or free choice; coefficients are fixed by m
and p as in the source. All denominators m(x,t) are strictly positive. The
ContDiffAt hypothesis for φ ensures its iterated `deriv` is genuine at each
value; C2 of m,θ controls every spatial derivative. Equality ρ=θm on the whole
cylinder also supplies genuine derivatives of ρ, including within-time
derivatives at the endpoints because T>0. No integral occurs. Nonvacuity:
m=1,b=0,θ=ρ=1+(1/2)exp(−t)cos x₁ for d≥1, with φ(z)=z² for item 2.
It gives a nontrivial equation; constant data cover d=0. The three equations
are complete local identities, not replacements for the later integral result.

Inspection: `vault/PDEBase/FokkerPlanck/Relative-Entropy-Ratio-Equation.md`, its Statement and Fidelity sections, and the following actual declarations:

- `lean/PDEBase/FokkerPlanck/RelativeEntropy.lean:139` and `Challenges/PDEBase/FokkerPlanck/RelativeEntropy.lean:26`: `relativeEntropy_theta_pde`.
- `lean/PDEBase/FokkerPlanck/RelativeEntropy.lean:245` and `Challenges/PDEBase/FokkerPlanck/RelativeEntropy.lean:58`: `relativeEntropy_phi_theta_pde`.
- `lean/PDEBase/FokkerPlanck/RelativeEntropy.lean:315` and `Challenges/PDEBase/FokkerPlanck/RelativeEntropy.lean:93`: `relativeEntropy_theta_rpow_pde`.

Their signatures match after whitespace normalization; this includes every hypothesis and conclusion, not merely theorem names. No new challenge check was run.

Binder inventory for `relativeEntropy_theta_pde` (repeated local dummy names have the indicated role at every occurrence):

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `T : ℝ` | standing |
| `hT : 0 < T` | standing |
| `m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | source |
| `ρ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | source |
| `θ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | source |
| `b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)` | source |
| `hm : ContDiffOn ℝ 2 m (Set.univ ×ˢ Set.Icc 0 T)` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hθ : ContDiffOn ℝ 2 θ (Set.univ ×ˢ Set.Icc 0 T)` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T)` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t)` | source |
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

Binder inventory for `relativeEntropy_phi_theta_pde` (repeated local dummy names have the indicated role at every occurrence):

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `T : ℝ` | standing |
| `hT : 0 < T` | standing |
| `m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | source |
| `ρ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | source |
| `θ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | source |
| `b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)` | source |
| `φ : ℝ → ℝ` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hm : ContDiffOn ℝ 2 m (Set.univ ×ˢ Set.Icc 0 T)` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hθ : ContDiffOn ℝ 2 θ (Set.univ ×ˢ Set.Icc 0 T)` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T)` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hφ : ∀ x, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 φ (θ (x, t))` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t)` | source |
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

Binder inventory for `relativeEntropy_theta_rpow_pde` (repeated local dummy names have the indicated role at every occurrence):

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `T : ℝ` | standing |
| `p : ℝ` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hT : 0 < T` | standing |
| `m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | source |
| `ρ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | source |
| `θ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | source |
| `b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)` | source |
| `hm : ContDiffOn ℝ 2 m (Set.univ ×ˢ Set.Icc 0 T)` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hθ : ContDiffOn ℝ 2 θ (Set.univ ×ˢ Set.Icc 0 T)` | ruled (plan.md section 14; generalization independently proved in this comparison) |
| `hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T)` | ruled (plan.md section 14; generalization independently proved in this comparison) |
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
