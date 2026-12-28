# Fidelity comparison: Fokker-Planck-Power-Identity

Source premises reconstructed before opening the Lean or challenge

Source: GPV, *Regularity Theory for Mean-Field Game Systems* (2016),
`literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 4; bibliography key
`GPV` checked in `bibliography/mfgv10_nn.bib`. The chapter opening, printed p. 35,
fixes the unit torus, a smooth drift b, a finite time interval [0,T], and the
forward equation m_t + div(bm) = Δm. Unless weak solutions are explicitly
mentioned, solutions are positive and smooth. Initial data are smooth,
nonnegative, and have mass one. Space integrals use torus volume. These are
standing assumptions, not extra information inferred from the Lean.

Proposition 4.12 proof, p. 41: for β>1 and positive smooth solution, d/dt∫m^β = β(β−1)∫m^(β−1)b·Dm − β(β−1)∫m^(β−2)|Dm|². The last term equals −4(β−1)/β∫|D(m^(β/2))|². Holds at interior times, with one-sided endpoint interpretation.

Source reconstruction recorded before statement inspection. Only citation-location searches in notes preceded it; no other audit comparison was consulted.

## Audit result

Verdict: PASS

The source's drift term has the positive sign β(β−1)∫m^(β−1)b·Dm;
the gradient term is negative. The note and Lean reproduce both, and replace
β(β−1)m^(β−2)|Dm|² by 4(β−1)/β times |D(m^(β/2))|². This is exactly the
chain rule, not a changed dissipation. The additional C1 conclusion and the
endpoint derivative convention are disclosed. Mass normalization can be
dropped, and smoothness reduced to the stated joint C1 and spatial C2,
under plan.md section 14: differentiate the moment under the integral,
integrate the classical equation by parts on the periodic cell, and use the
chain rule. Compact-cell bounds on the first derivatives justify the time
operation. No derivatives outside [0,T] are used.

Constants and witnesses: coefficients depend only on β, with β>1 making all
denominators nonzero and dissipation positive. There is no hidden constant.
The constant solution m=1,b=0 and the nonconstant positive heat solution
m=1+(1/2)exp(−4π²t)cos(2πx₁),b=0 show nonvacuity. Positivity and regularity on
the compact closed space-time cell ensure the integrability of every power and
gradient term, and differentiability of the moment. The identity is the exact
intermediate calculation cited, not an assertion that Proposition 4.12 has
already been obtained.

Inspection: `vault/PDEBase/FokkerPlanck/Fokker-Planck-Power-Identity.md`, its Statement and Fidelity sections, and the following actual declarations:

- `lean/PDEBase/FokkerPlanck/PowerIteration.lean:268` and `Challenges/PDEBase/FokkerPlanck/PowerIteration.lean:71`: `fokker_planck_power_identity`.

Their signatures match after whitespace normalization; this includes every hypothesis and conclusion, not merely theorem names. No new challenge check was run.

Binder inventory for `fokker_planck_power_identity` (repeated local dummy names have the indicated role at every occurrence):

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `T : ℝ` | standing |
| `β : ℝ` | source |
| `hT : 0 < T` | standing |
| `hβ : 1 < β` | source |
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
