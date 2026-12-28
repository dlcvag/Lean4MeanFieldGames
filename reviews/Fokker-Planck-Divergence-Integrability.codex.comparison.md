# Fidelity comparison: Fokker-Planck-Divergence-Integrability

Source premises reconstructed before opening the Lean or challenge

Source: GPV, *Regularity Theory for Mean-Field Game Systems* (2016),
`literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 4; bibliography key
`GPV` checked in `bibliography/mfgv10_nn.bib`. The chapter opening, printed p. 35,
fixes the unit torus, a smooth drift b, a finite time interval [0,T], and the
forward equation m_t + div(bm) = Δm. Unless weak solutions are explicitly
mentioned, solutions are positive and smooth. Initial data are smooth,
nonnegative, and have mass one. Space integrals use torus volume. These are
standing assumptions, not extra information inferred from the Lean.

Theorem 4.11, p. 39, assumes the weighted divergence bound ∫₀ᵀ∫|div b|²m<Ctilde and asserts uniform-in-time L^r bounds: 1≤r<d/(d−2) if d>2, every finite r≥1 if d≤2. Its printed constant depends only on Ctilde,r,d. The proof on p. 40 retains an initial high moment; that dependency must be checked rather than silently removed. Time zero belongs to the asserted range.

Source reconstruction recorded before statement inspection. Only citation-location searches in notes preceded it; no other audit comparison was consulted.

## Audit result

Verdict: PASS

This passes as the explicitly disclosed restricted form of Theorem 4.11(1),
under plan.md section 7, not as the entire printed theorem. The Statement says
d>2, bounds the initial datum by M₀ and assumes a Sobolev inequality with fixed
C_S. The Fidelity section expressly excludes d≤2 and identifies the extra
initial-data, time and Sobolev-constant dependencies. The Lean places C_r
before m,b, giving exactly C_r(d,T,r,C_div,M₀,C_S). It bounds the raw rth
moment; for r≥1 taking the rth root gives the corresponding Lr norm bound.
The endpoint r=1 is included.

Independent proof: start with β₀=0 and mass conservation. Iterate
β_(n+1)=2(β_n+1)/d; all finite iterates lie below 2/(d−2). Apply the preceding
induction step with the hypothesized Sobolev inequality. The initial moment is
at most M₀^(β_(n+1)+1) since the cell has volume one. Choose a finite n with
r≤1+β_n, then use m^r≤1+m^(1+β_n). This verifies the claimed dependence and
the lower-regularity extension under plan.md section 14; nothing assumes the
final r-moment bound itself. The hypothesis uniform in β is stronger packaging
than the finitely many Sobolev constants actually needed; it is explicitly
stated and disclosed as a restriction.

Source discrepancy, with counterexample to the printed dependency claim:
fix d=3, 1<r<3, b=0 and T=1. Take a smooth nonnegative bump η of integral one
in a small coordinate ball, periodize η_ε(x)=ε^(−d)η(x/ε), and set
m₀,ε=(1+η_ε)/2. Each datum is smooth, strictly positive, and has mass one;
its heat evolution satisfies all Chapter 4 standing assumptions and has zero
drift divergence. But ∫m₀,ε^r grows like ε^(−d(r−1)), unbounded as ε→0.
Consequently no common C depending only on Ctilde,r,d can control time zero
(or essential sup over times approaching zero). The note's M₀ dependency
repairs rather than reproduces that printed claim. This discrepancy is absent
from the checked GPV misprint list and registry findings; it should be recorded
there in subsequent authorized work. Only the requested comparison is changed
here. It is not a counterexample to the restricted Lean theorem.

All integrands are continuous on the compact closed cell times [0,T], using
joint C1 regularity, spatial C2 regularity and strict positivity; no division,
derivative or integral fallback is used. m=1,b=0 with M₀=C_S=C_div=1 witnesses
simultaneous satisfiability. The strict upper r range is exactly the finite-step
range of the cited iteration; this theorem does not assert the critical endpoint.

Inspection: `vault/PDEBase/FokkerPlanck/Fokker-Planck-Divergence-Integrability.md`, its Statement and Fidelity sections, and the following actual declarations:

- `lean/PDEBase/FokkerPlanck/DivergenceBound.lean:701` and `Challenges/PDEBase/FokkerPlanck/DivergenceBound.lean:123`: `fokker_planck_divergence_bound`.

Their signatures match after whitespace normalization; this includes every hypothesis and conclusion, not merely theorem names. No new challenge check was run.

Binder inventory for `fokker_planck_divergence_bound` (repeated local dummy names have the indicated role at every occurrence):

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `T : ℝ` | standing |
| `r : ℝ` | source |
| `C_div : ℝ` | source |
| `M₀ : ℝ` | ruled (plan.md section 7, Restricted statements and project lemmas; disclosed restriction) |
| `C_S : ℝ` | ruled (plan.md section 7, Restricted statements and project lemmas; disclosed restriction) |
| `hd : 2 < (d : ℝ)` | source |
| `hT : 0 < T` | standing |
| `hr1 : 1 ≤ r` | source |
| `hr2 : r < (d : ℝ) / ((d : ℝ) - 2)` | source |
| `hCdiv : 0 < C_div` | source |
| `hM₀ : 0 < M₀` | ruled (plan.md section 7, Restricted statements and project lemmas; disclosed restriction) |
| `hCS : 0 < C_S` | ruled (plan.md section 7, Restricted statements and project lemmas; disclosed restriction) |
| C_r : R, existential and positive, before m,b | source |
| m : R^d × R → R, universally quantified after the output constant | source |
| b : R^d × R → R^d, universally quantified after the output constant | source |
| joint C1 regularity of m on R^d × [0,T] | ruled (plan.md section 14; generalization independently proved in this comparison) |
| C2 regularity of each spatial slice of m | ruled (plan.md section 14; generalization independently proved in this comparison) |
| integer periodicity of m at every time | standing |
| strict positivity of m at every x and every time | standing |
| joint C1 regularity of b on R^d × [0,T] | ruled (plan.md section 14; generalization independently proved in this comparison) |
| integer periodicity of b at every time | standing |
| classical PDE at every x and t∈[0,T] | source |
| initial mass integral equals one | standing |
| initial pointwise upper bound at every x, ≤ M₀ | ruled (plan.md section 7, Restricted statements and project lemmas; disclosed restriction) |
| weighted divergence square space-time bound, ≤ C_div | source |
| every β : R in the Sobolev hypothesis | source |
| β>0 in that hypothesis | source |
| β<2/(d−2) in that hypothesis | source |
| Sobolev bound for every such β and every t∈[0,T], same C_S | ruled (plan.md section 7, Restricted statements and project lemmas; disclosed restriction) |
| conclusion: every t∈[0,T] | source |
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
