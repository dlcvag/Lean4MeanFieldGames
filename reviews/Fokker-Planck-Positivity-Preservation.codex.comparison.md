# Fidelity comparison: Fokker-Planck-Positivity-Preservation

## Source premises reconstructed before reading Lean

Auditor: codex. Source: bibliography key GPV, Gomes, Pimentel and Voskanyan,
Regularity Theory for Mean-Field Game Systems (2016), Chapter 4, printed pp. 35–36.
Read the local PDF in the shared checkout's literature/books/GomesPimentelVoskanyan2016.pdf;
this worktree has no literature directory. Only citation metadata was located in the
notes before this reconstruction; no Lean or challenge had been opened.

For arbitrary spatial dimension d, terminal time T, smooth vector field
b : T^d × [0,T] → R^d, and smooth initial density m0 with m0 ≥ 0 and
integral m0 = 1, consider every smooth solution m with m(x,0)=m0(x).
The equations are (4.1) m_t + div(bm)=0 and (4.2) m_t + div(bm)=Δm.
The domain is the flat unit torus, so spatial functions and derivatives are
periodic and there is no boundary flux. The chapter calls solutions positive
C-infinity functions; Proposition 4.3 specifically establishes nonnegativity
from nonnegative initial data, so assuming its conclusion is not appropriate.
Proposition 4.1 concludes integral m(t)=1 for all times in the solution's
lifespan (printed “for all t ≥ 0”, interpreted within [0,T]). Proposition 4.3
concludes m(x,t) ≥ 0 for every x and every t in [0,T]. Neither conclusion
introduces a constant or an existential witness. The mass proof integrates
the divergence and Laplacian; the positivity proof uses the backward adjoint.
The latter proof swaps the stated multipliers in its prose: the displayed
identity follows by multiplying (4.2) by v and (4.4) by m. This is a source
proof typo, not an additional premise. Equation (4.6) on p.36 belongs to
Proposition 4.4, not Proposition 4.3.

## Binder and hypothesis classification

All top-level parameters are universally quantified, including implicit parameters.
Rows for nested binders unpack the predicates rather than assuming any bundled theorem.
No project-defined structure is used: `SmoothPeriodic` is imported but is not an
argument or part of these statements' definition closure. Thus there are no hidden
structure fields to accept. The actual predicates used are expanded below.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ | ruled (plan.md section 14, explicit Euclidean/periodic settings; includes the harmless zero-dimensional case proved below) |
| T : ℝ | standing |
| hT : 0 < T | standing |
| m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ | ruled (plan.md section 14, periodic Euclidean lifts; values outside the time cylinder are irrelevant) |
| b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) | ruled (plan.md section 14, periodic Euclidean lifts) |
| m₀ : EuclideanSpace ℝ (Fin d) → ℝ | source |
| hm : joint C¹ regularity on univ × [0,T] | ruled (plan.md section 14, weakest sufficient hypotheses in the periodic setting; proof below) |
| hmx : ∀ t ∈ [0,T], spatial slice is C² | ruled (plan.md section 14, weakest sufficient hypotheses; proof below) |
| hm_per : ∀ t ∈ [0,T], IsPeriodic (m(·,t)) | standing |
| hb : joint C¹ regularity on univ × [0,T] | ruled (plan.md section 14, weakest sufficient hypotheses; proof below) |
| hb_per : ∀ t ∈ [0,T], IsPeriodic (b(·,t)) | standing |
| hpde : ∀ x, ∀ t ∈ [0,T], the displayed diffusive equation | source |
| hm₀ : ∀ x, m(x,0)=m₀(x) | source |
| hm₀_nonneg : ∀ x, 0 ≤ m₀(x) | source |
| conclusion x : EuclideanSpace ℝ (Fin d) | source |
| conclusion t : ℝ | source |
| conclusion ht : t ∈ [0,T] | source |
| nested time t and membership proof in each slice regularity/periodicity hypothesis | standing |
| nested x, t and membership proof in hpde | source |
| nested x in hm₀ and hm₀_nonneg | source |
| coordinate i : Fin d in each divergence and Laplacian sum | typing |
| lambda-bound y in the spatial flux and iterated derivative, and s in the time derivative | typing |
| IsPeriodic expansion: k : Fin d → ℤ | standing |
| IsPeriodic expansion: x : EuclideanSpace ℝ (Fin d) | standing |
| IsPeriodic expansion: f(x + k)=f(x), for each of m and b | standing |
| partialDeriv expansion: coordinate i, function f, point x, and basis vector eᵢ | typing |

## Source against note; note against Lean

The note explicitly identifies the classical periodic setting and discloses the
relaxation from smoothness to finite regularity. The Euclidean lift is the adopted
torus calculus model (plan.md section 14), with no boundary condition silently
substituted for periodicity. The actual production signature in
`lean/PDEBase/FokkerPlanck/ClassicalBasics.lean` agrees with the corresponding
signature in `Challenges/PDEBase/FokkerPlanck/ClassicalBasics.lean` and with the
note's Statement. Coordinate sums range over every coordinate, the flux is bᵢm
(not bᵢ times a derivative of m alone), and the time interval is closed at both ends.
The derivatives in time are explicitly within that interval, as the note says.
Nonnegativity is imposed only on the initial density, never on the solution.
The conclusion is pointwise at every spatial point and every time in [0,T],
not merely almost everywhere or for an existential time. There is no positive
lower bound claimed and no existential constant or witness. Omitting unit mass
is disclosed and justified by the proof below. Keeping drift periodicity matches
the source's domain even though the minimum argument needs less.

Citation correction (nonblocking for mathematical fidelity): the note correctly
names Proposition 4.3 on printed p.36, but its repeated identification with
“equation (4.6)” is false. The local PDF places (4.6) in Proposition 4.4, an
identity for the derivative of integral φ(m). Proposition 4.3 itself is the
nonnegativity statement and is unnumbered as an equation. The result being
formalized is unambiguous; this parenthetical should be corrected separately.

## Independent proof of the stated generality

Write c=div b. It is continuous and bounded on the closed cell times
[0,T]. Choose λ > sup |c| and minimize w=e^(-λt)m on that compact cylinder.
Periodicity makes its spatial minimum global on Rᵈ, even if the representative
lies on a cell face. A negative minimum must occur at t>0. At that minimum,
∇m=0 and m_t ≤ λm (the left derivative gives the same inequality at t=T).
Spatial C² regularity gives Δm ≥ 0 there. The PDE gives
0 ≤ m_t+cm ≤ (λ+c)m < 0, a contradiction. Only slice-wise C² is used;
no joint continuity of the Hessian is needed.
This proves the conclusion for arbitrary nonnegative initial mass, including
zero mass, without assuming any adjoint existence theorem or positivity of m.
The auxiliary λ may depend on b and T; it is internal to the proof and no
constant with restricted dependence appears in the conclusion.
For d=0 both coordinate sums are empty and the equation is m_t=0
on a nondegenerate interval, so the one-point spatial function is constant in
time and the conclusion still holds. T>0 is the source's evolution convention
and ensures unique one-sided derivatives; the excluded T=0 conclusion is just
the initial identity (or its sign), without any evolution to prove. No exponent
endpoint is being discarded.

## Definitions, vacuity, junk values, readability and traps

`IsPeriodic` is exactly invariance under every integer vector translation.
Its body, carrier and characterization pass; there is no representative choice.
`partialDeriv` is fderiv evaluated on the coordinate unit vector. Its body and
Euclidean carrier pass. Its characterization as a classical derivative passes
here because the hypotheses give genuine differentiability of every argument.
It is not a claim that fderiv characterizes a derivative for arbitrary functions.
There is no arbitrary choice affecting these values under the hypotheses.
There is no integral or division in the theorem, and no torus section or
`Classical.choose` appears in its conclusion or defining predicates.
Joint C¹ regularity restricts to C¹ time curves and spatial slices. Since
T>0, [0,T] has unique derivatives within at both endpoints. Flux slices are C¹;
spatial C² regularity also ensures the second derivatives are genuine.
Thus neither `derivWithin` nor `fderiv` can evade the PDE via a junk zero.
The assumptions are satisfiable: take T=1, any d, b=0, m(x,t)=1 and m₀(x)=1.
All derivatives vanish, periodicity holds, and the initial condition holds.
The zero solution also satisfies the assumptions: strict positivity is not smuggled in.
This is an explicit mathematical witness, not a newly compiled Lean test.

Every hypothesis has a standard classical-PDE interpretation. The theorem
establishes the claimed result, rather than assuming conservation or positivity
in a structure or proving only a helper estimate. None of the known compact
support, L-infinity duality, L¹ weak compactness or vector-valued compactness
traps applies: there is no support/density argument, dual-space identification,
subsequence extraction or infinite-dimensional target. The drift is a finite
Euclidean vector field and the density is real valued.

## Mechanical checks and verdict

Ran `python3 tools/mfg.py coherence` without `--write`: 1041 notes, 0 problems.
No warning named this statement or its closure. The five printed warnings concern
open tasks for already proved FGU/GPSM results; the separate aggregate notice
reports 421 upstream declarations without notes. Neither supplies an extra
hypothesis here. Inspection of the used Spec definitions found no argument-free
Prop and no hidden assumed theorem. This audit is a source/signature audit;
no build, kernel replay or audit record was performed, and no other system's
comparison or seeded-test fixture was read.

Verdict: PASS

The statement faithfully expresses the cited classical periodic result with the
explicit, mathematically justified generalizations above. There is no excess
hypothesis, vacuous premise, junk-value escape or weakened target.
The equation-number citation error is a documentation correction, not a change to the theorem.
