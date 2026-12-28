# Fidelity comparison: Viscous-HJ-Closed-Solution

## Source premises reconstructed before reading the Lean

Source: Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021),
`literature/books/Tran2021/chapter1-HJ.tex:1264–1306`, section
“Introduction to the classical Bernstein method”, equation `Lec7-Cvarepsilon`
and Theorem `thm: gradient bounds by Bernstein`. The bibliography key
`tranHamiltonJacobiEquationsTheory2021` identifies this book correctly.
The source files were consulted in the shared checkout's literature directory;
this worktree has no literature directory. Only the note's citation metadata
was inspected to locate the source before this reconstruction.

The spatial variable is universally quantified in Euclidean space R^n, and time
in (0,infinity); initial values are imposed for every x at time zero. For each
positive epsilon the equation is u_t + H(x,Du) = epsilon Delta u, with
u(x,0)=u_0(x). The datum u_0 is C^2 with finite C^2 norm. H is C^2 jointly in
(x,p); H and D_p H are bounded and uniformly continuous on every bounded
momentum ball, uniformly in x. The quantity H(x,p)^2/2 + D_x H(x,p) dot p tends
to infinity uniformly in x as |p| tends to infinity. Classical existence is
invoked for a sufficiently smooth solution with bounded gradient, whose bound
may depend on epsilon. The ensuing theorem quantifies epsilon in (0,1) and
provides a positive bound for |u_t|+|Du|, for all x and all nonnegative times,
independent of epsilon. No discount lambda occurs in this evolutionary source
equation. A finite closed time slab is a restriction of its time domain;
the text here does not separately define a named closed-slab solution bundle.
The derivative symbols refer to actual classical derivatives, not totalized
operators evaluated on nonsmooth functions. No existence, uniqueness or
uniform-in-epsilon conclusion should be inferred from a definition alone.

## Verdict and scope

Verdict: PASS

The note accurately describes the definitions and their constructor in
`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:78–121`. This is a local solution
class used in constructing the source's solution, not a claim that Tran
explicitly defines this bundle or proves existence for every parameter.
The source-to-note adaptations are disclosed and supported by the owner's
recorded construction decisions in `docs/TRAN2021_PLAN.md`, sections 14 and 16:
the bounded-two-spatial-derivatives construction, and the added discount term.
The move to Spec is recorded in `docs/SPEC_CHANGES.md`, 11 December entry for
`Spec/Parabolic/ViscousHJ.lean`; that move alone is not used as authorization
for a mathematical change.

## Binder and hypothesis table

Repeated binders have the same meaning in `IsClosedHJSolution` and its generated
constructor `.mk`; each constructor field is listed below. Nested binders in
those fields are listed separately. `IsHeatRegular` is expanded in full.
`Eucl n` abbreviates `EuclideanSpace ℝ (Fin n)` and has no additional fields.
The reference to Bounded-Hamiltonian in the note supplies notation only:
`IsBoundedHamiltonian`, `InitialDatum` and `IsGlobalHJSolution` are not
hypotheses hidden in this predicate.

| Binder or hypothesis | Classification |
| --- | --- |
| `n : ℕ`, dimension, in all four declarations and `Eucl`/`IsHeatRegular` | standing |
| `w : Eucl n × ℝ → ℝ` in `dx1`, `dx2`, an ambient scalar function | typing |
| `x : Eucl n` in `dx1`, `dx2` | source |
| `t : ℝ` in `dx1`, `dx2` | source |
| `ε : ℝ`, diffusion coefficient; positivity belongs to existence results, not forming the equation | source |
| `lam : ℝ`, discount coefficient | ruled (docs/TRAN2021_PLAN.md, section 16, owner decision of 7 December 2026) |
| `H : Eucl n → Eucl n → ℝ` | source |
| `T' : ℝ`, also `T` in the nested regularity predicate, finite slab parameter | ruled (docs/TRAN2021_PLAN.md, section 14, local existence stage) |
| `u : Eucl n × ℝ → ℝ`, also the function in `IsHeatRegular` | source |
| `A0 : ℝ`, bound on the value | ruled (docs/TRAN2021_PLAN.md, section 14, bounded-two-derivatives construction) |
| `A1 : ℝ`, bound on the first spatial derivative | ruled (docs/TRAN2021_PLAN.md, section 14, bounded-two-derivatives construction) |
| `A2 : ℝ`, bound on the second spatial derivative | ruled (docs/TRAN2021_PLAN.md, section 14, bounded-two-derivatives construction) |
| `.heat : IsHeatRegular T' u` | ruled (docs/TRAN2021_PLAN.md, section 14, classical solution from Duhamel construction) |
| `.smooth : ∀ t ∈ [0,T'], C²(u(·,t))` | ruled (docs/TRAN2021_PLAN.md, section 14, bounded-two-derivatives construction) |
| `.smooth` time `t` | source |
| `.smooth` membership `t ∈ [0,T']` | ruled (docs/TRAN2021_PLAN.md, section 14, local existence stage) |
| `.eq`, the pointwise discounted viscous HJ equation | ruled (docs/TRAN2021_PLAN.md, section 16, owner decision of 7 December 2026) |
| `.eq` point `p : Eucl n × ℝ` | source |
| `.eq` membership `p ∈ univ × (0,T')` | ruled (docs/TRAN2021_PLAN.md, section 14, local existence stage) |
| `.eq` summed index `i : Fin n` | typing |
| `.dx1_cont`, joint continuity of `Du` on the closed slab | ruled (docs/TRAN2021_PLAN.md, section 14, bounded-two-derivatives construction) |
| `.dx2_cont`, joint continuity of `D²u` on the closed slab | ruled (docs/TRAN2021_PLAN.md, section 14, bounded-two-derivatives construction) |
| `.bound0`, uniform value bound by `A0` | ruled (docs/TRAN2021_PLAN.md, section 14, bounded-two-derivatives construction) |
| `.bound1`, uniform derivative bound by `A1` | ruled (docs/TRAN2021_PLAN.md, section 14, bounded-two-derivatives construction) |
| `.bound2`, uniform Hessian bound by `A2` | ruled (docs/TRAN2021_PLAN.md, section 14, bounded-two-derivatives construction) |
| `.bound0` spatial point `x` | source |
| `.bound0` time `t` | source |
| `.bound0` membership `t ∈ [0,T']` | ruled (docs/TRAN2021_PLAN.md, section 14, local existence stage) |
| `.bound1` spatial point `x` | source |
| `.bound1` time `t` | source |
| `.bound1` membership `t ∈ [0,T']` | ruled (docs/TRAN2021_PLAN.md, section 14, local existence stage) |
| `.bound2` spatial point `x` | source |
| `.bound2` time `t` | source |
| `.bound2` membership `t ∈ [0,T']` | ruled (docs/TRAN2021_PLAN.md, section 14, local existence stage) |
| `heat.x_smooth`, spatial C² on positive times | source |
| `heat.x_smooth` time `t` | source |
| `heat.x_smooth` membership `t ∈ (0,T']` | ruled (docs/TRAN2021_PLAN.md, section 14, local existence stage) |
| `heat.t_smooth`, temporal C¹ within `(0,T']` | source |
| `heat.t_smooth` spatial point `x` | source |
| `heat.dx_cont`, continuity of each first spatial partial on positive times | source |
| `heat.dx_cont` coordinate index `i : Fin n` | typing |
| `heat.dxx_cont`, continuity of each second spatial partial on positive times | source |
| `heat.dxx_cont` coordinate index `i : Fin n` | typing |
| `heat.dxx_cont` coordinate index `j : Fin n` | typing |
| `heat.dt_cont`, joint continuity of the within-time derivative on `(0,T']` | source |
| `heat.cont`, joint continuity of the value through initial time | source |
| Points `p` in continuity-field function arguments | typing |
| Slice variables `x`, `y`, `s` in derivative and regularity expressions | typing |

No field assumes the conclusion of a regularity or existence theorem. The
constructor merely builds the conjunction from precisely these eight fields;
it neither supplies their proofs for free nor asserts that any solution exists.
There are no further constants, chosen witnesses or dependency restrictions
in its conclusion. Bounds are fixed inputs, uniform in x and t on this slab;
this definition makes no assertion of independence from H, epsilon, lambda,
the function or the slab length.

## Source against note

The source assumes a positive viscosity, regular Hamiltonian, a specified
initial datum and a global evolution. The definition packages the local PDE
and regularity only. It deliberately does not package those existence inputs,
the initial condition, coercivity or a uniform Bernstein estimate. This is
appropriate for a definition of a solution of an equation rather than a
solution of a prescribed initial-value problem. The note identifies the
separate global class and the role of the local class in the construction.
The note explicitly discloses both the discount term and the stronger,
quantified regularity class instead of attributing that bundle verbatim to Tran.

The recorded decision uses nonnegative lambda for the theorems. Allowing all
real coefficients in the predicate does not extend those theorems: every
term in the displayed equation still has its ordinary meaning for negative
lambda or nonpositive epsilon. No parabolic existence or comparison assertion
is made at those parameters. Likewise a finite slab is the domain of this
local definition, not a weakened replacement for the global source theorem.

## Note against Lean and separate definition checks

- **Body — PASS for `dx1`.** Line 78 takes the Fréchet derivative of the
  spatial slice, exactly as stated in the note, including the explicitly
  disclosed zero fallback outside differentiability.
- **Body — PASS for `dx2`.** Line 82 differentiates that derivative-valued
  spatial slice. It is the iterated derivative, not a time derivative or the
  square of the first derivative.
- **Body — PASS for `IsClosedHJSolution`.** Lines 106–121 are precisely the
  five prose items after unpacking `heat`. The diffusion sign is correct:
  subtracting epsilon times the trace on the left is equivalent to the
  source's right-hand-side epsilon Laplacian. The coordinate vectors are an
  orthonormal basis of Euclidean space, so the diagonal sum is that trace.
  `gradient` is the vector corresponding to the derivative covector in H.
  Norm of a real number is its absolute value; the derivative bounds are
  operator norms, as the note says, not sums of component bounds.
- **Carrier/type — PASS separately for all three definitions.** `dx1` is a
  real continuous linear functional; `dx2` is a continuous linear map into
  that space, equivalently a continuous bilinear form. The solution class
  is a proposition about a real scalar function on Euclidean space-time.
  It imposes spatial C² slice regularity and temporal C¹ regularity, not
  joint C² regularity that would incorrectly require two time derivatives.
- **Representative independence — PASS separately for all three.** These
  are pointwise functions, not equivalence classes. Values and spatial
  derivatives on a fixed time slice do not depend on values at other times.
  For positive T, changing an ambient extension outside the closed slab
  does not affect the within-time regularity or derivative at T, or any
  ordinary time derivative in the open interval. Thus the solution class
  is intrinsic to its slab. The cases T ≤ 0 are discussed below.
- **Characterization — PASS separately for all three.** The derivative
  wrappers exactly characterize the totalized operators described by the
  note. On members of the solution class they are actual classical
  derivatives everywhere on the closed slab. Unpacking the structure gives
  each stated condition, and providing those conditions constructs it via
  `.mk`; this is an equivalence, not merely consistency with the description.
  Its correspondence to the source is the disclosed construction class,
  not an assertion that every vaguely “smooth enough” function has bounded
  second derivatives.
- **Arbitrary choice — PASS separately for all three.** There is no
  `Classical.choose` witness deciding the meaning of the predicate.
  Derivatives are unique where used as derivatives. The totalized fallback
  of `dx1` and `dx2` is acknowledged explicitly, and the smoothness fields
  exclude it on the solution's domain. Standard noncomputable calculus
  machinery introduces no representative-dependent solution choice.

At t in (0,T'), a neighborhood of t lies inside (0,T']. Hence `heat.t_smooth`
implies ordinary differentiability there, and the `deriv` in `.eq` is genuine.
At t=T'>0, `heat.dt_cont` uses `derivWithin` on (0,T'], correctly giving the
one-sided time derivative, independently of the extension past T'. The note
requires the equation only on the open interval and therefore does not
mistakenly use an ambient derivative at the terminal endpoint. No temporal
smoothness at zero is required or claimed. Spatial C² at zero is explicitly
provided by `.smooth`, which is stronger than `heat.x_smooth` alone.

## Vacuity, examples and known traps

For T'>0, H=0, u=0 and A0=A1=A2=0 give a direct mathematical witness for all
fields, for every real epsilon and lambda and every dimension. All derivatives
are zero and all continuity and smoothness assertions hold. Thus this is not
an impossible bundle. The note's sine example for n≥1 has Laplacian -u,
time derivative -epsilon u, and spatial derivative norms at most
exp(-epsilon t). Its stated bounds for either sign of epsilon follow. The
constant-H example has u_t=-c and spatial derivatives zero when lambda=0;
for lambda≠0 the given exponential expression satisfies u_t+lambda u+c=0.
The sine example implicitly requires a first coordinate; the zero example
also covers dimension zero.

For T'<0 all intervals are empty, so the predicate imposes no conditions.
For T'=0 the equation and positive-time fields are empty, but spatial C²,
continuity on the time-zero slice and its three bounds remain. These are
faithful to the explicitly stated interval-based definition, not evidence
of an existence theorem on a negative-duration cylinder. For nonempty slabs,
negative A0, A1 or A2 make the corresponding norm bound impossible; there
is no theorem claiming every supplied bound admits a solution. Degenerate
dimension n=0 gives the expected scalar time equation with a zero Laplacian.

There are no integrals or divisions in the audited bodies and no unguarded
Fréchet derivatives on a solution slab. No support/relative-support issue,
L-infinity duality assertion, vector-target completeness problem, or L1 weak
compactness assertion is involved. The coordinate formulas are readable
finite-dimensional calculus. The note is explicitly a definition and has
no challenge; its constructor is not passed off as the existence theorem or
the Bernstein estimate.

## Mechanical warnings and validation

I ran the exact `coherence.disguised_theorems` warning routine on this note and
the existing production export. All four requested declarations were present;
it returned no warnings. I also inspected the source closure (`Eucl`, `dx1`,
`dx2`, `IsHeatRegular`, the solution structure and their constructors): no
argument-free Prop definition is assumed. The exported closure additionally
lists generated proof helpers associated with `rieszSymm`; these are proof
constants, not unproved assumptions. The export signatures agree with the
source read for this audit. I did not run the full `mfg.py coherence`, since
it calls `ensure_current` and may rebuild/write other files, contrary to this
task's one-file scope. No fresh Lean compilation is claimed.

The comparison was written without opening any other system's comparison.
Validation: `mfg.py audit-form` passed with no form findings.
