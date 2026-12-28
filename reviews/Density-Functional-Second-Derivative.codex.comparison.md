# Independent fidelity comparison (codex)

## Premises and quantifiers before inspecting the Lean files

Source identification: the note metadata has `sources: []`, the tag `project-lemma`,
and its Fidelity paragraph says that there is no printed source for this form.
There is consequently no cited passage in `literature/` whose premises or
quantifiers can be reconstructed. The relevant acceptance rule is `plan.md`
section 7, “Restricted statements and project lemmas”. This audit supplies an
independent mathematical derivation, rather than attributing a statement to an
uncited source. The Fidelity extraction also displayed the generated Lean
signature; this preliminary record was written after that display, but before
opening either the implementation or the challenge. Thus the requested strict
premises-before-any-Lean ordering was not fully achieved.

Independent mathematical premises: let d be a finite spatial dimension and I an
open real time set. Let m(t,x) be a strictly positive, jointly smooth real density
and v(t,x) a jointly smooth real vector field on I × R^d, each periodic of period
one in every spatial coordinate. Impose the continuity equation
∂t m + div(m v) = 0 at every (t,x). No probability normalization is needed.
Let U be a scalar function smooth enough on (0,∞), and define
P(r) = r U′(r) − U(r). Integrate with ordinary Lebesgue measure on the unit cell.
All these data are universally quantified, and local derivative identities hold
at every t in I. Strict positivity on a compact time-space neighborhood keeps
U and its derivatives away from their potentially singular endpoint r = 0.

Writing θ = div v and D_t = ∂t + v·∇, the continuity equation gives
D_t m = −m θ. Periodic integration by parts gives
F′(t) = −∫ P(m) θ, where F(t) = ∫ U(m).
If a = D_t v and S = Dv, then D_t θ = div a − tr(S²).
Differentiating F′ and integrating transport and acceleration terms by parts gives
F″(t) = ∫ [P(m) tr(S²) + (m P′(m) − P(m)) θ² + P′(m) ∇m·a].
For d ≥ 1, symmetric S, a = 0, P ≥ 0, and
m P′ ≥ (1 − 1/d)P, the trace inequality tr(S²) ≥ θ²/d makes this
integrand nonnegative. On a connected open time interval, F″ ≥ 0 implies
convexity. No conclusion constant or auxiliary witness is introduced.

## Binder and hypothesis classification

There is no printed-source hypothesis to label `source` or `standing` here.
The semantic assumptions are `ruled` by the explicit project-lemma permission in
`plan.md` section 7, “Restricted statements and project lemmas”, with the proof
sketch in this comparison. This does not claim coverage of a printed theorem.
All data binders are universal, including the implicit section variables.

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`, the finite Euclidean dimension | ruled (plan.md section 7, project lemmas) |
| `I : Set ℝ`, the time set | ruled (plan.md section 7, project lemmas) |
| `m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ`, the density | ruled (plan.md section 7, project lemmas) |
| `v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`, the velocity | ruled (plan.md section 7, project lemmas) |
| `U : ℝ → ℝ`, the scalar energy density, evaluated only at positive density | ruled (plan.md section 7, project lemmas) |
| `hI : IsOpen I` | ruled (plan.md section 7, project lemmas) |
| `hm`: joint `C∞` regularity of `m` on `I ×ˢ univ` | ruled (plan.md section 7, project lemmas) |
| `hv`: joint `C∞` regularity of `v` on `I ×ˢ univ` | ruled (plan.md section 7, project lemmas) |
| `hm_per : ∀ t ∈ I, IsPeriodic (m t)` | ruled (plan.md section 7, project lemmas) |
| `hv_per : ∀ t ∈ I, IsPeriodic (v t)` | ruled (plan.md section 7, project lemmas) |
| `hm_pos : ∀ t ∈ I, ∀ x, 0 < m t x` | ruled (plan.md section 7, project lemmas) |
| `hCE : ∀ t ∈ I, ∀ x, dtVec m t x + divVec (fun y => m t y • v t y) x = 0` | ruled (plan.md section 7, project lemmas) |
| Nested `t : ℝ` in each time-dependent hypothesis | ruled (plan.md section 7, project lemmas) |
| Nested proof `t ∈ I` in each such hypothesis | ruled (plan.md section 7, project lemmas) |
| Nested `x : EuclideanSpace ℝ (Fin d)` in each pointwise hypothesis | ruled (plan.md section 7, project lemmas) |
| `IsPeriodic` expansion: every lattice vector `k : Fin d → ℤ` | ruled (plan.md section 7, project lemmas) |
| `IsPeriodic` expansion: every spatial point `x` and equality `f (x + k) = f x` | ruled (plan.md section 7, project lemmas) |
| Definition parameter `E : Type*` in `IsPeriodic`, instantiated with the displayed scalar or vector target | typing |
| Bound spatial variable `y` in the flux `fun y => m t y • v t y` | typing |
| Bound time variable `τ` of the density functional | typing |
| Bound spatial integration variable `x` of the density functional | typing |
| Bound scalar argument `r` in `P(r) = r U′(r) − U(r)` | typing |
| `hU : ContDiffOn ℝ 3 U (Ioi 0)` | ruled (plan.md section 7, project lemmas) |
| `t : ℝ`, the evaluation time | ruled (plan.md section 7, project lemmas) |
| `ht : t ∈ I` | ruled (plan.md section 7, project lemmas) |
| Local `let P := fun r => r * deriv U r - U r` (definition, not an assumption) | typing |
| Bound spatial variable in the right-hand integral | typing |
| Local `let theta := fun τ y => divVec (v τ) y` (definition, not an assumption) | typing |
| Bound `τ : ℝ` and `y : EuclideanSpace ℝ (Fin d)` in `theta` | typing |
| Summation coordinate `i : Fin d` in the acceleration term | typing |
| Matrix multiplication/trace coordinates `i,j : Fin d` | typing |

## Definitions and their meaning

The statement uses no project-defined structure or hypothesis bundle. In
particular it uses the predicate `IsPeriodic`, not the `SmoothPeriodic` structure;
the latter's `toFun`, `smooth`, and `periodic` fields are not hidden assumptions
of this theorem. The Euclidean, matrix, derivative, and integration structures
are standard Mathlib objects with their canonical real instances.

Checked `lean/AnalysisBase/Spec/Domains/Torus.lean:27` (`IsPeriodic`),
`:31` (`partialDeriv`), and `:43` (`euclideanCell`), and the applicable definitions
in `lean/AnalysisBase/Spec/Domains/TorusVectorCalculus.lean:36` (`dtVec`),
`:40` (`divVec`), `:45` (`jac`), `:50` (`matDeriv`), and `:55` (`matDerivVec`).
The definitions agree with the Statements in
`vault/AnalysisBase/Domains/Smooth-Periodic-Function.md`,
`vault/AnalysisBase/Domains/Torus-Eulerian-Calculus.md`, and
`vault/AnalysisBase/Domains/Torus-Measure.md`.

Definition body verdict: PASS. Periodicity quantifies over every integer lattice
translation. The cell imposes `0 < x_i ≤ 1` on every coordinate. Coordinate
partials apply the Fréchet derivative to the standard unit vector. Time
derivatives are scalar derivatives. Divergence is the coordinate trace;
`jac i j = ∂j v_i`; `matDerivVec v w` means `∂t w + (v·∇)w`, in that argument
order. The local pressure formula is exactly `r * deriv U r - U r`.

Carrier/type verdict: PASS. Scalars are real, vectors are finite-dimensional
Euclidean vectors, and the integral is with respect to Lebesgue volume restricted
to the unit cell. There is no arbitrary measure, vector norm, or implicit
probability normalization of `m`.

Representative-independence verdict: PASS. These are ordinary functions on
Euclidean space, not equivalence classes with chosen representatives. Integer
periodicity makes their torus interpretations independent of the representative;
their spatial derivatives are periodic as well. Theorems integrate on a fixed
cell and do not invoke `torusSection` or a representative choice. Boundary faces
have zero volume in positive dimension. In dimension zero the cell is the whole
one-point space, of volume one.

Characterization verdict: PASS. Expanding the definitions gives the usual
classical differential operators and precisely lattice periodicity, rather than
a predicate merely consistent with those notions. No conclusion is supplied as
a field of an input structure.

Arbitrary-choice/junk-value verdict: PASS on the asserted domain. Neither the
pressure nor any project operator chooses a witness. `deriv` and `fderiv` do
have zero fallbacks, but smoothness and openness ensure genuine differentiability
at every point used. Values of `U` at nonpositive arguments and of `m,v` outside
`I` cannot affect an interior derivative.

## Integrability and genuine derivatives

Fix any t in I. Choose a closed time neighborhood J contained in I and the closed
unit spatial cube K. Joint continuity and strict positivity give a positive
minimum of m on J × K and a finite maximum. The needed derivatives of U are
continuous on this compact positive range. Hence the composed integrands and
required time/spatial derivatives are continuous and bounded on J × K. They are
integrable on the half-open cell, and differentiation under the integral follows
from a uniform local integrable bound. Periodicity cancels the opposite-face
boundary terms. This explicitly rules out a zero integral caused by failure of
integrability, and a zero derivative caused by failure of differentiability.

This is also reflected in the implementation:
`lean/AnalysisBase/Domains/TorusVectorCalculus.lean:466` proves an actual
`HasDerivAt` using a compact time-space rectangle and dominated differentiation.
The second-derivative engine at
`lean/PDEBase/FokkerPlanck/SmoothDisplacementConvexity.lean:101` proves
`HasDerivAt (deriv F)`, not just an equality of totalized derivatives. The
second-derivative proof explicitly supplies integrability for the split terms
before commuting sums and integrals or adding/subtracting integrals.

## Scope, readability, and known traps

All assumptions have direct classical meanings. Joint smoothness is stronger
than necessary but is explicitly disclosed in the Statements and Fidelity
sections, and acceptable for these identified project lemmas under section 7.
No probability mass assumption, global-in-time bound, or endpoint regularity is
silently added. This is a concrete finite-dimensional periodic PDE calculation,
as contemplated by `plan.md` section 14, not an unmotivated abstraction.

The compact-support trap does not occur: there is no support assumption and
boundary cancellation is obtained from periodicity. There is no claim about
L∞ duals, no extraction of a weakly convergent subsequence from L¹ boundedness,
and no vector-valued estimate on an unspecified target space. The integral is
scalar-valued and the velocity has its explicit Euclidean target.

## Mechanical checks and audit limits

Ran `mfg.py coherence` without `--write`: it reported 1656 notes and zero
problems. It issued no argument-free `Prop` warning for any of these statements.
The direct definition inspection likewise found no such proposition or hidden
assumed theorem in their statement closures. Its warning about
`Torus-Cell-Transport-Rule` being proved while task
`TORUS-VECTOR-CALCULUS-PIOLA` remains claimed is a task-record discrepancy,
not an additional premise. Its repository-wide notice about 381 upstream
declarations without notes is not a warning of a malformed theorem here.

Ran `mfg.py audit-form` on all three comparisons: each reported that the form
is right (PASS).

The explicit signatures of all three production theorems were compared as text
with their challenge signatures and were identical. Their shared section
variables, namespace, and opened specifications were checked too. The challenge
imports Mathlib and the specification only; it does not import its solution.
This audit did not rebuild Lean, rerun the kernel checker, or record an audit.
No other system's comparison or seeded-test fixture was read. Only the three
requested comparison files were written. The procedural ordering limitation is
stated in the opening section; the mathematical verdict below concerns fidelity.

## Source against note; note against Lean

The note is explicitly a project lemma without a printed source or bibliography
citation. Thus no literature passage or cited source quantifier is available to
verify; the applicable rule is `plan.md` section 7's project-lemma permission,
which requires the independent proof below. No full source theorem is claimed
as covered by this restricted smooth periodic calculation.

The Statement agrees with
`lean/PDEBase/FokkerPlanck/SmoothDisplacementConvexity.lean:142` and
`Challenges/PDEBase/FokkerPlanck/SmoothDisplacementConvexity.lean:51`.
All implicit dimension, time-set, density, and velocity binders were included.
There is no symmetry or zero-acceleration hypothesis here: the acceleration term
is retained. U is C³ on positive arguments; the pressure derivative is the
derivative of rU′(r) − U(r), and the coefficient of θ² is mP′(m) − P(m).
`(jac v t x * jac v t x).trace` means tr(S²), not (tr S)² and not tr(SᵀS).
The coordinate sum is exactly ∇m·a, with a = matDerivVec v v. Parentheses
place all three summands inside the same spatial integral.

The prose additionally says that the first derivative is differentiable.
The public conclusion exposes the equality of iterated `deriv`, rather than
conjoining differentiability. This is not a false extra prose assertion or a
junk-value gap: differentiability follows from the hypotheses by the proof below,
and is explicitly established by `hasDerivAt_firstDeriv` at line 101 before the
identity is proved. A public `HasDerivAt` corollary could make that evidence
easier to reuse, but is not needed for this fidelity verdict.

## Independent proof and nonvacuity

Write θ = div v, Sij = ∂j vi, a = ∂t v + (v·∇)v. Commutation of classical
partial derivatives gives

div a = ∂t θ + v·∇θ + Σij (∂i vj)(∂j vi),

so D_t θ = div a − tr(S²). The first-derivative formula holds throughout the
open time set, and its right-hand integrand is jointly C¹. It follows that F′
is genuinely differentiable. Applying the cell transport identity to P(m)θ
and using D_t m = −mθ yields

F″ = −∫[P′(m)(−mθ)θ + P(m)(div a − tr(S²)) + P(m)θ²]
   = ∫[P(m)tr(S²) + (mP′(m) − P(m))θ² − P(m)div a].

The acceleration is periodic because v and its derivatives are periodic
(including time derivatives, since periodicity holds throughout an open time
neighborhood). Integration by parts gives
−∫P(m)div a = ∫P′(m)∇m·a, establishing the plus sign and all coefficients.
This independent proof requires no hidden theorem hypothesis or sign condition.

The constant example I = R, m = 1, v = 0, U(r) = r² satisfies all hypotheses.
For a nonzero second derivative use d = 1, w(y) = sin(2πy),
X_t(y) = y + t w(y), |t| < 1/(4π),
m(t,X_t(y)) = 1/(1+t w′(y)), v(t,X_t(y)) = w(y).
This is a smooth positive periodic continuity-equation solution, with a = 0.
For U(r) = r², F(t) = ∫₀¹ 1/(1+t w′(y)) dy and F″(0) = 4π² > 0.
Thus a nonzero pointwise trace term is not the only evidence of nonvacuity:
the full functional really has a nonzero second derivative.

A separate example tests the acceleration sign. Set
X_t(y) = y + (t²/2)w(y), m₀(y) = 1 + ε cos(2πy), 0 < ε < 1,
and m(t,X_t(y)) = m₀(y)/∂y X_t(y),
v(t,X_t(y)) = ∂t X_t(y), on a sufficiently small open interval about zero.
At t = 0, v = 0, S = 0, θ = 0, a = w and m = m₀. With U(r) = r²,
F(t) = ∫₀¹ m₀(y)²/[1+(t²/2)w′(y)] dy, hence
F″(0) = −∫₀¹ m₀² w′ dy = −2πε.
The displayed acceleration term is ∫₀¹ 2m₀ m₀′ w dy = −2πε as well.
A reversed acceleration sign or a missing term would fail this example.
As another check, the two-dimensional shear v = (sin(2πx₂),0), m = 1 is
stationary with tr(S²) = 0 although S can be nonzero; replacing tr(S²) by a
squared Frobenius norm would be wrong. The actual statement does not do so.

Dimension zero is included: all coordinate sums vanish and the continuity
equation makes m stationary locally, so the second derivative vanishes for
mathematical reasons. Disconnected open I is permitted because the formula is
local. Empty I gives no evaluation time, and no closed-time endpoint or
zero-density assertion is made. Outside I the functions may be extended
arbitrarily; no extra global flow restriction is imposed by their Lean types.

Conclusion dependencies: there are no existential constants or witnesses.
Every quantity depends only on the supplied d,m,v,U,t and the fixed cell, and
a is derived from v rather than chosen independently. The complete transport
identity is proved; no convexity conclusion is silently substituted for it.

The coherence warning about the proved-but-claimed displacement-convexity task
belongs to the companion note; no task-state warning names this note.

Verdict: PASS — the full second-derivative identity matches its note and
challenge, including nonsymmetric velocity gradients and nonzero acceleration;
the independent proof and examples rule out the relevant sign, trace, and
junk-value errors.
