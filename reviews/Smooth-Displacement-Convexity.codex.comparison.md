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
| `hd : 1 ≤ d` | ruled (plan.md section 7, project lemmas; explicit nonzero dimension) |
| `hU : ContDiffOn ℝ 3 U (Ioi 0)` | ruled (plan.md section 7, project lemmas) |
| `hconn : IsPreconnected I` | ruled (plan.md section 7, project lemmas) |
| `hS_symm : ∀ t ∈ I, ∀ x, (jac v t x).IsSymm` | ruled (plan.md section 7, project lemmas) |
| `ha_zero : ∀ t ∈ I, ∀ x i, matDerivVec v v t x i = 0` | ruled (plan.md section 7, project lemmas) |
| Nested coordinate `i : Fin d` in `ha_zero` | ruled (plan.md section 7, project lemmas) |
| `hP_nonneg : ∀ r > 0, 0 ≤ r * deriv U r - U r` | ruled (plan.md section 7, project lemmas) |
| `hMcCann : ∀ r > 0, (1 - 1 / (d : ℝ)) * P r ≤ r * deriv P r` | ruled (plan.md section 7, project lemmas) |
| Each `r : ℝ` and premise `0 < r` in the two pressure conditions | ruled (plan.md section 7, project lemmas) |
| Bound `s : ℝ` in the pressure function differentiated by `hMcCann` | typing |
| Coordinate indices in symmetry and the operator sums | typing |
| Convexity's universal times `s,t ∈ I` and nonnegative weights summing to one | ruled (plan.md section 7, project lemmas) |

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

No external source is cited, so there is no bibliography key or literature
passage to verify and no source-coverage credit is claimed. The Statement
explicitly describes the positive, smooth periodic setting and the two velocity
conditions. This is the project-lemma route permitted by section 7, rather than
a formalization of the full optimal-transport theorem for nonsmooth densities.
The title and explanation should be read with that stated scope: no existence of
an optimal transport map or characterization of every Wasserstein geodesic is
asserted or used.

The Statement agrees with
`lean/PDEBase/FokkerPlanck/SmoothDisplacementConvexity.lean:271` and
`Challenges/PDEBase/FokkerPlanck/SmoothDisplacementConvexity.lean:71`.
`IsPreconnected I` makes I convex as a subset of the real line; together with
openness it includes possibly empty or unbounded intervals. The duplicated
“Let I be open” in the prose is editorial only. The McCann coefficient is exactly
`1 - 1 / (d : ℝ)`, its inequality has the correct direction, and the pressure
conditions hold for every positive real argument, not merely almost everywhere.
The velocity conditions hold for every time in I and every spatial point.
Componentwise zero acceleration is exactly vector zero, not an integral or norm
condition. There are no omitted smallness or global-existence assumptions.

## Independent proof and nonvacuity

From the derivative calculation in the opening section, write S = Dv and
θ = tr S. Symmetry gives tr(S²) = Σij Sij². Cauchy–Schwarz on the d diagonal
entries gives θ² ≤ d tr(S²). Since P(m) ≥ 0,

P(m) tr(S²) + (m P′(m) − P(m)) θ²
≥ [m P′(m) − (1 − 1/d)P(m)] θ² ≥ 0.

The acceleration term is zero. Integrability makes its integral nonnegative;
the actual twice differentiable F therefore has F″ ≥ 0. Its derivative is
monotone on each interval, and the mean-value theorem yields ConvexOn on I.
This proves the assertion independently of the formal proof and justifies every
semantic premise classified under the project-lemma ruling.

A simple admissible instance is I = R, any d ≥ 1, m = 1, constant v, and U(r) = r².
Here P(r) = r² and rP′(r) = 2r², so both pressure conditions hold. Importantly,
nonconstant examples exist on bounded time intervals: in dimension one put
w(y) = sin(2πy), X_t(y) = y + t w(y), and |t| < 1/(4π).
Then J_t(y) = 1 + t w′(y) > 0, X_t is an equivariant diffeomorphism, and define
m(t,X_t(y)) = 1/J_t(y), v(t,X_t(y)) = w(y). These are smooth positive periodic
data satisfying the continuity equation and zero material acceleration;
symmetry is automatic in dimension one. With U(r) = r², change of variables gives
F(t) = ∫₀¹ 1/J_t(y) dy and F″(0) = 2∫₀¹ (w′)² dy = 4π² > 0.
Extend the functions arbitrarily outside I; the hypotheses concern only I.
Thus the assumptions permit genuine, strictly convex evolution, not only static
or zero-energy examples.

Boundary checks: `hd` excludes division by zero. At d = 1 the pressure condition
reduces to 0 ≤ rP′(r), exactly as the note says. The omitted d = 0 case would have
a trivial constant-in-time density under the continuity equation but no
classical 1/d criterion; the note explicitly gives this reason. At r = 0 the
energy may be singular, so strict positivity and an open positive smoothness
domain are substantive and disclosed. No closed-time endpoint is claimed.
The empty I case is legitimately vacuous and does not make the nonempty cases
vacuous.

Conclusion dependencies: F is determined by d, m, U and the fixed cell, and
convexity is asserted on the supplied I. The field v supplies the evolution
hypotheses; there is no existential constant, modulus, selected minimizer, or
uniformity claim. Convexity means the full inequality for any two times and
convex weights in I, not just nonnegativity of an unrelated auxiliary quantity.

The additional coherence warning for this note says that
`CONTINUITY-EQUATION-DISPLACEMENT-CONVEXITY-MULTID` remains claimed although the
result is proved. It concerns task bookkeeping only and does not weaken the
mathematical target.

Verdict: PASS — the openly scoped project lemma has the stated hypotheses and
full convexity conclusion, justified by the independent calculation above;
there is no excess assumption, circular bundle, or junk-value dependence.
