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
| `hU : ContDiffOn ℝ 2 U (Ioi 0)` | ruled (plan.md section 7, project lemmas) |
| `t : ℝ`, the evaluation time | ruled (plan.md section 7, project lemmas) |
| `ht : t ∈ I` | ruled (plan.md section 7, project lemmas) |
| Local `let P := fun r => r * deriv U r - U r` (definition, not an assumption) | typing |
| Bound spatial variable in the right-hand integral | typing |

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

This is explicitly tagged as a project lemma and its Fidelity section disclaims
a printed source. No external source is cited, so there is no bibliography key
or literature passage to check. The audit verifies this mathematical claim under
`plan.md` section 7's project-lemma rule, without assigning it coverage of a
printed source theorem.

The Statement agrees with
`lean/PDEBase/FokkerPlanck/SmoothDisplacementConvexity.lean:71` and
`Challenges/PDEBase/FokkerPlanck/SmoothDisplacementConvexity.lean:35`.
It takes C² regularity of U on positive arguments, joint C∞ regularity of m,v,
pointwise positivity and the pointwise continuity equation on all of I × R^d.
There is no connectedness, zero acceleration, velocity-symmetry, McCann, or
pressure-sign assumption in this theorem. The conclusion is at every t in I,
with the minus sign outside the integral of P(m) div v. The `let P` introduces
the displayed pressure and is not an extra arbitrary function or a premise.
The total mass of m need not be one. Curried Lean functions represent the
uncurried functions of time and space in the note without changing quantifiers.

## Independent proof and nonvacuity

For any smooth periodic scalar f the cell transport identity is
(d/dt)∫ f = ∫(D_t f + f div v): integrate div(fv) to zero.
The continuity equation expands to D_t m = −m div v. With f = U(m), the chain
rule gives D_t f = −m U′(m) div v, so

F′ = ∫[U(m) − m U′(m)] div v = −∫P(m) div v.

All operations are legitimate by the compact-neighborhood argument above.
This proof needs less smoothness than the declared C∞ data, as the note
acknowledges, but proves precisely the stated project lemma.

For every dimension, I = R, m = 1, v = 0, U(r) = r² satisfies the hypotheses.
For a nonzero derivative take dimension one, w(y) = sin(2πy),
X_t(y) = y + t w(y), |t| < 1/(4π), and m₀(y) = 1 + ε cos(2πy), 0 < ε < 1.
Define m(t,X_t(y)) = m₀(y)/(1 + t w′(y)) and v(t,X_t(y)) = w(y).
The flow is an equivariant smooth diffeomorphism; its Jacobian is positive and
the density solves the continuity equation. With U(r) = r log r on positive
arguments, P(r) = r, and
F′(0) = −∫₀¹ (1 + ε cos(2πx)) 2π cos(2πx) dx = −πε ≠ 0.
Any definition of U at nonpositive arguments is harmless. These formulas need
only hold on I; arbitrary extensions outside I give the globally typed functions.
This is a concrete nontrivial example for the note's “generally nonzero” claim.

Endpoint checks: dimension zero is allowed. The coordinate sum is empty, the
cell has volume one, and the continuity equation gives ∂t m = 0; hence both
sides genuinely vanish. The time set need not be connected because the result
is local at t. An empty I supplies no `ht`, which is appropriate. No derivative
at a boundary time or at density zero is asserted, and no discarded exponent
endpoint is involved.

Conclusion dependencies: the equality involves only the supplied d,m,v,U,t and
the fixed cell, with no constant or existential witness. Although the target is
written using `deriv` rather than `HasDerivAt`, its hypotheses establish an
actual derivative of F; the identity is not weakened to a totalization artifact.
It is the advertised first variation, and does not pretend to prove the
subsequent convexity theorem.

The coherence warning about the proved-but-claimed displacement-convexity task
belongs to the companion note; no task-state warning names this note.

Verdict: PASS — the note and challenge match the production statement, and the
independent transport calculation proves this disclosed project lemma with
genuine integrals and derivatives and no excess hypothesis.
