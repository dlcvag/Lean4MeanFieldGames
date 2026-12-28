# Fidelity audit by codex

## Source reconstruction (written before opening the note or Lean)

Source checked in the shared checkout's `literature/books/foundations/EvansGariepy2015.pdf`,
revised edition, bibliography key `evansgariepy2015`. The worktree has no local
literature directory. The book's introductory Warnings distinguish summability
(finite absolute integral) from its broader word integrability, and keep actual
functions rather than identifying almost-everywhere equal representatives.
All almost-everywhere statements below concern Lebesgue measure unless specified.

Definition 6.1 and Theorem 6.4, pp. 262–265: for every scalar real
function f in BVloc(R^n), f is approximately differentiable at almost every x.
The derivative is a linear map R^n to R; for every epsilon > 0, the relative
measure in shrinking positive-radius balls of points with normalized first-order
error exceeding epsilon tends to zero. The value at the base point is f(x),
not a freely chosen representative value. Remark (i) identifies this derivative
almost everywhere with the density Df of the absolutely continuous part of the
distributional derivative. Remark (ii) identifies it with the weak derivative
for Sobolev functions, including the local W^{1,1} case and p=infinity.
The null set may depend on f and on the chosen density/weak-gradient representative.
No global L1 or finite total variation premise is made. The density is locally L1.

## Verdict and source-to-note comparison

Verdict: PASS

All three claims preserve Theorem 6.4 and its Remarks (i)–(ii), including the
identification with the absolutely continuous density and with the weak gradient.
The separate general data formulation is not an additional restriction on BVloc:
the data exist for every such function. The weak-gradient form includes Wloc^{1,p}
for every 1<=p<=infinity, because on compact sets Lp implies L1. The scalar-to-R^1
embedding is isometric and neither strengthens nor weakens the assertion.

The references to pp. 263–265 are accurate. Definition 6.1 uses L(y-x); the sign
misprint in Definition 6.2 is a different definition and is already recorded in
`paper_registry/misprints/EvansGariepy2015.md`, row 6. Row 12 records the harmless
unclosed parenthesis in Remark (ii). The proof here needs only the all-dimensional
L1 form, so the separate critical-exponent endpoint objection does not affect it.

## Note-to-Lean comparison and binders

Read `lean/AnalysisBase/BoundedVariation/BVDifferentiability.lean:133`, :154 and :167,
and `Challenges/AnalysisBase/BoundedVariation/BVDifferentiability.lean:95`, :106 and :127.
The note's three numbered parts match the three signatures, their a.e. quantifiers,
functions and derivative maps. In each table dotted names expose a nested binder
or premise. Bound integration variables have the ambient-space types and are
renamings of the tabulated evaluation variables, not additional assumptions.

### `bv_ae_approxDifferentiableAt`

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`: Euclidean dimension (the singleton case is harmless) | standing |
| `E d`: Euclidean metric, real inner product and Lebesgue measure | standing |
| `f : E d → ℝ`: arbitrary real function | source |
| `hf`: locally BV on every relatively compact open set | source |
| `hf.V : Set (E d)`: universally quantified local domain | source |
| `hf.IsOpen V` | source |
| `hf.IsCompact (closure V)` | source |
| Conclusion `x`: Lebesgue-a.e. point | source |
| Conclusion `y`: scalar function evaluation | source |
| Conclusion `L`: an existential continuous linear approximate derivative | source |

### `bv_ae_hasApproxFDerivAt_density`

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`: Euclidean dimension (the singleton case is harmless) | standing |
| `E d`: Euclidean metric, real inner product and Lebesgue measure | standing |
| `f : E d → ℝ`: arbitrary real function | source |
| `hf`: locally BV on every relatively compact open set | source |
| `hf.V : Set (E d)`: universally quantified local domain | source |
| `hf.IsOpen V` | source |
| `hf.IsCompact (closure V)` | source |
| `μ : Measure (E d)`: derivative variation measure | source |
| `σ : E d → E d`: polar density | source |
| `g : E d → E d`: density of the absolutely continuous derivative | source |
| `N : Set (E d)`: a Borel carrier of the singular part | source |
| `hμK`: compact finiteness | source |
| `hμK.K`: every compact test set | source |
| `hμK.IsCompact K` | source |
| `hσm`: a.e. strong measurability of the polar density | source |
| `hσ`: norm one μ-a.e. | source |
| `hσ.x`: μ-a.e. point | source |
| `hrep`: distributional representation with the minus sign | source |
| `hrep.φ`: every vector test | source |
| `hrep.ContDiff ℝ 1 φ` | source |
| `hrep.HasCompactSupport φ` | source |
| `hN`: Borel measurability of N | source |
| `hN0`: Lebesgue nullity of N | source |
| `hac`: μ restricted to the complement of N is absolutely continuous | source |
| `hg`: local integrability of g | source |
| `hdec`: vector integral identity identifying g | source |
| `hdec.K`: every compact localization set | source |
| `hdec.IsCompact K` | source |
| `hdec.A`: every Borel subset in that localization | source |
| `hdec.MeasurableSet A` | source |
| `hdec.A ⊆ K` | source |
| Conclusion `x`: Lebesgue-a.e. point | source |
| Conclusion `y`: function evaluation | source |
| Conclusion `w`: argument of the map w ↦ inner(g(x),w)e₀ | source |

### `bv_ae_hasApproxFDerivAt_of_weakGradient`

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`: Euclidean dimension (the singleton case is harmless) | standing |
| `E d`: Euclidean metric, real inner product and Lebesgue measure | standing |
| `f : E d → ℝ`: arbitrary real function | source |
| `h : E d → E d`: weak-gradient representative | source |
| `hf`: local integrability of f | source |
| `hh`: local integrability of h | source |
| `hweak`: distributional gradient identity | source |
| `hweak.φ`: every vector test | source |
| `hweak.ContDiff ℝ 1 φ` | source |
| `hweak.HasCompactSupport φ` | source |
| Conclusion `x`: Lebesgue-a.e. point | source |
| Conclusion `y`: function evaluation | source |
| Conclusion `w`: argument of the map w ↦ inner(h(x),w)e₀ | source |

### Fields and definition binders

| Binder or hypothesis | Classification |
|---|---|
| `MemBV.Ω`: the local open set under consideration | source |
| `MemBV.u`: the function under consideration | source |
| `MemBV` first conjunct: integrability on Ω | source |
| `MemBV` second conjunct: variation on Ω is finite | source |
| `variation.φ : UnitField d Ω`: every unit test | source |
| `UnitField.d`: ambient dimension | source |
| `UnitField.Ω`: domain of the test | source |
| `UnitField.val`: globally extended vector test | source |
| `UnitField.regular`: C1 regularity | source |
| `UnitField.compact`: compact topological support | source |
| `UnitField.inside`: topological support contained in Ω | source |
| `UnitField.bound`: norm at most one | source |
| `UnitField.bound.x`: every point of the ambient space | source |
| `div.φ`: vector test being differentiated | source |
| `div.x`: evaluation point | source |
| `coordDeriv.f`: coordinate function of that test | source |
| `coordDeriv.i : Fin d`: each coordinate direction | source |
| `coordDeriv.x`: evaluation point | source |
| Implicit `d` in `MemBV`, `variation`, `div`, `coordDeriv`: same Euclidean dimension | typing |
| `HasApproxFDerivAt.f`: map to R^1 | source |
| `HasApproxFDerivAt.L`: candidate linear derivative | source |
| `HasApproxFDerivAt.x`: base point | source |
| `HasApproxFDerivAt.ε`: every real tolerance | source |
| `HasApproxFDerivAt.0 < ε` | source |
| `HasApproxFDerivAt.r`: radius, tending to zero through positive values | source |
| `HasApproxFDerivAt.y`: variable of the exceptional set | source |
| `ApproxDifferentiableAt.f`: map | source |
| `ApproxDifferentiableAt.x`: base point | source |
| `ApproxDifferentiableAt.L`: existential approximate derivative | source |
| `n`, `m` in approximate predicates: dimension indices, here n=d and m=1 | typing |
| Continuous-linear-map continuity: automatic for linear maps on finite-dimensional R^d | typing |


## Definition and junk-value checks

The statement definitions were read in
`lean/AnalysisBase/Spec/BoundedVariation/Basic.lean:24`–the end of that file.
For `E`, `coordDeriv`, `div`, `UnitField`, `variation`, and `MemBV`:

- Body: PASS. Divergence is the sum of coordinate derivatives; the unit fields
  have C1 regularity, compact support **inside** the domain and Euclidean norm
  at most one. The nonnegative extended supremum is the classical variation:
  zero and negation are available tests, so clipping negative pairings loses nothing.
- Carrier/type: PASS. The space is finite-dimensional real Euclidean space,
  the variation lies in ENNReal, and BV functions are actual scalar functions.
- Independence of representatives: PASS in the required a.e. sense. Variation
  and BV membership depend only on the Lebesgue class. Pointwise tangent claims
  use the actual f(x); changing f on a null set may change which x are good,
  but preserves the a.e. theorem. Likewise changing g a.e. changes only a null set.
- Characterization: PASS. The universal local `MemBV` hypothesis is precisely
  BVloc, as checked by `bvLoc_iff_memBV`, not a smaller class of smooth functions.
- Arbitrary choices: PASS. No chosen derivative or zero fallback defines the
  conclusion. `fderiv` occurs only on C1 test functions, never on the BV function.
  Every pairing is integrable: local integrability times a bounded compactly
  supported derivative for the left side, and compact finiteness plus unit polar
  density for the right. The integrals in hdec are also genuinely integrable.

For all positive radii Euclidean balls have finite, strictly positive volume,
including in dimension zero (a singleton of volume one). Thus dividing by ball
volume cannot manufacture a zero limit. The filters use r tending to zero from
above, not nonpositive radii. Lower-integral averages in the L1/critical estimates
retain infinity for a nonintegrable norm, rather than the Bochner zero fallback.

The internal `BVDecomp` of
`lean/AnalysisBase/BoundedVariation/BVDecompPairing.lean:39` is constructed in the
proof, not an additional headline premise. Its fields hμK, hσm, hσ, hrep, hN,
hN0, hac, hg and hdec are exactly the explicit hypotheses tabulated above;
hfloc is local integrability, derived from hf. It contains no differentiability
assumption or fixed proposition. `BVDecomp.exists_of_bvLoc` in
`lean/AnalysisBase/BoundedVariation/BVDifferentiability.lean:77` obtains all the
data from the structure and decomposition results, so the conditional formulation
has not assumed the main analytic conclusion.

## Mechanical checks and scope

`mfg.py coherence` completed: 1654 notes, 0 problems. It printed only the general
notice that 383 upstream declarations have no note yet; it printed no closed-Prop
or other statement-specific warning for these declarations. I also inspected the
project definition bodies rather than relying on that check. The production and
challenge signatures are identical after whitespace normalization. This is a
fidelity audit, not a new build, kernel replay or challenge-check receipt.
No other system's comparison or seeded expected verdict was opened.

## Approximate-derivative definitions, dependency and nonvacuity

Read `lean/AnalysisBase/Spec/Lp/Approximate.lean:59` and :70. For
`HasApproxFDerivAt` and `ApproxDifferentiableAt`, body: PASS; carrier/type: PASS;
representative independence: PASS for the a.e. theorem, not pointwise after changing
f(x); characterization: PASS; arbitrary-choice independence: PASS. They say exactly
that the first-order error is small in density for every epsilon, and existentially
quantify a derivative. The error at y=x is zero, so the strict exceptional-set
inequality is false there. No division by distance at the base point is used.
Using strict rather than non-strict thresholds is equivalent by changing epsilon.
Closed balls match the source's convention; open-ball intermediate estimates are
equivalent by null spheres. The dot product has the correct order y-x.

For d=0 the domain is a singleton, every linear map out of it is zero and the
exceptional set is empty. This is a harmless valid boundary case, not vacuity.
For d>0, affine f(y)=a dot y+b with μ=norm(a) times Lebesgue measure,
σ=a/norm(a) if a is nonzero, g=a, N=empty gives a nonzero example with infinite
global mass allowed. For a=0 choose μ=0 and σ=0. The weak-gradient hypotheses
also hold with h=a. A jump function supplies a singular-derivative example;
its density is zero and the conclusion holds off its jump hyperplane.

The derivative at each good x is determined by g(x) or h(x), and is unique;
its null exceptional set may depend on the function and representatives. There
is no claimed uniform exceptional set over every representative and no hidden
universal constant. The statements are readable geometric claims. They assume
neither L1 weak compactness nor a false identification of the dual of Linfinity;
the vector target is explicitly finite dimensional. Compact support is genuinely
inside each local domain. These are the source's differentiability conclusions,
not a smooth-case substitute.

Form validation: `mfg.py audit-form` (run after completing this comparison).
