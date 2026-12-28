# Fidelity audit by codex

## Source reconstruction (written before opening the note or Lean)

Source checked in the shared checkout's `literature/books/foundations/EvansGariepy2015.pdf`,
revised edition, bibliography key `evansgariepy2015`. The worktree has no local
literature directory. The book's introductory Warnings distinguish summability
(finite absolute integral) from its broader word integrability, and keep actual
functions rather than identifying almost-everywhere equal representatives.
All almost-everywhere statements below concern Lebesgue measure unless specified.

Definitions 5.1–5.2 and Theorem 5.1, pp. 193–197: U is open in R^n,
f:U to R is locally summable, and for each open V compactly contained in U the
supremum of integral f div phi over phi in C_c^1(V;R^n), |phi|<=1, is finite.
There exist a Radon measure mu on U and a mu-measurable sigma:U to R^n with
|sigma|=1 mu-a.e. and integral f div phi=-integral phi dot sigma dmu for every
C_c^1(U;R^n) test. The converse follows from compact finiteness of mu; uniqueness
means equality of variation measures and equality of polar fields mu-a.e., not
pointwise equality. No global finite mass is assumed. Definition 5.1's global
BV additionally requires global L1 and finite total variation. All representation
witnesses may depend on f and U.

## Verdict and comparisons

Verdict: PASS

The three statements accurately capture Definition 5.2, Theorem 5.1 and the
well-definedness of its variation/polar pair. The note distinguishes the extra
uniqueness assertion and the strengthened formula for every open V contained in U
from what is printed on pp. 194–197. The measure is locally finite on U, not
necessarily finite on all U or locally finite across its boundary in the ambient
space. The ambient zero extension is exactly a measure on U.

Read `lean/AnalysisBase/BoundedVariation/StructureTheorem.lean:29`, :64, :178 and
`Challenges/AnalysisBase/BoundedVariation/StructureTheorem.lean:40`, :53, :67.
All three signatures match, including local integrability in uniqueness, explicit
integrability in existence, every-open-set variation equality, and a.e. rather
than pointwise equality of σ. The source's standing openness of U is present.
No global integrability or global finite total variation has slipped in.

## Binder and expanded-field tables

Repeated dotted rows below identify the individual nested quantifiers and
hypotheses of each theorem. Dummy integration/evaluation variables have the
already specified Euclidean type; renaming them introduces no premise.

### `bvLoc_iff_memBV`

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`: Euclidean dimension, including the harmless singleton case | standing |
| `E d`: real Euclidean norm, inner product and Lebesgue measure | standing |
| `U : Set (E d)` | standing |
| `hU`: U open | standing |
| `f : E d → ℝ` | source |
| Left conjunct: local integrability on U | source |
| Left `V`: every relatively compact open subdomain | source |
| Left `IsOpen V` | source |
| Left `IsCompact (closure V)` | source |
| Left `closure V ⊆ U` | source |
| Left existential `C : ℝ`: bound depending on V and f | source |
| Left `φ : UnitField d V`: every unit test | source |
| Left pairing bounded by C | source |
| Right `V`: every relatively compact open subdomain | source |
| Right `IsOpen V` | source |
| Right `IsCompact (closure V)` | source |
| Right `closure V ⊆ U` | source |
| Right `MemBV V f` | source |

### `bvLoc_structure`

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`: Euclidean dimension, including the harmless singleton case | standing |
| `E d`: real Euclidean norm, inner product and Lebesgue measure | standing |
| `U : Set (E d)` | standing |
| `hU`: U open | standing |
| `f : E d → ℝ` | source |
| `hf`: BV on each relatively compact open subset | source |
| `hf.V`: every local open set | source |
| `hf.IsOpen V` | source |
| `hf.IsCompact (closure V)` | source |
| `hf.closure V ⊆ U` | source |
| Existential `μ`: variation measure | source |
| Existential `σ`: polar field | source |
| Conclusion μ(U-complement)=0 | source |
| Conclusion `K`: every compact localization set | source |
| Conclusion `IsCompact K` | source |
| Conclusion `K ⊆ U` | source |
| Conclusion μ(K)<infinity | source |
| Conclusion a.e. strong measurability of σ | source |
| Conclusion `x`: μ-a.e. point with norm(σ(x))=1 | source |
| Conclusion `φ`: every vector test | source |
| Conclusion `ContDiff ℝ 1 φ` | source |
| Conclusion `HasCompactSupport φ` | source |
| Conclusion `tsupport φ ⊆ U` | source |
| Conclusion integrability of φ dot σ | source |
| Conclusion signed integration by parts | source |
| Conclusion `V`: any open subset, extending the relatively compact formula | ruled (plan.md, section 14, measure-theoretic generalization) |
| Conclusion `IsOpen V` in the extended formula | ruled (plan.md, section 14, measure-theoretic generalization) |
| Conclusion `V ⊆ U` in the extended formula | ruled (plan.md, section 14, measure-theoretic generalization) |
| Conclusion μ(V)=variation(V,f), including infinity | ruled (plan.md, section 14, measure-theoretic generalization) |

### `bvLoc_structure_unique`

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`: Euclidean dimension, including the harmless singleton case | standing |
| `E d`: real Euclidean norm, inner product and Lebesgue measure | standing |
| `U : Set (E d)` | standing |
| `hU`: U open | standing |
| `f : E d → ℝ` | source |
| `hf`: local integrability on U | source |
| `μ : Measure (E d)`: positive Borel measure | source |
| `σ : E d → E d`: polar field | source |
| `hσm`: a.e. strong measurability of σ | source |
| `hσ`: norm one μ-a.e. | source |
| `hσ.x`: μ-a.e. point | source |
| `hμ`: μ has no mass outside U | source |
| `hμK`: finiteness on compact subsets of U | source |
| `hμK.K`: every localization set | source |
| `hμK.IsCompact K` | source |
| `hμK.K ⊆ U` | source |
| `hrep`: integration by parts identity for all admissible tests | source |
| `hrep.φ`: arbitrary ambient vector test | source |
| `hrep.ContDiff ℝ 1 φ` | source |
| `hrep.HasCompactSupport φ` | source |
| `hrep.tsupport φ ⊆ U` | source |
| `μ′`: second positive measure | source |
| `σ′`: second polar field | source |
| `hμ′`: no mass outside U | source |
| `hμK′`: compact finiteness for μ′ | source |
| `hμK′.K`: every localization set | source |
| `hμK′.IsCompact K` | source |
| `hμK′.K ⊆ U` | source |
| `hσm′`: a.e. strong measurability | source |
| `hσ′`: unit norm μ′-a.e. | source |
| `hσ′.x`: μ′-a.e. point | source |
| `hrep′`: second integration by parts identity | source |
| `hrep′.φ`: every vector test | source |
| `hrep′.ContDiff ℝ 1 φ` | source |
| `hrep′.HasCompactSupport φ` | source |
| `hrep′.tsupport φ ⊆ U` | source |
| Conclusion `x`: μ-a.e. point of equality σ(x)=σ′(x) | source |

### Project definitions

| Binder or hypothesis | Classification |
|---|---|
| `UnitField.d`: ambient dimension | source |
| `UnitField.Ω`: local domain | source |
| `UnitField.val`: vector test | source |
| `UnitField.regular`: C1 regularity | source |
| `UnitField.compact`: compact support | source |
| `UnitField.inside`: topological support contained in Ω | source |
| `UnitField.bound`: Euclidean norm at most one | source |
| `UnitField.bound.x`: every evaluation point | source |
| `MemBV.Ω`: local domain | source |
| `MemBV.u`: function | source |
| `MemBV` integrability conjunct | source |
| `MemBV` finite-variation conjunct | source |
| `variation.φ`: every unit field in the supremum | source |
| `div.φ`: vector field | source |
| `div.x`: evaluation point | source |
| `coordDeriv.f`: scalar coordinate function | source |
| `coordDeriv.i`: coordinate index | source |
| `coordDeriv.x`: evaluation point | source |
| Implicit dimension indices in variation, divergence and coordinate derivative | typing |


## Independent sketches for equivalence, extended formula and uniqueness

Local integrability implies integrability on compact subsets, by a finite
subcover of integrable neighborhoods. It gives integrability on each V compactly
contained in U. A real bound on every unit test is equivalent to finiteness of
the ENNReal supremum; conversely a small ball with compact closure inside U
supplies local integrability from the right side of the equivalence. The bound
C may depend on f and V and is independent of the selected unit test.

For existence, define L(φ)=-integral f div φ on C_c^1(U). Finite variation on a
larger relatively compact neighborhood gives a uniform norm bound for tests
whose supports lie in a fixed compact subset. Smooth approximation with supports
in one such neighborhood extends L uniquely to C_c(U;R^d). Local Riesz gives a
regular measure and unit density on U. Pushing forward under the inclusion and
extending the density off U yields exactly the formal conclusion.

The variation formula for an arbitrary open V contained in U follows either by
compact localization of each test, or by exhausting V by relatively compact open
V_j and using monotone convergence of the measure. Every compactly supported
test in V eventually lies in V_j, so the corresponding suprema increase to the
full variation on V. This proves the asserted stronger formula even if μ(V) is
infinite. It is a justified extension in the measure-theory setting of section 14,
with the identified use V=U to recover the finite/global BV criterion.

For uniqueness, both polar pairs define locally bounded functionals on C_c(U).
Their values agree on C_c^1(U) by the common f; support-controlled approximation
extends equality to C_c(U). The variation supremum determines their measures,
and then testing each component determines the densities a.e. Extension by zero
makes equality on U equality of ambient measures. This derives the uniqueness
presupposed by the book's notation; no independent assumption that the pair is
already unique appears in Lean.

## Definition verdicts, vacuity and traps

For E, coordDeriv, div, UnitField, variation and MemBV in
`lean/AnalysisBase/Spec/BoundedVariation/Basic.lean:24`:
body PASS; carrier/type PASS; a.e.-representative independence PASS;
characterization PASS; arbitrary-choice independence PASS. The full UnitField
structure has been expanded in the table. C1 tests really have topological
support inside the open set; compact support relative to a restricted measure
would not suffice. The supremum of clipped real integrals in ENNReal is the
classical nonnegative variation, since zero and negation are admissible tests.
The `MemBV` integrability conjunct prevents a nonintegrable f from looking BV
through a zero integral. For the extended variation formula, local integrability
suffices since every test is compactly supported, even if f is not globally L1(V).

The fderiv calls are on C1 scalar components. The polar pairings are genuinely
integrable by compact finiteness and norm one, explicitly stated in existence
and implied by the hypotheses in uniqueness. Compact finiteness on U gives
regularity on the locally compact subspace U; it does not wrongly require
ambient compact finiteness near its boundary. Measures are Borel measures and
polar fields are a.e. strongly measurable, equivalent here to the source's
completed-measurability usage. No arbitrary selected pair is built into a
conclusion: μ is unique, σ is unique only μ-a.e., with harmless freedom off U.

The zero function admits μ=0 and σ=0. Nonconstant affine f on all R^d has
μ=norm(gradient f) times Lebesgue measure, so infinite global mass is genuinely
allowed. A half-space indicator supplies a singular hypersurface derivative.
U empty yields the zero measure; d=0 forces zero measure by the unit-norm
condition in the zero target and gives zero variation, as required.
The witnesses may depend on f,U,d; no universal bound or universal representative
is claimed. Uniqueness applies to each two given admissible pairs.

The targets are the full local structure theorem, its exact definition bridge
and uniqueness. No L1 weak compactness, false Linfinity duality or unsupported
infinite-dimensional vector target is involved. The perimeter misprint on
p. 197 is already recorded in `paper_registry/misprints/EvansGariepy2015.md`,
row 2, and is outside the function-variation formula formalized here.

## Mechanical checks

`mfg.py coherence` completed with 1654 notes and 0 problems. The only notice was
383 upstream declarations without notes; no closed-Prop or statement-specific
warning was printed for this result. I checked the definition bodies too. The
production and challenge signatures are identical after whitespace normalization.
No new compilation, kernel replay or challenge check is asserted by this audit.
No other system's comparison and no seeded expected verdict was read.
Form validation: `mfg.py audit-form` (run after completing this comparison).
