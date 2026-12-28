# Fidelity comparison: Relaxed existence

## Source premises reconstructed before reading the note or Lean

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`,
29 November 2026 authors' version, cited by
`ashrafyanQuantifyingMinimizingCollision2026` in `bibliography/mfgv10_nn.bib`.
The source was read from the main checkout's literature directory because
this worktree has no literature directory. Its SHA256 agrees with
`paper_registry/AshrafyanGomes2026.toml`:
`c493b0e2e0f7fea4b3a20808b763f4057cdd44aeb08636cffef443bddb5fecf2`.
These premises were written before opening the audited notes, their Lean,
or the challenge.

Standing conventions (lines 595–760, 1099–1158): the ambient space is
Euclidean R² with Lebesgue measure. A domain is open and nonempty.
A2 assumes a bounded simply connected Lipschitz domain Ω, an L¹ boundary
flux j with zero boundary integral, and a fixed additive constant for its
boundary primitive j̄. A3 fixes ψ_b in W¹,¹(Ω), with distributional
TD²ψ_b in L¹(Ω;R²) and trace j̄. Here TD²ψ=(2ψ_xy,ψ_xx−ψ_yy),
B consists of W¹,¹ functions with finite vector Radon measure TD²ψ and
ψ−ψ_b in W¹,¹₀, and J(ψ)=|TD²ψ|(Ω)/π. Functions and derivatives are
understood almost everywhere. P₀ is zero off disks; on a disk it is
(∫u q₀)/(∫q₀²) times q₀, where q₀ is the zero-boundary quadratic kernel
generator. Finite positive disk radius makes its denominator positive.

Theorem 5.4 (`thm:relaxed_dense_existence`, lines 1356–1385) assumes
A2–A3 and asserts the existence of ψ in B such that for every φ in B,
J(ψ)≤J(φ). The minimizer may depend on Ω and the prescribed trace (or
its fixed lifting). Since the lifting belongs to B with finite energy,
this is a finite attained minimum, not merely an extended-real infimum.
Neither uniqueness nor smoothness is asserted. Equality with the
unrelaxed infimum is a different theorem, Theorem 5.6.

## Source against note; note against Lean

Verdict: PASS

The handwritten note and the theorem both assert precisely attainment of
the minimum over B, the content of Theorem 5.4. They do not silently
replace attainment by an infimum or restrict competitors to smooth
functions or to normalized ones. The equality with the unrelaxed infimum
is explicitly left to Theorem 5.6. Neither uniqueness nor a common
minimizer for different data is asserted.

The signatures at
`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:636`
and `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/RelaxedExistence.lean:26`
agree with the note's displayed signature and mathematical Statement.
The lifting convention in DenseAssumptions is documented and expanded
below. There are no hypotheses asserting the existence of an optimizer,
compactness of the admissible class, or an unproved fixed proposition.

The existential minimizer is chosen after Ω, ψ_b and the assumptions, but
before the universal competitor χ. It may depend on the prescribed data;
it must work for every competitor in the full B. The extended-real order
in the conclusion is harmless: `classB` requires finite TD² variation,
and π⁻¹ is finite and positive, so every energy compared is finite.
In particular, the note's Fidelity phrase 'attained in [0,∞]' does not
allow an infinite minimizer under these hypotheses. Its Statement also
explicitly explains finiteness and nonemptiness.

Proof sketch: ψ_b supplies a finite-energy admissible competitor. Choose
a minimizing sequence with uniformly bounded energy, subtract P₀ without
changing trace or energy, and use Proposition 5.2. Lower semicontinuity at
the strong W¹,¹ limit gives energy ≤ the infimum. Membership in B gives
the reverse inequality and hence a minimizer. There is no use of compactness
at the infinite sublevel. The production proof uses the finite-bound
compactness result directly. Thus the separate stale generated signature
in AG-Relaxed-Sublevels does not invalidate this theorem or its note.

This is a readable instance of the direct method in the source's planar
Sobolev/measure setting; it states the full requested existence conclusion.

## Binder and hypothesis classification

Rows for a predicate apply to every occurrence of that predicate in the
statement, including conclusion witnesses. Integrability and approximation
conditions are expanded rather than hidden inside membership notation.

| Binder or hypothesis | Classification |
|---|---|
| `Ω : Set (ℝ × ℝ)` | source |
| `ψb : ℝ × ℝ → ℝ`, boundary data supplied by its lifting | ruled (docs/SPEC_CHANGES.md, 10 December 2026, Section 5 and Proposition 4.4; CONVENTIONS.md, Boundary data) |
| `hA : DenseAssumptions Ω ψb` (fields expanded below) | source |
| `DenseAssumptions.isOpen` | standing |
| `DenseAssumptions.bounded` | source |
| `DenseAssumptions.connected` (including nonemptiness) | standing |
| `DenseAssumptions.simplyConnected` | source |
| `DenseAssumptions.lipschitz` | source |
| `DenseAssumptions.lifting : ψb ∈ classA Ω ψb` | source |
| `classA` lifting: `MemW11 Ω ψb` | source |
| `classA` lifting: existential TD² density components and `HasTD2Density` | source |
| `classA` lifting: `MemW110 Ω (ψb - ψb)`; automatic zero-function membership | typing |
| Every `classB` membership: `MemW11 Ω ψ` | source |
| Every `classB` membership: `TD2Variation Ω ψ < ⊤` | source |
| Every `classB` membership: `MemW110 Ω (ψ - ψb)` | source |
| Existential minimizer `ψ : ℝ × ℝ → ℝ` | source |
| Minimizer `ψ ∈ classB Ω ψb` | source |
| Every competitor `χ : ℝ × ℝ → ℝ` | source |
| Competitor `χ ∈ classB Ω ψb` | source |
| `energyB Ω ψ ≤ energyB Ω χ` for every such competitor | source |
| Ambient points `p,x : ℝ × ℝ`, real scalars, Lebesgue measure and coordinate indices | standing |
| `HasLipschitzBoundary`: every boundary point `x` | source |
| `x ∈ frontier Ω` | source |
| Chart witness `e : Plane ≃ᵃⁱ[ℝ] Plane` (rigid motion) | source |
| Chart graph witness `φ : ℝ → ℝ` | source |
| Chart Lipschitz constant `L : ℝ≥0` | source |
| Chart radius `r : ℝ` | source |
| `LipschitzWith L φ` | source |
| `0 < r` | source |
| Local equality of the transformed domain with the strict epigraph in the ball | source |
| `Plane`, `toPlane` and their coordinate coercions | typing |
| `IsTestFn`: scalar test function `φ` | source |
| `ContDiff ℝ ∞ φ` | source |
| `HasCompactSupport φ` | source |
| `tsupport φ ⊆ Ω` | source |
| `HasWeakGrad`: test binder `φ` and its `IsTestFn Ω φ` hypothesis | source |
| Weak x-derivative integration-by-parts equality | source |
| Weak y-derivative integration-by-parts equality | source |
| `MemW11`: `IntegrableOn u Ω` | source |
| `MemW11`: existential gradient component `g₁` | source |
| `MemW11`: existential gradient component `g₂` | source |
| `MemW11`: `IntegrableOn g₁ Ω` | source |
| `MemW11`: `IntegrableOn g₂ Ω` | source |
| `MemW11`: `HasWeakGrad Ω u g₁ g₂` | source |
| `MemW110`: `IntegrableOn u Ω` | source |
| `MemW110`: existential gradient component `g₁` | source |
| `MemW110`: existential gradient component `g₂` | source |
| `MemW110`: `IntegrableOn g₁ Ω` | source |
| `MemW110`: `IntegrableOn g₂ Ω` | source |
| `MemW110`: approximating sequence `φ : ℕ → ℝ × ℝ → ℝ` | ruled (owner decision, examples/AshrafyanGomes2026/CONVENTIONS.md, 29 November 2026; zero-trace closure) |
| `MemW110`: every index `n` and `IsTestFn Ω (φ n)` | ruled (same owner decision in examples/AshrafyanGomes2026/CONVENTIONS.md, 29 November 2026) |
| `MemW110`: L¹ convergence of values and both derivatives | ruled (same owner decision in examples/AshrafyanGomes2026/CONVENTIONS.md, 29 November 2026) |
| `HasTD2Density`: density component `g₁` | source |
| `HasTD2Density`: density component `g₂` | source |
| `HasTD2Density`: integrability of `g₁` | source |
| `HasTD2Density`: integrability of `g₂` | source |
| `HasTD2Density`: each test component `Φ₁`, `Φ₂` and each `IsTestFn` hypothesis | source |
| `HasTD2Density`: equality of the distribution pairing and density integral | source |
| `TD2Variation`: each test component `Φ₁`, `Φ₂` and each `IsTestFn` hypothesis | source |
| `TD2Variation`: every point `p` and the Euclidean squared-norm bound `Φ₁ p ^ 2 + Φ₂ p ^ 2 ≤ 1` | source |

`DenseAssumptions` (`Spec/Definitions.lean:304`) has exactly six fields,
all expanded in the table. In particular, `lifting` is not assumed
compactness or existence of a minimizer: it is membership of ψ_b in the
explicit classA. Its self-difference is identically zero and automatically
lies in W¹,¹₀. Openness and connectedness exclude the empty-domain loophole.
The change from flux j and its primitive to a fixed lifting is documented
in `docs/SPEC_CHANGES.md`, 10 December 2026, and the package conventions;
it does not assert that every lifting arises from a classical L¹ flux.
These variational results use only its Sobolev trace and finite TD² energy.
The proof sketches below also work with arbitrary such lifting, so the
recorded reading introduces neither an extra premise nor a false claim.

Vacuity check: take Ω=(0,1)², ψ_b=0, j=0. The square is a bounded nonempty
simply connected Lipschitz domain; the zero gradient, zero TD² density and
identically zero approximating sequence satisfy every lifting field.
Every smooth function compactly supported in the square belongs to B;
this provides nonzero competitors as well as the zero one. These are
mathematical witnesses, not new Lean declarations written during this audit.

## Definitions, representatives, junk values and known traps

Definitions were read in
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean`:
`IsTestFn` (101), `HasWeakGrad` (105), `MemW11` (111), `MemW110` (117),
`HasTD2Density` (155), `TD2Variation` (173), `classB` (179),
`energyB` (183), and `HasLipschitzBoundary` (294).
Their bodies agree with the challenge's copies; empty sections and local
open commands do not change these definitions. The theorem signature in
the production file agrees with its challenge signature, including binder
order. This was checked as text, independently of the generated note block.

**Bodies: PASS.** The signs and factor 2 in the distributional TD² pairing
are correct (two integrations by parts give a positive sign). Smooth test
fields and their derivatives are bounded on compact support. For L¹ input
all pairings are genuine integrals. The symmetric test set contains Φ and
−Φ, so taking the supremum of `ENNReal.ofReal` of the signed pairing is
exactly the variation norm; truncation at zero loses nothing. Finite
variation characterizes a finite vector Radon measure by Riesz, with total
mass equal to this supremum. This is also the content of
`RelaxedRepresent.lean:349` and `RelaxedRepresent.lean:402` in the same
paper directory. The Lipschitz predicate is the usual local rigid-motion
epigraph definition, not a compactness theorem packaged as a hypothesis.

**Carriers/types: PASS.** The ambient product has the sup norm, but disks,
variation tests and the coercive gradient norm use explicit Euclidean
formulas. The coordinate-sum norm used for convergence is equivalent to
the Euclidean norm. Sobolev functions are represented by total functions;
all the relevant predicates depend only on their a.e. restrictions to Ω.
No assertion uses values outside Ω as boundary values. Finite vector
measures take values in `EuclideanSpace ℝ (Fin 2)`, a finite-dimensional
Banach space, so there is no missing target-space assumption.

**Independence of representatives: PASS.** Changing a function on a
Lebesgue-null subset of Ω changes neither its distributional pairings nor
its Sobolev conditions. Integrable weak gradients and TD² densities are
unique a.e. on the open domain. The closure definition of `MemW110`
implies the weak-gradient identity by passing to the limit against any
fixed smooth compact test. Thus it characterizes W¹,¹₀, not a weaker
condition with unverified gradient witnesses. On a Lipschitz domain this
is the zero-trace space, as in the recorded owner decision.

**Characterization: PASS in these statements.** The definitions give the
source's Sobolev and measure classes. `classB` explicitly requires finite
variation. Its energy is finite and nonnegative because π is positive.
`HasWeakGrad` alone would not impose integrability, but every occurrence
here supplies it through `MemW11`, a convergence predicate, or explicit
hypotheses. None relies on a junk integral of a nonintegrable function.
The `fderiv` operations in the distributional pairings act on smooth test
functions, not on the rough stream function. There is no totalized
second derivative of a nonsmooth competitor in the audited statements.

**Arbitrary choice/fallback: PASS.** No conclusion uses the zero fallback
of `energyA`. The relevant energy is `energyB`, with no choice or fallback.
The zero TD² density for a zero lifting is an actual density. The ordinary
zero function, and smooth compactly supported functions, give nontrivial
checks that these predicates are satisfiable. There is no hidden fixed
proposition asserted as a structure field.

The compact-support trap is explicitly avoided by `tsupport φ ⊆ Ω`, in
addition to `HasCompactSupport`. No identification of the dual of L∞ with
L¹ occurs. No step claims that an L¹ bound alone yields weak compactness:
the compactness input is the BD bound on the rotated weak gradient,
followed by Poincaré on zero-trace differences. The bridge is
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/BDCompact.lean:29`.

## Mechanical warnings and scope of checks

`mfg.py coherence` completed with 1168 notes and 0 problems. It printed
no warning for any of the four audited statements and no argument-free
`Prop` warning. Its three task warnings were that BD-Compact-Embedding,
BD-Derivative-Representation and Lipschitz-Outer-Normal-Existence are
proved while their tasks remain open. The first is a proof dependency,
not an additional hypothesis; none supplies a disguised mathematical
assumption. The aggregate notice about 448 upstream declarations without
notes does not assert a defect in these statements. The shared definition
closure was also inspected directly, since a clean coherence result does
not itself establish fidelity or freshness of a printed signature.

No new build or kernel replay was run for this statement audit. Existing
ledger evidence records proof/challenge checks; that evidence is distinct
from this mathematical comparison. No other system's comparison was
read. No source misprint was found in the passages used here. The form of
this comparison was checked with `mfg.py audit-form`.
