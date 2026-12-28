# Fidelity comparison: AG-BD-Norm

## Source reconstruction (written before opening the note or Lean)

The source is Ashrafyan and Gomes, *Quantifying and minimizing collision
intensity in stationary crowd flow*, authors' version
`literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`.
The registry identifies this version, later than arXiv v1, as the intended
source. The bibliography key is
`ashrafyanQuantifyingMinimizingCollision2026`.

Section 2, lines 362–365, fixes a bounded simply connected domain
Omega in R^2 with Lipschitz boundary, unless otherwise specified.
Lines 394–404 use the usual Lebesgue and Sobolev spaces, finite
vector-valued Radon measures, their total variation, and planar Lebesgue
measure. Functions in L1 are identified up to almost-everywhere equality.

Lines 406–414 define, for every w in L1(Omega; R^2), its distributional
symmetric gradient Ew = (Dw + Dw^T)/2. BD(Omega) consists exactly of those
w for which Ew is a finite Radon measure with values in symmetric 2 by 2
matrices. That target carries the Frobenius norm. For each w in this space,
the BD norm is the L1 norm of w plus the total variation mass of Ew on
Omega. The vector L1 norm uses the usual Euclidean norm on R^2.

The intended quantification is: for each such domain and each BD vector
field, return this finite nonnegative real number. The distributional
gradient is determined by w, not an independently selectable measure.
No smoothness, absolute continuity of Ew, divergence constraint, boundary
condition on w, or stream-function representation is required. There are
no existential constants or witnesses with permitted parameter dependence.
The later boundary-flux assumptions in Section 4 do not enter this
definition. In particular, the norm must include singular deformation
measures, be invariant under changes on null sets, and vanish only on the
zero L1 class.

## Comparison and verdict

Verdict: PASS

The current note correctly limits the mathematical interpretation to
integrable vector fields and explicitly describes the totalized value
outside that domain. On that domain the expression is exactly the source's
BD norm, extended to infinity when the symmetric gradient is not a finite
measure. This verdict concerns the definition, not a claim that the
total Lean function is a norm on all its inputs.

**Source against note.** The Statement gives the right sum and the correct
Euclidean norm. Its opening integrability premise governs the subsequent
claim that finiteness characterizes BD membership. No smoothness or
absolute continuity restriction on the symmetric gradient is introduced.
The source's finite real norm is embedded into the extended nonnegative
reals, and the extension to all integrable fields records failure of BD
membership by infinity. The citation key resolves to the correct authors,
title, year and arXiv identifier in `bibliography/mfgv10_nn.bib:16356`.
There is a minor locator error: the note's "Line 416" and the Lean
docstring's same locator should point to line 414 of the checked source;
line 416 starts the convention for generic constants. The intended
formula is present two lines earlier. This does not change its meaning.

**Note against Lean.** The body at
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:209`
is exactly
`ENNReal.ofReal (∫ p in Ω, √(w₁ p ^ 2 + w₂ p ^ 2)) + symGradVariation Ω w₁ w₂`.
The declaration has precisely three explicit arguments, no implicit
hypotheses, and no structure parameter. The integrability premise is a
documented domain of interpretation, not a hidden Lean argument. The
sup norm on Lean's product type is not substituted for the Euclidean norm:
the latter is written out. Product Lebesgue measure is planar Lebesgue
measure. There is no challenge assigned to this definition.

## Binder and hypothesis table

The first three rows exhaust the target's binders. Subsequent rows expand
the local definitions it uses and identify the note's mathematical domain.
No project-defined structure or bundle is used in this dependency chain;
in particular, `LocalRegularity`, although in the same file, is not used.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `Ω : Set (ℝ × ℝ)` | source | The planar domain; the total function also accepts arbitrary sets without asserting they are domains. |
| `w₁ : ℝ × ℝ → ℝ` | source | First component of the source's vector field, represented on the ambient plane. |
| `w₂ : ℝ × ℝ → ℝ` | source | Second component of the same field. |
| Omega is a bounded simply connected open domain with Lipschitz boundary, in the source interpretation | standing | Section 2, lines 362–364; not a Lean hypothesis or an additional restriction. |
| The note's premise that w is integrable on Omega | source | Line 406; essential to the stated BD interpretation. |
| Almost-everywhere identification of integrable fields | standing | Standard L1 convention in Section 2. |
| `p : ℝ × ℝ` in the norm integral | typing | Bound integration variable. |
| Repeated `Ω`, `w₁`, `w₂` in `symGradVariation` and `symGradPairing` | source | The same domain and field, not additional parameters. |
| `σ₁₁ : ℝ × ℝ → ℝ` in the variation supremum and pairing | standing | First diagonal entry of a symmetric test tensor in the dual characterization of total variation. |
| `σ₁₂ : ℝ × ℝ → ℝ` in the variation supremum and pairing | standing | Off-diagonal entry, used in both symmetric positions. |
| `σ₂₂ : ℝ × ℝ → ℝ` in the variation supremum and pairing | standing | Second diagonal entry. |
| `IsTestFn Ω σ₁₁` | standing | Smooth compactly supported scalar test component inside Omega. |
| `IsTestFn Ω σ₁₂` | standing | Same requirement for the off-diagonal component. |
| `IsTestFn Ω σ₂₂` | standing | Same requirement for the second diagonal component. |
| `∀ p, σ₁₁ p ^ 2 + 2 * σ₁₂ p ^ 2 + σ₂₂ p ^ 2 ≤ 1` | standing | Unit Frobenius ball in the dual characterization of total variation. |
| `p` bound in that inequality and in the pairing integral | typing | Point of the plane for pointwise evaluation or integration. |
| `Ω`, `φ` in `IsTestFn Ω φ` | standing | Domain and scalar component of a distributional test field. |
| `ContDiff ℝ ∞ φ` in `IsTestFn` | standing | Smoothness of each test component. |
| `HasCompactSupport φ` in `IsTestFn` | standing | Compact support of each component. |
| `tsupport φ ⊆ Ω` in `IsTestFn` | standing | Support lies inside the domain, as required for interior distributions. |
| `f : ℝ × ℝ → ℝ` in `dx`, `dy` | standing | Here always a smooth test component. |
| `p : ℝ × ℝ` in `dx`, `dy` | typing | Evaluation point for the coordinate derivative. |

The whole-plane representation imposes no extension regularity on w:
only values in Omega are integrated. Smooth compactly supported functions
on an open Omega extend smoothly by zero to the plane, so the global
test-function presentation loses none of the source's tests. The global
unit bound is equivalent to the bound on Omega because these tests vanish
outside Omega. No broadened geometric theorem is being claimed for
nonopen sets, and no unrecorded ruling is needed to assign a total formula
to them.

## Separate checks for the definition

**Body: PASS.** `symGradPairing` at line 197 is minus the integral of
`w₁(∂x σ₁₁ + ∂y σ₁₂) + w₂(∂x σ₁₂ + ∂y σ₂₂)`, exactly the distributional
pairing of `(Dw + Dw^T)/2` with a symmetric tensor. The two off-diagonal
contributions correctly cancel the factor one half. `symGradVariation`
at line 202 uses `σ₁₁² + 2σ₁₂² + σ₂₂² ≤ 1`, the squared Frobenius norm,
and not a componentwise or operator norm. Test tensors occur with both
signs, so taking the supremum of the positive part of the pairing gives
the same supremum as absolute values. Adding the nonnegative integral of
the explicit Euclidean norm gives exactly the printed expression.

**Carrier/type: PASS on the stated domain.** Components represent L1
fields; the result lies in `ENNReal`. For BD fields the result is finite
and canonically represents the source's nonnegative real norm. The use
of extended reals also handles integrable fields not in BD. Raw functions
are representatives, so this is not a claim to have installed a normed
space instance on the raw function type. The source's geometry suffices;
the same characterization also works on any open planar domain by the
argument below, without a boundary or connectivity hypothesis.

**Independence of representatives: PASS.** If both components agree
almost everywhere for restricted Lebesgue measure, their Euclidean
norms and every pairing integrand agree almost everywhere. Integral
congruence identifies each integral, hence each term in the supremum
and the entire value. Changes outside Omega also have no effect. This
justifies descent to L1 classes without choosing representatives.

**Characterization of the source object: PASS.** Here is the substantive
argument, rather than mere agreement with an example. For integrable w,
all test pairings are genuine finite integrals: derivatives of smooth
compactly supported tests are bounded. If their unit-ball supremum M is
finite, symmetry and scaling give
`|<Ew,Σ>| ≤ M sup |Σ|_F`. The distribution therefore extends by density
from smooth compactly supported symmetric tensors to continuous tensors
vanishing at infinity. Finite-dimensional Riesz representation supplies
a unique finite symmetric-matrix-valued Radon measure. Conversely such
a measure bounds every pairing by its variation mass. Smooth test tensors
are dense in the continuous unit ball in the uniform norm (with a
rescaling if needed), so their supremum equals that mass. This proves
finiteness is equivalent to the paper's BD condition for integrable w,
including singular measures. The L1 term then proves definiteness on
classes, while integral and variation inequalities give homogeneity and
the triangle inequality. No arbitrary substitute measure is supplied as
input, and no existence theorem is concealed in a bundled hypothesis.

**Arbitrary choices and junk values: PASS with the note's explicit
qualification.** No `Classical.choose` or selected density occurs here.
`ENNReal.ofReal` discards negative inputs, but the L1 integral is
nonnegative, and symmetric tests remove any loss from discarding negative
pairings. `fderiv` is applied only to smooth test functions within the
supremum. There is no division. Outside integrable w the total function
need not be a norm, exactly as the note says. In particular, failure of
integrability of the scalar norm makes its real integral zero; it does
not force every test pairing to vanish. Failure of measurability of w
alone does not force failure of integrability of its scalar norm either.

For an independent check of the latter warning about pairings, on
Omega = (0,1)^2 take `w₁(x,y)=1/x`, `w₂=0`. The scalar norm is not
integrable, so the first Lean term is zero. Choose a nonzero nonnegative
smooth compactly supported `φ` in the square with `φ ≤ 1`, and use
`σ₁₁=-φ`, `σ₁₂=σ₂₂=0`. Integration by parts on its compact support gives
the pairing `∫ φ/x² > 0`. Thus the variation is nonzero despite the first
term's junk value. This confirms the current qualification without
consulting the earlier comparison mentioned in the note.

## Vacuity, scope, and mechanical checks

The admissible test family contains the zero tensor. The intended field
domain is nonempty: on the unit square, the zero field has value zero,
and a constant field (a,b) has value `sqrt(a²+b²)` because its interior
distributional gradient vanishes and the square has area one. This also
checks that a nonzero rigid translation is not assigned norm zero. A
jump field `(1_{x>1/2},0)` on the square is another useful check: its L1
part is 1/2 and its symmetric-gradient variation is 1, giving 3/2 and
retaining a singular deformation measure. These are mathematical checks,
not newly compiled Lean witnesses.

The statement is readable in standard BD terminology. It claims a
definition and its correct domain, not compactness or the existence
results of Sections 4–5. Its cited use at
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/BDNorm.lean:119`
explicitly assumes both components of the weak gradient integrable,
so that use avoids the documented junk-value regime. No theorem constant
or existential witness is part of the audited conclusion.

The compact-support trap is avoided by the explicit `tsupport ⊆ Ω`
condition. The target is the fixed finite-dimensional Euclidean space,
with the correct Frobenius tensor norm. There is no assertion about
the dual of L-infinity and no inference of weak sequential compactness
from L1 boundedness. The distribution-to-measure argument uses bounded
functionals on continuous functions vanishing at infinity, which is the
appropriate duality.

`mfg.py coherence` completed with 1142 notes and 0 problems. It printed
no statement-specific warnings and no zero-argument Prop warning for
this definition. Its informational count of 446 upstream declarations
without notes is project-wide, not an additional hypothesis of this
statement. Direct inspection of the local definition chain likewise
finds no such fixed proposition. No other system's comparison was read.

Validation: `mfg.py audit-form reviews/AG-BD-Norm.codex.comparison.md`
accepted the verdict and binder table. Only this comparison was edited;
no audit record or approval was created, and no build was run.
