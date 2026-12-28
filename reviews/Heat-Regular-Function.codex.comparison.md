# Fidelity comparison: Heat-Regular-Function

## Source premises reconstructed before opening Lean

The note's citation information identifies Evans, *Partial Differential Equations*,
second edition, section 2.3, and Tran (2021), chapter 1. The worktree has no
`literature/` directory; the source copies were read in the main checkout's
`literature/books/` tree. No other auditor's comparison was read.

Evans, `literature/books/foundations/Evans2010.pdf`, printed pp. 51–52,
fixes T > 0 and defines the parabolic cylinder U × (0,T], explicitly including
its top. Appendix A.3(viii), p. 702, defines C²₁ by existence and joint
continuity of u, D_x u, D²_x u, and u_t on that cylinder, including the top.
Section 2.3.3, Theorem 7, p. 59, uses
C²₁(ℝⁿ × (0,T]) intersected with C(ℝⁿ × [0,T]). Thus the regularity
predicate concerns every spatial point, every positive time at most T, and every
first and second spatial coordinate derivative; it demands no mixed space-time
derivatives. At T the time derivative is understood from within the cylinder.
The theorem additionally quantifies continuous initial data g and forcing f,
assumes the PDE and initial trace, and requires a growth bound with positive
constants A and a. These are hypotheses of uniqueness, not of its regularity
class. No such constants belong in a definition of that class.

Tran, `literature/books/Tran2021/chapter1-HJ.tex:1283–1300`, assumes C² bounded
initial data, a C² Hamiltonian with local-in-momentum uniform continuity bounds
and the displayed coercivity condition. For each viscosity ε in (0,1), the
solution is described as smooth enough with bounded gradient; its later bound
is uniform in ε. Tran supplies no named regularity class here. This definition
must therefore be assessed as the explicit Evans regularity class used in
Tran's setting, not as all of Tran's existence or Bernstein hypotheses.

This source reconstruction was written before inspecting the Lean definition.
The note was opened to locate its citations; its full comparison follows below.

## Binder and hypothesis table

The structure and its generated constructor have the same parameters and six
fields. There are no additional project-defined bundles in their signatures.
Rows for locally bound evaluation variables also cover the lambdas in the fields.

| Binder or hypothesis | Classification |
| --- | --- |
| `n : ℕ`, finite Euclidean spatial dimension | standing |
| `T : ℝ`, final time | source |
| `u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ`, ambient real-valued function | typing |
| `x_smooth : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x,t))` | source |
| `t : ℝ` in `x_smooth` | source |
| `t ∈ Ioc 0 T` in `x_smooth` | source |
| `t_smooth : ∀ x, ContDiffOn ℝ 1 (fun t => u (x,t)) (Ioc 0 T)` | source |
| `x : EuclideanSpace ℝ (Fin n)` in `t_smooth` | source |
| `dx_cont`, joint continuity of each first spatial coordinate derivative | source |
| `i : Fin n` in `dx_cont` | source |
| `dxx_cont`, joint continuity of every second spatial coordinate derivative | source |
| `i : Fin n` in `dxx_cont` | source |
| `j : Fin n` in `dxx_cont` | source |
| `dt_cont`, joint continuity of the within-time derivative on the positive cylinder | source |
| `cont`, continuity of u on the closed cylinder | source |
| `p : EuclideanSpace ℝ (Fin n) × ℝ` in the three derivative-continuity functions | typing |
| Spatial evaluation variables `x`, `y` in slice functions under `ContDiff` and `fderiv` | typing |
| Time evaluation variables `t`, `s` in slice functions under `ContDiffOn` and `derivWithin` | typing |

The ambient domain for u is a typing convenience: the predicate is invariant
under changing u outside the closed cylinder. No regularity there is assumed.
The note explicitly extends the definition to nonpositive T. This adds no
hypothesis to the source's class: for T > 0 it is the same class; for T = 0 it
means continuity of the initial slice; for T < 0 it is the empty-domain
predicate. Dimension zero likewise has the ordinary empty-coordinate meaning:
space is a singleton, leaving a scalar time-regularity condition. These
conventions do not assert an extension of any PDE theorem to a vacuous domain.

## Source against note and note against Lean

Evans's definition and Theorem 7 support exactly the regularity stated in the
note. The note does not claim uniqueness from regularity alone, nor identify
this predicate with a solution of the heat equation. Its Fidelity section
correctly says that Tran supplies no named class. The empty `sources` metadata
is less useful than a structured citation, but the explicit prose citations
are identifiable and were checked against the local sources.

In `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:89`, `x_smooth` and `t_smooth`
are items 1 and 2, `dx_cont` and `dxx_cont` are item 3, `dt_cont` is item 4,
and `cont` is item 5. `Ioc` includes T and excludes zero; `Icc` includes both.
The first derivative is the Fréchet derivative of a spatial slice, evaluated
on a standard coordinate vector. The second is the derivative of that
Fréchet derivative, evaluated on two coordinate vectors. Neither is a
space-time derivative with a hidden extra time-regularity requirement.
The universal quantification over both indices includes all Hessian entries.

## Separate definition verdicts

- **Body: PASS.** All six fields express the listed regularity, with no PDE,
  growth bound, smooth initial trace, or hidden theorem assumed.
- **Carrier/type: PASS.** This is a predicate on real-valued functions on a
  finite-dimensional Euclidean space times time. Its total ambient domain is
  harmless because all tests are restricted to the relevant cylinder.
- **Independence of representatives: PASS.** These are actual functions, not
  equivalence classes modulo null sets. Equality on the closed cylinder
  preserves the predicate: spatial slices agree at each relevant time and
  within-time derivatives depend only on the time interval.
- **Characterization: PASS.** For T > 0, existence and joint continuity of
  coordinate first and second derivatives is equivalent in finite dimension
  to continuity of the gradient and Hessian. Conversely, continuous partial
  derivatives through order two give C² spatial slices. Continuous time
  derivative gives C¹ slices, with the left derivative at T. One can extend
  each C¹ time slice across T by its affine tangent there, so the within-set
  `ContDiffOn` condition adds no unmentioned smooth extension requirement.
  Together with `cont` these are precisely Evans's class, not merely
  sufficient conditions for it.
- **Arbitrary choices: PASS.** No `Classical.choose` or representative selection
  appears. `fderiv` and `derivWithin` are totalized operations, but their
  values at every tested point are genuine unique derivatives, as detailed
  below. Their irrelevant values outside the tested set do not matter.

`IsHeatRegular.mk` is the introduction constructor taking these six proofs;
it is not an independent existence or regularity theorem. It yields only
`IsHeatRegular T u` for the supplied n, T, u and field proofs. There are no
estimated constants, existential witnesses, or concealed uniformity claims.

## Vacuity, junk values, readability, weak targets, and traps

For every n and T the constant zero function satisfies the definition:
spatial and time slices are smooth, all derivatives are zero, and all required
continuities hold. For positive T the class is nontrivial; a time-independent
spatial absolute-value cusp in dimension one fails `x_smooth`. The note's
example exp(-t) sin(x₁) has u_t = Δu = -exp(-t) sin(x₁), so is indeed a heat
solution in every positive dimension. Neither example requires a build to
verify the elementary derivatives; no Lean witness was compiled in this audit.

For T > 0 and t in (0,T], spatial C² regularity supplies both Fréchet
 derivatives, avoiding their zero fallback. Time `ContDiffOn` supplies a
within derivative. The interval (0,T] has unique differentiation at each of
its points: interior points have a two-sided interval and T has a nontrivial
left interval. Thus `derivWithin` cannot manufacture continuity from arbitrary
zero values. When T ≤ 0 the derivative-testing set is empty, exactly as the
note states, and the remaining continuity requirement is correctly described.
There are no integrals, divisions, or almost-everywhere identifications.

The Euclidean and scalar setting is readable and useful for whole-space heat
and viscous Hamilton–Jacobi equations. No unsupported vector-valued extension,
compact-support convention, duality identification, or weak L¹ compactness
argument is involved. This is openly a definition, with no challenge; its
constructor does not masquerade as Tran's Bernstein theorem or Evans's
uniqueness theorem. The relocation recorded in `docs/SPEC_CHANGES.md:795`
claims no substantive change and supplies no extra regularity assumptions.

## Mechanical checks and overall verdict

`mfg.py coherence` reported 24 repository-wide problems, including a stale
ledger and constructor-note/link issues for other definitions. It reported
none for `Heat-Regular-Function` or `IsHeatRegular`, and no argument-free
Prop warning for this statement. Direct inspection also finds a parameterized
predicate with explicit analytic fields, not a fixed proposition in disguise.
No ledger or other source file was changed to address unrelated warnings.

Verdict: PASS

The source regularity class, the note's five clauses, and the six Lean fields
agree. The time endpoint, spatial second derivatives, initial continuity,
and explicitly documented degenerate time intervals have the intended meanings.
The requested comparison was checked with `mfg.py audit-form`.
