# Fidelity comparison: Periodic-Viscosity-Uniqueness-Lipschitz

## Source reconstruction, recorded before opening the audited Lean or challenge

Checked the TeX source `<private source>/.source/Filho_Pimentel_Sousa.tex`, particularly the first-order problem (1.2), Assumption A_H (lines 184–196), the viscosity convention (line 251), and the limiting argument around line 747. This source is in the related formalization checkout, not in this checkout's absent `literature/` directory; it was also absent from the main checkout's literature collection. The paper is Filho–Pimentel–Sousa, *Vanishing viscosity rates via the nonlinear adjoint method*, arXiv:2612.09142. The manuscript assumes a finite positive horizon, a finite-dimensional torus, H(p,x) of class C², periodicity in x, a coercivity condition, and C² initial data for its main viscous results. Convexity is a separate premise used for other estimates. Its first-order viscosity equation is u_t+H(Du,x)=0, interpreted using smooth touching tests; it invokes uniqueness in the vanishing-viscosity argument.

The manuscript does not print the claimed general one-sided-Lipschitz comparison theorem, nor a periodic-comparison “Step 5”: the Step 5 found in this TeX is an unrelated interpolation optimization. Thus the relevant source of the extracted project statement must be distinguished from the printed paper: it is the related formalization's comparison argument. Before inspecting that code, the mathematical claim to check is as follows. For arbitrary continuous periodic real functions u,v on [0,T]×R^d, with u a viscosity subsolution and v a supersolution on (0,T), initial ordering and a uniform spatial Lipschitz bound on one side, comparison should hold everywhere on the closed slab. Smoothness and spatial periodicity of H give uniform continuity on bounded momentum sets. Coercivity, convexity and smooth initial data should not be needed when the spatial Lipschitz bound is supplied. Every spatial point and every time in the slab is quantified; there is no exceptional set. All constants used in doubling variables may depend on H, the horizon and the given Lipschitz constant, but the conclusion is the exact order u≤v.

For uniqueness both functions must be viscosity solutions of the same equation, their initial traces must be equal, and one function must have the spatial Lipschitz bound. Applying the two comparisons should give equality on the whole closed slab, without assuming that both functions are Lipschitz.

## Source against note

The actual extracted source is `<private source>/ViscosityUniqueness.lean:851`. Its section heading at line 192 is “Periodic Viscosity Comparison and Uniqueness (Section 4, Step 5)”. This identifies the note's Step-5/section reference as formalization provenance; it is not a numbered theorem in the manuscript. The note already labels the result a project lemma and says there is no printed theorem in this generality. For precise future citation, that reference should explicitly say “the formalization's section”, rather than suggest a printed comparison proof. This provenance imprecision is not an extra mathematical assumption or a false comparison theorem.

The extracted source uses curried functions u(t)(x), H(p)(x) and periodicity on Euclidean lifts. The library uses u(t,x) and H(x)(p). Swapping the two Hamiltonian arguments and uncurrying the functions is a faithful translation: the periodic argument remains x and the differentiated argument remains the spatial variable of the test. The complete list of hypotheses agrees with that source. In particular no coercivity, convexity, nonlocal operator, smoothness of initial data or second Lipschitz bound from the larger paper is imported. This result is an independently proved comparison tool for that paper, not a purported formalization of its main vanishing-viscosity-rate theorem.

## Binder and hypothesis table

Here `source` denotes the extracted formalization statement identified above; `standing` denotes ordinary real Euclidean/periodic and viscosity conventions. The project predicates are expanded below, including every conjunct of the solution predicate. None is a structure with additional hidden fields. Their fixed dimension, interval, Hamiltonian and function parameters are supplied by the top-level rows. Repeated internally bound test variables have the same classifications in each occurrence.

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`: arbitrary finite dimension, including zero | standing |
| `T : ℝ`: time horizon | source |
| `hT : 0 < T` | source |
| `H : ℝᵈ → ℝᵈ → ℝ`: spatial argument first | source |
| `hH_cd : ContDiff ℝ 2 (Function.uncurry H)` | source |
| `hH_per`: spatial periodicity for every momentum | source |
| `u : ℝ × ℝᵈ → ℝ` | source |
| `v : ℝ × ℝᵈ → ℝ` | source |
| `hu_cont`: joint continuity of u on the closed slab | source |
| `hv_cont`: joint continuity of v on the closed slab | source |
| `hu_per`: u is spatially periodic at each slab time | source |
| `hv_per`: v is spatially periodic at each slab time | source |
| `hu_sol`: u solves the interior viscosity equation | source |
| `hv_sol`: v solves the same interior viscosity equation | source |
| `hu_sol.1`: subsolution conjunct for u | source |
| `hu_sol.2`: supersolution conjunct for u | source |
| `hv_sol.1`: subsolution conjunct for v | source |
| `hv_sol.2`: supersolution conjunct for v | source |
| `hinit`: equal initial traces at every spatial point | source |
| `C_L : ℝ`: one uniform spatial Lipschitz constant | source |
| `hCL : 0 ≤ C_L` | source |
| `hu_lip`: spatial Lipschitz bound on u for every slab time | source |
| `p : ℝᵈ` in `hH_per` | source |
| `t : ℝ` in `hu_per` | source |
| `t ∈ Icc 0 T` in `hu_per` | source |
| `t : ℝ` in `hv_per` | source |
| `t ∈ Icc 0 T` in `hv_per` | source |
| `x : ℝᵈ` in `hinit` | source |
| `t : ℝ` in the Lipschitz premise | source |
| `t ∈ Icc 0 T` in the Lipschitz premise | source |
| `x : ℝᵈ` in the Lipschitz premise | source |
| `y : ℝᵈ` in the Lipschitz premise | source |
| `t : ℝ` in the conclusion | source |
| `t ∈ Icc 0 T` in the conclusion | source |
| `x : ℝᵈ` in the conclusion | source |
| `IsPeriodic`: k : Fin d → ℤ, in each of hH_per, hu_per, hv_per | standing |
| `IsPeriodic`: x : EuclideanSpace ℝ (Fin d), in each periodicity predicate | standing |
| `IsPeriodic`: equality f(x+k)=f(x), in each periodicity predicate | standing |
| Time argument ignored in the autonomous Hamiltonian lambda | typing |
| Spatial argument x in that lambda | typing |
| Functional p : ℝᵈ →L[ℝ] ℝ in that lambda, mapped to its Riesz vector | typing |
| Test function φ : ℝ × ℝᵈ → ℝ in every sub/sup predicate | standing |
| `ContDiff ℝ 1 φ` in every sub/sup predicate | standing |
| `t₀ : ℝ` in every sub/sup predicate | standing |
| `t₀ ∈ Ioo 0 T` in every sub/sup predicate | source |
| `x₀ : ℝᵈ` in every sub/sup predicate | standing |
| Upper touching premise `IsLocalMaxOn` in each subsolution conjunct | ruled (docs/SPEC_CHANGES.md, 3 December 2026 entry for Viscosity.lean; open-domain equivalence below) |
| Lower touching premise `IsLocalMinOn` in each supersolution conjunct | ruled (docs/SPEC_CHANGES.md, 3 December 2026 entry for Viscosity.lean; open-domain equivalence below) |
| Space-time point q in the touching difference function w(q)−φ(q) | typing |
| Subsolution inequality ∂tφ+H(x,Dxφ)≤0 at every upper contact | standing |
| Supersolution inequality 0≤∂tφ+H(x,Dxφ) at every lower contact | standing |

## Note against Lean and challenge

Compared `lean/PDEBase/HamiltonJacobi/PeriodicComparisonLipschitz.lean:658` with `Challenges/PDEBase/HamiltonJacobi/PeriodicComparisonLipschitz.lean:75` and the note's Statement. The target signatures match; the challenge imports Mathlib and the two specification modules, not this solution. All spatial quantifiers range over the full Euclidean space, all periodic shifts over every integer lattice vector. The PDE is imposed only on `(0,T)`; continuity, periodicity and the uniform spatial Lipschitz bound cover `[0,T]`. The conclusion also includes both endpoints. Thus the final time is not silently discarded and the initial trace is not confused with an interior viscosity boundary condition. The Lipschitz constant is allowed to be zero. Dimension zero is also legitimate: the spatial part is a singleton and the proof becomes scalar-in-time comparison.

The conclusion is pointwise equality v(t,x)=u(t,x) throughout the slab. Both functions have both viscosity inequalities, the initial premise is equality, and only u has a Lipschitz hypothesis. The direction v=u rather than u=v is immaterial. No existence of a solution is claimed.

## Definitions: separate semantic checks

The relevant definitions are `lean/AnalysisBase/Spec/Domains/Torus.lean:27` and `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean:56`, `:75` and, for the solution conjunction, `:92`.

- **Bodies — PASS.** `IsPeriodic f` is exactly ∀k,x, f(x+k)=f(x), with coordinatewise integer-to-real inclusion in Euclidean space. The subsolution predicate tests every globally C¹ function at every local maximum of w−φ, and concludes the correctly signed time-plus-Hamiltonian inequality. The supersolution changes maximum to minimum and reverses the inequality. `IsViscositySolution` is exactly their conjunction. Continuity and initial data are deliberately supplied outside these predicates and are present here.
- **Carriers/types — PASS.** The state space is real finite-dimensional Euclidean space; time and function values are real. `fderiv φ (t,x) (1,0)` is the time derivative, and composition with the right inclusion is the spatial derivative. The inverse real Riesz isometry converts that functional to its unique gradient vector. There is no unintended sup-norm space, complex scalar convention or missing vector-target hypothesis.
- **Representative independence — PASS.** The theorems use pointwise Euclidean lifts, not arbitrary almost-everywhere representatives. Periodicity ensures invariance under all integer translations. The relative local extrema depend only on w within `(0,T)×ℝᵈ`; values of its total-function extension outside this set cannot affect them. There is no measurable choice of torus representatives in these target statements.
- **Characterization — PASS.** The slab interior is open, so a relative local extremum there is an ordinary local extremum. Any local smooth test can be extended with a cutoff without changing its germ at a contact. Conversely, testing with smooth functions recovers C¹ testing under continuity of w and H by local smoothing and strict-contact perturbations; this is also expressed by `isViscositySubsolution_iff_contDiffOn_infty` at `lean/PDEBase/HamiltonJacobi/ViscosityBasics.lean:327` and its super/solution versions at lines 573 and 649. The source's smooth-test interpretation and the library's C¹-test interpretation therefore characterize the same viscosity condition here, rather than merely two consistent predicates.
- **Arbitrary choices/junk values — PASS.** All derivatives in the predicates are derivatives of C¹ test functions, so the nondifferentiable zero fallback is excluded. No integral or totalized infinite sum occurs. Riesz inversion is the inverse of an isometric equivalence and is uniquely characterized, not an unconstrained `Classical.choose`. The proof's divisions by α and T−t are made with α>0 and interior t<T; its barrier need not be smooth at T because no test at T is required.

## Independent proof, constants and permissible generality

Here is the doubling-variable argument for the underlying comparison, independently of any certificate. Suppose a positive difference occurs. Initial ordering and continuity move it to an interior time. Periodicity and continuity on the compact time–cell product supply uniform bounds and uniform continuity. For small α>0, maximize

`u(t,x)−v(s,y)−(‖x−y‖²+(t−s)²)/(2α)−ηt−μ/(T−t)−μ/(T−s)`.

Use a compact time interval [0,T₁] with T₁<T chosen near enough to T that the barriers exclude its upper endpoints. Simultaneous integer translation reduces one space variable to a cell; the quadratic difference penalty bounds the other, giving an attained maximum. A positive value and initial ordering exclude time zero, using uniform continuity and the O(√α) bounds on the variable separations. If the subsolution is C_L-Lipschitz, varying its spatial variable to the other one gives ‖x−y‖≤2C_Lα. Thus the common test momentum p=(x−y)/α lies in the fixed ball of radius 2C_L. The C² periodic Hamiltonian has a spatial derivative uniformly bounded on the cell times this ball; hence |H(x,p)−H(y,p)|≤L_H‖x−y‖ globally in x,y. Subtracting the two viscosity inequalities gives a strictly positive quantity at least η bounded above by 2L_H C_L α, a contradiction for small α. The same argument works for C_L=0, when x=y. Continuity extends interior comparison to T.

For this target first compare u as subsolution against v as supersolution using the Lipschitz bound on u. Then compare v as subsolution against u as supersolution, using the right-side Lipschitz comparison. Equality of initial traces gives the required order in each direction; antisymmetry yields v=u. Neither use requires a Lipschitz bound on v. This is precisely the production proof at lines 676–681.

The final conclusion has no existential constant or witness: it is exact pointwise order/equality. Auxiliary constants and maximum points may depend on H,u,v,T,C_L and the alleged positive gap; no source restriction forbids this. The uniform derivative bound is proved from periodicity and C² regularity rather than assumed in the target. Removing the larger paper's coercivity and smooth-data premises is justified by this proof and the independently stated extracted source. The setting remains explicitly Euclidean/periodic as required by plan.md section 14; no abstract Banach-space PDE generalization has been made.

## Nonvacuity, readability, weak targets and known traps

For a nonconstant example take d=1, T=1, H=0 and u(t,x)=v(t,x)=sin(2πx), with C_L=2π. Both are classical solutions, hence viscosity solutions (or directly compare derivatives at a touching point), and have the same trace. The constant example u=v=0 also realizes C_L=0. The singleton-space case d=0 is harmless.

Every hypothesis is an ordinary smoothness, periodicity, continuity, PDE, trace or Lipschitz condition. The target states actual slab comparison/uniqueness; it does not merely restate a comparison assumption, and does not pretend to establish the main paper's convergence rates. The compact-support trap does not apply to a measure restriction: no such restriction appears; local test cutoffs are chosen inside an open Euclidean neighborhood. No scalar-duality identification or L¹ weak compactness is used. Vector targets are the explicit finite-dimensional real Euclidean gradient space. There is no hidden project-defined structure or argument-free theorem predicate.

## Mechanical evidence and scope

The existing export was checked as current before running `mfg.py coherence` without write options. Its only failure was the pre-existing stale `docs/ledger.csv`; it also reported 395 missing upstream notes across the whole project. No fixed, argument-free `Prop` warning occurred for this target. The target's exported local closure contains `IsPeriodic`, the relevant viscosity predicates and generated proof declarations; these were inspected above and contain no extra unproved premise. The current challenge export records this target as passed. This audit used that existing evidence and did not rebuild, replay the kernel or modify generated records.

No note-specific task warning was emitted for this target.

No other system's comparison or seeded-test fixture was read. Only the requested comparisons were written.

Verdict: PASS
The extracted comparison statement and the note agree with the Lean target after the explicit argument-order and viscosity-definition translations. All assumptions are substantive and satisfiable, and the full closed-slab conclusion follows without growth assumptions on H.

Form validation: `mfg.py audit-form` accepted this comparison with no form errors on 18 December 2026.
