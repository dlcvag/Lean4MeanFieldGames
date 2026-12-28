# Fidelity comparison: Periodic-Grid-Summation-By-Parts

## Premises recorded before reading the statement or Lean

Only source metadata and source-disclaimer lines were inspected at this stage. The note lists `sources: []` and explicitly disclaims a printed source. Thus there are no cited passages or source standing assumptions to reconstruct from `literature/`. The accessible literature inventory was checked; no invented citation is substituted. Section 7 of `plan.md` permits project lemmas with an independent proof sketch. The following is the auditor's mathematical baseline, not an attribution to an external source.

For every nonempty real cyclic grid of size N and every y,z, forward and backward differences commute and compose to N²(y_(j+1)-2y_j+y_(j-1)); cyclic reindexing gives <D_-y,z>_h=-<y,D_+z>_h and <D_+y,z>_h=-<y,D_-z>_h. Consequently <-D_-D_+y,z>_h=<D_+y,D_+z>_h. The one-sided self-pairing is <D_-y,y>_h=(h/2)<D_-y,D_-y>_h, not zero. Quantify all functions and indices; inspect degeneracies N=1 and N=2 separately.

Verdict: PASS — all six targets have the correct shifts, signs, mesh scaling and domains, and together state exactly the five numbered items of the note.

## Source against note; note against Lean

The note explicitly identifies these as project lemmas without a printed source. The independently recorded cyclic-shift argument proves them. The premise-first baseline included the related one-sided self-pairing identity as a diagnostic; the actual last target concerns equality of the two difference norms, not that self-pairing. The last target was checked from its full type rather than guessed from its name.

The solution declarations at `lean/NumericsBase/Schemes/PeriodicGridPoincare.lean:212`, `:220`, `:229`, `:252`, `:265`, `:271` match respectively the challenge declarations at `Challenges/NumericsBase/Schemes/PeriodicGridPoincare.lean:30`, `:37`, `:43`, `:49`, `:55`, `:61`. Existing challenge evidence records all six as passed.

The first equality is between grid functions and allows every natural N, as the note explicitly says. The Laplacian identity is pointwise for arbitrary i; universal quantification over i is equivalent to the note's function identity. Both adjoint identities have the difference in the second inner-product argument on the left, with the other difference in the first argument and an external minus sign on the right. The energy identity has a pointwise negation of the composite, not a negation of y inside a nonlinear operation. The final identity is between squared norms of D₋y and D₊y, exactly as the note states. All five targets other than commutation require `[NeZero N]`, exactly N≥1.

## Binder and hypothesis classification

There is no printed source. Mathematical parameters are classified under the project-lemma/definition ruling in section 7, supported by the checks below. No source premise is invented.

| Binder or hypothesis | Classification |
|---|---|
| `periodicBackwardDiff_forwardDiff_comm`: `N : ℕ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `periodicBackwardDiff_forwardDiff_comm`: `y : ZMod N → ℝ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `periodicBackwardDiff_forwardDiff_eq_periodicLaplacian`: `N : ℕ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `periodicBackwardDiff_forwardDiff_eq_periodicLaplacian`: `[NeZero N]`, equivalently N≥1 | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `periodicBackwardDiff_forwardDiff_eq_periodicLaplacian`: `y : ZMod N → ℝ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `periodicBackwardDiff_forwardDiff_eq_periodicLaplacian`: `i : ZMod N` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `periodicGridInner_backwardDiff`: `N : ℕ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `periodicGridInner_backwardDiff`: `[NeZero N]`, equivalently N≥1 | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `periodicGridInner_backwardDiff`: `y : ZMod N → ℝ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `periodicGridInner_backwardDiff`: `z : ZMod N → ℝ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `periodicGridInner_forwardDiff`: `N : ℕ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `periodicGridInner_forwardDiff`: `[NeZero N]`, equivalently N≥1 | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `periodicGridInner_forwardDiff`: `y : ZMod N → ℝ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `periodicGridInner_forwardDiff`: `z : ZMod N → ℝ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `periodicGridInner_neg_laplacian`: `N : ℕ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `periodicGridInner_neg_laplacian`: `[NeZero N]`, equivalently N≥1 | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `periodicGridInner_neg_laplacian`: `y : ZMod N → ℝ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `periodicGridInner_backwardDiff_self`: `N : ℕ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `periodicGridInner_backwardDiff_self`: `[NeZero N]`, equivalently N≥1 | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `periodicGridInner_backwardDiff_self`: `y : ZMod N → ℝ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Definition closure `periodicForwardDiff`: natural parameter N | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Definition closure `periodicForwardDiff`: grid-function argument | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Definition closure `periodicForwardDiff`: grid-index argument | typing |
| Definition closure `periodicBackwardDiff`: natural parameter N | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Definition closure `periodicBackwardDiff`: grid-function argument | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Definition closure `periodicBackwardDiff`: grid-index argument | typing |
| Definition closure `periodicGridInner`: natural parameter N | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Definition closure `periodicGridInner`: `[NeZero N]` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Definition closure `periodicGridInner`: first grid-function argument | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Definition closure `periodicGridInner`: second grid-function argument | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Definition closure `periodicGridInner`: finite summation index | typing |
| Definition closure `periodicLaplacian`: implicit natural parameter N | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Definition closure `periodicLaplacian`: real mesh h, instantiated at 1/N | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Definition closure `periodicLaplacian`: real grid-function argument | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Definition closure `periodicLaplacian`: grid-index argument | typing |

## Definition closure: separate checks

The only project definitions in these types are `periodicForwardDiff`, `periodicBackwardDiff`, `periodicGridInner` in `lean/NumericsBase/Spec/Schemes/PeriodicGridDifference.lean:34`, `:38`, `:42`, and `periodicLaplacian` in `lean/NumericsBase/Spec/Schemes/PeriodicFokkerPlanck.lean:43`. The latter is (U(i+1)−2U(i)+U(i−1))/h². Other definitions in the imported Fokker–Planck file do not occur in these statement closures, so no time-step, coefficient or positivity assumption is hidden there. No project-defined structure is used.

Bodies pass: they are the displayed difference quotients and weighted product. Carriers pass: these are real functions on the cyclic grid and real scalar pairings. Representative independence passes: shifts are operations in `ZMod N`, and sums enumerate the quotient type. Characterization passes: expanding these formulas yields exactly the standard mesh-1/N calculus; the pairing is positive definite for N≥1. Arbitrary-choice assessment passes: none uses `Classical.choose`, a representative-dependent coordinate, or an undisclosed fallback. The only statement using N=0 is commutation, which does not use the pairing or a mesh reciprocal. The separately audited gap definition is not used by any of these six targets.

## Independent proof sketch and dependence

Let S₊y(i)=y(i+1) and S₋y(i)=y(i−1). These are inverse shifts for every `ZMod N`, even N=0. Then D₊=N(S₊−I), D₋=N(I−S₋), so they commute and their product is N²(S₊−2I+S₋). For N≥1, N²=1/(1/N)², giving the pointwise Laplacian identity.

Cyclic reindexing gives Σᵢ yᵢzᵢ₋₁=Σᵢ yᵢ₊₁zᵢ. Consequently

hΣᵢ yᵢ N(zᵢ−zᵢ₋₁) = −hΣᵢ N(yᵢ₊₁−yᵢ)zᵢ,

which is the backward-difference adjoint identity. The forward version follows either by the inverse reindexing or by symmetry of the real pairing. Insert z=D₊y in the backward identity and negate to obtain inner(y,−D₋D₊y)=inner(D₊y,D₊y). Finally D₋y(i)=D₊y(i−1), so invariance of the finite sum under shift proves equality of the squared norms directly. These arguments apply to arbitrary y,z, with no mean-zero condition.

There are no unspecified constants, witnesses, or convergence choices. The mesh is exactly 1/N throughout, and no coefficient depends on y or z. The h factor is common on both sides and is never silently dropped in a conclusion.

## Vacuity, endpoints, junk values, and traps

For N=1 both differences and the Laplacian are zero; all identities are true for every real value at the single point. The pairing remains ordinary multiplication. For N=2 and y=(1,−1), D₊y=(−4,4), D₋y=(4,−4), and −D₋D₊y=16y. Thus the energy identity has both sides 16, and both squared difference norms are 16. With z=y, inner(y,D₋y)=4 and −inner(D₊y,y)=4, verifying the sign in a case where the pairing is not zero. This also checks the coincident forward/backward neighbors at N=2; the three-point stencil counts both contributions correctly.

For N=0, `ZMod 0` is ℤ, both differences have the zero prefactor, and commutation holds as a genuine algebraic zero identity. It is explicitly included, without asserting a finite-grid sum or physical mesh there. All other statements have positive mesh and finite sums. No nonintegrable integral, nondifferentiable derivative, or zero denominator supports a claimed finite-grid result. The conditions are ordinary finite-dimensional algebra, and all advertised identities are present rather than replaced with weak surrogates. The compact-support, scalar-duality, vector-target and weak-L¹-compactness traps do not apply. Coherence printed no note-specific warning for this note.

## Mechanical evidence and scope

`mfg.py coherence` was run without `--write`. It reported no argument-free `Prop` warning for these statements. It failed because `docs/ledger.csv` is out of date; that is a generated-record discrepancy, not a counterexample to the mathematics, and was left untouched. Its two note-specific task warnings are addressed below where applicable. The global summary also reports 378 upstream declarations without notes; that is documentation coverage, not an extra hypothesis. The inspected statement closure has no project-defined structure, bundled assumptions, or fixed proposition assumed as a theorem. Upstream typeclass instances supply the usual real analysis or finite sums, not an additional mathematical premise.

This is a fidelity review, not a new kernel replay. Existing current export/check records were read, and the solution and challenge signatures were inspected directly. No other auditor's comparison or seeded-test answer was read. Only the seven requested comparisons were written. The final form is checked with `mfg.py audit-form`.
