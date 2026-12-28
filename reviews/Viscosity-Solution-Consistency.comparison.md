# Fidelity comparison: Viscosity-Solution-Consistency

Auditor: codex (OpenAI). Date: 2026-12-04.

## Source premises recorded before reading the note or Lean

Sources were read from the main checkout's `literature/` at
`literature/`;
this worktree has no literature directory. No other auditor's comparison was read.

Evans, *Partial Differential Equations*, second edition, §10.1.1,
pp. 579–583 (PDF pages 590–594): space is finite-dimensional real Euclidean
space; time is positive. H(p,x) and the initial datum g are continuous.
For every T>0 the solution is bounded and uniformly continuous on
ℝⁿ×[0,T], and u(x,0)=g(x). For every smooth test v on ℝⁿ×(0,∞)
and every interior contact (x₀,t₀), a local maximum of u-v implies
v_t+H(D_x v,x₀)≤0, and a local minimum implies the reverse inequality.
Contacts need not be strict, and equality u=v at contact is not required.
Both conditions define the PDE part; the initial condition and the global
bounded-uniform-continuity class are separate requirements of the printed
initial-value problem. H has neither time nor solution-value dependence.

Evans §10.1.2 Theorem 1, pp. 585–586: every viscosity solution u that is
differentiable at one specified interior (x₀,t₀) satisfies
u_t(x₀,t₀)+H(D_xu(x₀,t₀),x₀)=0. No neighborhood C¹ hypothesis on u is
required. The proof separately gives ≤0 for subsolutions and ≥0 for
supersolutions, using touching C¹ functions. A smooth-solution version is a
corollary, not a replacement for the differentiability-at-a-point assertion.

## Audited declarations

- `PDEBase.HamiltonJacobi.viscositySubsolution_pde_le_zero_of_differentiableAt`
- `PDEBase.HamiltonJacobi.viscositySupersolution_pde_ge_zero_of_differentiableAt`
- `PDEBase.HamiltonJacobi.viscositySolution_pde_eq_zero_of_differentiableAt`
- `PDEBase.HamiltonJacobi.pde_eq_zero_of_contDiffOn_infty_viscosity`

## Verdict and source-to-note comparison

Verdict: PASS

The central equality has precisely the strength of Evans §10.1.2 Theorem 1,
pp. 585–586: one-point differentiability of a continuous viscosity solution
suffices. The note also exposes the two signs separately and a version using
the original smooth-test formulation. It correctly says that H need not be
continuous for the first three statements because their viscosity premise
already permits C¹ tests. The fourth theorem restores continuous H for
Evans's C∞ convention. The citation and bibliography key match the source.

## Binder inventory

The common exterior rows apply to each theorem in which they occur; the
first three differ only in their viscosity premise and concluding relation.
The fourth replaces the viscosity premise by its two smooth-test hypotheses
and adds hH. Both components and their bound variables are expanded below.

In expanded predicate rows, `u` denotes the function argument of that
occurrence (for example `uk k`, `v`, `u-v`, or the translated function),
and the I in each row denotes its displayed time set. Each shared row applies
to every named declaration with that identical binder; no hypothesis is inferred
from a proof-internal helper.

| Binder or hypothesis | Classification | Reason / ruling |
|---|---|---|
| `d : ℕ` | standing | Finite-dimensional real Euclidean space. d=0 also makes sense: time alone, zero spatial dual. |
| `I : Set ℝ` | ruled | plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| `hI : IsOpen I` | standing | Source contacts lie in an open time cylinder; this is not an artificial boundary condition. |
| `H : ℝ → ℝ^d → (ℝ^d →L[ℝ] ℝ) → ℝ` | ruled | Time dependence and the Euclidean dual representation: plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| `u : ℝ × ℝ^d → ℝ` | ruled | Interior PDE predicate, ambient representatives and separately imposed regularity; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| `hu_cont : ContinuousOn u (I ×ˢ univ)` | standing | Source solution class entails continuity; localized touching suffices. |
| `hu_sub` in the first theorem | source | Upper-test viscosity condition. |
| `hu_sup` in the second theorem | source | Lower-test viscosity condition. |
| `hu_visc` in the third theorem | source | Both viscosity conditions. |
| `hu_visc.1` | source | Upper component. |
| `hu_visc.2` | source | Lower component. |
| `t₀ : ℝ` | source | The given differentiability time. |
| `ht₀ : t₀ ∈ I` | source | Interior time. |
| `x₀ : E` | source | The given spatial point. |
| `hdu : DifferentiableAt ℝ u (t₀,x₀)` | source | Differentiability at the single contact, not on a neighborhood. |
| Fourth theorem `hH : ContinuousOn H (I ×ˢ univ ×ˢ univ)` | standing | Continuous H is needed to recover C¹ tests from smooth tests. |
| Fourth theorem `hu_sub` | source | Every smooth upper test obeys the inequality. |
| Fourth theorem `hu_sup` | source | Every smooth lower test obeys the inequality. |
| C¹ upper hypothesis `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| C¹ upper hypothesis `ContDiff ℝ 1 φ` | ruled | Equivalent local C¹ convention; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| C¹ upper hypothesis `t₀ : ℝ` | source | Every test time. |
| C¹ upper hypothesis `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| C¹ upper hypothesis `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| C¹ upper hypothesis `IsLocalMaxOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | On the open cylinder this is precisely an ambient local maximum. |
| C¹ lower hypothesis `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| C¹ lower hypothesis `ContDiff ℝ 1 φ` | ruled | Equivalent local C¹ convention; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| C¹ lower hypothesis `t₀ : ℝ` | source | Every test time. |
| C¹ lower hypothesis `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| C¹ lower hypothesis `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| C¹ lower hypothesis `IsLocalMinOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | On the open cylinder this is precisely an ambient local minimum. |
| Fourth theorem hu_sub `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| Fourth theorem hu_sub `ContDiffOn ℝ ∞ φ (I ×ˢ univ)` | source | Evans smooth domain tests. |
| Fourth theorem hu_sub `t₀ : ℝ` | source | Every test time. |
| Fourth theorem hu_sub `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| Fourth theorem hu_sub `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| Fourth theorem hu_sub `IsLocalMaxOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | On the open cylinder this is precisely an ambient local maximum. |
| Fourth theorem hu_sup `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| Fourth theorem hu_sup `ContDiffOn ℝ ∞ φ (I ×ˢ univ)` | source | Evans smooth domain tests. |
| Fourth theorem hu_sup `t₀ : ℝ` | source | Every test time. |
| Fourth theorem hu_sup `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| Fourth theorem hu_sup `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| Fourth theorem hu_sup `IsLocalMinOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | On the open cylinder this is precisely an ambient local minimum. |


## Note-to-Lean and independent proof sketch

The four signatures are at `ViscosityBasics.lean:1105`, `:1136`, `:1167`,
`:1191`. In particular the fourth name does not mean “u is smooth”: it
assumes smooth TESTS and only one-point differentiability of u. Every
signature matches the numbered Statement. No challenge is associated.

For the general setting, work on a small closed ball in the open cylinder
around z₀. Multiply u by a cutoff supported in a larger interior ball to
obtain a globally continuous representative equal to u near z₀. Subtract
its affine tangent. Its remainder r(h)=o(‖h‖) has a continuous radial
majorant ρ with ρ(0)=0. The standard radial integral construction gives a
C¹ function above r, equal at zero and with zero derivative there; applied
to -r it gives a C¹ lower touching function. Localize/extend the touching
functions without changing them near z₀. Their derivatives equal Du(z₀)
by Fermat. Apply the respective viscosity inequality at this SAME point.
No continuity of H or moving-point limit is used. This justifies time
dependence, arbitrary open cylinders and the absence of global BUC, as
permitted by plan.md section 14. Combining signs gives equality. In the
fourth theorem, the smooth-test equivalence under continuous H,u first
provides both C¹ test inequalities; then use the same argument.

The carrier is E=EuclideanSpace ℝ (Fin d), not an arbitrary normed space.
The momentum is E→L[ℝ]ℝ, isometrically identified with E by the Euclidean
inner product; its operator norm is exactly the Euclidean gradient norm.
Ordering space-time as (t,x), rather than (x,t), changes no quantifier.
For a differentiable test, Dφ(1,0) is its time derivative and
Dφ∘inr is the spatial covector. The `1` in ContDiff is C¹, and `∞` in
ContDiffOn is smoothness, not analyticity. The product's equivalent norm
changes neither local extrema nor differentiability. No project-defined
structure bundles are hidden in these types.

## Witness dependence, vacuity and traps

No constant or witness occurs in the conclusion: it is the PDE expression
at the prescribed point. Touching functions and cutoff radii in the proof
may depend on u and that point and are not advertised as uniform estimates.
For I=(0,1), u=0, H=0, t₀=1/2 and any x₀ the hypotheses hold. The ht₀
binder prevents an empty-domain proof from masquerading as a pointwise
result. The d=0 case is the same valid time-only argument.

Joint DifferentiableAt implies differentiability of the two slices, so
neither `deriv (s ↦ u(s,x₀)) t₀` nor spatial `fderiv` is a junk zero.
The C¹ tests are globally differentiable; the smooth-on-domain tests are
differentiable at contacts because I is open. The localized cutoff lies
inside the domain, and this is not a restricted-measure compact-support
assertion. There are no statement-level integrals, divisions, arbitrary
choices, scalar-duality claims or weak L¹ compactness assumptions. The
scalar target is explicit. No C¹ regularity of u has been smuggled into a
bundle, and the target is not weakened to an everywhere-smooth case.

## Mechanical warnings and scope of verification

`python3 tools/mfg.py coherence` was attempted without `--write`. It stopped
before producing warnings with `PermissionError: Operation not permitted`
opening `~/WorkLocal/lean4mfg/memory.lock`. Thus this report does
not claim a successful coherence run or an empty mechanically computed warning
list. The shared lock was not bypassed. The statement closure was checked
manually: its only project-defined predicates are `IsViscositySubsolution`,
`IsViscositySupersolution` and, where used, their conjunction
`IsViscositySolution`. Each has arguments d,I,H,u. None is a zero-argument
Prop, a hidden theorem assumption, or a structure with unexamined fields.
The remaining carriers, derivatives, topology and linear maps are Mathlib
objects. This addresses the disguised-theorem test in
`tools/coherence.py:disguised_theorems` by source inspection; machine-wide
coherence remains unverified. No compilation or kernel replay was requested
or performed, and generated formal-status labels are not treated as proof of
fidelity. No other auditor's comparison was consulted.
