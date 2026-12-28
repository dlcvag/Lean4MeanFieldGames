# Fidelity comparison: Classical-Solution-Is-Viscosity-Solution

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

Evans §10.1.2, pp. 583–584: if u is C¹ and solves the PDE classically
(and meets the initial-value regularity/trace requirements), it is a viscosity
solution. At each interior local extremum of u-v, both first derivatives
agree. Applying a classical ≤0 or ≥0 inequality gives the respective
one-sided assertion too. No constant or auxiliary witness is in the conclusion.

## Audited declarations

- `PDEBase.HamiltonJacobi.isViscositySubsolution_of_classical`
- `PDEBase.HamiltonJacobi.isViscositySupersolution_of_classical`
- `PDEBase.HamiltonJacobi.isViscositySolution_of_classical`

## Verdict and source-to-note comparison

Verdict: PASS

The note states exactly the three classical-to-viscosity implications, and
explicitly names the weaker pointwise differentiability assumption, arbitrary
open I, and time-dependent H. Evans pp. 583–584 supply the equality case
and its proof; the very same derivative-equality argument supplies each
one-sided case. The initial-value regularity and trace are deliberately
outside this PDE assertion. The Evans citation and bibliography entry match.

## Binder inventory

This common table applies separately to each of
`isViscositySubsolution_of_classical`,
`isViscositySupersolution_of_classical`, and
`isViscositySolution_of_classical`. The only change in `hpde` is its displayed
relation. The last two test inventories expand the corresponding conclusion
predicates; the solution conclusion uses both.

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
| `hdu : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ u (t,x)` | ruled | Pointwise joint differentiability instead of C¹; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| `hdu.t : ℝ` | source | Every time. |
| `hdu.ht : t ∈ I` | source | Only points in the PDE domain. |
| `hdu.x : E` | source | Every spatial point. |
| `hpde` (≤0, ≥0, =0 respectively) | source | Classical equation and its two one-sided components. |
| `hpde.t : ℝ` | source | Every time in the pointwise equation. |
| `hpde.ht : t ∈ I` | source | Time-domain membership. |
| `hpde.x : E` | source | Every spatial point in the equation. |
| Solution conclusion: upper component | source | Upper contact inequality. |
| Solution conclusion: lower component | source | Lower contact inequality. |
| Subsolution conclusion `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| Subsolution conclusion `ContDiff ℝ 1 φ` | ruled | Equivalent local C¹ convention; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| Subsolution conclusion `t₀ : ℝ` | source | Every test time. |
| Subsolution conclusion `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| Subsolution conclusion `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| Subsolution conclusion `IsLocalMaxOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | On the open cylinder this is precisely an ambient local maximum. |
| Supersolution conclusion `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| Supersolution conclusion `ContDiff ℝ 1 φ` | ruled | Equivalent local C¹ convention; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| Supersolution conclusion `t₀ : ℝ` | source | Every test time. |
| Supersolution conclusion `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| Supersolution conclusion `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| Supersolution conclusion `IsLocalMinOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | On the open cylinder this is precisely an ambient local minimum. |


## Note-to-Lean and independent proof sketch

The three signatures in `ViscosityBasics.lean:144`, `:171`, `:200` match
the Statement, including `hI : IsOpen I`. There is no challenge for this note.
Fix any admitted C¹ test and contact. The cylinder contains a neighborhood
of the contact, so a relative extremum is an ambient extremum. Joint
pointwise differentiability of u and C¹ regularity of φ imply
D(u-φ)=Du-Dφ. Fermat gives D(u-φ)=0, hence Du=Dφ. Evaluating at (1,0)
and composing with inr transfers the classical inequality to the test.
Combining both inequalities gives the solution result. This proof uses
neither continuity of Du nor continuity of H, and works pointwise for
time-dependent H on any open cylinder, justifying the ruled generalization.

The carrier is E=EuclideanSpace ℝ (Fin d), not an arbitrary normed space.
The momentum is E→L[ℝ]ℝ, isometrically identified with E by the Euclidean
inner product; its operator norm is exactly the Euclidean gradient norm.
Ordering space-time as (t,x), rather than (x,t), changes no quantifier.
For a differentiable test, Dφ(1,0) is its time derivative and
Dφ∘inr is the spatial covector. The `1` in ContDiff is C¹, and `∞` in
ContDiffOn is smoothness, not analyticity. The product's equivalent norm
changes neither local extrema nor differentiability. No project-defined
structure bundles are hidden in these types.

## Dependence, vacuity, junk values and strength

There are no existential constants or witnesses in any conclusion. The
same I,H,u are retained. Tests remain universal, not selected by a hypothesis.
For I=(0,1), H=0 and u=0, all assumptions hold and both signs follow from
Fermat, so the statements are not vacuous. Joint differentiability implies
differentiability of each time and space slice by composition with the
canonical affine embeddings. Thus both `deriv` and `fderiv` in `hpde` are
actual derivatives, not totalized zeros at nondifferentiable points.

Openness is essential for the chosen relative-extremum definition: I={0},
u=0, H=0 obey the classical equation, but φ=t has relative maximum contact
and time derivative 1, violating the subsolution inequality. φ=-t similarly
violates the supersolution inequality. The repaired hypothesis is explicitly
recorded in docs/SPEC_CHANGES.md (3 December 2026) and is the source's
interior-domain convention, not an excess restriction. Empty open I gives
the proper empty-domain implication; d=0 leaves the same valid time argument.

All hypotheses have ordinary mathematical meanings. There is no integral,
division or choice in the statement, no unexamined bundle, no compact-support
or duality trap, and no weak-L¹ compactness argument. The targets prove the
full advertised classical implication rather than assuming the desired
viscosity condition as a premise.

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
