# Fidelity comparison: Viscosity-Smooth-Test-Equivalence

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

Evans §10.1.2, pp. 585–586, proof of Theorem 1: first touch with C¹ v,
then mollify to smooth vε with first derivatives converging uniformly locally.
Strictified contacts converge to the original contact; continuity of H permits
passing the viscosity inequality to the limit. This proves that C∞ tests imply
C¹ tests; the converse is inclusion of test classes. Tran chapter1-HJ.tex
lines 376–386 also explicitly poses equivalence of C¹, C² and C∞ tests.
The relevant quantifiers are all tests and all interior contacts, for fixed u,H.

## Audited declarations

- `PDEBase.HamiltonJacobi.isViscositySubsolution_iff_contDiffOn_infty`
- `PDEBase.HamiltonJacobi.isViscositySupersolution_iff_contDiffOn_infty`
- `PDEBase.HamiltonJacobi.isViscositySolution_iff_contDiffOn_infty`

## Verdict and source-to-note comparison

Verdict: PASS

Evans pp. 585–586 explicitly carries out the C¹-to-smooth approximation in
the proof of consistency, and pp. 582–583 give the smooth-test conditions.
The note correctly extracts this argument as a separate equivalence and
explicitly states all needed continuity assumptions. The bibliography key
and page references were checked. It does not claim that equivalence holds
for arbitrary discontinuous H or u.

## Binder inventory

The common exterior binders occur in all three equivalence theorems. The
upper or lower test rows apply to the respective one-sided theorem; the
solution theorem contains each once on each side. Bound triple `q` in `hH`
is merely the tuple (t,x,p) used to uncurry H, not an additional hypothesis.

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
| `hH : ContinuousOn (t,x,p ↦ H t x p) (I ×ˢ univ ×ˢ univ)` | standing | Continuous Hamiltonian; only local continuity is used, as proved below. |
| `hu : ContinuousOn u (I ×ˢ univ)` | standing | Source solutions are continuous; local continuity suffices. |
| Solution LHS: upper component | source | Upper test condition. |
| Solution LHS: lower component | source | Lower test condition. |
| C¹ upper predicate `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| C¹ upper predicate `ContDiff ℝ 1 φ` | ruled | Equivalent local C¹ convention; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| C¹ upper predicate `t₀ : ℝ` | source | Every test time. |
| C¹ upper predicate `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| C¹ upper predicate `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| C¹ upper predicate `IsLocalMaxOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | On the open cylinder this is precisely an ambient local maximum. |
| C¹ lower predicate `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| C¹ lower predicate `ContDiff ℝ 1 φ` | ruled | Equivalent local C¹ convention; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| C¹ lower predicate `t₀ : ℝ` | source | Every test time. |
| C¹ lower predicate `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| C¹ lower predicate `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| C¹ lower predicate `IsLocalMinOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | On the open cylinder this is precisely an ambient local minimum. |
| Smooth upper RHS `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| Smooth upper RHS `ContDiffOn ℝ ∞ φ (I ×ˢ univ)` | source | Evans smooth domain tests. |
| Smooth upper RHS `t₀ : ℝ` | source | Every test time. |
| Smooth upper RHS `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| Smooth upper RHS `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| Smooth upper RHS `IsLocalMaxOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | On the open cylinder this is precisely an ambient local maximum. |
| Smooth lower RHS `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| Smooth lower RHS `ContDiffOn ℝ ∞ φ (I ×ˢ univ)` | source | Evans smooth domain tests. |
| Smooth lower RHS `t₀ : ℝ` | source | Every test time. |
| Smooth lower RHS `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| Smooth lower RHS `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| Smooth lower RHS `IsLocalMinOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | On the open cylinder this is precisely an ambient local minimum. |


## Note-to-Lean, generalization and proof sketch

The three signatures at `ViscosityBasics.lean:321`, `:567`, `:643` are
biconditionals, not only the easier direction. They use `ContDiffOn ℝ ∞`
on exactly I×ℝ^d, quantify over all tests and all contact points, and have
the exact signs and conjunction stated in the note. There is no challenge.

The generalizations in the table have a direct local justification, as required
by plan.md section 14. A contact in an open cylinder has a smaller closed ball
inside it. A domain C¹ or smooth test can be multiplied by a smooth cutoff
whose support lies inside that cylinder and which equals one near the contact;
extend the product by zero. Its value and first derivative near the contact
are unchanged. To recover C¹ tests from smooth tests when u and H are
continuous, strictify with a quadratic of zero derivative at the contact,
mollify in C¹ locally, maximize u minus the approximating tests on the small
closed ball, and pass the inequalities to the limit. The maximizers approach
the strict contact. Continuity of H in all (t,x,p) permits the same argument
for time-dependent H. No initial trace or growth at spatial infinity enters
this interior argument. This use is concrete: finite time cylinders and
time-dependent Hamilton–Jacobi equations in the library.

The carrier is E=EuclideanSpace ℝ (Fin d), not an arbitrary normed space.
The momentum is E→L[ℝ]ℝ, isometrically identified with E by the Euclidean
inner product; its operator norm is exactly the Euclidean gradient norm.
Ordering space-time as (t,x), rather than (x,t), changes no quantifier.
For a differentiable test, Dφ(1,0) is its time derivative and
Dφ∘inr is the spatial covector. The `1` in ContDiff is C¹, and `∞` in
ContDiffOn is smoothness, not analyticity. The product's equivalent norm
changes neither local extrema nor differentiability. No project-defined
structure bundles are hidden in these types.

The proof's cutoff has support inside a closed ball contained in the open
cylinder (see the explicit `hball` input to `contDiff_cutoff_mul`). It does
not confuse compact support for a restricted measure with support inside
the domain. The mollification argument does not require u differentiable:
continuity ensures maximizers exist on compact balls and strictification
forces them to converge to the contact. Only first derivatives of the test
are passed to the limit. This proves the proposed general setting, rather
than relying on its compiled status or another audit.

## Dependence and nonvacuity

The conclusion is an equivalence for the same prescribed d,I,H,u. It introduces
no uniform constant, canonical mollifier or chosen witness. Auxiliary balls,
cutoffs and approximations may depend on the test and its contact, which
is consistent with the universal test conclusion. I=(0,1), u=0, H=0 is a
nonempty example satisfying both conditions; an empty open I is harmless,
and d=0 reduces to ordinary one-variable tests.

Openness makes smooth-on-domain tests differentiable in the ambient space
at every admitted contact, so the ambient `fderiv` cannot be a junk value
there. Outside the cylinder its value is immaterial. Equal representatives
on an open cylinder have the same derivative at its points, so no outside
extension is silently being tested. No integration, division, L∞ duality,
weak L¹ subsequence claim or unconstrained vector target occurs in the
statement. This is the full advertised equivalence, with readable local
continuity assumptions, not a smooth-u substitute.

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
