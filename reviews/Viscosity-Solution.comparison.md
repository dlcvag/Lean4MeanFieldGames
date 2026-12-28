# Fidelity comparison: Viscosity-Solution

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

The PDE solution condition is the conjunction of the upper-test and lower-test conditions, universally quantified over their respective tests.

## Audited declarations

- `PDEBase.HamiltonJacobi.IsViscositySolution`

## Verdict and comparison

Verdict: PASS

The body agrees exactly with the note's Statement. The source comparison
passes as the explicitly disclosed interior PDE predicate and recorded
relative-extremum extension, not as the whole initial-value definition in
Evans. The Evans bibliography key exists and names the second edition
(2010); the cited pp. 582–583 were checked visually as well as by extracted
text. The inequality directions are non-strict: maxima give ≤0, minima ≥0.
The notes disclose the absence of BUC and initial data, the time-dependent
Hamiltonian, the C¹ convention, and the special meaning on non-open I.
The phrase “exactly Evans's” for open I must be read with those preceding
qualifications, in particular continuous u,H for the smooth-test equivalence.
It is not an equivalence with the complete initial-value solution class for
arbitrary discontinuous functions.

## Binder inventory

All exterior binders and the binders of the unfolded predicate are listed.
There are no additional project-defined structure fields.

| Binder or hypothesis | Classification | Reason / ruling |
|---|---|---|
| `d : ℕ` | standing | Finite-dimensional real Euclidean space. d=0 also makes sense: time alone, zero spatial dual. |
| `I : Set ℝ` | ruled | docs/SPEC_CHANGES.md, 3 December 2026, extrema relative to I × ℝ^d. |
| `H : ℝ → ℝ^d → (ℝ^d →L[ℝ] ℝ) → ℝ` | ruled | Time dependence and the Euclidean dual representation: plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| `u : ℝ × ℝ^d → ℝ` | ruled | Interior PDE predicate, ambient representatives and separately imposed regularity; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| Conjunction component `IsViscositySubsolution I H u` | source | Upper-test condition (16). |
| Conjunction component `IsViscositySupersolution I H u` | source | Lower-test condition (17). |
| Upper component `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| Upper component `ContDiff ℝ 1 φ` | ruled | Equivalent local C¹ convention; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| Upper component `t₀ : ℝ` | source | Every test time. |
| Upper component `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| Upper component `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| Upper component `IsLocalMaxOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | ruled | docs/SPEC_CHANGES.md, 3 December 2026, extrema relative to I × ℝ^d. |
| Lower component `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| Lower component `ContDiff ℝ 1 φ` | ruled | Equivalent local C¹ convention; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| Lower component `t₀ : ℝ` | source | Every test time. |
| Lower component `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| Lower component `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| Lower component `IsLocalMinOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | ruled | docs/SPEC_CHANGES.md, 3 December 2026, extrema relative to I × ℝ^d. |


## Separate definition checks

- Body: PASS. It is the universal contact inequality with the correct
  derivative, momentum, sign and domain; the solution predicate conjoins the
  two universal conditions and imposes no additional condition.
- Carrier/type: PASS. These are Prop-valued predicates of real-valued
  functions on concrete Euclidean space-time, with exactly the parameters in
  the Statement. H is not a structure carrying an undisclosed assumption.
- Independence of representatives: PASS. If u and v agree on I×ℝ^d, then
  u-φ and v-φ agree there and at every allowed contact. Their eventual
  comparisons in the within-neighborhood filter are identical. Hence their
  predicate values coincide, even if their outside values are discontinuous.
  No quotient or almost-everywhere representative is involved.
- Characterization: PASS for the disclosed PDE part and the expressly ruled
  extension. It is a necessary and sufficient test condition, not merely a
  consequence of the intended definition. On open I, within-neighborhoods
  and ordinary neighborhoods agree at contacts. On non-open I, the one-sided
  boundary tests are genuinely extra and are not attributed to Evans.
- Arbitrary choice: PASS. No `Classical.choose`, selected derivative,
  integral, infimum, supremum or division defines the predicate. The total
  Mathlib `fderiv` has no junk-value effect: every quantified test is globally
  C¹ and thus differentiable at each tested point.

The carrier is E=EuclideanSpace ℝ (Fin d), not an arbitrary normed space.
The momentum is E→L[ℝ]ℝ, isometrically identified with E by the Euclidean
inner product; its operator norm is exactly the Euclidean gradient norm.
Ordering space-time as (t,x), rather than (x,t), changes no quantifier.
For a differentiable test, Dφ(1,0) is its time derivative and
Dφ∘inr is the spatial covector. The `1` in ContDiff is C¹, and `∞` in
ContDiffOn is smoothness, not analyticity. The product's equivalent norm
changes neither local extrema nor differentiability. No project-defined
structure bundles are hidden in these types.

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

## Vacuity, boundary cases and traps

A nonempty witness is I=(0,1), H≡0, u≡0, in every dimension. Fermat's
first-derivative test at an interior contact gives Dφ=0, hence both required
inequalities. This qualifies the note's shorthand example: it is NOT a
witness for arbitrary I. For I={0}, the test φ(t,x)=t disproves the upper
condition for u=0, while φ(t,x)=-t disproves the lower one. For I=∅ the
predicate is vacuously true because no contact time is admitted; this is
proper behavior for a predicate on the empty domain, not a proof of an
existence theorem. Closed-interval endpoints likewise require one-sided
tests, exactly as disclosed and authorized in the 3 December ruling.
For example changing 0 to min(t,0) outside [0,1] cannot change the new
predicate; both functions now have the same boundary tests.

The arbitrary time-set extension is evaluated as an explicitly chosen
definition, not as an assertion that classical solutions must satisfy it.
There is no compact-support density claim, L∞ duality assertion, weak L¹
compactness claim, or unspecified vector-valued target. The scalar target
and Euclidean covector spaces are explicit. No weak substitute for a source
theorem is advertised: the object being audited is a definition.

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
