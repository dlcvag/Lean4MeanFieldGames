# Fidelity comparison: Cauchy existence and uniqueness for Lipschitz data

## Source premises and quantifiers

Source read directly: `literature/books/Tran2021/chapter1-HJ.tex`, lines
1669–1714, 1789–1920, and the viscosity conventions at lines 304–345.
The bibliography key is `tranHamiltonJacobiEquationsTheory2021`.
For each finite Euclidean dimension n, a fixed autonomous Hamiltonian
H(x,p) is bounded and uniformly continuous on every momentum slab
R^n × B(0,R), for every R>0; uniformly in x it tends to +infinity
as |p| tends to infinity. The initial datum is C1 with bounded C1 norm
in Theorems 1.34, 1.36 and 1.38. The sentence after Theorem 1.38
explicitly permits instead any bounded Lipschitz initial datum.
Theorem 1.36 additionally assumes a single finite structural constant C
bounding |H(x,p)-H(y,p)| by C(1+|p|)|x-y| and
|H(x,p)-H(x,q)| by C|p-q|, for all x,y,p,q.
Theorem 1.38 removes that structural assumption. The conclusion is a
viscosity solution with the prescribed initial trace, globally Lipschitz
in space and time, and uniqueness in the Lipschitz class discussed in
Remark 1.37. The source's definition additionally uses BUC on each finite
time strip. Constants may depend on H and the initial datum, but not on
x or t. The solution exists on all nonnegative times; the PDE is imposed
only for strictly positive times. All tests are C1 and quantified at all
interior contact points; both subsolution and supersolution inequalities
are required. Strict contacts and normalized test values are equivalent
to ordinary local contacts by perturbation and adding a constant.
The source's barrier constant C0 bounds |H(x,Du0(x))| for every x;
it is chosen from the data, not supplied with a prescribed spatial L.
The upper barrier printed with a minus sign in Theorem 1.36 Step 1
must have a plus sign, as the earlier barrier construction explicitly does.

This source reconstruction was written before opening this note, its Lean
implementation or challenge. No other system’s comparison was read.

## Source against note; note against Lean

Verdict: PASS

Item 1 is explicitly a project lemma with no printed source; its exact
constants and level-only coercivity are disclosed. Item 2 supplies the
bounded-Lipschitz-data extension stated after Tran's Theorem 1.38, with
uniqueness explicitly restricted to Lipschitz solutions as in Remark 1.37.
The Statement and Fidelity section disclose that uniqueness among arbitrary
BUC solutions is not established. This meets plan.md section 7's restricted
statement ruling; it must not be advertised as that stronger uniqueness
claim. The joint estimate is the global Lipschitz conclusion corresponding
to the a.e. gradient estimate, without claiming a formal Rademacher theorem.

Production targets are in
`lean/PDEBase/HamiltonJacobi/CauchyExistenceLipschitzData.lean:207` and `:415`;
challenge targets are in
`Challenges/PDEBase/HamiltonJacobi/CauchyExistenceLipschitzData.lean:60` and
`:89`. Their binders and conclusions match the two Statement items. The
generated signature block shows only the first theorem, but the front matter
names both and the actual second theorem was checked separately.
Open momentum balls versus closed-ball bounds make no difference: enlarge
R to R+1. Negative radii in the boundedness quantifier give empty sets and
impose nothing additional. Coercivity is uniform in x, with its radius
chosen before x and p, as required by the source.

## Binder inventory

Rows marked “both” apply separately to each theorem. Ruling rows for item 1
use the project-lemma allowance, not an assertion that Tran states its
stronger quantitative claim. There are no project-defined assumption bundles.

| Binder or hypothesis | Classification |
|---|---|
| d : natural dimension (both) | standing |
| H : Euclidean space → continuous dual → real (both) | source |
| hH_bdd : bounded H on every closed momentum slab (both) | source |
| Every real R in hH_bdd (both) | source |
| Existential M after R and before x,p in hH_bdd (both) | source |
| Every x in hH_bdd (both) | source |
| Every p in hH_bdd (both) | source |
| norm p ≤ R in hH_bdd (both) | source |
| hH_buc : uniformly continuous on each open momentum slab (both) | source |
| Every R in hH_buc (both) | source |
| 0 < R in hH_buc (both) | source |
| K : nonnegative real Lipschitz constant (both) | source |
| Nonnegativity carried by the NNReal subtype K (both) | typing |
| u₀ : Euclidean space → real (both) | source |
| hu₀_bdd : bounded absolute initial datum (both) | source |
| Existential M uniform in x in hu₀_bdd (both) | source |
| Every x in hu₀_bdd (both) | source |
| hu₀_lip : LipschitzWith K u₀ (both) | source |
| Every pair of spatial points in the LipschitzWith inequality (both) | source |
| C₀ : real supplied time constant (item 1) | ruled (plan.md section 7, project-lemma ruling) |
| L : real supplied spatial constant (item 1) | ruled (plan.md section 7, project-lemma ruling) |
| hC₀ : 0 ≤ C₀ (item 1) | ruled (plan.md section 7, project-lemma ruling) |
| hKL : K ≤ L (item 1) | ruled (plan.md section 7, project-lemma ruling) |
| hH_K : absolute H bound at radius K (item 1) | ruled (plan.md section 7, project-lemma ruling) |
| Every x in hH_K | standing |
| Every p in hH_K | standing |
| norm p ≤ K in hH_K | ruled (plan.md section 7, project-lemma ruling) |
| hLcoer : coercivity only at level C₀ (item 1) | ruled (plan.md section 7, project-lemma ruling) |
| Every x in hLcoer | standing |
| Every p in hLcoer | standing |
| L ≤ norm p in hLcoer | ruled (plan.md section 7, project-lemma ruling) |
| hcoer : uniform coercivity (item 2) | source |
| Every real level M in hcoer | source |
| Existential radius R after M and before x,p in hcoer | source |
| Every x in hcoer | source |
| Every p in hcoer | source |
| R ≤ norm p in hcoer | source |
| Existential U on real space-time (both) | source |
| Every x and U(0,x)=u₀(x) (both) | source |
| Interior IsViscositySolution assertion (both) | source |
| Ignored time argument and x,p in autonomous H embedding (both) | typing |
| Every t in the solution's joint estimate (both) | source |
| 0 ≤ t in the joint estimate (both) | source |
| Every s in the joint estimate (both) | source |
| 0 ≤ s in the joint estimate (both) | source |
| Every x in the joint estimate (both) | source |
| Every y in the joint estimate (both) | source |
| Estimate with exactly the given L,C₀ (item 1) | ruled (plan.md section 7, project-lemma ruling) |
| Every T in the bounded-image assertion (item 2) | standing |
| 0 < T for bounded image on [0,T] × space (item 2) | standing |
| Bounded image of U on [0,T] × space (item 2) | standing |
| Every T in the uniform-continuity assertion (item 2) | standing |
| 0 < T for uniform continuity on [0,T] × space (item 2) | standing |
| UniformContinuousOn U on [0,T] × space (item 2) | standing |
| Existential spatial L in U's estimate (item 2) | source |
| Existential time C in U's estimate (item 2) | source |
| 0 ≤ L in U's estimate (item 2) | standing |
| 0 ≤ C in U's estimate (item 2) | standing |
| Every competing V on real space-time (item 2) | source |
| V has a joint Lipschitz bound (item 2 uniqueness premise) | ruled (plan.md section 7, restricted-statement ruling; Remark 1.37) |
| Existential spatial L for V, independent of U's L | standing |
| Existential time C for V, independent of U's C | standing |
| 0 ≤ L for V | standing |
| 0 ≤ C for V | standing |
| Every t in V's estimate | standing |
| 0 ≤ t in V's estimate | standing |
| Every s in V's estimate | standing |
| 0 ≤ s in V's estimate | standing |
| Every x in V's estimate | standing |
| Every y in V's estimate | standing |
| V satisfies the interior viscosity equation | source |
| Every x and the trace V(0,x)=u₀(x) | source |
| Every t in the uniqueness conclusion | source |
| 0 ≤ t in the uniqueness conclusion | source |
| Every x in the uniqueness conclusion V(t,x)=U(t,x) | source |

## Independent proof sketches and constant dependence

For item 1 use nonnegative smooth compactly supported convolution kernels
of mass one, supported in balls of radii δ→0. The mollified data have the
same bound in absolute value, remain K-Lipschitz, are smooth, and differ
uniformly from u₀ by at most Kδ. Their derivatives have norm ≤K. The given
Hamiltonian bound therefore supplies exactly C₀ for every mollified datum,
and L≥K supplies the required spatial initial bound. The given-constants
Perron lemma yields solutions with the same pair (L,C₀). Its mathematical
argument is the nonempty bounded Perron family, time shifts, and strict
spatial bump argument detailed in the companion comparison written in this
same audit; it requires neither global coercivity nor a structure condition.

On each finite time strip the solutions are bounded by the initial bound
plus C₀T and uniformly continuous. Comparison of Lipschitz solutions uses
bounded momenta and uniform continuity of H there, not global Lipschitz
regularity of H. Comparing two mollified solutions after constant shifts
gives uniform difference ≤K(δ+δ′), independent of the time horizon. Thus
they converge uniformly on the entire nonnegative half-space to U. Local
viscosity stability applies since H is continuous on every neighborhood
(which follows by placing it in a larger open momentum slab). Both PDE
inequalities, initial trace, and the exact joint estimate pass to the limit.

For item 2 take a slab bound M_K at radius K, C₀=max(M_K,0), a coercivity
radius R at level C₀, and L=max(K,R). Apply item 1. Boundedness on finite
closed strips is |U(t,x)|≤bound(u₀)+C₀T; the joint estimate gives uniform
continuity. A competing V can have different finite Lipschitz constants.
Its initial datum and time bound also imply boundedness on finite strips;
apply Lipschitz comparison in both directions with a momentum radius
covering both constants. This proves equality at every t≥0.

U depends on the input H,u₀ and dimension, and in item 1 on the given K,C₀,L.
Item 1 fixes the bounds themselves: they do not depend on the initial
supremum norm, smoothing scale, space-time point or chosen time horizon.
Item 2's quantifiers alone allow its existential constants to depend on
all data; they do not assert a parameter-uniform choice. Its proof chooses
them only from K, the Hamiltonian slab bound and coercivity radius. The
note explicitly distinguishes these two levels of assertion. The coercivity
radius is necessary, as the note explains; no dimension-only bound is claimed.

## Nonvacuity, endpoints and readability

H(x,p)=norm p, u₀=0, K=C₀=L=0 satisfies item 1 and full coercivity; U=0
is a solution and makes the uniqueness class nonempty. A non-C1 example
in dimension one is u₀(x)=min(1,max(−1,x)), H=|p| and K=C₀=L=1.
The solution U(t,x)=min(1,max(−1,x−t)) for t≥0 has the required trace,
viscosity equation and bounds. These show the Lipschitz extension is real,
not a disguised C1 hypothesis. For K=0 smoothing gives the same constant
datum; there is no division by K. For L=0 the supplied hypotheses force
K=0 and H(x,0)=C₀, yielding the linear-in-time solution. Dimension zero is
just the scalar time equation and is consistent with the same bounds.
Values for negative times are unconstrained, so uniqueness correctly stops
at the nonnegative half-line rather than asserting equality of extensions.
Closed finite strips at the upper endpoint are legitimate since solutions
exist beyond every T; they impose no artificial viscosity boundary tests.

These are readable Euclidean scalar PDE contracts, with actual existence,
trace, regularity and uniqueness conclusions. The restricted competitor
class is visible, not hidden in a bundle or assumed theorem. The source's
repeated equation label is already recorded as row 6 of
`paper_registry/misprints/Tran2021.md`; no correction of that label changes
the mathematical assertion.

## Definitions and internal binders

The only project-defined predicates in these signatures are
`IsViscositySolution`, `IsViscositySubsolution` and
`IsViscositySupersolution`, read in
`lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean:64`, `:86`, and `:108`.
They are definitions, not structures containing additional hypotheses.
Their full parameter and test inventory follows; the same rows apply to
both halves of the solution predicate and to each occurrence for U or V.

| Binder or hypothesis | Classification |
|---|---|
| Definition parameter d, finite Euclidean spatial dimension | standing |
| Definition parameter I, instantiated as the open positive time half-line | source |
| Definition parameter H(t,x,p), instantiated with the autonomous H(x,p) | source |
| Definition parameter u, instantiated with the candidate U or V | source |
| IsViscositySolution first conjunct: IsViscositySubsolution I H u | source |
| IsViscositySolution second conjunct: IsViscositySupersolution I H u | source |
| Every test function φ : real space-time → real | source |
| ContDiff real 1 φ, global C1 test regularity | standing |
| Every contact time t₀ | source |
| Membership t₀ ∈ I, hence t₀ > 0 | source |
| Every contact location x₀ | source |
| Local maximum of u−φ relative to I × univ in the subsolution test | source |
| Local minimum of u−φ relative to I × univ in the supersolution test | source |
| Dummy point p in the function u−φ and in the relative-neighborhood test | typing |
| Time derivative evaluated on (1,0), plus H evaluated at the spatial derivative, ≤0 or ≥0 | source |

Body verdict: PASS. The signs and spatial derivative restriction are correct:
`fderiv φ (1,0)` is the time derivative and composition with `inr` is
D_x φ. Carrier/type verdict: PASS. Continuous linear functionals on finite
Euclidean space identify isometrically with the source's momenta; functions
are real-valued on real space-time. Representative independence verdict:
PASS, these are pointwise functions, not equivalence classes. Characterization
verdict: PASS in the present statements. The predicate alone does not impose
continuity or a trace, but the separate joint Lipschitz bound and initial
condition supply both. On the open half-line relative contacts equal ambient
contacts. A local C1 test can be multiplied by a smooth cutoff equal to one
near its contact point, so requiring global C1 tests loses no local tests.
Adding constants normalizes the contact value and adding/subtracting a small
quadratic makes a contact strict. Arbitrary-choice verdict: PASS. None of
these predicates contains `Classical.choose`, a fallback, or an unproved
zero-argument proposition. The derivatives are of C1 tests, so cannot be
Lean's nondifferentiable zero fallback. No integral or division occurs in
the target or its viscosity predicates.

The four known traps in plan.md section 7 do not arise: there is no compact
support relative to a restricted measure, dual identification of L-infinity,
vector-valued compactness claim, or inference of weak compactness from L1
boundedness. The Euclidean dual used here is finite-dimensional.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It exited 1 with 1271 problems,
principally generated book/note mismatches. For this note it reports that
its correspondingly named `book/PDEBase/HamiltonJacobi/` TeX file does not
match its note. This is a generated-publication synchronization issue,
not an extra premise or discrepancy between the inspected note and Lean.
No zero-argument Prop warning was printed for these targets. The predicates
were also inspected directly as above; this is not an inference of fidelity
from a clean mechanical run. No build or kernel replay was performed in
this statement audit. No other auditor's comparison or seeded-test answers
were read. Only the two requested comparisons were written.
