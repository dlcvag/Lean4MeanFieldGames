# Fidelity comparison: Perron existence with given constants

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

Process limitation: the first note, including its generated signature, was
opened while locating its citation, before this source reconstruction was
written. Thus the requested blind premises-first order was not fully met
for this note. No Lean implementation, challenge, or other comparison had
been opened when this reconstruction was written.

## Source against note; note against Lean

Verdict: PASS

This is a substantive mathematical fidelity pass for the explicitly declared
project lemma, with the premises-first process limitation recorded above.
It is not a claim that Tran prints this theorem. The note's title, Statement,
project-lemma tag and Fidelity section distinguish it from Theorem 1.36.
The weaker continuity assumption, possibly unbounded datum, given constants,
and single-level coercivity are all disclosed. This is permitted by plan.md
section 7, “Restricted statements and project lemmas”, project-lemma ruling.
The proof sketch below independently justifies the changed statement.

The production statement at
`lean/PDEBase/HamiltonJacobi/CauchyExistenceLipschitzData.lean:127`
and challenge at
`Challenges/PDEBase/HamiltonJacobi/CauchyExistenceLipschitzData.lean:35`
express exactly the note's three assumptions and conclusion. Every time
estimate includes zero, while the equation is only on positive times.
No uniqueness is promised. The docstrings' shorthand attribution to
Theorem 1.36 should be read through the note's explicit project-lemma
qualification, not as an assertion that the book prints the exact contract.

| Binder or hypothesis | Classification |
|---|---|
| d : natural number, Euclidean dimension | standing |
| H : Euclidean space → continuous dual → real, autonomous Hamiltonian | source |
| hH_cont : joint continuity of H, with no uniform slab condition | ruled (plan.md section 7, project-lemma ruling) |
| u₀ : Euclidean space → real, allowed to be unbounded | ruled (plan.md section 7, project-lemma ruling) |
| hu₀ : C1 regularity of u₀ | source |
| C₀ : real, given barrier/time constant | ruled (plan.md section 7, project-lemma ruling) |
| L : real, given spatial constant | ruled (plan.md section 7, project-lemma ruling) |
| hC₀ : 0 ≤ C₀ | ruled (plan.md section 7, project-lemma ruling) |
| hL : 0 ≤ L | ruled (plan.md section 7, project-lemma ruling) |
| hH_u₀ : absolute Hamiltonian along Du₀ bounded by C₀ | source |
| Every x in hH_u₀ | source |
| hLip : global L-Lipschitz bound of u₀ | ruled (plan.md section 7, project-lemma ruling) |
| Every x in hLip | standing |
| Every y in hLip | standing |
| hLcoer : single-level coercivity at the supplied radius L | ruled (plan.md section 7, project-lemma ruling) |
| Every x in hLcoer | standing |
| Every covector p in hLcoer | standing |
| L ≤ norm p in hLcoer | ruled (plan.md section 7, project-lemma ruling) |
| Existential U on all real space-time | source |
| Every x and the equality U(0,x)=u₀(x) | source |
| Interior IsViscositySolution assertion | source |
| Ignored time argument in the autonomous embedding of H | typing |
| Spatial x and momentum p in the embedding of H | typing |
| Every t in the joint bound | source |
| 0 ≤ t in the joint bound | source |
| Every s in the joint bound | source |
| 0 ≤ s in the joint bound | source |
| Every x in the joint bound | source |
| Every y in the joint bound | source |
| Joint estimate with exactly the prescribed L and C₀ | ruled (plan.md section 7, project-lemma ruling) |

## Independent project-lemma proof sketch and dependence

Take the supremum of continuous L-spatially-Lipschitz subsolutions between
u₀−C₀t and u₀+C₀t. The lower barrier is a member, because its residual is
−C₀+H(x,Du₀)≤0; the upper barrier is a supersolution. The family is nonempty
and bounded above at every positive space-time point. Its supremum retains
the spatial bound. For h≥0 the forward competitor
max(v(t+h,x)−C₀h,u₀(x)−C₀t) remains in the family. The backward competitor
is u₀(x)−C₀t for t≤h and v(t−h,x)−C₀h for t>h; the barriers make it continuous
at h, and the lower barrier supplies the subsolution test there. Maximality
therefore gives both time increment inequalities with constant C₀. This
makes the supremum continuous, hence a subsolution by local supremum stability.

If a test ψ touches it from below and has negative PDE residual, the time
bound implies ψ_t≥−C₀, hence H(x,Dψ)<C₀. Single-level coercivity implies
norm Dψ<L. Continuity gives room for a small strict subsolution bump whose
spatial derivative stays below L. Where the upper barrier is touched its
supersolution property already rules out a negative residual; elsewhere
choose the bump below that barrier and glue its maximum with the supremum,
with equality to the original function near the boundary of a small ball.
The spatial Lipschitz bound survives gluing. This contradicts maximality.
Thus the supremum is a supersolution. The barriers give its trace u₀ as
t tends to zero; adjoining that trace preserves the full joint estimate.
This uses no global comparison theorem and no uniform continuity at infinity.
The implementation's assembly and the time-shift and bump lemmas reflect
these steps (`PerronCauchyExistenceFamily.lean:88`, `:505`, and
`PerronCauchyExistenceBump.lean:151`, all under `lean/PDEBase/HamiltonJacobi/`).

U can depend on d,H,u₀,C₀,L. The two bounds are precisely the caller's
constants, with no hidden dependence on x,t or the size of u₀. This is the
identified use in uniform mollification estimates. No existence hypothesis
or desired conclusion is hidden among the assumptions.

## Nonvacuity, endpoints and readability

In dimension one choose H(x,p)=norm p, u₀(x)=x, C₀=L=1;
U(t,x)=x−t satisfies the PDE and the exact bound. This is an unbounded
nonconstant datum, demonstrating the additional scope. At L=0 the datum
is constant and the assumptions force H(x,0)=C₀, so U=u₀−C₀t works.
At C₀=0 the initial datum itself is a stationary classical solution.
Dimension zero reduces to a scalar time equation; spatial momenta are zero
and there is no geometry or missing positivity-of-dimension premise.
The C1 hypothesis on u₀ makes its fderiv genuine. The pointwise Perron
supremum is taken over a nonempty bounded-above set at every point where
it is used; arbitrary values at negative times are immaterial, and the
construction explicitly supplies u₀ at zero. All assumptions have direct
mathematical meanings. The target asserts an actual solution, its trace and
a global estimate, rather than merely conditional properties of a supplied
solution. Source misprint row 26 in `paper_registry/misprints/Tran2021.md`
records the upper-barrier sign used here; the source confirms that reading.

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
