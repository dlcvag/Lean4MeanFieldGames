# Fidelity comparison: Boundary-Viscosity-One-Dimensional-Equivalence

Source reconstruction, written before opening the note, Lean or challenge.

Tran, literature/books/Tran2021/appendix-boundary-value.tex:22–55:
U is open and bounded with smooth boundary in R^n. F is continuous on
closure U × R × R^n and B is continuous on boundary U × R × R^n.
u belongs to C(closure U). For every C¹ test φ touching u from above
at x₀∈closure U, impose F≤0 in U and min(F,B)≤0 on boundary U;
for tests from below impose F≥0 and max(F,B)≥0 respectively.
The source phrases contacts as strict maxima/minima. A solution satisfies
both tests. For n=1 one can identify R with EuclideanSpace R (Fin 1);
this coordinate equivalence is not a separately printed theorem here.
Any assertion for arbitrary sets or discontinuous coefficients is a project
transport lemma and needs to be identified as such, with a proof sketch.

## Comparison after source reconstruction

Verdict: PASS

This is a valid, explicitly labeled project lemma transporting the two specified
boundary-test predicates. It is not claimed to be a printed theorem of Tran,
or an existence or regularity theorem. The note says that no source prints it,
and has the project-lemma tag required by plan.md section 7.

The signature at lean/PDEBase/HamiltonJacobi/BoundaryViscosity.lean:81 matches
Challenges/PDEBase/HamiltonJacobi/BoundaryViscosity.lean and the note: image of
U under t↦(t), F and B composed with coordinate 0 on both position and gradient,
and u composed with the same projection. There is an iff, not just one direction.
There are no extra structures, typeclass hypotheses, or unmentioned regularity
assumptions. I checked both predicate bodies, including their conjunctions,
in lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:45–89,135–159.

### Binder inventory

The repeated test binders occur in each of the four sub/sup predicates and have
the same classification. Conjunction components are listed as bundle fields.

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| U : Set ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) | Arbitrary set for the explicitly identified coordinate-transport lemma; proof below works without openness or smooth boundary. |
| F : ℝ → ℝ → ℝ → ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) | Arbitrary coefficient for the predicate-transport identity; continuity is unnecessary for transport. |
| B : ℝ → ℝ → ℝ → ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) | Arbitrary boundary coefficient, transported by the same coordinate identification. |
| u : ℝ → ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) | Arbitrary function for the equivalence of the two specified predicates; no regularity conclusion about u is claimed. |
| n=1 on the Euclidean side | typing | The specific Euclidean model of the real line; no dimension quantifier is hidden. |
| t in the embedding t↦(t) | typing | Coordinate of a point; the map is a fixed linear isometry. |
| x in the transported coefficients and function | typing | A point of the one-dimensional Euclidean space. |
| z in the transported coefficients | source | Scalar value of the unknown. |
| p in the transported coefficients | source | Gradient variable, whose sole coordinate is the scalar derivative. |
| IsBoundaryViscositySolution: subsolution conjunct | source | Part (a) of Definition E.1. |
| IsBoundaryViscositySolution: supersolution conjunct | source | Part (b) of Definition E.1. |
| IsBoundaryViscositySolution1D: subsolution conjunct | source | The same upper-test condition in scalar coordinates. |
| IsBoundaryViscositySolution1D: supersolution conjunct | source | The same lower-test condition in scalar coordinates. |
| φ in each sub/sup predicate, on both sides | source | Every test function, transported bijectively by the isometry. |
| ContDiff ℝ 1 φ in each predicate | standing | C¹ tests. Global C¹ extensions represent the source C¹ closure tests on its smooth bounded domains. |
| x₀ in each test | source | Every potential contact point. |
| x₀ ∈ closure U (or its image) | source | The full closed-domain contact set. |
| y in each strict extremum condition | source | Every other comparison point. |
| y ∈ closure U (or its image) | source | Comparison on the entire closure, as printed. |
| y ≠ x₀ | source | Strictness excludes the contact point itself. |
| upper contact: u(y)−φ(y) < u(x₀)−φ(x₀) | source | Strict maximum in subsolution tests. |
| lower contact: u(x₀)−φ(x₀) < u(y)−φ(y) | source | Strict minimum in supersolution tests. |
| x₀ ∈ U, premise of the interior conclusion | source | Interior equation test in the source domain. |
| x₀ ∈ frontier U, premise of the boundary conclusion | source | Boundary min/max test. |

### Independent proof sketch and source scope

Let e(t)=(t), a fixed linear isometry from ℝ onto EuclideanSpace ℝ (Fin 1),
with inverse π(x)=x₀. It is a homeomorphism, so e maps closure U onto closure
(e(U)), and frontier U onto frontier(e(U)). It also preserves membership in
U and inequality of points. Given a scalar C¹ test φ, set Φ=φ∘π. Conversely,
given a C¹ Euclidean test Φ, set φ=Φ∘e. These operations preserve C¹
regularity and are inverse. Strict maxima and minima of u−φ on the closure
are preserved because all comparison points correspond bijectively. The chain
rule and the Euclidean inner product give
(gradient Φ(e(t)))₀=deriv φ(t). Substituting into F and B gives exactly the
same interior inequalities and boundary min/max inequalities in either direction.
Do this for both subsolution and supersolution tests and combine the conjunctions.
No openness, coefficient continuity, or continuity of u enters this argument.
This proves the arbitrary-input project lemma and justifies its ruled rows.

The source's standing conditions must still be distinguished from that lemma.
Tran's Definition E.1 is stated for continuous u and continuous F,B on a bounded
smooth open domain. The project predicates themselves encode the tests, not
those conditions. This difference is expressly documented in the linked
vault/PDEBase/HamiltonJacobi/Boundary-Viscosity-Solution.md, and the scalar
note refers to it. The audited note expressly allows arbitrary U,F,B,u and
identifies the two named project predicates. Thus the transport theorem neither
loses a source hypothesis needed for its proof nor asserts that testing alone
implies continuity. Applying it to Tran's notion requires his standing conditions;
these too transport across the same isometry. It does not transport the separate
state-constraint predicate, as the note correctly says.

A useful stress test is U=(0,1), F=B=0 and a discontinuous step function u.
Both project predicates hold, since all tested inequalities are 0≤0 or 0≥0,
while u is outside Tran's continuous solution class. This demonstrates why one
must not read these predicates as supplying continuity. It does not contradict
the equivalence being audited: both sides still agree. The explicit project-lemma
scope and linked definition's stated conventions are essential to this PASS.

### Definition checks, vacuity and strength

Body: PASS for the boundary-test predicates. Upper tests use F≤0 and min(F,B)≤0;
lower tests use F≥0 and max(F,B)≥0. Solution is their conjunction. Neither
boundary condition is erroneously imposed classically, and no state-constraint
test is substituted.
Carrier/type: PASS for the coordinate equivalence. Arbitrary subsets and
real-valued coefficient functions are meaningful inputs to both predicates;
the source setting is a special case. On nonopen sets both interior-membership
and frontier-membership implications can apply, identically on both sides.
Representative independence: PASS. The coordinate map is a bijection, with
no quotient representatives or choice of orientation. On the source's smooth
domain, different global C¹ extensions agreeing on the closure also have the
same derivative there: equality on the open interior fixes derivatives, and
continuity extends this to its boundary. Only u on the closure, F at interior
and boundary test points, and B on the boundary are used.
Characterization: PASS for the two test notions, and for Definition E.1 under
its standing conditions. Global C¹ tests restrict to the source C¹ closure
tests; on a bounded smooth domain the latter have C¹ extensions, so no tests
are lost. Strict global extrema follow the printed source wording. The audit
does not certify testing as a characterization of continuous solutions for
arbitrary discontinuous input functions; the stress test above rules that out.
Arbitrary choice: PASS. The transport and predicates use no Classical.choose,
no fallback-valued integral or supremum, and no unspecified witness. Gradients
and derivatives are taken only of C¹ tests, so the fderiv/deriv zero fallback
cannot enter.

The predicates are satisfiable without an empty-domain trick: U=(0,1),u=0,
F=B=0 works. They are not tautologies: with the same U,u and F=B=1, the
C¹ test φ(t)=(t−1/2)² touches from above strictly at 1/2 and violates the
interior inequality 1≤0. The transported test fails identically. The empty set
also gives true predicates on both sides, which is a legitimate boundary case
for an equivalence and not its only content. Singleton or nonopen sets do not
break the bijective transport either.

There are no constants or existence witnesses in the conclusion whose dependency
could be weakened; the embedding is fixed. The result proves exactly the full
coordinate equivalence advertised. Its hypotheses and conclusion are readable,
and all spaces are explicit real finite-dimensional spaces. None of the compact-
support, L∞ duality, vector-target completeness, or L¹ weak-compactness traps
is involved.

### Mechanical check and scope

`mfg.py coherence`, without `--write`, printed no warnings, including no
argument-free Prop warning. It exited 1 with 1,337 problems over 1,411 notes:
generated book fragments (including this note's) do not match the notes and
the ledger is out of date. No generated file was changed. The actual predicate
bodies were also inspected directly. Bibliography key
tranHamiltonJacobiEquationsTheory2021 is present at bibliography/mfgv10_nn.bib:16365;
the cited author's LaTeX was read in literature/books/Tran2021/. No source
misprint is needed. No other system's comparison was opened, and this audit
makes no claim of a new build or kernel replay.

Form validation: `mfg.py audit-form` accepted this comparison, including its verdict
and binder table. Only the four requested comparison files were written.
