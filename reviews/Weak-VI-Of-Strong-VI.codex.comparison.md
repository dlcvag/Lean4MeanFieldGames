# Fidelity comparison: Weak-VI-Of-Strong-VI

Auditor: codex. Date: 2026-12-04.

Independent premises reconstructed before reading the note body or Lean:
metadata declares no printed source and labels this a project lemma. Let H be
a real inner product space, K any subset, and A:H->H monotone on K, meaning
<A(v)-A(u),v-u> >= 0 for all u,v in K. For every u in K satisfying
<A(u),v-u> >= 0 for every v in K, conclude <A(v),v-u> >= 0 for every v in K.
No completeness, closedness, convexity, continuity, boundedness, or coercivity
is needed. The independent proof is addition of the monotonicity inequality
and the strong inequality. No existential constant or limiting argument occurs.

The preliminary independent reconstruction used inner products to write the
pairing. After reading the note, its actual setting is a real normed space and
continuous dual. The same independent argument needs only evaluation and
subtraction of linear functionals, so it proves this generality without a
Hilbert identification. This is allowed functional-analytic generality under
section 14 and serves the stated use in Minty's formulation.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| universe u_1 | typing | Universe level has no mathematical restriction. |
| X : Type u_1 | ruled (plan.md, section 7, project lemmas; section 14) | Arbitrary real normed space for the elementary dual-pairing argument. |
| NormedAddCommGroup X | typing | Normed vector space infrastructure. |
| NormedSpace R X | ruled (plan.md, section 14) | Real scalars and continuous real dual. |
| K : Set X | ruled (plan.md, section 7, project lemmas) | Arbitrary constraint set. |
| A : X -> StrongDual R X | ruled (plan.md, section 7, project lemmas; section 14) | Operator with continuous linear functional values; no continuity of A assumed. |
| hA : IsMonotoneOperator K A | ruled (plan.md, section 7, project lemmas) | The monotonicity premise. |
| v1 : X inside IsMonotoneOperator | ruled (plan.md, section 7, project lemmas) | First universally quantified point. |
| v1 in K inside IsMonotoneOperator | ruled (plan.md, section 7, project lemmas) | Restricts monotonicity to K. |
| v2 : X inside IsMonotoneOperator | ruled (plan.md, section 7, project lemmas) | Second universally quantified point. |
| v2 in K inside IsMonotoneOperator | ruled (plan.md, section 7, project lemmas) | Restricts monotonicity to K. |
| 0 <= (A v1 - A v2)(v1-v2) | ruled (plan.md, section 7, project lemmas) | Exact inequality imposed by hA, with matching signs. |
| u : X | ruled (plan.md, section 7, project lemmas) | Candidate strong solution. |
| hu : u in K | ruled (plan.md, section 7, project lemmas) | Needed to apply monotonicity at u. |
| hstrong : for every v in K, 0 <= (A u)(v-u) | ruled (plan.md, section 7, project lemmas) | Strong variational inequality. |
| v : X inside hstrong | ruled (plan.md, section 7, project lemmas) | Every strong test point. |
| v in K inside hstrong | ruled (plan.md, section 7, project lemmas) | Admissibility of each test. |
| v : X in the conclusion | ruled (plan.md, section 7, project lemmas) | Every weak test point. |
| hv : v in K in the conclusion | ruled (plan.md, section 7, project lemmas) | Admissibility of weak tests. |

Source against note: no printed source is claimed, sources is empty, the
Fidelity section explicitly identifies a project lemma, and its tag is present.
The independent proof required by section 7 is as follows: for v in K,
monotonicity at (v,u) gives (A v)(v-u)-(A u)(v-u)>=0. Add the nonnegative
strong pairing to obtain (A v)(v-u)>=0. No norm estimate, inner product,
completeness, convexity or hemicontinuity enters this proof.

Note against Lean: `lean/AnalysisBase/Monotone/VanishingRegularization.lean:51`
and `Challenges/AnalysisBase/Monotone/VanishingRegularization.lean:20` have the
same statement (the implementation's X and instances come from its enclosing
variable block). The result is weak VI, not a convergence theorem. K need not
be closed or convex. The operator outside K does not enter any quantification.
The definition `IsMonotoneOperator` in `Spec/Monotone/Basic.lean:32` expands to
exactly the pairwise inequality in the table; it has parameters and is not a
nullary Prop concealing an unproved theorem. There are no other project bundles.

Definition checks: body, carrier, characterization and choice independence
all pass. The strong dual is the space of continuous linear functionals, not
an assumed representation by L1 functions. There is no quotient representative
issue in this statement. No derivatives, division or integrals occur. In
particular it makes no false assertion about the dual of L-infinity.

Vacuity: take X=R, K=R, A=0 and u=0; or A(x)(h)=x*h and u=0, where monotonicity
is (v-u)^2>=0 and the weak inequality is v^2>=0. These give both zero and
nonzero operators. Membership hu rules out an empty K in any realized input.
There are no existential constants or witnesses in the conclusion. Readability
is ordinary dual-pairing notation. No vector-target or weak-L1 subsequence trap
is implicated; the later limit theorem is not smuggled into this elementary one.

Mechanical check: `mfg.py coherence` emitted no target-specific/nullary-Prop
warning; its stale-book failure and five other-paper task warnings are unrelated.
No other comparison was read and no build or audit record was written.

Verdict: PASS
The elementary project lemma has the required provenance, its direct dual-pairing
proof establishes the stated generality, and note, definition and challenge agree.
