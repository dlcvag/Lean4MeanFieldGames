# Fidelity comparison: eventual equality on a test set

## Source premises, recorded before reading the note or Lean

The citation metadata identifies this as a project lemma without a printed source.
Its motivating passage is `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex:1963`
through line 1986, checked in the repository's literature collection. The paper fixes
finite exponents beta > 0 and alpha > 1, with b = beta + 1 and
g = alpha (beta + 1) / beta, a periodic domain, H satisfying monotonicity,
regularity H1 and weak growth, and V in L^(b'). A sequence epsilon_k > 0
tends to zero; regularized solutions w_k have a weakly convergent subsequence
in L^b times W^(1,g), with limit w and nonnegative density. For each fixed
bounded test z = (mu,v), with mu bounded away from zero and v in W^(1,infinity),
the regularized Hamiltonian and momentum derivative agree eventually with
the original ones. The threshold depends on z, not uniformly on all tests.
The regularized VI holds for every admissible test and every index. Passing
to the limit against the fixed dual functional, and discarding the vanishing
epsilon_k regularizer pairing, gives the weak VI at w for each such test.
This is the source's application, not a printed abstract theorem. The abstract
project lemma must therefore receive an independent proof sketch under
plan.md section 7's project-lemma ruling.

## Verdict and comparison

Verdict: PASS

The note explicitly labels itself `project-lemma`, disclaims a printed
abstract source, and accurately extracts the eventual-equality step. Its
Statement agrees with `lean/AnalysisBase/Monotone/EventuallyConstantRegularization.lean:38`.
In particular, it does not assert eventual equality uniformly over tests,
does not conclude equality or a strong VI, and does not assume D is contained
in K. For each v in D the conclusion is conditional on a dual element L and
eventual equality to that L. If there is no such L at one test, it makes no
claim at that test, just as the Statement says. This is useful in the cited
application, where the source separately supplies such an L for every test.

## Binder and hypothesis table

For this unpublished project lemma, `ruled` refers to the project-lemma
permission in plan.md section 7; section 14 also permits this normed-space
setting. The independent proof below justifies the generalization. Nested
quantifiers in hypotheses and conclusions are included explicitly.

| Binder or hypothesis | Classification |
| --- | --- |
| `X : Type*`, the carrier of the real normed space | ruled (plan.md section 7, project lemma; section 14, functional analysis) |
| `[NormedAddCommGroup X]` | typing |
| `[NormedSpace ℝ X]` | ruled (plan.md section 14, functional analysis) |
| `K : Set X` | ruled (plan.md section 7, project lemma) |
| `D : Set X`, a separate test set | ruled (plan.md section 7, project lemma) |
| `hK : Convex ℝ K` | ruled (plan.md section 7, project lemma) |
| `hK_closed : IsClosed K` | ruled (plan.md section 7, project lemma) |
| `A : ℕ → X → StrongDual ℝ X` | ruled (plan.md section 7, project lemma) |
| `B : X → StrongDual ℝ X` | ruled (plan.md section 7, project lemma) |
| `ε : ℕ → ℝ` | source |
| `hε : ε → 0` along `atTop` | source |
| `u : ℕ → X` | source |
| `hu : ∀ n, u n ∈ K` | source |
| `n : ℕ` quantified in `hu` | source |
| `u₀ : X` | source |
| `hweak`, convergence against every continuous linear functional | source |
| `f : StrongDual ℝ X` quantified in `hweak` | standing |
| `hvi`, nonnegative regularized weak pairing for all indices and tests | source |
| `n : ℕ` quantified in `hvi` | source |
| `v : X` quantified in `hvi` | ruled (plan.md section 7, project lemma) |
| `v ∈ D` premise in `hvi` | ruled (plan.md section 7, project lemma) |
| Conclusion `v : X` | ruled (plan.md section 7, project lemma) |
| Conclusion premise `v ∈ D` | ruled (plan.md section 7, project lemma) |
| Conclusion `L : StrongDual ℝ X` | ruled (plan.md section 7, project lemma) |
| Conclusion premise `∀ᶠ n in atTop, A n v = L` | source |
| Eventual index `n : ℕ` | source |

There is no project-defined hypothesis bundle in this signature. `StrongDual`
is the ordinary continuous linear dual, not an identification with L1.

## Independent proof, dependencies and nonvacuity

A norm-closed convex subset of a real normed space is weakly closed, by
Hahn–Banach separation, so the given weak limit belongs to K. This needs
neither completeness nor reflexivity: a weakly convergent sequence is
already supplied. At fixed v,L let a_n = L(v-u_n) and b_n = B(v)(v-u_n).
Weak convergence gives a_n -> L(v-u₀) and b_n -> B(v)(v-u₀). Thus
a_n + epsilon_n b_n -> L(v-u₀). Eventual equality and the assumed VI make
these numbers eventually nonnegative, so their limit is nonnegative.
No continuity of A or B as maps in v is needed; only their values must be
continuous linear functionals. No sign restriction on epsilon is needed.
This proves the full generalized statement and matches the Lean proof.

There are no existential constants or selected witnesses in the conclusion.
L is universally quantified after v; the eventual threshold may depend on
both. Membership of the weak limit does not depend on D or eventual equality.
The proof's use of the earlier result with the empty test set is legitimate
for that membership conclusion, not a way of making the claimed test
inequality vacuous. A concrete nonempty-test witness is X = R, K = D = R,
A_n = B = 0, u_n = u₀ = 0, epsilon_n = 1/(n+1), L = 0. Every premise and
the conclusion hold. K cannot be empty under `hu`; D may be empty, in which
case only the independently meaningful membership conclusion remains.

## Junk values, readability and known traps

No integrals, derivatives, divisions or arbitrary `choose` values enter the
statement. The dual evaluations are ordinary real numbers. Real normed
spaces are a readable and useful abstraction of the paper's product space.
There is no compact-support density issue, no claim that (L-infinity)* is
L1, no missing vector-target completeness assumption, and no extraction of
a weak subsequence from mere L1 boundedness. This is explicitly an auxiliary
limit lemma, not a replacement for the paper's weak existence theorem.

## Mechanical check

`mfg.py coherence` emitted no argument-free-Prop warning for this statement.
Its note-specific diagnostic was `task FGU-WG-LIMIT points to note` followed
by an empty note identifier. The run also reported a stale global ledger,
an unrelated open-task warning for FGU-Theorem-Weak-Growth, and an aggregate
448 unnoted upstream declarations. The task/ledger diagnostics do not change
this statement's mathematical meaning; no records were changed to fix them.
The Lean source and its immediate weak-closure proof were read, but no build,
audit record or approval was run. `mfg.py audit-form` checks this comparison's
format separately from the fidelity verdict.

