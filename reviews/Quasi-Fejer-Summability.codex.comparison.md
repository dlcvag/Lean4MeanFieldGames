# Fidelity comparison: Quasi-Fejer-Summability

## Premises first: source reconstruction before Lean

Both notes declare `sources: []` and carry `project-lemma`. No printed source,
source quantifiers, or source standing conventions can therefore be reconstructed
or citation-checked in `literature/`. A text search there for quasi-Fejer found no
matching source. This is not evidence of a printed theorem. The applicable basis
is the project-lemma ruling in plan.md section 7, requiring an independent proof
sketch. No other comparison has been consulted.

Before opening either Lean file or challenge, the mathematical claim to test is:
universally quantify five real sequences E, a, b, lambda, e on the natural numbers;
assume E, a, b are pointwise nonnegative, lambda pointwise positive, the recurrence
E(n+1)+a(n)+lambda(n)b(n) <= E(n)+e(n) at every natural n, and absolute summability
of e. The base conclusions are convergence of E to some real limit and summability
of a and lambda*b. Under the additional divergence of the positive-weight sum,
b is below every positive threshold at arbitrarily large indices; consequently
its liminf is zero. There is no uniform rate, fixed limit, or source-imposed
constant. These premises come from the project claim, not from an invented source.

Verdict: PASS

The statement is a true, explicitly identified project lemma under plan.md
section 7, with matching note and challenge and no excess hypotheses.

## Binder and hypothesis classification

All mathematical inputs below are authorized project-lemma premises under the
explicit ruling in plan.md section 7, "Restricted statements and project lemmas".
They are not attributed to an absent printed source. The independent proof below
justifies that ruling. There are no project-defined bundles or structure fields.

| Binder or hypothesis | Classification |
| --- | --- |
| `E : ℕ → ℝ`, energy sequence | ruled (plan.md section 7, project-lemma ruling) |
| `a : ℕ → ℝ`, dissipation sequence | ruled (plan.md section 7, project-lemma ruling) |
| `b : ℕ → ℝ`, weighted dissipation sequence | ruled (plan.md section 7, project-lemma ruling) |
| `e : ℕ → ℝ`, signed error sequence | ruled (plan.md section 7, project-lemma ruling) |
| `lam : ℕ → ℝ`, weight sequence | ruled (plan.md section 7, project-lemma ruling) |
| `hE : ∀ n, 0 ≤ E n` | ruled (plan.md section 7, project-lemma ruling) |
| `ha : ∀ n, 0 ≤ a n` | ruled (plan.md section 7, project-lemma ruling) |
| `hb : ∀ n, 0 ≤ b n` | ruled (plan.md section 7, project-lemma ruling) |
| `hlam : ∀ n, 0 < lam n` | ruled (plan.md section 7, project-lemma ruling) |
| `h : ∀ n, E (n+1) + a n + lam n * b n ≤ E n + e n` | ruled (plan.md section 7, project-lemma ruling) |
| `hsum : Summable e` | ruled (plan.md section 7, project-lemma ruling) |
| Natural index `n` in each pointwise hypothesis and product sequence | typing |
| Existential real limit `L` in the convergence conclusion | ruled (plan.md section 7, project-lemma ruling) |
| Conditional premise `¬ Summable lam` in the last conjunct | ruled (plan.md section 7, project-lemma ruling) |
| Universal real threshold `δ` and premise `0 < δ` | ruled (plan.md section 7, project-lemma ruling) |
| Frequently quantified natural witness `n` in `b n < δ` | ruled (plan.md section 7, project-lemma ruling) |

## Source against note; note against Lean

The note's Fidelity section explicitly disclaims a printed source and identifies
this as a project lemma; `sources: []` supplies no citation to verify in
`literature/`. The private adaptation provenance is not an accessible printed
source and is not used as evidence of correctness. The project-lemma ruling
therefore applies, with the proof below rather than an invented citation.

The implementation target at
`lean/AnalysisBase/FunctionalAnalysis/QuasiFejer.lean:30` and challenge at
`Challenges/AnalysisBase/FunctionalAnalysis/QuasiFejer.lean:18` have identical
binders and conclusions. The challenge imports Mathlib alone. The natural index
starts at zero; all signs are pointwise and the recurrence holds for every index.
The note states all four conjuncts, placing weight divergence only on the last.
Lean does the same. Strict positivity of delta and strict inequality b(n)<delta
are preserved; frequency is infinitude on naturals, not eventual smallness.
The target does not assert convergence of b or summability of unweighted b.

## Independent proof and witness dependencies

Put S(N) = sum over i < N of e(i), and d(n) = a(n) + lam(n)b(n).
Absolute summability gives S(N) convergent, hence |S(N)| ≤ B for some finite B.
The recurrence gives E(N+1)-S(N+1) ≤ E(N)-S(N)-d(N).
Since d ≥ 0 and E ≥ 0, E-S is decreasing and bounded below by -B.
It therefore converges, and adding the convergent S proves E converges.
Telescoping gives sum over n < N of d(n) ≤ E(0)-E(N)+S(N) ≤ E(0)+B.
The nonnegative partial sums are bounded, so d is summable; comparison gives
summability of a and lam*b separately.

If b(n) ≥ delta > 0 eventually, then delta*lam(n) ≤ lam(n)b(n) on that tail.
Comparison and division by the strictly positive delta imply summability of lam
on the tail, and adding the finitely many omitted terms gives Summable lam,
a contradiction. Thus for each delta > 0 and each N there is n ≥ N with
b(n) < delta. No uniform bound on that n is claimed.

The limit L depends on E (uniquely), and its construction can use all supplied
data. Auxiliary B depends on e. Threshold witnesses depend on delta, N and the
sequences; no prescribed rate or uniform constant is claimed. These dependencies
match the note. All sums here are of real numbers; no extended-infinity arithmetic
or sign-changing comparison has been used.

## Definitions, nonvacuity, and known traps

`Summable` is unconditional summability over finite subsets, not merely convergence
of ordered partial sums. For real sequences it is equivalent to absolute
summability: see `summable_norm_iff` in
`.lake/packages/mathlib/Mathlib/Analysis/Normed/Module/FiniteDimension.lean:605`,
with the real norm equal to absolute value. Thus the note correctly writes
sum |e(n)| < infinity. Positivity of lam makes its nonsummability equivalent to
divergence of its nonnegative partial sums to positive infinity. `atTop` on
naturals is a nontrivial filter, and frequency means arbitrarily large indices.

Take E=a=b=e=0 and lam=1 at every index. Every hypothesis holds, including
nonsummability of lam, and the conclusions hold with L=0. This is a mathematical
witness; no extra Lean file was created. Signed errors also occur nonvacuously:
take E(0)=1, E(n)=0 for n≥1, e(0)=-1, e(n)=0 for n≥1, a=b=0, lam=1.
The recurrence is equality and e is absolutely summable.

There are no derivatives, integrals, quotient representatives, project-defined
predicates, arbitrary chosen witnesses in definitions, or unguarded divisions
in the target. The proof's inverse of delta is guarded by delta > 0. No function
space, scalar duality, vector-valued assumption, compact-support convention or
weak compactness inference occurs. In particular no L1 boundedness is promoted
to weak sequential compactness. The statements use readable scalar sequences
and their full advertised conclusions, not a weak surrogate.

## Mechanical checks and scope

`mfg.py coherence` printed no disguised-theorem warnings, and no argument-free
Prop assumption occurs in these statements. It did report five generated-record
problems: the book pages for both notes do not match their notes, both built book
editions are stale, and docs/ledger.csv is stale. These concern generated artifacts,
not mathematical hypotheses; they were left unchanged as requested. It also
reported an aggregate 376 upstream declarations without notes, without attributing
that informational count to either target.

This is a fidelity review of source text, the current note, the Lean target and
its proof; it does not claim a fresh compilation or kernel replay. No other
system's comparison was read, and no audit/approval record was written.

Form validation: `mfg.py audit-form` was run on both requested comparisons and passed.
