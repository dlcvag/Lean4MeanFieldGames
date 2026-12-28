# Fidelity comparison: Metric-Outer-Measure-Coincidence

Auditor: codex (OpenAI), 2026-12-05.

## Source premises

Source premises reconstructed by viewing literature/books/foundations/Friedman1982.pdf,
PDF page 14, printed pp.20–21, §1.9, Theorems 1.9.1–1.9.2:
X is a metric space; K is a sequential covering class containing the empty
set; λ is nonnegative extended-real-valued with λ(empty)=0. For every
positive integer n the subclass K_n of sets of diameter ≤1/n is itself a
sequential covering class. For every A in K, every ε>0 and every positive
integer n there exists a sequence E_k in K_n covering A with
Σ λ(E_k) ≤ λ(A)+ε. The conclusion is equality on every subset of X between
the unrestricted covering outer measure and the limit of the restricted
covering outer measures as n tends to infinity. The cover may depend on
A,ε,n; no uniform choice of cover or finite cost is required.

Reading-order disclosure: a citation-locating extraction of the Fidelity section also displayed the generated Lean signature before this source reconstruction was written. I have independently checked the source above; this was a procedural deviation from the requested premises-first order. No challenge or production Lean file had been opened then.

## Binder inventory

| Binder or hypothesis | Classification |
|---|---|
| Universe level | typing |
| X : Type | source |
| EMetricSpace X | ruled (plan.md section 14, general measure setting; extended-distance proof below) |
| K : Set (Set X), without a covering-class assumption | ruled (plan.md section 14, general measure setting; proof below) |
| lam : Set X → ENNReal | source |
| Values of lam outside K | typing |
| h : small-diameter covering refinement hypothesis | source |
| A : Set X within h | source |
| A ∈ K | source |
| ε : ENNReal, including ∞ | ruled (plan.md section 14, harmless extended-error parameter; proof below) |
| 0 < ε | source |
| n : ℕ | source |
| 0 < n | source |
| E : ℕ → Set X, existential cover within h | source |
| k : ℕ in class membership | source |
| E k ∈ K | source |
| k : ℕ in diameter bound | source |
| ediam (E k) ≤ (n : ENNReal)⁻¹ | source |
| k : ℕ in covering union | source |
| A ⊆ union of E k | source |
| k : ℕ in the cost sum | source |
| Σ lam(E k) ≤ lam(A)+ε | source |
| A : Set X in each set-function lambda in the conclusion | typing |
| Proof of A ∈ K indexing each infimum | typing |

There are no project-defined bundles in the statement. The upstream
OuterMeasure carrier has a set-value function, zero value on the empty set,
monotonicity, and countable subadditivity. These are properties of the two
constructed conclusion objects, not additional assumptions on λ. Equality
of outer measures entails equality on every subset, as in the source.

## Source against note; note against Lean

The local scan confirms Theorem 1.9.2 and its standing assumptions. The
proposed bibliography entry `friedmanFoundationsModernAnalysis1982` identifies
this book. The note explicitly expands beyond metric spaces and sequential
covering classes, and explains the changed empty-set convention. Its
Statement uses that convention, so it is not claiming the raw source formula
for a class that omits empty sets. The named production theorem in
`lean/AnalysisBase/Lp/MetricOuterMeasureCoincidence.lean` and the target in
`Challenges/AnalysisBase/Lp/MetricOuterMeasureCoincidence.lean` have identical
binders, inequalities, and equality conclusion. No finite-measure or
finite-cost hypothesis was silently introduced.

Definition body: PASS. In Mathlib/MeasureTheory/OuterMeasure/OfFunction.lean,
`boundedBy_apply` gives an infimum over countable covers of the sum of
`sup (_ : (E k).Nonempty), m(E k)`. This assigns zero to empty sets, m to
nonempty sets. For `m A = inf (_ : A ∈ K), lam A`, m is λ on K and infinity
elsewhere. Infinite-cost inadmissible covers cannot decrease the infimum,
so this is precisely the note's displayed convention. In
Mathlib/MeasureTheory/Measure/Hausdorff.lean, `mkMetric'.pre` first restricts
to ediam ≤ r, and `mkMetric'` takes the supremum for r>0. The scales 1/n,
n≥1, are cofinal at zero, including in an extended metric space.
Carrier/type: PASS, both are outer measures on all subsets, not just Borel
measures. Representative independence: PASS, there are no quotient choices.
Characterization: PASS, the covering formulas and cofinal scales give exact
equalities with the note's objects. Choice: PASS, no chosen optimal cover
is built into a definition. Empty infima are ∞ in ENNReal, as the note says;
this is an explicitly meaningful value, not a real-infimum junk value.

## Independent proof of the permitted generalization

Fix any r>0 and choose a positive n with 1/n≤r. For any nonempty A∈K
of finite λ(A), the refinement assumption and outer-measure subadditivity
give pre(m,r)(A)≤λ(A)+ε for every finite ε>0. Hence pre(m,r)(A)≤λ(A).
For λ(A)=∞ or A outside K the inequality pre(m,r)(A)≤m(A) is automatic;
for A empty it follows from the outer-measure axiom. Therefore the maximal
outer measure bounded by m, namely boundedBy(m), dominates pre(m,r).
Take the supremum in r. Conversely, boundedBy(m) is bounded by every
small-set-restricted cost, hence boundedBy(m)≤pre(m,r) for every r>0.
This gives equality. No covering-class, λ(empty)=0, or finite-distance
assumption was used. This is the auditor's proof, justifying section 14's
measure-theoretic generalization. It is useful for the metric-outer-measure
construction that produces Borel measurability.

Allowing ε=∞ in h adds no requirement beyond ε=1: the latter supplies a
cover with the same diameter and the infinite-error cost bound is automatic.
The natural index starts at 0 rather than 1 without mathematical effect.
The condition n>0 prevents the reciprocal-of-zero endpoint. Covers depend
on A,ε,n and may have infinite cost if λ(A)=∞, exactly as allowed by the
source. The conclusion introduces no constant or selected witness.

Nonvacuity: on a singleton X, K the class of all subsets and λ=0 satisfies
h by taking E₀=A and all later E_k empty. More generally interval coverings
on R give the intended nontrivial use. K empty is allowed: both constructions
are zero on empty and infinity on every nonempty set, so equality is still
correct. No integral, derivative, scalar duality, support, or L1 compactness
trap appears. The full equality is proved, not merely one inequality.

Minor prose qualifications: the note's Fidelity bullet saying λ=0 on all
sets satisfies h "trivially" needs a countable small-set-cover property of
X. On an uncountable discrete space with distance 1, λ=0 on all sets does
not give a countable cover of X by sets of diameter ≤1/2. This does not
invalidate the Statement, which assumes h explicitly. Also, the challenge
and theorem docstrings identify boundedBy with (1.4.1) without repeating
the empty-set qualification; the note's Statement and Fidelity supply it.
These are explanatory qualifications, not counterexamples to the target.

Verdict: PASS
The mathematical Statement and Lean target agree, and the source-setting
generalization is valid with the note's explicit empty-set convention.

## Mechanical checks and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because
the built book and status editions are out of date. Its five task warnings
concern FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth,
GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters.
It also reports 423 upstream declarations without notes. None of these is a
warning for this statement; no argument-free Prop warning was printed for
its closure. The definitions inspected here hide no fixed proposition as
an assumption. No other system's comparison or seeded-test answer was read.
This is a statement audit, not a fresh compilation or kernel replay.
