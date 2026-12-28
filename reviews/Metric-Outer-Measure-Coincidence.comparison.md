# Fidelity comparison: Metric-Outer-Measure-Coincidence

Auditor: codex (OpenAI), 2026-12-04. Independent source-first audit.

## Source premises and quantifiers (written before opening the note or Lean)

Source: Friedman, Foundations of Modern Analysis (Dover, 1982), Theorem 1.9.2,
printed pp. 21-22 (PDF pages 14-15), together with the standing construction on
p. 20 and Section 1.4 on p. 11. Citekey:
`friedmanFoundationsModernAnalysis1982`, verified in `bibliography/proposed.bib`.
The main checkout's `literature/books/foundations/Friedman1982.pdf` was visually
read; SHA-256 is `1a205ffba93cfc75bcfae4bdc3878e220d2f33454dbd31c6bca6b75ff6d41e00`,
matching the registry.

Let X be an arbitrary metric space. Let K be a sequential covering class of
subsets of X: the empty set belongs to K and every subset of X admits a countable
cover by members of K. Let lambda be an extended nonnegative real-valued function
on K with lambda(empty)=0. For each positive integer n, let
K_n={A in K : diam(A)<=1/n}, with diam(empty)=0. Each K_n is assumed to be a
sequential covering class. The unrestricted outer measure mu* is the infimum of
sum lambda(E_j) over countable K-covers; mu_n* uses K_n-covers, and
mu_0*(A)=lim_n mu_n*(A).

Additional hypothesis: for every A in K, every real epsilon>0 and every positive
integer n, there exists a sequence E_j in K_n covering A with
sum_j lambda(E_j)<=lambda(A)+epsilon. The cover may depend on A, epsilon and n.
Conclusion: mu*=mu_0* on every subset of X, including empty sets and sets of
infinite outer measure. No boundedness, finiteness, measurability, separability,
or regularity of X or lambda is assumed. The conclusion has no chosen constant
or witness. The proof refines an almost optimal cover, distributing its error
geometrically, and then takes epsilon to zero.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level `u_1` | typing | Carrier universe only. |
| `{X : Type u_1}` | source | The ambient space. |
| `[EMetricSpace X]` | ruled | plan.md section 14, general measure-theory setting; the valid extended-metric Lean generalization is justified by the proof sketch below. The prose Statement still calls X a metric space. |
| `𝒦 : Set (Set X)` | source | The covering class. The source's additional conditions on it are missing, not implicit in this binder. |
| `lam : Set X → ℝ≥0∞`, values on `𝒦` | source | Extended nonnegative costs lambda. |
| `lam` values outside `𝒦` | typing | Total-function encoding; the membership-indexed infimum discards these values. |
| Refinement hypothesis `h` | source | Almost cost-preserving covers at every positive integer scale. |
| `A : Set X` inside `h` | source | Every class set to refine. |
| Membership premise `A ∈ 𝒦` | source | Restricts the refinement requirement to class members. |
| `ε : ℝ≥0∞` inside `h` | ruled | plan.md section 14; positive infinite epsilon adds no restriction, since any cover for epsilon=1 also works for infinity. Finite positive values are the source's real epsilons. |
| Premise `0 < ε` | source | Positive approximation error. |
| `n : ℕ` | source | Scale index. |
| Premise `0 < n` | source | Positive integers only, avoiding the n=0 scale. |
| Witness `E : ℕ → Set X` in `h` | source | A countable refining cover depending on A, epsilon and n. |
| `k : ℕ` in the class-membership clause | source | Every covering set. |
| Clause `E k ∈ 𝒦` for all k | source | Refinement stays inside the class. |
| `k : ℕ` in the diameter clause | source | Every covering set must be small. |
| Clause `Metric.ediam (E k) ≤ (n : ℝ≥0∞)⁻¹` for all k | source | Diameter at most 1/n. |
| `k : ℕ` in the covering union | source | Countable covering index. |
| Clause `A ⊆ ⋃ k, E k` | source | Coverage, with no disjointness requirement. |
| `k : ℕ` in the cost sum | source | Countable nonnegative cost sum. |
| Clause `∑' k, lam (E k) ≤ lam A + ε` | source | Almost cost preservation. |
| Dummy `A : Set X` in each conclusion set function | source | The cost function is defined on subsets of X. |
| Proof index `_ : A ∈ 𝒦` in each conclusion infimum | typing | Encodes lam(A) on the class and infinity outside it. |
| Equality of the two constructed outer measures | source | Intended coincidence conclusion; the identification of these constructions with the note's displayed formula fails below. |

There are no project-defined structure fields in this statement. `EMetricSpace`
is upstream metric structure with possibly infinite distances; it supplies no
covering assumption. In particular, none of the missing empty-set assumptions
is hidden in a bundle. The failure is a definition mismatch, not an excess
hypothesis, so there is no `excess` row to manufacture.

## Source against note

The citation is correct: the printed source explicitly assumes empty-set
membership and zero empty-set cost, as well as sequential covering at every
scale. The note explicitly drops all three, then displays the original formula
over infinite sequences in the original class, asserting that it defines an
outer measure. The Fidelity discussion tries to justify this by saying
`boundedBy` gives the empty set cost zero. That changes the displayed
construction; it is not a reason the original formula already has this property.
The source avoids this issue precisely through its standing assumptions.

The extended-metric generalization of the Lean equality is mathematically valid
and within section 14's setting policy. However, the Statement describes an
ordinary metric space and only Fidelity mentions the broader formal setting.
This is a secondary prose/formal scope difference; the concrete failure below
already occurs in a one-point ordinary metric space.

## Counterexample to the claimed definition correspondence

Take X={a} with its usual one-point metric. Let `𝒦={{a}}` and set
lambda({a})=infinity (extend lam by infinity everywhere if desired).
For every A in `𝒦`, every positive epsilon and every positive integer n, take
E_k={a} for all k. All E_k lie in `𝒦`, have diameter zero, cover A, and have
sum lambda(E_k)=infinity<=infinity+epsilon. Thus the note's and Lean's refinement
hypothesis is satisfied nonvacuously, at every scale.

For A=empty, every sequence allowed by the note's displayed infimum is the
constant sequence {a}, and its total cost is infinity. Hence the displayed
mu*(empty)=infinity. The same holds for each displayed mu_n*. These are not
outer measures, since an outer measure must vanish at the empty set.
On the other hand, Lean's `OuterMeasure.boundedBy m empty=0`, and its
`OuterMeasure.mkMetric' m empty=0`, as they are actual outer measures. Thus the
claimed identification of the note's mu* with `boundedBy m` is false. Even the
simpler case `𝒦=empty` exposes the discrepancy, but the one-point example above
does not rely on a vacuous refinement hypothesis.

This is a counterexample to the note's asserted definition correspondence and
outer-measure characterization, not a refutation of the Lean equality. The two
raw formulas in this example both take infinity at the empty set, so their
numerical equality does not fix the erroneous assertion that they are the
formal outer measures.

## Note against Lean and definition checks

The challenge and production target have identical signatures. The formal
hypothesis has the intended order: for each class member, error, and positive
scale, there is a cover; it does not ask for one cover simultaneously at all
scales. Natural indices starting at zero reindex the source's countable covers.
The positive-integer condition ensures the reciprocal is finite and nonzero.
Extended-real epsilon=infinity is redundant, as explained in the binder table.

Upstream definitions inspected:

- `Mathlib/MeasureTheory/OuterMeasure/OfFunction.lean:242` defines `boundedBy m`
  as `ofFunction (fun s => ⨆ _ : s.Nonempty, m s) ...`.
  `boundedBy_apply` at line 261 explicitly sums these modified costs. Empty
  covering terms cost zero whether or not they belong to the original class.
- `Mathlib/MeasureTheory/Measure/Hausdorff.lean:248` defines `mkMetric'.pre` by
  applying `boundedBy` to the diameter-restricted cost. Line 254 defines
  `mkMetric'` as the supremum over positive extended radii. The same empty-set
  modification therefore occurs at every scale.
- `Mathlib/Topology/EMetricSpace/Diam.lean:30` defines `ediam` as the supremum of
  pairwise extended distances. It is zero on empty sets and infinity on
  unbounded sets, so this is not the real-valued diameter with a misleading
  zero fallback on unbounded sets.

Separate definition findings: the class-cost encoding's body PASS (lam on
members, infinity elsewhere); its carrier/type PASS; independence of
representatives PASS; independence from arbitrary choice PASS. The claimed
characterization of the note's raw covering formula by `boundedBy` FAILS, by the
counterexample. `boundedBy` itself is well-defined and is the largest outer
measure below m, but this is a different construction at the empty set without
the book's conditions. The supremum/limit interpretation of `mkMetric'` for
these normalized outer measures PASSes: the positive reciprocal-natural scales
are cofinal as radii tend to zero. That does not repair the preceding mismatch.
No `Classical.choose`, representative dependence, or unproved proposition is
concealed in any of these definition bodies.

## Independent proof sketch for the actual Lean generalization

Let m(A)=lam(A) on the class and infinity elsewhere, and normalize the cost of
empty sets to zero as `boundedBy` does. For any radius r>0 choose a positive
integer n with 1/n<=r. For a finite-cost nonempty set, the class-refinement
hypothesis provides an r-small cover with arbitrarily small excess cost. Empty
sets instead admit the all-empty zero-cost cover under the normalized cost.
Given a cover of a target set with finite total normalized cost, refine each
nonempty member with errors summing to at most eta. Flatten the countable family
of covers to bound the r-restricted outer measure by the original total plus
eta. Take infima and let eta decrease to zero. Infinite total cost imposes no
further inequality. The reverse inequality follows because restricting diameter
reduces the available covers. Taking the supremum over radii proves the Lean
equality. This argument needs neither finite distances nor sequential
coverability of all sets, and covers infinity-valued costs correctly.

There is no conclusion constant or existential witness. The assumed covers
may depend on A, epsilon and n; the proof's auxiliary cover may also depend on
the target set, radius and error. All such choices disappear from the equality.
Thus the failure concerns what the formal construction characterizes, not the
validity of this generalized proof.

## Vacuity, readability, weak targets, and known traps

The one-point counterexample supplies satisfiable nonvacuous hypotheses. Valid
ordinary examples also include X a singleton, all subsets allowed, and zero
costs. The note's claim that zero cost on all sets satisfies the hypothesis
"trivially" requires care on a general space: an uncountable discrete metric
space cannot be covered by countably many sets of diameter <=1/2. It is the
existence of small covers, not their costs alone, that matters.

No integral or derivative occurs. The extended nonnegative sums do not have a
nonsummability-to-zero fallback: divergent nonnegative sums have value infinity.
The issue is the explicit empty-set cost normalization, which the prose formula
does not implement. The theorem genuinely proves equality of outer measures;
it is not a weak auxiliary bound presented as the coincidence theorem. Its
hypotheses are readable and have no disguised regularity assumption. The
compact-support, scalar-duality, vector-target and L1 weak-compactness traps do
not otherwise occur here.

A repair could retain empty-set membership with lambda(empty)=0, or change the
Statement to define the normalized construction (equivalently, freely adjoin a
zero-cost empty set to the class). Any retained generalization must be described
consistently in the note and challenge documentation. No such repair was made
in this audit.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` was attempted without `--write`, but aborted
before emitting statement warnings because opening the shared
`~/WorkLocal/lean4mfg/memory.lock` is forbidden by the sandbox.
A successful mechanical coherence check is therefore not claimed. Direct
inspection of the target and upstream definition bodies, together with the
warning rule in `tools/coherence.py`, finds no project-defined nullary Prop or
project-defined bundle in the statement closure. There is no assumed theorem
hidden behind a local predicate. No other auditor's comparison was read before this comparison was written, and
no build, audit-record command, or writing git command was run.

The final form check detected an overwritten source-first prefix containing another comparison.
The auditor restored the original premises recorded earlier in this session and retained
only this independently written comparison; the verdict was unchanged by that inspection.

Verdict: FAIL

The source's empty-set assumptions were dropped while retaining a covering
formula that need not define an outer measure. Under the stated, satisfiable
refinement premise that formula can give the empty set value infinity, whereas
Lean's actual construction gives zero. The Lean equality may be valid, but the
note and its definition correspondence are not faithful as written.
