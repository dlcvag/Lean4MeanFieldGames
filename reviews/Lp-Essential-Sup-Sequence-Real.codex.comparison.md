# Fidelity comparison: essential supremum sequence

## Premises recorded before opening Lean or the challenge

Both `sources: []` and the Fidelity section expressly identify project lemmas,
not a theorem printed in a book or paper. There is consequently no literature
citation or source standing convention to reconstruct. Under plan.md section 7,
“Restricted statements and project lemmas”, the independent mathematical contract
below is reconstructed from the prose, and must be justified independently.

For every finite measure space (X, μ), and every nonempty family F of real
functions, assume every member is μ-a.e. measurable. There exists a single
real-valued function B such that, for each g in F separately, g ≤ B almost
everywhere. No measurability of B, directedness of F, or common exceptional set
for all g is assumed. Seek a sequence of members whose finite running maxima
converge almost everywhere to a real a.e.-measurable upper bound f*. Each member
of F is dominated almost everywhere, with its own possible exceptional set.

For the second assertion quantify arbitrary sets U ⊆ S of real functions,
a nonempty U, a common real a.e. upper bound B for S, and a.e. measurability
of every member of S. Require max(u,s) ∈ U for every u ∈ U and s ∈ S.
For every sequence v in U which is pointwise nondecreasing, and every
real function w which is its almost-everywhere limit, require w ∈ U.
Seek one member of U which dominates each member of S almost everywhere.
No closure of S under maxima is assumed. These are all project-lemma premises,
not premises attributed to an unavailable printed source.

## Binder and hypothesis table

Here `ruled` refers to the explicit project-lemma permission, not to a purported
printed theorem. Shared binders are listed once with both occurrences indicated.
There is no project-defined structure or bundle in either target's statement.

| Binder or hypothesis | Classification |
| --- | --- |
| `X : Type*` (both targets) | typing |
| `[MeasurableSpace X]` (both): arbitrary measurable domain | ruled (plan.md section 7, project lemmas; section 14, measure theory) |
| `μ : Measure X` (both) | ruled (plan.md section 7, project lemmas) |
| `[IsFiniteMeasure μ]` (both): finite total mass | ruled (plan.md section 7, project lemmas) |
| `ℱ : Set (X → ℝ)` | ruled (plan.md section 7, project lemmas) |
| `hne : ℱ.Nonempty` | ruled (plan.md section 7, project lemmas) |
| `hm : ∀ f ∈ ℱ, AEMeasurable f μ` | ruled (plan.md section 7, project lemmas) |
| `hB : ∃ B, ∀ f ∈ ℱ, f ≤ B` a.e. | ruled (plan.md section 7, project lemmas) |
| `B : X → ℝ`, inside `hB` (both targets) | ruled (plan.md section 7, project lemmas) |
| `f : X → ℝ`, `f ∈ ℱ`, in `hm` and `hB` | ruled (plan.md section 7, project lemmas) |
| `x : X`, under each a.e. quantifier | typing |
| `f : ℕ → X → ℝ`, existential sequence | ruled (plan.md section 7, project lemmas) |
| `fs : X → ℝ`, existential real limit | ruled (plan.md section 7, project lemmas) |
| `n : ℕ` in sequence membership and convergence | typing |
| `k : ℕ` in the finite maximum | typing |
| `Finset.nonempty_range_add_one`, proof argument to `sup'` | typing |
| `g : X → ℝ`, `g ∈ ℱ`, in the domination conclusion | ruled (plan.md section 7, project lemmas) |
| `U : Set (X → ℝ)` | ruled (plan.md section 7, project lemmas) |
| `S : Set (X → ℝ)` | ruled (plan.md section 7, project lemmas) |
| `hUS : U ⊆ S` | ruled (plan.md section 7, project lemmas) |
| `hne : U.Nonempty` | ruled (plan.md section 7, project lemmas) |
| `hm : ∀ s ∈ S, AEMeasurable s μ` | ruled (plan.md section 7, project lemmas) |
| `hB : ∃ B, ∀ s ∈ S, s ≤ B` a.e. | ruled (plan.md section 7, project lemmas) |
| `hUmax : ∀ u ∈ U, ∀ s ∈ S, u ⊔ s ∈ U` | ruled (plan.md section 7, project lemmas) |
| `u : X → ℝ`, `u ∈ U`, in `hUmax` | ruled (plan.md section 7, project lemmas) |
| `s : X → ℝ`, `s ∈ S`, in `hm`, `hB`, `hUmax`, and conclusion | ruled (plan.md section 7, project lemmas) |
| `hUlim`, closure under the specified limits | ruled (plan.md section 7, project lemmas) |
| `v : ℕ → X → ℝ`, universally quantified within `hUlim` | ruled (plan.md section 7, project lemmas) |
| `w : X → ℝ`, universally quantified within `hUlim` | ruled (plan.md section 7, project lemmas) |
| `∀ n, v n ∈ U`, premise of `hUlim` | ruled (plan.md section 7, project lemmas) |
| `∀ x, Monotone (fun n => v n x)`, premise of `hUlim` | ruled (plan.md section 7, project lemmas) |
| a.e. convergence of `v` to `w`, premise of `hUlim` | ruled (plan.md section 7, project lemmas) |
| `n : ℕ` and `x : X` inside `hUlim` | typing |
| `ustar : X → ℝ`, existential dominating member of `U` | ruled (plan.md section 7, project lemmas) |

## Independent proof and comparison

Let H consist of nonempty finite maxima of members of ℱ. Every h in H is
a.e. measurable. The integrals J(h) = integral arctan(h) are genuine integrals:
absolute values are at most π/2 and μ is finite. Their image is nonempty and
bounded above and below. Choose h_j whose integrals approach its real supremum.
Enumerate the union of the finite families used to form h_j, with repetitions
if that union is finite, as f_n. Its running maxima r_n increase pointwise.
A countable intersection of full-measure sets gives r_n ≤ B for all n almost
everywhere. At these points the increasing sequence is bounded below by f_0
and above by a finite real number, so it has a finite limit fs. Extend fs
arbitrarily on the null exceptional set. It is a.e. measurable.

Each h_j is below some r_N, and every r_N is in H, so J(r_n) tends to sup J(H).
Dominated convergence identifies this limit with J(fs). For any fixed g in ℱ,
max(r_n,g) is still in H. Dominated convergence gives J(max(fs,g)) ≤ J(fs).
The integrable difference arctan(max(fs,g)) - arctan(fs) is nonnegative, hence
zero a.e. Strict monotonicity of arctan gives g ≤ fs a.e. This is for each g
separately; no uncountable intersection of full-measure sets has been used.
If b is any other a.e. upper bound, the countably many inequalities f_n ≤ b
and convergence imply fs ≤ b a.e. Thus the title's least-upper-bound meaning
follows even though the target only explicitly asks for an upper bound.

For the second theorem choose u_0 in U, apply the first to S, and set
v_n = max(u_0,r_n). Induction using `hUmax` gives v_n in U. These functions
increase at every point, including the exceptional set, and converge a.e.
to w = max(u_0,fs). The stated `hUlim` gives w in U and w dominates S a.e.
This proves exactly the full project claims in the allowed general setting.

The note matches these contracts, and the signatures in
`lean/AnalysisBase/Lp/EssentialSupSequence.lean:141` and
`lean/AnalysisBase/Lp/EssentialSupSequence.lean:297` match the two challenge
signatures at `Challenges/AnalysisBase/Lp/EssentialSupSequence.lean:22` and
`Challenges/AnalysisBase/Lp/EssentialSupSequence.lean:39`. In particular `B`
is existential and not required to be measurable; a.e. measurability rather
than everywhere measurability is sufficient; maxima need not belong to ℱ;
and `hUlim` quantifies every real-valued limit representative, not just one
chosen representative. It consequently forces U to be stable under a.e.
changes, by applying it to constant sequences. This is a strong but explicit
premise of the prose, not a hidden premise or the desired domination theorem
in disguise.

The witnesses f and fs may depend on μ and ℱ and choices made using their
hypotheses; ustar may also depend on U and S. No canonical representative,
uniqueness as a pointwise function, or independence from the input data is
promised. The only auxiliary domination constant π/2 is universal.

## Definitions, vacuity, junk values, and traps

Definition body: PASS. The public finite maximum is written out with range
`n + 1`, hence includes indices 0 through n and is never an empty supremum.
The helper `runningMax` at line 42 has exactly this body. `IsFiniteMax` at
line 70 uses a nonempty finset, subset membership and equality to its maximum;
it is proof-internal, not an extra target premise. The helper `arctanIntegral`
at line 109 is the stated Bochner integral, only used on integrable compositions.
Carrier/type: PASS, functions are real valued on X, with no quotient bundle.
Representative independence: PASS at the a.e. level intended; maxima and
convergence of a countable sequence respect a.e. changes, while membership
in a raw function family is deliberately representative-sensitive.
Characterization: PASS, these are actual maxima and the resulting fs is the
essential supremum, as proved above. Arbitrary choice: PASS, enumeration and
null-set values affect witnesses but not their required a.e. properties.
The real `iSup` in the implementation can have a junk value where the sequence
is unbounded, but boundedness is established on the full-measure set on which
the conclusion asserts convergence. It is not used to manufacture domination
at an unbounded point. No integral in the proof relies on a zero fallback.

Vacuity: on a one-point space with unit mass, let ℱ consist of the zero function.
For theorem 2 take U = S to be all functions taking values in [0,1]; there
are no nonempty null sets and monotone real limits stay in this interval.
More generally the a.e.-bounded class {s : 0 ≤ s ≤ 1 a.e.} is a nonempty
example satisfying all closure requirements. Empty X and μ = 0 are also
legitimate degenerate cases, not contradictions. Removing the real upper
bound would fail for constant functions n on the unit-mass singleton.

Readability: ordinary finite-measure theory, with the maximal-subsolution use
stated in the note. Neither target substitutes a weak auxiliary claim for its
headline assertion. There is no compact-support claim, scalar duality claim,
vector-valued generalization, or extraction of weak convergence from L¹
boundedness. The convergence here comes from monotonicity and boundedness.

## Mechanical checks and verdict

`mfg.py coherence` exited 1. It reports the stale `docs/ledger.csv`, and for
this note that task `LP-ESSENTIAL-SUP-SEQUENCE-REAL` points to an empty note
field and names a different challenge; it warns that the theorem is proved
but that task remains open. These are metadata inconsistencies, not extra
mathematical hypotheses. The other note has the same two task-link problems
and open-task warning. It also reports 367 unnoted upstream declarations
globally without assigning that count to this statement. There is no emitted
zero-argument Prop/disguised-theorem warning. Direct inspection confirms the
targets have no project-defined proposition or bundle hiding a hypothesis.
No ledger or task record was changed. This is a fidelity verdict, not a claim
that the repository coherence gate passed or a new compilation was run.

Verdict: PASS

Both project lemmas are true with the stated quantifiers and bounds, and the
note and independent challenge agree with Lean. The record problems above
remain separate from mathematical fidelity. No other system's comparison
was read. The completed comparison is checked with `mfg.py audit-form`.
