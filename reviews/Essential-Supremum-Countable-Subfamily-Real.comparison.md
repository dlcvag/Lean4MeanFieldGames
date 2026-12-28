# Real essential supremum — independent Codex comparison

## Source premises reconstructed before opening Lean or challenge

Date: 3 December 2026. Source: `Bog07`, Volume I, §4.7(i), Theorem 4.7.1,
printed pp. 277–278; definitions immediately before it and warning on p. 279.
Read the main checkout's `literature/books/foundations/Bog07-Vol1.txt`
and inspected PDF page 292 (printed p. 277). Also read
`literature/papers/GomesUcer2026/main.tex`, Lemma `lub-lemma`, lines
1335–1344, and its reference-domain convention at line 1192. Bibliographic
key `Bog07` checked locally. This worktree has no `literature/` directory.
No other comparison or audit fixture was read. A preliminary citation search
displayed the note's source/fidelity lines; this reconstruction precedes
reading the full note, any target Lean, or its challenge.

Bogachev fixes an arbitrary σ-finite measure space `(X,A,μ)`. `L⁰(μ)`
consists of real μ-measurable functions, ordered by almost-everywhere
inequality; its quotient identifies a.e.-equal representatives. A nonempty
family `F` with an upper bound `h∈L⁰(μ)` has a least upper bound in this
order. There is an at most countable subfamily `{fₙ}⊆F` with
`f ≤ supₙ fₙ ≤ h` a.e. for every fixed `f∈F`. The exceptional set may
depend on `f`; there is no common-null-set assertion for uncountable `F`.
Nonemptiness is implicit in the proof's choice of `f₀∈F` and needed for
a sequence of selected members. No integrability, bounded constant, common
lower bound, or countability of `F` is assumed. Finite maxima of the chosen
sequence increase to the supremum; the real upper bound keeps the limit
finite a.e. The least-upper-bound property quantifies over every competing
upper bound. The representative and enumerating sequence are not unique,
but the supremum is unique up to a.e. equality. The source explicitly warns
against replacing essential order by pointwise supremum over all of `F`.

Gomes–Üçer fixes a reference domain `U`, an open subset of Euclidean space,
the torus, or the time-space cylinder, with Lebesgue measure. Its lemma
quantifies over every nonempty family of Lebesgue measurable functions and
asserts existence of a sequence of members and a measurable limit of their
finite maxima that a.e. dominates each member. It does not state an upper
bound or explicitly give the limit's codomain in that lemma. A finite-real
reading without an upper bound is false: on `(0,1)`, the family of constants
`fₙ=n` has no finite a.e. upper bound (intersect the countably many full
measure sets). Extended-real values remove that obstruction. This issue
must be distinguished from the bounded real-valued Bogachev statement.


## Verdict

Verdict: PASS

The note and Lean correctly state the bounded, finite-real essential
supremum theorem. The unused integrability premise is gone, as required
by `pending_decisions.md`, R6, and the 2 December 2026 EssentialEnvelope
entry in `docs/SPEC_CHANGES.md`. The remaining upper bound is mathematically
necessary for a finite-real conclusion; it is not an undisclosed substitute
for the conclusion. Allowing a nonmeasurable bound and competing upper
bounds is a valid strengthening, justified below. No `excess` premise remains.

## Source-to-note comparison and conventions

The Statement explicitly says σ-finite, nonempty, measurable real-valued
family, a real-valued a.e. upper bound, and existence of a sequence and a
measurable real-valued least upper bound. This is Bogachev's construction
and universal property. The note does not claim the unbounded finite-real
reading of the paper's lemma. Its Fidelity section explains that discrepancy
and the example `fₙ=n`. The literature check confirms both cited locations:
Bogachev Vol. I Theorem 4.7.1 and the paper's actual `lub-lemma`.
The general measure-space setting is already in Bogachev; it is not a
geometry generalization based solely on the paper's reference domains.

A further convention check, made after opening the formal statements, used
Bogachev Definitions 2.1.1 and 2.1.10 and Proposition 2.1.11 (printed
pp. 105 and 108–109). The source's “μ-measurable” permits completion-measurable
functions and functions undefined or infinite on a null set; `L⁰` does not
permit infinities on a set of positive measure. Lean's `Measurable (f i)`
uses the supplied σ-algebra and total real functions. This is a representative
convention in the a.e. theorem, not an assumption that the measure is complete:
Proposition 2.1.11 gives an everywhere finite, original-σ-algebra-measurable
representative of each source function. Choose such representatives, apply
the theorem, and transfer the domination separately for each original member.
For the selected sequence, only countably many null exceptional sets must
be removed, so its convergence transfers as well. Alternatively the supplied
σ-algebra can itself be the completion. There is no loss of the source's
a.e.-ordered content, and no invalid intersection over all indices is needed.

Bogachev's displayed upper bound belongs to `L⁰`; here `B` may be any
real-valued function. Competing `h` also need not be measurable. These
strengthen the source's statement and are disclosed by the note's wording
and Fidelity section. The independent proof below checks both. The result
is directly useful for the bounded subsolution envelope identified by the
note, consistent with plan.md section 14.

## Binder table

All structure/typeclass fields in this target come from upstream Mathlib;
there are no project-defined bundles to unfold. The table includes the
nested quantified variables and the proof argument of `Finset.sup'`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level of `α` | typing | No source cardinality restriction. |
| Universe level of `ι` | typing | Arbitrary index size. |
| `α : Type*` | source | Underlying set of the measure space. |
| `ι : Type*` | typing | Indexing a family instead of a set of functions. |
| `[MeasurableSpace α]` | source | The source's σ-algebra. |
| `μ : Measure α` | source | Nonnegative countably additive measure. |
| `[SigmaFinite μ]` | source | Explicit premise of Bogachev Theorem 4.7.1. |
| `[Nonempty ι]` | source | Explicit in Gomes–Üçer and implicit in Bogachev's nonempty-family construction; necessary for `u : ℕ → ι`. |
| `f : ι → α → ℝ` | standing | Source real-valued functions, using total representatives as justified by Bogachev Proposition 2.1.11. |
| `hf : ∀ i, Measurable (f i)` | standing | Source measurability in the measurable-representative convention explained above. |
| `i : ι` in `hf` | source | Every member is measurable; no countability restriction. |
| `B : α → ℝ` | ruled | pending_decisions.md R6; docs/SPEC_CHANGES.md, 2 December EssentialEnvelope entry; finite bound need not be measurable, proved below. |
| `hbdd : ∀ i, f i ≤ᵐ[μ] B` | source | Upper bound in the a.e. order, with the representative convention and R6 generalization of `B` above. |
| `i : ι` in `hbdd` | source | Bound for every fixed member, with member-dependent null sets. |
| `x` implicit in each `≤ᵐ[μ]` relation | standing | Source a.e. ordering, not a pointwise order or a common exceptional set for the whole family. |
| Existential `u : ℕ → ι` | source | A countable selected subfamily, enumerated with repetition if finite. |
| Existential `g : α → ℝ` | source | A finite-real representative of the essential supremum. |
| `Measurable g` | standing | Measurable representative of the source supremum; measurable construction below. |
| `∀ i, f i ≤ᵐ[μ] g` | source | Universal a.e. domination. |
| `i : ι` in the domination conclusion | source | Inequality separately for each member. |
| `g ≤ᵐ[μ] B` | source | The selected envelope is below the given upper bound. |
| `h : α → ℝ` in leastness | ruled | plan.md section 14; comparison with arbitrary, even nonmeasurable upper bounds is valid by the countable argument below. |
| Premise `∀ i, f i ≤ᵐ[μ] h` in leastness | source | Meaning of a competing upper bound in the source order. |
| `i : ι` in the competing-bound premise | source | Competing function dominates every member separately a.e. |
| Conclusion `g ≤ᵐ[μ] h` in leastness | source | Least-upper-bound property, not merely an upper bound. |
| A.e. `x : α` in convergence | source | Source realization is an a.e. assertion after selecting representatives. |
| `n : ℕ` in the convergent sequence | source | Increasing finite partial maxima in Bogachev's proof and Gomes–Üçer's lemma. |
| `k : ℕ` in `Finset.range (n+1)` | typing | The finite indices `0≤k≤n`. |
| `Finset.nonempty_range_add_one` passed to `sup'` | typing | Guarantees a genuine nonempty finite maximum even at `n=0`; it is proved, not an added hypothesis. |

## Note-to-Lean comparison and witness dependence

The production theorem at `lean/AnalysisBase/Lp/EssentialEnvelope.lean:227`
and the last target of `Challenges/AnalysisBase/Lp/EssentialEnvelope.lean`
have the same binders and conclusion. Their only input regularity is `hf`;
there is no `Integrable B μ`, measurability of `B`, directedness hypothesis,
constant bound, or lower bound. The challenge imports only Mathlib and
its configuration includes the named real-valued target.

The conjunction order in Lean is: `Measurable g`, domination of each `f i`,
`g≤B` a.e., universal leastness, and a.e. convergence of finite maxima.
This is exactly the three numbered items in the note plus its measurable
witness requirement. The finite set is `range (n+1)`, so the first term is
`f (u 0)`, not an empty supremum; shifting the enumeration by one from the
paper's convention changes nothing. `atTop` and `𝓝 (g x)` mean ordinary
real convergence as `n→∞`.

The witnesses `u` and `g` may depend on the entire family and the measure,
as in the source; Lean also permits dependence on `B` and proof arguments.
The conclusion does not require a canonical sequence or a representative
independent of those arguments. Leastness forces any two resulting envelopes
of the same family to be a.e. equal: use each envelope as the competing
upper bound for the other. Thus even varying a permitted `B` cannot change
the a.e. class. The sequence is not allowed to depend on `x`, the member
being dominated, or a subsequently chosen competing `h`: both witnesses
are quantified before all those assertions. There are no numeric constants.

## Independent proof of the stronger bounds and representative properties

For each rational `q`, apply the countable essential-union argument to the
measurable sets `{f i>q}` on a σ-finite space. One way to see that argument
is to replace the measure by an equivalent finite measure, maximize the
measure of finite unions, and select a sequence approaching the supremum;
adding any remaining set cannot increase that supremum, so its difference
from the selected countable union has measure zero. Take the union of the
selected index sets over rational `q`, and add a fixed index from `Nonempty ι`.
Enumerate this nonempty countable set as `u`, repeating indices when needed.

Let `gE(x)=supₙ (f(u n)(x) : EReal)`. It is measurable. For every fixed
`i`, remove the countably many exceptional sets for rational levels. If
`f i(x)>gE(x)`, a rational strictly between them gives a contradiction.
Thus `f i≤gE` a.e. for each `i`, without asserting simultaneous domination
outside one null set for all `i`.

Intersect the countably many full-measure sets
`f(u n)(x)≤B(x)`. There `f(u 0)(x)≤gE(x)≤B(x)`, so `gE(x)` is neither
infinity. This uses no measurability or integrability of `B`.
The measurable function `g=gE.toReal` is therefore a real representative
agreeing with `gE` a.e., and has the asserted domination and bound.
For any other upper bound `h`, the same countable intersection gives
`supₙ f(u n)≤h` a.e., whether or not `h` is measurable. This proves
leastness in the stronger form used in Lean. Finally, the nonempty finite
partial maxima increase and are bounded above by the finite supremum on
that full-measure set, so they converge to `g` there.

This proof establishes exactly the generalizations classified as ruled
under section 14 and R6. In particular it never integrates `B` or assumes
it measurable. The production proof explicitly proves `gE≠⊤`, `gE≠⊥`
on the appropriate full-measure set and the equality
`(g x : EReal)=gE x` before transferring the order and convergence assertions.

## Definition checks, vacuity, junk values and known traps

Body: PASS. `≤ᵐ[μ]` is a.e. pointwise inequality, `Measurable` is inverse-image
measurability, and `Finset.sup'` over the nonempty range is the ordinary
finite maximum. Carrier/type: PASS. The conclusion is genuinely real-valued
and uses ordinary real topology, not a limit in extended reals masquerading
as a real limit. Representative independence: PASS in the a.e. sense;
changing each input on its own null set preserves each domination statement,
and countably many selected changes preserve convergence. Characterization:
PASS. The universal leastness clause, in addition to domination and a
countable realization, characterizes the source's essential supremum.
Arbitrary choice: PASS. Selection uses classical choice, but the a.e. class
of the envelope is forced by leastness; no property of a preferred enumeration
or null-set representative is claimed.

The important junk-value check is `EReal.toReal`: upstream it sends both
infinities to zero. This occurs only in the proof, not the target definition,
and the proof above excludes both infinities a.e. before using the conversion.
Values on the remaining null set are harmless because all order and
convergence assertions are a.e. In particular the target does not promise
pointwise bounds there. There is no conditional real `iSup` of an unbounded
set, no empty finite maximum, no integral, derivative, or division in the
statement.

For nonvacuity, take `(0,1)` with Lebesgue measure, `ι=ℕ`,
`f i(x)=1-1/(i+1)`, and `B=1`. Then `u n=n` and `g=1` satisfy every
conclusion; the supremum need not be attained by a single member. The
constant singleton family also works, including on the zero measure.
The assumptions are satisfiable with a nonintegrable bound: on `ℝ` with
Lebesgue measure take the singleton family `f=0` and `B=1`. A nonmeasurable
nonnegative `B` works with that same family as well. No compiled witness
was required or run.

Nonemptiness is necessary for the selected sequence. The upper bound is
necessary for finite-real values by the constants `fₙ=n` example in the
source reconstruction. σ-finiteness is substantive: on an uncountable set
with counting measure, the family of singleton indicators has bound one,
but any countable subfamily misses some singleton of positive measure;
there is no countable realization dominating all members. The theorem
correctly retains that source assumption.

The familiar uncountable-null-set trap is avoided: singleton indicators on
`[0,1]` with Lebesgue measure have essential supremum zero, whereas their
pointwise supremum over all indices is one. Lean states `∀ i, ∀ᵐ x, ...`,
not `∀ᵐ x, ∀ i, ...`. There is no claim that the chosen sequence itself is
monotone; only its finite maxima are used, so no hidden directedness is
needed. This is the full bounded-real envelope theorem, not a weak helper
standing in for it. The known compact-support, duality, vector-codomain and
`L¹` weak-compactness traps are inapplicable to this scalar order theorem.

## Mechanical checks and limits

Ran `python3 tools/mfg.py coherence` without `--write`. It failed before
printing any warnings because the sandbox prevents opening the shared
`~/WorkLocal/lean4mfg/memory.lock` for writing. No successful
coherence result is claimed, and the lock was not bypassed. No build or
large export load without its memory place was attempted.

The target type contains only upstream Mathlib definitions, with no local
structure, predicate, or nullary `Prop` to assume a hidden fixed theorem.
The proof's helper theorems and chosen `EReal` envelope are not hypotheses
or definitions in the target statement. Direct source inspection therefore
finds no disguised-theorem warning to address; this does not substitute
for a completed exported-closure check. Signature agreement was checked
against the source files, not by a new Comparator run. No audit/approval
command, git write, or edit outside the two requested comparisons was made.

Final read-only validation: the repository's `comparison_verdict` and
`comparison_table_problems` functions accept this verdict and binder table.
The audited production and challenge signatures are identical after
whitespace normalization. This is source comparison, not a build or audit record.
