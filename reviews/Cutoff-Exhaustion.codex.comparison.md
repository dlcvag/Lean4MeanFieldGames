# Fidelity audit: Cutoff-Exhaustion

Auditor: codex.

## Source reconstruction (written before opening the Lean or challenge)

Source checked in `literature/books/foundations/EvansGariepy2015.pdf` (shared
main-checkout literature copy), revised edition, Chapter 5. U is an arbitrary
open subset of R^n (p. 193). Theorem 5.3 assumes f∈BV(U), and asserts smooth
BV approximants converging in L¹ with convergence of total variation. Its
proof on p. 200 chooses an exhaustion U_k relatively compact in U and annuli
V_k=U_{k+1} minus closure(U_{k-1}), then nonnegative smooth ζ_k of compact
support in V_k with sum 1 on U. The partition is locally finite, explicitly
used on the same page. The initial exhaustion index depends on f and ε for
the BV error estimate; existence of a smooth partition itself only needs U.

For the isolated geometric consequence, partial sums χ_n of that partition
are globally smooth after zero extension, compactly supported inside U,
nondecreasing in n, and between 0 and 1. Every compact K⊂U has an open
neighborhood W⊂U on which all sufficiently late partial sums equal 1,
because local finiteness and compactness leave only finitely many partition
terms meeting a suitable W. The sequence depends on U; W and N may depend
on K and the sequence. This is an auxiliary consequence, not the BV
approximation theorem, and supplies no uniform derivative bound.

## Verdict and source-to-note comparison

Verdict: PASS

The note accurately identifies an auxiliary geometric consequence of the
partition of unity used in Evans–Gariepy's local BV approximation proof.
It explicitly says that it keeps the cutoffs instead of the partition
weights, and that no derivative estimate is asserted. It does not present
this as the entire approximation theorem. The `project-lemma` tag and the
Fidelity description make that scope clear. The relevant precise source
location is Theorem 5.3, proof step 1, printed p. 200; the note's broader
Chapter 5 citation reaches the correct construction. The source's BV
function and ε are not prerequisites of the isolated geometric lemma.

## Binder classification

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `Ω : Set (E d)` | source |
| `hΩ : IsOpen Ω` | standing |
| `d : ℕ` in the body of the abbreviation `E` | typing |
| existential `χ : ℕ → E d → ℝ` | ruled (plan.md section 7, partition partial-sum project consequence proved below) |
| `n : ℕ` in the smoothness/support clause | typing |
| `ContDiff ℝ ∞ (χ n)` | source |
| `HasCompactSupport (χ n)` | source |
| `tsupport (χ n) ⊆ Ω` | source |
| `x : E d` in the initial-value clause | typing |
| `χ 0 x = 0` | ruled (plan.md section 7, empty partial sum convention) |
| `n : ℕ` and `x : E d` in the nonnegativity clause | typing |
| `0 ≤ χ n x` | source |
| `n : ℕ` and `x : E d` in the upper-bound clause | typing |
| `χ n x ≤ 1` | source |
| `n : ℕ` and `x : E d` in the monotonicity clause | typing |
| `χ n x ≤ χ (n+1) x` | ruled (plan.md section 7, partial sums of a nonnegative partition) |
| universal `K : Set (E d)` | ruled (plan.md section 7, compact-uniform consequence of local finiteness) |
| `IsCompact K` | ruled (plan.md section 7, compact-uniform consequence of local finiteness) |
| `K ⊆ Ω` | source |
| existential threshold `N : ℕ` | ruled (plan.md section 7, compact-uniform consequence of local finiteness) |
| existential neighborhood `W : Set (E d)` | ruled (plan.md section 7, compact-uniform consequence of local finiteness) |
| `IsOpen W` | source |
| `K ⊆ W` | source |
| universal tail index `n : ℕ` | typing |
| `n ≥ N` | ruled (plan.md section 7, eventual partial-sum identity) |
| universal `x : E d` in the neighborhood identity | typing |
| membership `x ∈ W` | typing |
| eventual identity `χ n x = 1` | ruled (plan.md section 7, eventual partial-sum identity proved below) |

Repeated `n,x` pairs in separate clauses are separate universal binders,
listed separately above. The only project-defined object in the closure
is `E`; it is an abbreviation with no structural fields. In particular,
`ScalarTest`, `UnitField`, `MemBV`, and `HasBVGradient` from the imported
Spec file are not used in this statement and supply no hidden hypotheses.

## Note-to-Lean and independent proof

The signature at `lean/AnalysisBase/BoundedVariation/CutoffExhaustion.lean:32`
matches `Challenges/AnalysisBase/BoundedVariation/CutoffExhaustion.lean:29`.
The note's chain 0≤χ_n≤χ_{n+1}≤1 is equivalent to the three separate
Lean inequalities. The quantifiers correctly say that one sequence χ
works for all compact K; for each K there are a single N and a single
open W, which work simultaneously for all n≥N and x∈W. They do not
allow W to shrink separately for each n. W⊆Ω is not explicitly stated,
but follows: at n=N the function is 1 on W, so W is contained in its
support, which is contained in Ω. This is no weakening.

Independent proof: take a countable locally finite nonnegative smooth
partition {ζ_i} of Ω with each support compact in Ω, as on source p. 200,
and extend every ζ_i by zero to R^d. Define χ_n=Σ_{i<n}ζ_i. Finite
sums are smooth and have compact support inside Ω; the empty sum is zero.
Nonnegativity and the identity Σζ_i=1 imply 0≤χ_n≤1 and monotonicity.
For every x∈K, local finiteness gives a neighborhood meeting the supports
of only finitely many ζ_i. Intersect with Ω. A finite subcover of K and
the largest of the finitely many indices yield an open union W and a
single N with χ_n=1 on W for all n≥N. This proves the theorem and the
rulings in the table. Conversely ζ_n=χ_{n+1}-χ_n are smooth nonnegative
compactly supported functions; the neighborhood-tail condition makes
them locally finite in Ω, and telescoping gives sum 1 there. Thus the
note's claimed use as a partition of unity is valid.

Dependence: χ may depend on d and Ω; N and W may also depend on K and
χ. No uniform radius, uniform threshold over all K, or derivative bound
is promised. No dependence on a BV function, measure, or ε is present
or needed in this geometric statement.

## Definition audit

Body: PASS. `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean:23` defines
`E d` as exactly `EuclideanSpace ℝ (Fin d)`, not the sup-norm product
or a space with artificial dimension. Carrier/type: PASS; its topology
and differential structure are the intended finite-dimensional real ones.
Representative independence: PASS; there is no quotient or representative
choice. Characterization: PASS; `E` is a transparent abbreviation for
Euclidean space. Arbitrary choice: PASS; the abbreviation uses none,
and the theorem asserts existence of χ rather than defining a preferred
choice by `Classical.choose`. Proof-level choices of neighborhoods and
partitions do not alter the contract.

`ContDiff ℝ ∞` means smoothness of every finite order, not analyticity.
`tsupport` is the closure of the nonzero locus, and `HasCompactSupport`
is compactness of that closed support. These are the source's support
conventions, including at the boundary of Ω.

## Vacuity, junk values, readability, and strength

For Ω empty, χ_n=0 works: the only K is empty and W can be empty.
For nonempty Ω the conclusion is substantive, since applying it to a
singleton forces some cutoff to equal 1 near that point; the identically
zero sequence cannot satisfy it. At d=0 the ambient space is one point;
for Ω equal to that point choose χ_0=0 and χ_n=1 for n≥1. These cases
show no unnecessary nonemptiness or positive-dimension condition is
missing. A general nonempty open set has the smooth partition used above.

There are no integrals, derivatives evaluated outside their domain,
divisions, real-valued infima, or infinity conversions in the statement.
The critical support condition is explicitly `tsupport (χ n) ⊆ Ω`;
compactness relative to a restricted measure is not substituted for
C_c(Ω). Its conclusion is stronger than mere pointwise convergence to 1
and supplies exactly the local eventual identity used by the partition
argument. It is not a surrogate for the full BV approximation theorem,
and the note explicitly says what it retains from the construction.
All premises and conclusions have direct standard mathematical readings.
Vector duality, L∞ duals and weak compactness of L¹ are inapplicable.

## Mechanical evidence

The export was verified current before running `mfg.py coherence`.
It reported 1153 notes, zero problems, no statement warnings, and only
a global notice about 448 upstream declarations without notes. The
local statement closure contains the target and `E`, neither a hidden
argument-free proposition. The current challenge receipt passes the
target. The implementation's finite-sum and finite-subcover proof was
read; no fresh build or kernel replay is claimed. No other system's
comparison was read. Final form checked with `mfg.py audit-form`.
