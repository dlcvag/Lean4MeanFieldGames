# Fidelity comparison: Discrete-Time-Finite-State-MFG-Unique

Auditor: codex (OpenAI). Date: 2026-12-06.

## Source reconstruction, written before opening the note or Lean

Source: Gomes, Mohr and Souza, *Discrete time, finite state space mean field
games*, J. Math. Pures Appl. 93 (2010), 308–328,
`gomesDiscreteTimeFinite2010`, DOI 10.1016/j.matpur.2009.10.010.
The worktree has no `literature/`; the inspected local source is
`literature/papers/GomesMohrSouza2010/JMPA-2010-published.pdf`.
The title, authors, journal, year and DOI agree with the canonical bibliography.
I read pp. 309–312 and 325, including the rendered formulas on p. 312.
No other auditor's comparison was opened.

The following reconstruction was written before opening either the note or its
Lean/challenge files:

1. The standing setting on p. 309 is a finite number of states `d > 1`, a natural
   horizon `N ≥ 1`, and the probability simplex
   `S = {π ∈ ℝ^d : π_i ≥ 0, Σ_i π_i = 1}`. Stochastic matrices have each row in S.
   Initial data π⁰ are any point of S; terminal cost Vᴺ is any vector in ℝ^d.
2. For every population π, stochastic matrix P, continuation vector V and state i,
   the one-step objective is `e_i(π,P,V) = Σ_j (c_ij(π,P) + V_j) P_ij`.
   Definition 1 quantifies over every alternative row q ∈ S, replacing row i
   alone. A Nash minimizer minimizes every such row objective.
3. Assumption 4 (p. 311), standing from section 5 onward and explicitly repeated
   in Theorem 6, says that for every `(π,V) ∈ S × ℝ^d` there exists exactly one
   Nash-minimizing stochastic matrix. This is global, not merely along a solution.
4. Assumption 7 (p. 312) says c_ij depends on π and row i of P only. It does not
   itself require additive separation of the population and control costs.
5. Assumption 8 (p. 312) asserts a single γ > 0, independent of π, π̃, V, Ṽ,
   such that, for every π, π̃ ∈ S and V, Ṽ ∈ ℝ^d,
   `π̃·(G_π̃(V)−G_π(V)) + π·(G_π(Ṽ)−G_π̃(Ṽ)) ≥ γ ‖π−π̃‖²`.
   Here G and K use the unique Nash minimizer, as defined in (2)–(3), p. 310.
6. Equations (8)–(9), p. 312, give a sufficient special case:
   `c_ij(π,P_i) = W_i(π) + c̃_ij(P_i)` with
   `(π−π̃)·(W(π)−W(π̃)) ≥ γ ‖π−π̃‖²` for all populations and one γ > 0.
   This example is more restrictive than the operator assumption in Theorem 6.
7. Definition 2 and (1), pp. 309–310, require a sequence of probability vectors
   πⁿ and real value vectors Vⁿ for `0 ≤ n ≤ N`, with some Nash minimizer Pⁿ at
   each `0 ≤ n < N`, satisfying both the backward optimal-value equation and
   `π_j^(n+1) = Σ_i π_i^n P_ij^n`.
8. Theorem 6, section 6.2, p. 325, compares **any two** such solutions for the same
   costs with equal initial populations and equal terminal value vectors. Under
   Assumptions 4, 7 and 8 it concludes equality of both vectors at **every**
   `0 ≤ n ≤ N`, including the terminal population and initial value. It is a
   uniqueness implication, not an existence theorem. Its conclusion introduces
   no constants or choices. Values are equal in ℝ^d, not only modulo constants.
   The strict-concavity and continuity assumptions used elsewhere in the paper
   are not assumptions of this theorem.

The displayed sum in the source proof controls populations only for `n < N`.
The terminal population follows using the last forward equation and the unique
minimizer, after the backward equations identify the values. This fills a small
implicit step without changing the theorem.

## Verdict and scope

Verdict: PASS

The note states a true, explicitly identified project lemma, not a transcription
of the full printed Theorem 6. Its `project-lemma` tag, title, Statement and
Fidelity section disclose the separated-cost restriction and all substantive
changes. This is admissible under `plan.md`, section 7, “Restricted statements
and project lemmas,” the owner's decision of 22 November 2026. The independent
proof below establishes the variant without borrowing any missing source
assumptions. There are no excess hypotheses, hidden solution-uniqueness
assumptions, junk-value shortcuts or missing time endpoints.

This verdict concerns the requested statement. The read-only coherence command
also reports a stale generated book fragment; that repository synchronization
problem is recorded below and is not a mathematical counterexample.

## Source against note

The source locator in the note is correct: section 6.2, Theorem 6, printed
p. 325. The cited Assumptions 4, 7 and 8 are on pp. 311–312. Equations (8)–(9)
are the separated, strongly monotone example on p. 312. The note correctly
rejects its old locator: Theorem 2 is about Nash minimizers, not MFG uniqueness.
`docs/SPEC_CHANGES.md`, entry of 6 December 2026 for
`Challenges/MFG/Uniqueness/FiniteState.lean`, records the citation correction.

The note accurately distinguishes the following mathematical changes:

- An aggregate own-row cost `c₀(k,i,p)+F(k,m)_i` replaces the general own-row
  cost satisfying the source's operator condition. For the example (8),
  `c₀(i,p)=Σ_j c̃_ij(p)p_j`; the population term leaves the sum because
  `Σ_j p_j=1`. Conversely any scalar aggregate cost can be represented by
  setting every destination cost equal to that scalar. There is no missing
  expectation factor.
- Weak monotonicity replaces the source's uniform positive constant γ.
  Unique minimizing rows, rather than a positive population pairing, supply
  the strictness in the new proof. The hypothesis `hStrictMin` is equivalent
  to **at most one** minimizer for each row objective. It does not assert
  strict convexity, a uniform cost gap, or existence for every continuation
  vector. Assumption 4 implies this uniqueness for separated costs; each
  assumed solution supplies the minimizers actually used.
- Time dependence is permitted separately at each step. The terminal datum is
  a monotone population-dependent map, not a prescribed vector. A constant
  terminal map recovers the source's boundary condition.
- A finite indexing type replaces the numbered states, and `N=0` and a
  singleton state space are included. The hypothesis on m₀ excludes the empty
  type. These cases are expressly described, and the proof below covers them.

Thus neither statement is advertised as equivalent to the other. The note
proves the separated special case of Theorem 6 and additional cases with weak
monotonicity or a terminal coupling. It expressly does not establish the
non-separated source theorem or count toward that paper's coverage. This
satisfies the section 7 project-lemma ruling. The Lean docstrings' source
lines are compressed citations of the motivating theorem; the note supplies
the necessary qualification that the actual statement is a variant, not the
source theorem under literally the same assumptions.

## Binder and hypothesis inventory

In this table, a `ruled` entry cites the precise standing project-lemma ruling,
not an inferred mathematical claim of the paper. Each such deviation is covered
by the independent proof below. Conjunctions in the project predicates are
expanded as bundle fields even though these predicates are not Lean structures.
Repeated simplex and monotonicity definitions are expanded once with all their
uses identified. All displayed variables are universal unless specified as
data of a predicate.

| Binder or hypothesis | Classification | Meaning and justification |
| --- | --- | --- |
| Universe level of `ι` | typing | Universe polymorphism has no mathematical content. |
| `{ι : Type*}` | ruled (plan.md, section 7, “Restricted statements and project lemmas,” 22 November 2026) | Finite state labels; arbitrary labels and the singleton case are disclosed. |
| `[Fintype ι]` | standing | Finitely many states, p. 309; the instance supplies finite sums. |
| `{N : ℕ}` | ruled (plan.md, section 7, “Restricted statements and project lemmas,” 22 November 2026) | Finite horizon, allowing the disclosed zero horizon. |
| `{c₀ : ℕ → ι → (ι → ℝ) → ℝ}` | ruled (plan.md, section 7, “Restricted statements and project lemmas,” 22 November 2026) | Time-dependent separated aggregate row cost. |
| `{F : ℕ → (ι → ℝ) → ι → ℝ}` | ruled (plan.md, section 7, “Restricted statements and project lemmas,” 22 November 2026) | Time-dependent population coupling. |
| `{m₀ : ι → ℝ}` | source | Common initial probability vector; membership is imposed separately. |
| `{uN : (ι → ℝ) → ι → ℝ}` | ruled (plan.md, section 7, “Restricted statements and project lemmas,” 22 November 2026) | Population-dependent terminal map instead of a fixed vector. |
| `{u₁ : ℕ → ι → ℝ}` | source | First real value trajectory, relevant on 0 through N. |
| `{m₁ : ℕ → ι → ℝ}` | source | First population trajectory, relevant on 0 through N. |
| `{u₂ : ℕ → ι → ℝ}` | source | Second real value trajectory. |
| `{m₂ : ℕ → ι → ℝ}` | source | Second population trajectory. |
| `{P₁ : ℕ → ι → ι → ℝ}` | source | First sequence of minimizing transition matrices, Definition 2. |
| `{P₂ : ℕ → ι → ι → ℝ}` | source | Second sequence of minimizing transition matrices. |
| `hSol₁` | ruled (plan.md, section 7, “Restricted statements and project lemmas,” 22 November 2026) | First solution for the disclosed time-dependent separated model and terminal map. |
| `hSol₁`: initial field `m₁ 0 = m₀` | source | Common initial distribution. |
| `hSol₁`: terminal field `u₁ N = uN (m₁ N)` | ruled (plan.md, section 7, “Restricted statements and project lemmas,” 22 November 2026) | Disclosed terminal coupling. |
| `hSol₁`: kernel field `∀ k < N, IsMarkovKernel (P₁ k)` | source | Stochastic matrices at every transition, Definition 2. |
| `hSol₁`: Bellman attained-value field, every `k < N` and `i` | source | Equation (1), with the already classified cost substitution. |
| `hSol₁`: Bellman comparison field, every `k < N`, `i`, `p ∈ Δ` | source | Definition 1: no alternative own row lowers the cost. |
| `hSol₁`: forward field, every `k < N` and `j` | source | `m₁(k+1)_j = Σ_i m₁(k)_i P₁(k)_ij`, equation (1). |
| `hSol₂` | ruled (plan.md, section 7, “Restricted statements and project lemmas,” 22 November 2026) | Second solution for exactly the same model and boundary data. |
| `hSol₂`: initial field `m₂ 0 = m₀` | source | Common initial distribution. |
| `hSol₂`: terminal field `u₂ N = uN (m₂ N)` | ruled (plan.md, section 7, “Restricted statements and project lemmas,” 22 November 2026) | Disclosed terminal coupling. |
| `hSol₂`: kernel field `∀ k < N, IsMarkovKernel (P₂ k)` | source | Stochastic matrices at every transition. |
| `hSol₂`: Bellman attained-value field, every `k < N` and `i` | source | Equation (1), second solution. |
| `hSol₂`: Bellman comparison field, every `k < N`, `i`, `p ∈ Δ` | source | Definition 1, second solution. |
| `hSol₂`: forward field, every `k < N` and `j` | source | Equation (1), second solution. |
| `hm₀ : m₀ ∈ ProbSimplex ι` | standing | Initial probability distribution, p. 309. |
| `hStrictMin` | ruled (plan.md, section 7, “Restricted statements and project lemmas,” 22 November 2026) | At most one minimizing row; Assumption 4's existence part is deliberately absent. |
| `hStrictMin`: `k : ℕ` | source | Quantification over each transition step. |
| `hStrictMin`: `k < N` | source | Only steps within the horizon. |
| `hStrictMin`: `i : ι` | source | Every state, whether populated or not. |
| `hStrictMin`: `p₁ : ι → ℝ` | source | Candidate optimal row. |
| `hStrictMin`: `p₁ ∈ ProbSimplex ι` | source | Admissible transition probability. |
| `hStrictMin`: `p₂ : ι → ℝ` | source | Competing row. |
| `hStrictMin`: `p₂ ∈ ProbSimplex ι` | source | Admissible competing transition probability. |
| `hStrictMin`: `w : ι → ℝ` | source | Any continuation cost vector, not only solution values. |
| `hStrictMin`: `p₁ ≠ p₂` | source | Distinct rows, as needed for uniqueness. |
| `hStrictMin`: minimizing premise for `p₁` | source | Row minimization from Definition 1 after separation. |
| Within that premise: `q : ι → ℝ` | source | Every competing row. |
| Within that premise: `q ∈ ProbSimplex ι` | source | Competitors range over the entire simplex. |
| `hMonoF` | ruled (plan.md, section 7, “Restricted statements and project lemmas,” 22 November 2026) | Weak running monotonicity instead of source Assumption 8. |
| `hMonoF`: `k : ℕ` | source | Every step of the trajectory. |
| `hMonoF`: `k < N` | source | No assumption on unused later running costs. |
| `hMonoN` | ruled (plan.md, section 7, “Restricted statements and project lemmas,” 22 November 2026) | Weak monotonicity of the new terminal map. |
| `IsDiscreteTimeMFGSolution`: parameter `N` | typing | Reuses the theorem's classified horizon. |
| `IsDiscreteTimeMFGSolution`: parameter `c` | typing | Instantiated by `fun k i p m => c₀ k i p + F k m i`; no extra premise. |
| `IsDiscreteTimeMFGSolution`: parameter `m₀` | typing | Reuses the common initial datum. |
| `IsDiscreteTimeMFGSolution`: parameter `uN` | typing | Reuses the terminal map. |
| `IsDiscreteTimeMFGSolution`: parameter `u` | typing | Instantiated by each of `u₁`, `u₂`. |
| `IsDiscreteTimeMFGSolution`: parameter `m` | typing | Instantiated by each of `m₁`, `m₂`. |
| `IsDiscreteTimeMFGSolution`: parameter `P` | typing | Instantiated by each of `P₁`, `P₂`. |
| `IsMarkovKernel`: parameter `P` | typing | The transition matrix already supplied by the solution. |
| `IsMarkovKernel`: row quantifier `∀ i`, field `P i ∈ Δ` | source | Exactly the row-stochastic convention on p. 309. |
| `ProbSimplex`: argument `m : ι → ℝ` in membership | typing | The distribution or row being tested. |
| `ProbSimplex`: field `∀ i, 0 ≤ m i` | standing | Nonnegative coordinates, including boundary zeros. |
| `ProbSimplex`: field `Σ_i m i = 1` | standing | Unit total mass. Applies to m₀, every kernel row and all competitors. |
| `IsLasryLionsMonotoneOn`: parameter `K` | typing | Instantiated by `ProbSimplex ι` in both uses. |
| `IsLasryLionsMonotoneOn`: parameter `F` | typing | Instantiated by `F k` or `uN`. |
| `IsLasryLionsMonotoneOn`: implicit vector `m₁` | source | Arbitrary first population, as in (9). |
| `IsLasryLionsMonotoneOn`: `m₁ ∈ K` | source | The first population must be a probability vector. |
| `IsLasryLionsMonotoneOn`: implicit vector `m₂` | source | Arbitrary second population. |
| `IsLasryLionsMonotoneOn`: `m₂ ∈ K` | source | The second population must be a probability vector. |
| `IsLasryLionsMonotoneOn`: nonnegative-pairing field | ruled (plan.md, section 7, “Restricted statements and project lemmas,” 22 November 2026) | The disclosed weak version, including coincident populations. |
| Conclusion's first `k : ℕ` | source | Every population time index. |
| Conclusion's first bound `k ≤ N` | source | Population equality through the terminal time, endpoints included. |
| Conclusion's second `k : ℕ` | source | Every value time index. |
| Conclusion's second bound `k ≤ N` | source | Value equality through the terminal time, endpoints included. |
| Bound finite-sum indices `i`, `j` throughout | typing | Coordinate expressions for scalar products and matrix multiplication. |

The repeated implicit `ι` and `Fintype ι` parameters of the predicates reuse the
first rows of this table. There are no additional project-defined structures,
fields, typeclasses or axiomatic propositions in the statement's definition
closure.

## Independent proof sketch of the project lemma

Write Δ for the simplex and suppress k where harmless. Define
`A^ℓ_ki(p) = c₀(k,i,p) + p·uℓ(k+1)`. Each supplied row `Pℓ(k,i)` minimizes
`A^ℓ_ki` on Δ: the F term in its Bellman equation is independent of p.
Induction using stochasticity gives `mℓ(k) ∈ Δ` for every `k ≤ N`; explicitly,
nonnegativity is preserved by sums of products and total mass is preserved by
`Σ_j Pℓ(k,i,j)=1`.

Define the nonnegative gaps
`G₁(k,i)=A¹_ki(P₂(k,i))−A¹_ki(P₁(k,i))` and
`G₂(k,i)=A²_ki(P₁(k,i))−A²_ki(P₂(k,i))`, and let
`D(k)=(m₁(k)−m₂(k))·(u₁(k)−u₂(k))`.
Expansion of both Bellman equalities and both forward equations gives

`D(k)−D(k+1) = (F(k,m₁(k))−F(k,m₂(k)))·(m₁(k)−m₂(k))`
`                 + Σ_i [m₁(k,i)G₂(k,i)+m₂(k,i)G₁(k,i)]`.

All terms on the right are nonnegative. The common initial distribution gives
`D(0)=0`; the two terminal equations and terminal monotonicity give `D(N)≥0`.
Summation over `k<N` therefore forces every term to vanish, particularly
`m₁(k,i)G₂(k,i)=0` for each k,i. This deduction needs no positive monotonicity
constant and remains valid when a population coordinate is zero.

Induct forward on k to show `m₁(k)=m₂(k)`. The initial step is the boundary
condition. At step k, if the common mass in state i is positive, `G₂(k,i)=0`.
Since `P₂(k,i)` is a minimizer of `A²_ki`, `hStrictMin` forbids a distinct
`P₁(k,i)` with the same value. Thus the rows coincide at every positive-mass
state. At a zero-mass state both rows contribute zero to either forward sum.
Consequently the next populations agree, including k+1=N.

The common terminal population gives `u₁(N)=u₂(N)` even though uN is a map.
Induct backward: at each state the two Bellman equations now take the minimum
of the same scalar objective, with the same population term. Test each chosen
row against the other to get both inequalities between the two value functions.
Their values agree at every state, including unpopulated states. This proves
exactly both conjuncts of the target. Afterward, strict minimizer uniqueness
also identifies every row of P₁ and P₂ for `k<N`, as the note observes.

For N=0, only the two boundary equations are needed: both populations at time
zero equal m₀ and both values equal uN(m₀). A singleton index set causes no
problem. Arbitrary finite labels merely rename the finite sums. Time dependence
does not enter the argument across different steps. These observations justify
every ruled departure in the binder table; none appeals solely to a Lean proof
being present.

## Note against Lean and challenge

I inspected `lean/MFG/Spec/FiniteState/Basic.lean`, particularly lines 54–55,
77–78 and 163–187, and the complete discrete-time theorem and proof beginning
at line 325 of `lean/MFG/Uniqueness/FiniteState.lean`. I also inspected the
discrete-time challenge and its target configuration. A direct string comparison
of the two theorem signatures up to `:= by` reports equality. The challenge
targets the correct production declaration.

The quantified data, separation lambda, boundary conditions, strict-minimizer
implication and both weak monotonicity hypotheses agree with the note. The
quantifier over w is genuinely over all real vectors, not just the two solution
values. Monotonicity is required for every pair in Δ, not outside Δ. Every
Bellman equation and comparison applies to every state regardless of its mass.
Both equality conclusions use `k ≤ N`; the Markov, Bellman and forward equations
use `k < N`, so neither endpoint is dropped or extended incorrectly. The theorem
does not conclude equality of entire functions on ℕ or constrain transitions
at `k ≥ N`.

The English sentence about time dependence should be read with its preceding
typed data: c₀ and F depend on k, while uN depends on terminal population and
has no time argument. The displayed Statement and formal signature are clear
about this; it creates no extra terminal-time quantifier.

There are no existential constants or output witnesses. All data and both
solutions are universally quantified; the conclusion depends on that common
data and the stated hypotheses only. In particular no hidden γ, modulus,
positive lower bound on populations, or chosen optimal feedback appears.
The Lean proof implements the finite-sum identity and two inductions above,
not a hypothesis already asserting equality of MFG solutions.

## Definition checks, separately by criterion

These judgments concern the definitions as used in this theorem; they do not
claim the extended solution predicate is identical to the paper's full model.

| Definition | Body | Carrier or type | Independence of representatives | Characterization | Arbitrary choice or fallback |
| --- | --- | --- | --- | --- | --- |
| `ProbSimplex` | PASS: nonnegativity and mass one. | PASS: finite real coordinate vectors. | PASS: actual vectors, no quotient representatives. | PASS: exactly the source's closed simplex, including its boundary. | PASS: no choice or fallback. |
| `IsMarkovKernel` | PASS: every row belongs to Δ. | PASS: real matrices with the same source and destination state type. | PASS: pointwise matrices, no quotient. | PASS: exactly stochastic matrices, not rate matrices or substochastic matrices. | PASS: no choice or fallback. |
| `IsDiscreteTimeMFGSolution` | PASS: both boundaries, stochasticity, attained Bellman value, all row comparisons and the forward equation. | PASS: real trajectories and matrices restricted by time hypotheses. | PASS: no quotient or representative selection. | PASS for this theorem's disclosed variant: with hm₀, it exactly gives probability-valued solutions of the separated own-row model. It neither characterizes all non-separated source models nor asserts global existence of minimizers. | PASS: the minimizing rows are supplied explicitly, not chosen through a partial minimum or a default value. |
| `IsLasryLionsMonotoneOn` | PASS: the scalar pairing is nonnegative. | PASS: a set of population vectors and a real-vector-valued map. | PASS: actual vectors, no quotient. | PASS: exactly weak monotonicity on the indicated set; expressly not source γ-strong monotonicity. | PASS: no choice or fallback. |

The solution predicate alone omits probability membership of its populations.
That does not weaken this theorem into a statement about signed distributions:
hm₀ and the Markov/forward fields force membership at all relevant steps.
No bundle contains a concealed regularity, existence or uniqueness assertion.

## Vacuity, adversarial checks, junk values and readability

A concrete nontrivial satisfying example has two states, arbitrary finite N,
`c₀(k,i,p)=p₁²+p₂²`, `F=0`, `uN=0`, and initial distribution `(1,0)`.
Set every transition row to `(1/2,1/2)`, let m(0)=(1,0), let m(k)=(1/2,1/2)
for k≥1, and set each value coordinate to `(N−k)/2` for `0≤k≤N`.
The minimum of `p₁²+p₂²` on Δ is 1/2, attained at the uniform row, so Bellman
and the forward and boundary equations hold. For arbitrary w, the function
`p₁²+p₂²+p·w` is strictly convex: two distinct minimizing rows would have a
midpoint with strictly smaller value. Hence hStrictMin holds for every w, not
only for the constant continuation vectors in this example. Both couplings
are weakly monotone with pairing zero. Taking both triples equal gives actual
witnesses of all hypotheses. This example also exercises an unpopulated
initial state. It is a mathematical witness, not a newly compiled Lean example.

The empty index type cannot satisfy hm₀, because its total mass is zero, not
one. This is the appropriate exclusion of a model with no states, not hidden
vacuity of the nonempty cases. Singleton states and N=0 are covered explicitly.
Failure of global existence for arbitrary discontinuous costs is harmless to
this uniqueness implication: it assumes two actual solutions. The explicit
example shows it is not relying on nonexistence of all solutions.

As a stress test, removing hStrictMin would make uniqueness false: take two
states, N=1, c₀=F=uN=0, initial mass `(1,0)` and both value trajectories zero.
An identity transition and a transition sending state 1 to state 2 both satisfy
all Bellman comparisons and yield different terminal populations. In the
actual theorem hStrictMin excludes precisely this example. This is not a
counterexample to the audited statement. Similarly the proof does not try to
divide by an unpopulated state's mass; it treats that case as a zero term.

There are no derivatives, integrals, infima, quotients, divisions, partial
optimization operators, or `Classical.choose` values in the target's definition
closure. No nonintegrability or nondifferentiability convention is involved.
The known traps about compact support relative to a restricted measure,
L-infinity duality, vector-valued Banach targets and weak compactness in L1 do
not apply to these finite real sums. No norm convention is needed here.

The hypotheses have standard meanings: stochastic transitions, attained
Bellman minima, at most one optimal row and monotone population costs. The
generalization serves the stated time-dependent and terminal-coupling model;
it does not replace the problem with abstract operator axioms. Equality of
both complete finite-horizon trajectories is a substantive uniqueness result,
not merely the cross-testing identity. Omitting kernel equality does not lose
part of Theorem 6's conclusion; the source defines its solution as the pair
of population and value trajectories.

## Mechanical checks and limitations

`python3 tools/mfg.py coherence` was run without write options. It exited 1
with this sole failure:

> FAIL: book/MFG/Uniqueness/Discrete-Time-Finite-State-MFG-Unique.tex doesn't match its note

This is a stale generated rendering, not a disagreement between the note's
mathematics and its Lean theorem. It should be regenerated by the ordinary
repository workflow; the instruction to change only this comparison precludes
doing so here. The command printed no argument-free-Prop warning for this
statement. Direct inspection confirms that the only project predicates in
its statement closure are parameterized by their mathematical data.

Other output consisted of open-task warnings for FGU-Theorem-Congestion-Growth,
FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters,
GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, plus the repository-wide
count of 423 upstream declarations without notes. None was a warning about
the audited statement. No passing global coherence gate is claimed.

No build, audit recording, approval, review recording or Git write was run.
No other system's comparison or seeded expected verdict was consulted.
Only this requested comparison was changed in the worktree.

The required form checker, invoked from this worktree using the exact tools
path supplied in the request, accepted this comparison with exit status 0:

```text
python3 'tools/mfg.py' audit-form reviews/Discrete-Time-Finite-State-MFG-Unique.codex.comparison.md
reviews/Discrete-Time-Finite-State-MFG-Unique.codex.comparison.md: the form is right (PASS).
```
