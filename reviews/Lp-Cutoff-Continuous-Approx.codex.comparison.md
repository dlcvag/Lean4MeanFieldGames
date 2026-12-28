# Fidelity comparison: continuous approximation with prescribed values

## Premises recorded before opening Lean or the challenge

The note has `sources: []`, the `project-lemma` tag, and expressly denies a
printed source for these formulations. Thus there is no citation in literature/
to verify and no printed standing assumptions to import. The applicable source
policy is plan.md section 7, “Restricted statements and project lemmas”.
The following independent contract is recorded from the prose before Lean.

For every pseudometric space X, every subset K, and every natural k, use
c_k(x) = max(0, 1 - (k+1) dist(x,K)), with distance to the empty set stipulated
to be zero. Require continuity, bounds zero and one, and value one at each
point of K. For closed nonempty K and each x outside K, require eventual
vanishing as k tends to infinity. No positive uniform separation over all
points outside K is claimed.

For every such X with its Borel sigma algebra and every finite Borel measure ρ,
quantify a Borel measurable real f and real M with 0 ≤ f(x) ≤ M at every x;
a nonempty closed K of measure zero; and a continuous real G with
0 ≤ G(x) ≤ M_G at every x for a real M_G. Seek a sequence F_n, each continuous,
nonnegative and at most max(M,M_G) everywhere, equal to G at every point of K,
and converging to f almost everywhere. There is no required compatibility
between f and G on K, no uniform convergence, and no separability or local
compactness premise. The independent proof must justify that last generality.

## Binder and hypothesis table

The mathematical inputs are classified under the explicit project-lemma
permission. Shared binders occur in each of the listed cutoff lemmas as
applicable; no project-defined structure or bundle occurs in these statements.

| Binder or hypothesis | Classification |
| --- | --- |
| `X : Type*` (all six targets) | typing |
| `[PseudoMetricSpace X]` (all six) | ruled (plan.md section 7, project lemmas; section 14, general analysis) |
| `K : Set X` (all six) | ruled (plan.md section 7, project lemmas) |
| `k : ℕ` (continuity, lower bound, upper bound, value on K) | ruled (plan.md section 7, project lemmas) |
| `x : X` (lower bound, upper bound, value on K, eventual vanishing) | ruled (plan.md section 7, project lemmas) |
| `hx : x ∈ K` (value on K) | ruled (plan.md section 7, project lemmas) |
| `hK : IsClosed K` (eventual vanishing and approximation) | ruled (plan.md section 7, project lemmas) |
| `hne : K.Nonempty` (eventual vanishing and approximation) | ruled (plan.md section 7, project lemmas) |
| `hx : x ∉ K` (eventual vanishing) | ruled (plan.md section 7, project lemmas) |
| `k : ℕ` under the eventual quantifier | typing |
| `x : X` under continuity's function binder | typing |
| `[MeasurableSpace X]` (approximation) | typing |
| `[BorelSpace X]`: that sigma algebra equals the Borel sigma algebra | ruled (plan.md section 7, project lemmas) |
| `ρ : Measure X` | ruled (plan.md section 7, project lemmas) |
| `[IsFiniteMeasure ρ]` | ruled (plan.md section 7, project lemmas) |
| `f : X → ℝ` | ruled (plan.md section 7, project lemmas) |
| `hf : Measurable f` | ruled (plan.md section 7, project lemmas) |
| `hf0 : ∀ x, 0 ≤ f x` | ruled (plan.md section 7, project lemmas) |
| `M : ℝ` | ruled (plan.md section 7, project lemmas) |
| `hfM : ∀ x, f x ≤ M` | ruled (plan.md section 7, project lemmas) |
| `hρK : ρ K = 0` | ruled (plan.md section 7, project lemmas) |
| `G : X → ℝ` | ruled (plan.md section 7, project lemmas) |
| `hG : Continuous G` | ruled (plan.md section 7, project lemmas) |
| `hG0 : ∀ x, 0 ≤ G x` | ruled (plan.md section 7, project lemmas) |
| `MG : ℝ` | ruled (plan.md section 7, project lemmas) |
| `hGM : ∀ x, G x ≤ MG` | ruled (plan.md section 7, project lemmas) |
| `x : X` in the four pointwise bound hypotheses | typing |
| `F : ℕ → X → ℝ`, existential approximating sequence | ruled (plan.md section 7, project lemmas) |
| `n : ℕ` in continuity, bounds, equality on K, and convergence | typing |
| `x : X` in bounds, equality on K, and a.e. convergence | typing |
| `x ∈ K` in the equality conclusion | ruled (plan.md section 7, project lemmas) |

## Independent proof and comparison

For nonempty K, distance to K is a nonnegative 1-Lipschitz function, including
on a pseudometric space. For empty K the stipulated value is identically zero
and is continuous as well. Composing with t ↦ max(0,1-(k+1)t) proves continuity,
nonnegativity and the upper bound one. Distance is zero on K, giving value one.
If K is closed and x is outside K, its open complement contains a positive
radius ball about x. Thus distance from x to K is strictly positive when K
is nonempty. Choose a natural threshold N with (N+1)dist(x,K) ≥ 1. Every k ≥ N
has c_k(x)=0. This argument uses no separation of distinct points at distance
zero: closed subsets of a pseudometric space already contain whole zero-distance
classes.

For completeness, the approximation step needs no separability or compactness.
Every open subset O of a pseudometric space is an increasing union of closed
sets: if its complement is nonempty, use {x : dist(x,X\O) ≥ 1/n} for positive
n; handle O = X separately. Finite Borel measures therefore approximate open
sets from inside by closed sets. The class of sets approximable from inside
by closed sets and outside by open sets is closed under complement and
countable unions (use summable errors and finite total measure), so includes
all Borel sets. Given closed C contained in open O, the continuous distance
ratio for C and X\O, handling either empty set separately, gives a [0,1]-valued
continuous function equal to one on C and zero outside O. Its denominator
is positive at every point since the two sets are disjoint and closed.
This approximates the indicator of a Borel set in L¹. Approximation by simple
functions proves density of bounded continuous functions for the bounded real
f in question. Choose errors summable, for example 2^(-n); Markov's inequality
and the summability argument give almost-everywhere convergence of a sequence
of continuous approximants g_n. This is an independent proof of the required
generality, not an assumption of compact inner regularity.

Since K is nonempty, the bounds on f give M ≥ 0. Clip each g_n to [0,M], using
a continuous map which fixes f pointwise. Define
F_n = (1-c_n) clip(g_n) + c_n G.
The coefficient c_n lies in [0,1], so F_n is continuous, nonnegative, and at
most max(M,MG), with a bound independent of n and x. It equals G on K. Outside
K it eventually equals clip(g_n) at each fixed x; since K is null, this gives
the required a.e. convergence to f. No equality between f and G on K is needed.

The actual proof uses L¹ convergence followed by extraction of an a.e.
convergent subsequence. Its upstream density invocation is valid:
`Mathlib/MeasureTheory/Function/ContinuousMapDense.lean:238` requires weak
regularity, and `Mathlib/MeasureTheory/Measure/Regular.lean:1071` supplies it
for finite Borel measures on pseudometrizable spaces. These dependency files
were checked in the pinned Mathlib package. This is weak regularity by closed
sets, not a claim of compact approximation for arbitrary nonseparable spaces.

The note's six assertions match
`lean/AnalysisBase/Lp/CutoffContinuousApprox.lean:34`, `:40`, `:45`, `:53`,
`:59`, and `:76`, respectively. The six challenge signatures at
`Challenges/AnalysisBase/Lp/CutoffContinuousApprox.lean:18`, `:23`, `:28`,
`:33`, `:39`, and `:48` agree with the production statements. In particular
the first four need neither closedness nor nonemptiness; eventual vanishing
needs both. The approximation requires Borel measurability, pointwise bounds,
a closed nonempty null set and a globally continuous G with pointwise bounds.
Its conclusion is a.e. convergence, not uniform convergence or pointwise
convergence everywhere. All these distinctions are explicit in the prose.
The restriction to nonempty K is explicitly disclosed, including the omitted
empty-K case, and is permitted for this project lemma. There is no omitted
Lp endpoint in the target: p=1 occurs only as a proof device.

F may depend on all the input data X, ρ, f, K, G, M and MG and on choices of
approximants or subsequences. Its claimed uniform bound depends only on M
and MG. The eventual-vanishing threshold may depend on x and K. Neither Lean
nor the note asserts a threshold uniform over the complement of K, which
would fail near its boundary.

## Definitions, vacuity, junk values, and traps

Definition body: PASS. There is no new public definition; the real cutoff
expression is repeated verbatim and is the displayed mathematical formula.
Carrier/type: PASS, distance and cutoffs are real valued, k is a natural
number cast to the reals before adding one, and F_n are functions on X.
Representative independence: PASS, these are actual functions and sets, not
arbitrarily chosen Lp representatives. Pseudometric zero-distance points
cannot be separated by continuous functions or Borel real functions, and
closed K is saturated under that relation. Characterization: PASS, distance
is the infimum for nonempty K, and the explicitly disclosed zero convention
covers empty K; the cutoff has exactly the stated behavior. Arbitrary choice:
PASS, the cutoff is canonical; F is only existential, so choices of density
approximants and subsequences are permitted.

The empty-set junk value is genuinely relevant: K empty makes c_k identically
one, so the eventual-zero statement would be false without nonemptiness.
The statement includes it. The approximation uses neither a derivative nor
a division. The proof's errors 1/(n+1) have strictly positive denominator,
and f belongs to L¹ because it is measurable and bounded on a finite-measure
space. There is no zero integral masquerading as an approximation estimate.

Nonvacuity: take X = ℝ with its Borel structure, ρ the unit mass at 1,
K = {0}, f = 1, G = 0, M = 1 and MG = 0. All hypotheses hold, f and G disagree
on K, and F_n = 1-c_n supplies the conclusion. An atomless example uses
Lebesgue measure restricted to [0,1] with the same K and functions. The zero
measure is also allowed. The cutoff lemmas handle k=0 and empty X; the main
approximation excludes empty X through K.Nonempty.

Readability and strength: this is a concrete scalar approximation result on
a pseudometric space useful for prescribed continuous test values on null
sets. The full approximation conclusion accompanies the five auxiliary
cutoff facts; it is not replaced by them. “Trace” means pointwise equality
on K here, not a Sobolev trace operator. There is no compact support assertion,
no assertion about the dual of L∞, and no vector-valued extension with missing
Banach assumptions. The a.e. subsequence comes from strong L¹ convergence,
not merely L¹ boundedness or an unjustified weak compactness claim.

## Mechanical checks and verdict

`mfg.py coherence` exited 1 and reported that `docs/ledger.csv` is stale.
For this note task `LP-CUTOFF-CONTINUOUS-APPROX` has an empty note link and
a different challenge link, and the theorem is proved while the task is open.
The essential-supremum note has the analogous task errors and warning.
These are metadata defects to reconcile, not mathematical counterexamples.
The command also reports 367 upstream declarations without notes globally;
it emits no zero-argument Prop/disguised-theorem warning for these targets.
Direct inspection finds no project-defined bundle or fixed proposition in
the target statements. None of the records was changed. This audit makes
no claim that coherence passed or that a fresh Lean build was performed.

Verdict: PASS

All six statements have the advertised meanings, satisfiable hypotheses and
valid proofs in the stated generality. The independently stated challenge
matches the note and production Lean. The record inconsistencies above are
separate from mathematical fidelity. No other system's comparison was read.
The completed comparison is checked with `mfg.py audit-form`.
