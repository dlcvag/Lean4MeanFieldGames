# Fidelity comparison: Smooth-Compact-Support-Dense-Lp

Auditor: codex. Date: 2026-12-10.

## Source premises reconstructed before opening Lean or the challenge

Source: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), Corollary 4.23, printed p. 109, proof p. 110, in
`literature/books/foundations/Brezis2011.pdf`. The worktree has no literature
folder; the copy in the main checkout's literature folder was consulted.
The bibliography key `brezisFunctionalAnalysisSobolev2010` identifies this 2011
book; its year field is 2011 despite the key's suffix.

For every finite Euclidean dimension N, every open subset Omega of R^N, and
 every real exponent 1 <= p < infinity, the real-valued smooth functions with
compact support contained in Omega are dense in L^p(Omega). Expanded: for every
L^p equivalence class f and every real epsilon > 0, there exists such a function
g with L^p distance from f less than epsilon. No boundedness, regular boundary,
connectedness, or nonemptiness of Omega is assumed. The approximant may depend
on N, p, Omega, f and epsilon. No uniform bound on its support or derivatives
is asserted.

Standing conventions checked: pp. 89-91 use real-valued measurable functions,
identify functions equal almost everywhere, and use Lebesgue measure for R^N.
The notation on p. 107 defines C_c(Omega) by vanishing outside a compact subset
of Omega, and C_c^infinity by intersection with C^infinity. The proof on p. 110
extends f by zero, cuts it off on compact subsets inside Omega and convolves
with shrinking smooth kernels; the resulting supports remain inside Omega.
Thus globally smooth zero extensions are an equivalent way to represent the
source's test functions. The endpoint p=1 is included; p=infinity is excluded.

This source reconstruction was written before opening the Lean implementation
or challenge. No other auditor's comparison was read.

## Verdict and comparison

Verdict: PASS

The source, note, production statement at
`lean/AnalysisBase/Lp/Mollification.lean:488`, and independent challenge at
`Challenges/AnalysisBase/Lp/Mollification.lean:100` agree. The production and
challenge signatures are identical. The note's displayed signature uses the
elaborated coercion of the infinite differentiability order; it means smooth,
not analytic. This is the full open-domain density assertion, not merely
whole-space density or approximation by functions whose supports may cross
the boundary. No excess hypothesis was found.

## Binder and hypothesis table

The table includes existential and lambda binders as well as assumptions.
There is no project-defined structure or bundle in the statement, so there
are no additional project fields to unpack. All spaces, measures and predicates
appearing in its type are upstream Mathlib constructions.

| Binder or hypothesis | Classification | Explanation |
| --- | --- | --- |
| `d : ℕ` | ruled (plan.md, section 14, The setting) | Concrete finite Euclidean dimension as in the source; Lean also includes dimension zero, verified below. |
| `p : ℝ≥0∞` | typing | Encoding the source's nonnegative real exponent together with an infinity endpoint. The next two hypotheses select precisely its range. |
| `hp_one : 1 ≤ p` | source | Includes the endpoint 1 and excludes zero and subunit exponents. |
| `hp_top : p ≠ ∞` | source | The source's finite-exponent restriction. |
| `Ω : Set (EuclideanSpace ℝ (Fin d))` | source | Arbitrary subset of R^d. |
| `hΩ : IsOpen Ω` | source | Openness, without boundary regularity or boundedness. |
| `f : EuclideanSpace ℝ (Fin d) → ℝ` | standing | Real-valued representative, extended arbitrarily outside Omega; pp. 89-91 fix real scalars and a.e. identification. |
| `hf : MemLp f p (volume.restrict Ω)` | source | Membership in L^p(Omega), including a.e. strong measurability and finite norm. |
| `ε : ℝ` | source | Arbitrary real approximation tolerance in the expanded definition of density. |
| `hε : 0 < ε` | source | Positive tolerance. |
| `∃ g : EuclideanSpace ℝ (Fin d) → ℝ` | source | The test-function witness; zero extension gives the equivalent global representation. |
| `x` in `fun x => f x - g x` | typing | Dummy point of the ambient Euclidean space in the norm integrand. |

The conclusion's five predicates require smoothness, compactness of topological
support, containment of that support in Omega, L^p membership, and the strict
error estimate. The first three exactly unpack C_c^infinity(Omega); membership
in L^p is automatic for a continuous compactly supported real function and is
usefully explicit. The strict estimate is equivalent to density with non-strict
estimates by halving the tolerance.

## Definitions, representatives, and dependencies

The inspected upstream definitions are in
`.lake/packages/mathlib/Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean:69`,
`:92`, and `:154`: for positive finite p and an a.e. strongly measurable function,
`eLpNorm` is the p-th root of the nonnegative integral of the p-th power of its
norm. In this version `MemLp` is defined by `eLpNorm < ∞`; the nonmeasurable branch
of `eLpNorm` is infinity, so this also enforces a.e. strong measurability.
There is no missing measurability assumption hidden by that abbreviation.

Definition-body check: PASS. `tsupport` is the closure of the nonzero set, and
`HasCompactSupport` means that closure is compact (upstream
`.lake/packages/mathlib/Mathlib/Topology/Algebra/Support.lean`). `ContDiff` at
`(⊤ : ℕ∞)` requires continuous derivatives of every finite order, as confirmed by
`contDiff_infty` in
`.lake/packages/mathlib/Mathlib/Analysis/Calculus/ContDiff/Defs.lean:1114`.

Carrier/type check: PASS. `EuclideanSpace ℝ (Fin d)` is the standard finite
Euclidean space, with its canonical Lebesgue volume. Restricting that measure to
Omega measures precisely the desired domain; neither finiteness of its volume
nor global L^p membership of f is imposed.

Representative-independence check: PASS. The input is an actual function but
its L^p membership and error depend only on its a.e. class on Omega. Every source
class has such a representative by zero extension. Altering f outside Omega or
on a null set does not alter the assertion. Topological support is deliberately
a pointwise condition on the smooth witness g, not on an arbitrary representative
of f. No quotient-support ambiguity is introduced.

Characterization check: PASS. A smooth function with compact topological support
inside Omega restricts to a source test function. Conversely, a source test
function vanishes outside a compact K contained in Omega. Its extension by zero
is smooth on the whole space: at each point outside Omega a neighborhood misses
K, and inside Omega smoothness is unchanged. These two directions establish
exact equivalence, not just consistency with the source terminology.

Choice-dependence check: PASS. The statement contains no `Classical.choose`,
selected derivative, zero fallback, or chosen measure. The approximation is
existential. Its witness may depend on d, p, Omega, f and epsilon, just as in the
source; no common witness for different f or tolerances is claimed, and no
uniform constant with concealed dependencies is asserted.

## Independent mathematical and boundary checks

For positive dimension, choose increasing compact sets K_n inside Omega
exhausting it, with distance to the complement at least 2/n, and truncate the
zero extension of f to K_n. Dominated convergence gives convergence of these
truncations in L^p. Convolution with a nonnegative normalized smooth kernel of
radius at most 1/n gives smooth compact supports inside Omega. Young's inequality
bounds the truncation error after convolution, while the approximate-identity
theorem makes the convolution error of the zero extension tend to zero. Select
n large enough for the required epsilon. When Omega is the whole space the
boundary-distance condition is simply unnecessary. This independently recovers
the assertion and the allowed dependencies of the witness.

For the dimension-zero convention covered by section 14, the ambient space has
one point and Omega is empty or the whole space. In the empty case take g=0. In
the whole-space case take the constant function with value f at that point; it
is smooth, has compact support, belongs to L^p, and has error zero. Thus inclusion
of zero dimension causes no false extension of the source. The setting remains
the concrete Euclidean one intended for PDE test-function approximation.

Vacuity check: the hypotheses are satisfiable, for example d=1, p=1, Omega=R,
f=0, epsilon=1, with g=0. They also allow nonzero nonsmooth functions such as the
indicator of (1/4,3/4) on Omega=(0,1), p=1; the proof sketch genuinely approximates
such inputs. Empty Omega is a valid boundary case, not evidence of global
vacuity. Unbounded domains and infinite measure are allowed.

Junk-value check: hp_one and hp_top force p.toReal to be positive and finite,
so no division by zero occurs in the exponent 1/p. Positive real epsilon has
strictly positive finite `ENNReal.ofReal ε`. Membership of f and the returned g
implies that their difference is measurable and has finite L^p seminorm. No
conversion of infinity to a real zero occurs in the error comparison. There is
no unconstrained Bochner integral or `fderiv` in the theorem's conclusion.

Endpoint check: p=1 is retained. The note correctly explains why infinity cannot
be included: on (0,1), f=1 has essential-supremum distance at least 1 from every
compactly supported test function because each such function vanishes on a
nonempty interval near 0. The bound fails for epsilon=1/2. This counterexample
supports the stated endpoint exclusion; it is not a failure of this theorem.

Known traps: `tsupport g ⊆ Ω` is explicitly present in both signatures, avoiding
the restricted-measure compact-support trap. The scalar target is R, so there
is no missing vector-space completeness assumption. No duality identification
or extraction of a weakly convergent L^1 subsequence is asserted. Every hypothesis
has a standard readable meaning. No proposition encoding the desired theorem
is assumed, and no auxiliary proof-local predicate is a statement hypothesis.

## Mechanical checks and scope

`mfg.py coherence` completed successfully: 1078 notes, 0 problems. It printed
four unrelated proved-note/open-task warnings (FGU-Theorem-Congestion-Growth,
FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold)
and one for GPSM16-Lemma-Parameters, plus an informational count of 426 upstream
declarations without notes. None concerns this statement. There was no warning
for a nullary Prop in this statement's closure. Direct inspection of the full
signature also finds no project-defined proposition or bundle hiding premises.
Coherence is a metadata check, not a fresh kernel replay; no compilation or
new challenge-check result is claimed here.

The final comparison was checked with `mfg.py audit-form`. No audit record,
approval, source file, note, or challenge was changed. No other comparison or
seeded-test expectation was consulted.
