# Fidelity comparison

Auditor: codex (OpenAI). Date: 2026-11-24.

## Source premises, recorded before the note body and Lean

I first inspected only the note's source metadata, checked the bibliography key
`brezisFunctionalAnalysisSobolev2010` against the local 2011 Brezis book, and read
`literature/books/foundations/Brezis2011.pdf`, Chapter 8, §§8.4–8.5. This section
was written before opening this note's body, its Lean, or its challenge. No other
system's comparison or audit test fixture was read.

The standing setting here is the real scalar interval I=(0,1), Lebesgue measure,
Sobolev functions identified almost everywhere, and boundary values of their
continuous representatives. H² functions have C¹ representatives on the closed
interval, so derivative traces make sense. H¹₀ imposes zero value traces, not zero
derivative traces. All data below are universally quantified; solution witnesses
may depend on the data, and the variational identity quantifies over every test
function in the stated Sobolev space.

Brezis Proposition 8.21, p. 230, assumes arbitrary f∈L²(I) and
the H² solution u of −u″+u=f with u′(0)=u′(1)=0. It concludes
ess inf f≤u(x)≤ess sup f for every x∈[0,1]. The extrema use
extended essential bounds (footnote 16 on p. 229), not values of an
arbitrary L² representative. Consequently f≥0 a.e. gives u≥0
everywhere, and f∈L∞ yields ‖u‖∞≤‖f‖∞. Proposition 8.21 is
the Neumann counterpart of Theorem 8.19 and Corollary 8.20. No
positivity of a finite upper bound or negativity of a lower bound
is required. No derivative boundary data other than zero are permitted
for this assertion.

## Binder and hypothesis table

Here μ = volume.restrict (0,1). Repeated quantifiers are distinguished by their
clause. No project bundle is hidden behind these expanded hypotheses.

| Binder or hypothesis | Classification | Source or explanation |
|---|---|---|
| `u : ℝ → ℝ` | source | Source solution value, weak derivative, or L² forcing. |
| `u' : ℝ → ℝ` | source | Source solution value, weak derivative, or L² forcing. |
| `f : ℝ → ℝ` | source | Source solution value, weak derivative, or L² forcing. |
| `hu_cont : ContinuousOn u [0,1]` | standing | Brezis Theorem 8.2/Remark 5 selects the continuous H¹ representative. |
| `hu : MemLp u 2 μ` | source | Source H¹ solution or L² forcing; the redundant value L² condition is part of that source space. |
| `hu' : MemLp u' 2 μ` | source | Source H¹ solution or L² forcing; the redundant value L² condition is part of that source space. |
| `hf : MemLp f 2 μ` | source | Source H¹ solution or L² forcing; the redundant value L² condition is part of that source space. |
| hu_weak: weak derivative identity | source | Explicit definition of u' as the weak derivative of u; Brezis §8.2, p. 202. |
| `hu_weak.φ : ℝ → ℝ` | source | Arbitrary test function in the source weak derivative definition. |
| hu_weak: `ContDiff ℝ 1 φ` | source | C¹ test regularity; zero extension of a compactly supported interior test is globally C¹. |
| hu_weak: `HasCompactSupport φ` | source | Compact support required by C¹_c(I). |
| hu_weak: `tsupport φ ⊆ (0,1)` | source | Support stays inside the open interval, not merely compact in the ambient space. |
| `hu_sol` | source | Weak Neumann identity (36), over all H¹ tests; equivalent to the H² equation and zero derivative traces under these hypotheses. |
| `hu_sol.v : ℝ → ℝ` | source | Arbitrary H¹ test or competitor value representative. |
| `hu_sol.v' : ℝ → ℝ` | source | Its weak derivative representative. |
| hu_sol: `ContinuousOn v [0,1]` | standing | Brezis Theorem 8.2 and Remark 5, p. 204: continuous representative convention for traces. |
| hu_sol: `MemLp v 2 μ` | source | Value belongs to L²(I). |
| hu_sol: `MemLp v' 2 μ` | source | Weak derivative belongs to L²(I). |
| hu_sol.weak: weak derivative identity | source | Explicit definition of v' as the weak derivative of v; Brezis §8.2, p. 202. |
| `hu_sol.weak.φ : ℝ → ℝ` | source | Arbitrary test function in the source weak derivative definition. |
| hu_sol.weak: `ContDiff ℝ 1 φ` | source | C¹ test regularity; zero extension of a compactly supported interior test is globally C¹. |
| hu_sol.weak: `HasCompactSupport φ` | source | Compact support required by C¹_c(I). |
| hu_sol.weak: `tsupport φ ⊆ (0,1)` | source | Support stays inside the open interval, not merely compact in the ambient space. |
| Upper conclusion: `M : ℝ` | source | Any finite essential upper bound in the equivalent real-bound formulation. |
| Upper conclusion: `f ≤ M` a.e. | source | Meaning of a finite essential upper bound; source footnote 16. |
| Upper conclusion: a.e. point `x : ℝ` | typing | Dummy variable of the almost-everywhere bound. |
| Upper conclusion: `x : ℝ` | source | Arbitrary point for the stated pointwise assertion. |
| Upper conclusion: `x ∈ [0,1]` | source | The closed interval, including both endpoint traces. |
| Lower conclusion: `m : ℝ` | source | Any finite essential lower bound. |
| Lower conclusion: `m ≤ f` a.e. | source | Meaning of a finite essential lower bound; source footnote 16. |
| Lower conclusion: a.e. point `x : ℝ` | typing | Dummy variable of the almost-everywhere bound. |
| Lower conclusion: `x : ℝ` | source | Arbitrary point for the stated pointwise assertion. |
| Lower conclusion: `x ∈ [0,1]` | source | The closed interval, including both endpoint traces. |
| Integral #1: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #2: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #3: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #4: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #5: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #6: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |
| Integral #7: bound `x : ℝ` | typing | Integration dummy variable, numbered by occurrence in the Lean signature. |

## Note against Lean and independent checks

I checked the production declaration in `lean/PDEBase/Elliptic/IntervalMaximumPrinciple.lean`
and the independent challenge in `Challenges/PDEBase/Elliptic/IntervalMaximumPrinciple.lean`.
Their signatures agree exactly after whitespace normalization. The note's Statement
matches those binders, inequalities, trace conditions and quantifier order. The
challenge imports Mathlib alone. There are no project-defined structures, bundles,
or fixed zero-argument propositions in the statement: all Sobolev conditions are
expanded explicitly. Proof-internal subspaces are not assumed in the signature.

All interval integrals are oriented from 0 to 1. Lebesgue measure gives endpoints
measure zero, so integrability on `(0,1)` is equivalent to the integrability needed
by the `0..1` interval integrals. Products of L² functions are in L¹ by Cauchy–Schwarz;
continuous coefficients and test derivatives are bounded on the compact interval.
Thus none of the weak identities, energies or PDE tests can hold merely because a
nonintegrable integral was assigned zero. Every `deriv φ` has an explicit global
C¹ hypothesis. No fderiv fallback is used. The only numeric division in the energy,
where present, is 1/2, with nonzero denominator.

Definition-body check: PASS. The inline weak derivative identity is exactly
Brezis §8.2's definition, including support inside the open interval.
Carrier/type check: PASS. Real functions with the listed L²/weak-derivative
conditions present the real interval Sobolev spaces.
Representative-independence check: PASS. Integrals and a.e. equations ignore null
changes; every evaluated boundary trace or pointwise solution is required to be
continuous on the closed interval. Two continuous representatives equal a.e. in
the interval agree everywhere on its closure.
Characterization check: PASS. These are full weak derivative and Sobolev tests,
not arbitrary predicates compatible with the intended space. Compactly supported
global C¹ tests are exactly zero extensions of C¹_c((0,1)).
Arbitrary-choice check: PASS. The public statement contains no `Classical.choose`,
conditional fallback or selected junk representative. Existence witnesses may be
nonunique outside the interval, where no equation or uniqueness is claimed.

The concrete one-dimensional, scalar setting is readable and is the source setting.
No Banach-valued assertion, L∞ dual identification, or L¹ weak compactness inference
occurs. `HasCompactSupport` is accompanied by `tsupport φ ⊆ (0,1)` at every occurrence,
which closes the compact-support trap. The exponent 2 belongs to the source H¹/H²
problem; this is not a finite-p Sobolev theorem silently dropping p=∞.

Mechanical warnings: the read-only `python3 tools/mfg.py coherence` run inspected by
the coordinating auditor reported no warning for this statement and no fixed
zero-argument Prop warning. Its two reported failures concern stale generated
book and status editions, and its three unrelated warnings concern GPSM tasks;
none is a warning about these signatures. No build, audit-record
command, approval command, or git write was run for this comparison.

## Source against note, bounds and nonvacuity

The source uses extended essential infimum/supremum. The note's universal finite
bounds are equivalent: taking the infimum over all finite essential upper bounds
and the supremum over all finite essential lower bounds recovers the source
inequalities. If f is unbounded in one direction, the corresponding source bound
is infinite and the universal finite-bound clause has no premise, just as it should.
No real-valued essSup default is used. M and m are arbitrary, may be negative or
positive, and are supplied after fixing u,u′,f; the bound is sharp with constant 1.
There is no existential bound depending improperly on the solution.

The H¹ weak Neumann formulation is equivalent under f∈L² to the source H² equation
and zero derivative traces: interior tests yield u″=u−f∈L², and unrestricted H¹
tests identify both traces. For a direct independent proof, test with a monotone
C¹ truncation G(u−M) vanishing below zero. The left side after subtracting M∫G is
∫G′(u−M)(u′)²+∫(u−M)G(u−M)≥0, while the right side is nonpositive. Consequently
u≤M a.e., and continuity extends this to [0,1]. Apply the same reasoning to −u
for the lower bound. Thus the note states the full maximum principle, not merely
a classical smooth special case. For every c∈ℝ, u=f≡c,u′≡0 realizes the premises,
including sharp negative upper bounds and positive lower bounds when appropriate.

Verdict: PASS
Proposition 8.21 is faithfully expressed through finite a.e. bounds, with the full
weak solution class and both endpoints. No essential-supremum junk value occurs.
