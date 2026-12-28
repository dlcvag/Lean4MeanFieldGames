# Fidelity comparison: Frechet-Differentials-Dense

## Source premises reconstructed before reading the note or Lean

Source consulted: `literature/books/Tran2021/chapter1-HJ.tex`, in the main
checkout at `` (the audited
worktree has no literature directory). The definition of generalized differentials
is at lines 392–402; Proposition 1.10, labelled
`properties_of_oneside_diff`, and its proof are at lines 492–555.

The ambient space is finite-dimensional Euclidean real space R^n. Omega is an
open subset (standing convention in the preceding definition and section).
The proposition quantifies over a real-valued function f on Omega and a given
x in Omega. Part (d) additionally assumes f continuous on Omega. For each sign,
Omega^sign consists of those y in Omega for which there exists a vector p in
R^n satisfying the corresponding first-order limsup/liminf inequality at y.
The limit is taken through points other than y, within the domain. For every
x0 in Omega and every sufficiently small positive radius, part (d) asserts a
point y in that ball belonging to Omega^sign. Equivalently Omega is contained
in the ambient closure of each of these two sets. The points and slopes for
the two signs need not coincide; they may depend on f, Omega, x0 and radius.
No uniform bounds on the slopes are asserted. The assertion of nonemptiness
uses the given point in Omega, hence requires Omega nonempty; density itself
also makes sense for the empty open set. No boundedness, convexity, Lipschitz
regularity or differentiability of f is assumed.

The source proof uses a smooth barrier blowing up on the boundary of a ball
with closure inside Omega, so continuity provides boundedness on that closed
ball and an interior maximum of f minus the barrier. Its derivative there
is a supergradient; applying the same argument to -f gives a subgradient.
These are separate density assertions, not density of differentiability.

## Comparison and verdict

Verdict: PASS

All four declarations faithfully express Proposition 1.10(d). The source's
standing open-domain convention is explicit in Lean. The note accurately
separates the two density assertions from their nonemptiness consequences.
The latter use the source's given point in Omega only through nonemptiness.
Row 24 of `paper_registry/misprints/Tran2021.md` records the implicit condition;
it is also already implied by the proposition's introductory `x ∈ Omega`.
For an empty domain, density is true and nonemptiness would be false, which
explains exactly why only the last two declarations need this hypothesis.

The note's Fidelity citation was checked against the actual TeX passage and
proof, not another comparison. The source title and author also agree with
`bibliography/mfgv10_nn.bib`, key `tranHamiltonJacobiEquationsTheory2021`.
The note has an empty structured `sources` list, but its explicit Fidelity
citation unambiguously identifies the checked source; this is a metadata
omission, not a discrepancy in these statements.

### Binder and hypothesis accounting

Rows marked “all four” apply separately to each of the four named declarations.
The last rows unfold their conclusion predicates; there are no project-defined
structures or bundles with additional fields in these statements.

| Binder or hypothesis | Classification |
| --- | --- |
| `n : ℕ` (all four), finite Euclidean dimension | standing |
| `Ω : Set (EuclideanSpace ℝ (Fin n))` (all four) | source |
| `hΩ : IsOpen Ω` (all four) | standing |
| `f : EuclideanSpace ℝ (Fin n) → ℝ` (all four); total extension of the source function, irrelevant off Ω | typing |
| `hf : ContinuousOn f Ω` (all four) | source |
| `hΩ_ne : Ω.Nonempty` in `nonempty_frechetSuperdiff_nonempty` | source |
| `hΩ_ne : Ω.Nonempty` in `nonempty_frechetSubdiff_nonempty` | source |
| Universally quantified `x₀ ∈ Ω` when unfolding either density inclusion | source |
| Universally quantified radius `r : ℝ` and `0 < r` when interpreting either closure membership | source |
| Point `x` in the set builder for each conclusion, with `x ∈ Ω` | source |
| Existential point `x ∈ Ω` in each nonemptiness conclusion | source |
| Existential slope `p : EuclideanSpace ℝ (Fin n)` in each differential's `Nonempty` | source |
| Definition parameter `u : E → ℝ` instantiated by `f`, and evaluation point `x : E` | source |
| Definition parameter `p : E` in `IsSupergradient` and `IsSubgradient` | source |
| Ambient `E : Type*`, instantiated by `EuclideanSpace ℝ (Fin n)` | typing |
| `[NormedAddCommGroup E]` in the differential definitions, the canonical Euclidean instance here | typing |
| `[InnerProductSpace ℝ E]` in the differential definitions, the canonical real Euclidean instance here | typing |
| `ε : ℝ` universally quantified in both gradient predicates | source |
| `0 < ε` in both gradient predicates | source |
| Increment `h : E` eventually in `𝓝 0` in both gradient predicates | source |

The total function encoding neither assumes a continuous extension across the
boundary nor restricts the source functions: extend any function on Omega by
zero outside it. At a point of an open Omega a whole neighborhood lies in
Omega, so the local predicates for every extension agree. Thus the total
function binder is only a typing representation of the source's function.
No abstract infinite-dimensional generalization is made by these targets.

### Definitions checked independently

Body: PASS. `frechetSuperdiff u x` is exactly the set of vectors satisfying
`IsSupergradient u x p`, and `frechetSubdiff` uses `IsSubgradient`. The former
requires, for every ε > 0, eventually
`u(x+h) ≤ u(x) + ⟪p,h⟫ + ε‖h‖`; the latter reverses the inequality with
`-ε‖h‖`. For nonzero h division by the positive norm recovers respectively
the source's limsup upper bound and liminf lower bound. Conversely those
bounds give each eventual ε-inequality. Including h = 0 imposes only equality,
so using an unpunctured neighborhood introduces no extra condition.

Carrier/type: PASS. Slopes are vectors in R^n with its Euclidean inner product,
just as in the source. These are local Fréchet differentials, not the global
convex subdifferential; neither the function nor its domain must be convex.

Independence of representatives: PASS. Functions are pointwise functions, not
a.e. equivalence classes. The only representation issue is extension beyond
Omega, which is immaterial by the locality argument above.

Characterization: PASS. The ε conditions are equivalent to the source's
one-sided first-order conditions, not just sufficient tests for them. In
dimension zero the space has a single point and a single slope, zero, which
satisfies both predicates. The density and nonemptiness conclusions remain
true in this harmless degenerate Euclidean case.

Arbitrary choice: PASS. The definitions contain no `Classical.choose`, fallback
value, division, derivative, integral or extremum. The statements assert
existence without selecting any preferred point or slope.

### Note, challenge and implementation

I read all four signatures in both
`Challenges/AnalysisBase/Convex/FrechetDifferentialsDensity.lean` and
`lean/AnalysisBase/Convex/FrechetDifferentialsDensity.lean`. Their binders and
conclusions agree exactly. Each corresponds to its numbered item in the
note's Statement. Closure is ambient closure, and including `x ∈ Ω` in the
set builder makes the inclusion precisely density relative to Ω, not density
in all of R^n. The result does not require the two differentials to be nonempty
at the same point. There is no dropped endpoint, extra smoothness assumption,
or bundled assertion of the desired theorem.

For a fixed f and Ω, density supplies a point y and slope p separately for
each sign, depending also on x₀ and the requested neighborhood. The two
nonemptiness results supply y and p depending on f and Ω. There are no
uniform constants or restrictions on dependence in the source to lose.

An independent proof check is the barrier argument reconstructed above: choose
a positive smaller ball whose closure lies in both Ω and the requested
neighborhood, bound f on its compact closure, and use boundary blowup to
confine a maximum of f minus the barrier to a smaller compact ball. This is
an interior local maximum in the original ball and gives a supergradient.
Apply this to -f and negate the slope for a subgradient. A point in Ω then
turns either density assertion into nonemptiness. The implementation follows
this reasoning, explicitly proving positivity of the barrier denominator
where it uses differentiability; its boundary value under Lean's inverse-zero
convention cannot supply a spurious maximum or derivative.

Vacuity and junk values: Ω = the whole Euclidean space and f = 0 satisfy all
hypotheses, including nonemptiness, in every dimension. At every point p = 0
satisfies both ε predicates by nonnegativity of ε‖h‖. The empty domain is
allowed only for the density results and is a legitimate boundary case.
No `fderiv` zero fallback, nonintegrable integral, finite-valued limsup
fallback, or division by zero occurs in a target or its defining predicates.

Readability and strength: all hypotheses have their usual mathematical
meaning. The four targets cover the full density claim and its two existence
consequences; they are not merely touching lemmas substituted for the result.
The known compact-support, L-infinity duality, vector-valued range, and L1
weak-compactness traps do not arise: this is a local scalar-valued theorem on
finite-dimensional Euclidean space, with no integration or function-space
compactness assertion.

### Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with `1069 notes, 0 problems`.
It printed no warning about this note or these declarations. Its five
proved/open-task warnings concern FGU, GPSM15 and GPSM16 notes; its aggregate
426 upstream-declarations notice is unrelated to an added premise here.
Inspection of the definitions likewise reveals no nullary Prop used as a
hidden theorem hypothesis.

This is a source-fidelity audit, not a fresh compilation or kernel replay.
No other system's comparison or audit test fixtures were read. Only this
comparison was changed; no audit-recording or git-writing command was run.
