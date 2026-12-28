# AG-Fixed-Trace-Compactness

## Premises and quantifiers from the manuscript

I read `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex` first. Lines
362–417, 611–635 and 726–739 fix a bounded simply connected Lipschitz planar
domain Ω, an integrable signed flux of zero arclength mean, one boundary
primitive and a W¹,¹ lifting b of that trace with integrable TD²b. Traces are
in L¹. Lines 1102–1145 take B to consist of ψ ∈ W¹,¹ with ψ − b ∈ W¹,¹₀
and TD²ψ a finite planar vector Radon measure on Ω. Its variation mass divided
by π is the energy. Weak-* convergence is against C₀(Ω; ℝ²).

For every sequence in B with one uniform bound on the variation masses,
the proposition at 1248–1281 subtracts P₀ψₙ from each term. P₀ vanishes
off disks and projects along the zero-trace quadratic by the integral
formula at 944–961 on disks. Every normalized term remains admissible and
preserves the measure and energy. There exist one subsequence and one
normalized limit in B with strong W¹,¹ convergence of the normalized terms
and weak-* convergence of the original measures along that subsequence.

The intermediate step at 1283–1307 starts with a **uniform W¹,¹ bound**
already obtained by coercivity, a uniform variation bound and common trace.
BD compactness for the rotated gradients (912–924) and Poincaré on differences
give a strongly convergent subsequence. Closedness (1177–1231) then identifies
the limit. The example at 926–942 rules out deducing the initial norm bound
from energy and trace alone on a disk.

The authors’ revised `main_lipschitz_final.tex` (21 December, SHA-256 `70a5d998a3a075ee0555b01636b68217e134234b85bba8393d90619044926156`)
isolates the step at 954–969 as `cl:fixed_trace_compactness`. On **any bounded
Lipschitz domain**, for every sequence uₙ ∈ W¹,¹ with one common trace,
each TD²uₙ a finite vector measure, and supₙ (‖Duₙ‖₁ + |TD²uₙ|(Ω)) finite,
there exists a subsequence converging strongly in W¹,¹. This claim assumes
neither normalization nor a bound on ‖uₙ‖₁. It requires no flux or lifting
data and promises no weak-* statement. Lines 396–408 define W¹,¹₀ by closure
of smooth compactly supported functions and identify it with the trace kernel.

Verdict: PASS

The hypotheses give the common trace and exactly the two uniform controls
used in the claim. The conclusion gives one genuine subsequence with a
strong Sobolev limit. It does not assume compactness or require normalization.

## Source, note and Lean

The citekey matches `bibliography/mfgv10_nn.bib:16356`. The 29 November
archive matches the hash at `paper_registry/AshrafyanGomes2026.toml:6–7`.
Its lines 954–962 concern the projection, and it has no separately labelled
claim. I checked the new claim directly in the separate 21 December source
identified above, including the uses at 1028–1030 and 1294–1299. The change
is recorded in `docs/SPEC_CHANGES.md:1674–1686`. The earlier manuscript
already uses the argument at 990–1006 and 1287–1303. The note correctly
attributes the standalone formulation to the revision.

**Citation correction.** The title at
`vault/Papers/AshrafyanGomes2026/AG-Fixed-Trace-Compactness.md:3`
places the claim in §4.4. The revised manuscript's five subsection headings
in §4 start at 605, 642, 732, 773 and 913. The claim at 954 is in **§4.5,
Normalization and coercivity**. Section 4.4 concerns kernel geometry.
Proposition 4.4 is the subsequent coercivity proposition. The note's
Fidelity section gives the right claim label and lines 954–962, so this
title error leaves the source assertion and the comparison unambiguous.

The note replaces the bound on the sum by two uniform bounds. With
nonnegative terms, one bound works for each term, and conversely their sum
is bounded by C + M.toReal. Testing a finite variation bound is equivalent
to asking for a representing measure with bounded mass. The common trace
is imposed on every pair. There is no prescribed numerical trace, no
normalization, and no bound on a full Hessian. The note explicitly allows
disconnected open sets. The argument below verifies that extension.

In `examples/AshrafyanGomes2026/`, the signature of
`CrowdCollision.fixedTrace_compactness` at
`Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:602–608` matches
`lean/Papers/AshrafyanGomes2026/TraceCompactness.lean:29–35` verbatim.
The current comparison export lists the target as passed. Its wrapper
calls `Coerc.compactness_W11` in `Compactness.lean:71` with the same data.
The challenge definitions agree with `Spec/Definitions.lean`.

## Binders and predicates

The first table follows the theorem. The second expands its project
predicates. The latter are definitions without additional structure fields.
In particular `DenseAssumptions` is absent.

| Binder or hypothesis | Classification |
|---|---|
| Ω, planar set allowing disconnected open sets | ruled (plan.md section 14) |
| hΩ, Ω open | standing |
| hb, Ω bounded | source |
| hL, HasLipschitzBoundary Ω | source |
| us, sequence indexed by ℕ of real functions represented on the plane | source |
| hu, every n has MemW11 Ω (us n) | source |
| htr, every first index n | source |
| htr, every second index m | source |
| htr, MemW110 Ω (us n − us m) | source |
| M, one extended nonnegative mass bound | source |
| hM, M strictly below infinity | source |
| hT, for every n the TD2Variation is at most M | source |
| C, one real gradient bound | source |
| hg, for every n | source |
| hg, existence of first gradient component g₁ for this n | source |
| hg, existence of second gradient component g₂ for this n | source |
| hg, g₁ integrable on Ω | standing |
| hg, g₂ integrable on Ω | standing |
| hg, HasWeakGrad Ω (us n) g₁ g₂ | source |
| hg, integral of √(g₁² + g₂²) bounded by C | source |
| Conclusion, existence of φ from ℕ to ℕ | source |
| StrictMono φ | source |
| Existence of one limit function u | source |
| TendstoW11 along n ↦ us (φ n) with limit u | source |

| Binder or hypothesis | Classification |
|---|---|
| Boundary, every x in the frontier of Ω | standing |
| Existence of an affine Euclidean isometry e for x | standing |
| Existence of a scalar graph function f for x | standing |
| Existence of a nonnegative Lipschitz bound L for x | standing |
| Existence of a radius r for x | standing |
| LipschitzWith L f | standing |
| r strictly positive | standing |
| Equality with the strict epigraph in the transformed ball | standing |
| MemW11, integrability of each us n | standing |
| MemW11, existence of first weak component | standing |
| MemW11, existence of second weak component | standing |
| MemW11, integrability of first component | standing |
| MemW11, integrability of second component | standing |
| MemW11, HasWeakGrad for this pair | standing |
| HasWeakGrad, for every scalar test | standing |
| HasWeakGrad, x integration by parts | standing |
| HasWeakGrad, y integration by parts | standing |
| IsTestFn, smooth on the plane by extension by zero | standing |
| IsTestFn, compact support | standing |
| IsTestFn, topological support contained in Ω | standing |
| MemW110, integrability of the pairwise difference | standing |
| MemW110, existence of first limiting gradient component | standing |
| MemW110, existence of second limiting gradient component | standing |
| MemW110, integrability of first limiting component | standing |
| MemW110, integrability of second limiting component | standing |
| MemW110, existence of an approximating sequence | standing |
| MemW110, every approximant is an IsTestFn on Ω | standing |
| MemW110, integral of the three absolute errors tends to zero | standing |
| TD2Variation, supremum over first smooth test component Φ₁ | standing |
| TD2Variation, supremum over second smooth test component Φ₂ | standing |
| TD2Variation, for every p the sum of their squares is at most one | standing |
| TendstoW11, existence of first gradient component sequence | standing |
| TendstoW11, existence of second gradient component sequence | standing |
| TendstoW11, existence of first limit component | standing |
| TendstoW11, existence of second limit component | standing |
| TendstoW11, u integrable | standing |
| TendstoW11, first limit component integrable | standing |
| TendstoW11, second limit component integrable | standing |
| TendstoW11, weak gradient identities at the limit | standing |
| TendstoW11, every selected term integrable | standing |
| TendstoW11, every selected first component integrable | standing |
| TendstoW11, every selected second component integrable | standing |
| TendstoW11, weak gradient identities for every selected term | standing |
| TendstoW11, integral of all three absolute differences tends to zero at infinity | source |

## Definition checks

- **Body — pass.** Challenge lines 263–276 describe local Lipschitz graph
  charts in the Euclidean plane. A graph given only on the local interval
  extends with the same Lipschitz constant, so a global f costs nothing.
  Lines 114–134 encode W¹,¹ by the two integration-by-parts identities and
  W¹,¹₀ by smooth approximation in function and both gradient components.
  Passing those identities to the L¹ limit forces the limiting pair to be
  the weak gradient even though `MemW110` does not repeat that equation.
  The trace kernel identification therefore gives precisely common trace.
- **Carrier — pass.** Lines 164–165 and 186–188 pair TD² with a vector
  test using 2Φ₁,xy + Φ₂,xx − Φ₂,yy and the Euclidean unit bound. The
  extended nonnegative supremum is finite by hM and hT. The gradient bound
  is Euclidean too. At 300–307 `TendstoW11` sums absolute component errors.
  For z in the plane, ‖z‖₂ ≤ ‖z‖₁ ≤ √2 ‖z‖₂, so it describes precisely
  strong convergence in the required topology.
- **Representatives — pass.** Tests are globally smooth with compact
  topological support inside Ω. Integration against them and convergence
  in L¹ are invariant under a.e. changes in Ω and all changes outside Ω.
  Weak gradients are unique a.e. The gradients in hu, hg and the conclusion
  cannot encode different derivatives.
- **Characterization — pass.** Negating a unit test accounts for both signs
  despite `ofReal`. By density of interior smooth tests in C₀, a finite
  supremum gives a bounded functional there. Riesz representation identifies
  its norm with the total variation of the unique measure on Ω, as proved
  in `RelaxedEnergy.lean:34–43`. This uses no identification of the dual of
  L∞ with L¹. A strictly increasing index map selects an actual subsequence.
  The limit is required to be Sobolev, and the same subsequence works for
  both components and the functions.
- **Choice and junk values — pass.** Test derivatives exist and are bounded
  with compact support. All functions and candidate gradients used in the
  norm integrals are integrable. In particular √(g₁² + g₂²) is dominated
  by abs(g₁) + abs(g₂). A negative C cannot satisfy hg. M = ∞ is expressly
  excluded. No arbitrary selection or zero fallback can force convergence.

## Generality, dependence and nonvacuity

The rotated gradients have BD norm at most C + M.toReal/√2 by the
symmetric-gradient identity at revised lines 921–929. The compact embedding
of BD on bounded Lipschitz domains yields a single strongly L¹ convergent
subsequence of these planar fields. For disconnected Ω, the same local
charts work. A bounded set with such boundary has only finitely many
components. Otherwise points from distinct components accumulate in the
compact closure. An interior ball, or a smaller graph box at a boundary
point with connected epigraph portion, precludes that accumulation. One
can thus extract on each component successively. On the empty set all
norms vanish. Poincaré for zero-trace differences follows even by extending
the approximants by zero into one enclosing box. It makes the selected
functions Cauchy in L¹. Completeness and passage to the weak derivative
identities finish the argument. Mere L¹ boundedness would not suffice.

The two bounds are independent of n. Charts may vary with the boundary
point. The Poincaré constant can depend only on the enclosing box, hence
on Ω. The subsequence and limit may depend on the whole input sequence.
No uniform rate or canonical choice is promised. The compactness claim
is the full one in the revision, distinct from the subsequent assertions
about normalization and measures.

On the unit disk take uₙ = x + (−1)ⁿ(x² + y² − 1)/2. All traces equal x,
the variation vanishes and C = 2π suffices. The two parity subsequences
have different limits. Replacing (−1)ⁿ by n destroys the gradient bound
and compactness while retaining trace and zero variation. Constants uₙ = n
instead violate only common trace. These examples test the readable
distinction between the hypotheses and the strength of the conclusion.

## Mechanical checks

`mfg.py coherence` reported no warning for this note or declaration and no
argument-free Prop in the closure. It reported three other stale book
entries and an outdated ledger. No generated record was changed.
