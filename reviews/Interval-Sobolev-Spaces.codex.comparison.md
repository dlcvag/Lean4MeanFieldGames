# Fidelity comparison: Interval-Sobolev-Spaces

## Source premises reconstructed before reading Lean

Source checked in the main checkout: `literature/books/foundations/Brezis2011.pdf`,
Chapter 8, §8.2, printed pp. 202–204, and §8.3, printed pp. 217–218.
Only citation/front-matter information was extracted from the note to locate the source;
no Lean or challenge was opened before this reconstruction.

Brezis fixes an open interval I=(a,b), possibly unbounded, with real-valued functions
and Lebesgue measure. For every exponent 1≤p≤∞ and every u in Lᵖ(I), membership
in W¹ᵖ(I) means there exists g in Lᵖ(I) such that, for every φ in C_c¹(I),
∫_I u φ′ = −∫_I g φ. The derivative g is unique almost everywhere. The norm
is ‖u‖p+‖g‖p. Proposition 8.1 asserts completeness for the full exponent range;
its proof embeds u as (u,u′) in Lᵖ×Lᵖ and shows the image is closed.
Reflexivity and separability are additional assertions, not needed for defining
this Banach carrier.

In §8.3 the exponent is explicitly restricted to 1≤p<∞. W₀¹ᵖ(I) is the closure
of C_c¹(I) in W¹ᵖ(I), with the inherited norm, and is Banach. Footnote 10
explicitly declines to define W₀¹∞. For every u in W¹ᵖ(I), Theorem 8.12 says
u belongs to W₀¹ᵖ(I) exactly when its continuous representative vanishes on
∂I. On a bounded interval a<b this means both endpoint values vanish. On a
half-line only the finite endpoint occurs; on ℝ the boundary condition is empty.
Endpoint values concern the continuous representative, never an arbitrary Lᵖ
representative. No constants or quantitative witnesses occur in these statements.

## Verdict and scope

Verdict: PASS

The ten declarations express the note's graph, closure, completeness, inclusion,
and bounded-interval characterization correctly. This is a pass for the disclosed
scope, not a claim to cover all of Proposition 8.1 or the unbounded cases of
Theorem 8.12. The bibliography key ending in `2010` correctly identifies the 2011
book in `bibliography/mfgv10_nn.bib`; the printed citations and PDF were checked.
PDF pages 217 and 232 were also rendered and inspected (printed pp. 202 and 217).

## Source against note; permitted extensions and independent proof sketches

Brezis uses an open interval. The note's Statement explicitly uses an open set
of ℝ. Its final wording “as in Brezis” should be understood as referring to
openness, not to an assertion that Brezis prints the disconnected-domain version.
`pending_decisions.md`, R4, calls for openness, and the implementation is expressly
recorded under 2 December 2026 in `docs/SPEC_CHANGES.md` (the interval Sobolev
carrier entry). Independently, plan.md section 14 permits Sobolev spaces on open
Euclidean domains. The identified use is the interval dual-space constructions
named in Why it matters. I checked the open-set generalization, rather than
assuming connectedness irrelevant:

For an open I⊆ℝ and p≥1, every compactly supported C¹ test and its derivative
belong to L^q(I), where q is conjugate to p, including q=∞ for p=1 and q=1 for
p=∞. Hölder makes the two test integrals continuous linear functionals of the
jet. Their zero sets are closed, so their intersection is a closed subspace of
the Banach sum product. On every component interval the fundamental lemma for
locally integrable functions makes g unique; hence g is unique a.e. on I (there
are at most countably many components). No connectedness is required for these
claims. A compactly supported C¹ function on I extends by zero to a global C¹
function, since its support is a compact subset of the open domain. Conversely
a global test restricts to the source's class. The graph therefore characterizes
weak derivatives, rather than merely imposing some compatible identities.

The set of test jets is itself linear: sums and scalar multiples preserve C¹,
compact support inside I, and the derivative identities. Thus taking its span
adds nothing. Integration by parts puts each test jet in the graph. Since that
graph is closed, taking closure in the ambient product equals taking closure
in the Sobolev graph. Closedness and completeness of the zero space and its
inclusion in the graph follow, for all p≥1.

For p=∞ these arguments still prove exactly the closure properties asserted.
The note explicitly disclaims attribution of this extension to Brezis, including
his footnote 10, and does not extend the endpoint characterization to infinity.
This is a concrete Sobolev-domain/exponent extension under plan.md section 14,
not a newly assumed density theorem. To test this distinction, on (-1,1) the
function 1−|t| has zero endpoint values and belongs to W¹∞, but its derivative
has a jump of size 2 at 0 and cannot be approximated in essential-sup norm by
continuous derivatives: an error below 1 contradicts continuity across 0.
Thus the excluded infinity version of the equivalence really would be false.

For a<b and finite p, the trace equivalence is Brezis 8.12 on precisely that
bounded interval. The existential continuous representative is equivalent to
Brezis's boundary values: two continuous functions on [a,b] equal a.e. on (a,b)
coincide on [a,b] by continuity and the positive measure of every interior
neighborhood. One implication follows by continuous Sobolev embedding applied
to approximating test jets. Conversely the zero-trace approximation of Brezis
8.12 gives convergence of both components in Lᵖ, hence of their sum norm.
The note explicitly labels omission of half-lines and ℝ a stepping stone under
plan.md section 7. It retains p=1; the finite-p restriction is the source's,
not an unexplained loss of a valid endpoint.

## Binder and bundle inventory

Rows below cover outer binders of each declaration separately. Shared inner
binders and bundled fields are then expanded once, with their scope named.
`Fact` stores the displayed inequality; it contains no further assumption.

| Binder or hypothesis | Classification |
|---|---|
| `IntervalJet`: `I : Opens ℝ` | ruled (pending_decisions.md R4; docs/SPEC_CHANGES.md interval carrier entry; plan.md section 14, open-domain proof above) |
| `IntervalJet`: `p : ENNReal` | typing |
| `intervalSobolevGraph`: `I : Opens ℝ` | ruled (pending_decisions.md R4; docs/SPEC_CHANGES.md interval carrier entry; plan.md section 14) |
| `intervalSobolevGraph`: `p : ENNReal` | standing |
| `intervalSobolevGraph`: `[Fact (1 ≤ p)]` and its `out` field | source |
| `intervalSobolevZero`: `I : Opens ℝ` | ruled (pending_decisions.md R4; docs/SPEC_CHANGES.md interval carrier entry; plan.md section 14) |
| `intervalSobolevZero`: `p : ENNReal`, including the disclosed infinity closure | ruled (plan.md section 14; endpoint extension proved above) |
| `intervalSobolevZero`: `[Fact (1 ≤ p)]` and its `out` field | source |
| `mem_intervalSobolevGraph_iff`: `{I : Opens ℝ}` | ruled (pending_decisions.md R4; docs/SPEC_CHANGES.md interval carrier entry; plan.md section 14) |
| `mem_intervalSobolevGraph_iff`: `{p : ENNReal}` | standing |
| `mem_intervalSobolevGraph_iff`: `[Fact (1 ≤ p)]` | source |
| `mem_intervalSobolevGraph_iff`: `x : IntervalJet I p` | source |
| `isClosed_intervalSobolevGraph`: `I : Opens ℝ` | ruled (pending_decisions.md R4; docs/SPEC_CHANGES.md interval carrier entry; plan.md section 14) |
| `isClosed_intervalSobolevGraph`: `p : ENNReal` | standing |
| `isClosed_intervalSobolevGraph`: `[Fact (1 ≤ p)]` | source |
| `instCompleteSpaceIntervalSobolevGraph`: `I : Opens ℝ` | ruled (pending_decisions.md R4; docs/SPEC_CHANGES.md interval carrier entry; plan.md section 14) |
| `instCompleteSpaceIntervalSobolevGraph`: `p : ENNReal` | standing |
| `instCompleteSpaceIntervalSobolevGraph`: `[Fact (1 ≤ p)]` | source |
| `isClosed_intervalSobolevZero`: `I : Opens ℝ` | ruled (pending_decisions.md R4; docs/SPEC_CHANGES.md interval carrier entry; plan.md section 14) |
| `isClosed_intervalSobolevZero`: `p : ENNReal`, including infinity | ruled (plan.md section 14; closure proof above) |
| `isClosed_intervalSobolevZero`: `[Fact (1 ≤ p)]` | source |
| `instCompleteSpaceIntervalSobolevZero`: `I : Opens ℝ` | ruled (pending_decisions.md R4; docs/SPEC_CHANGES.md interval carrier entry; plan.md section 14) |
| `instCompleteSpaceIntervalSobolevZero`: `p : ENNReal`, including infinity | ruled (plan.md section 14; completeness proof above) |
| `instCompleteSpaceIntervalSobolevZero`: `[Fact (1 ≤ p)]` | source |
| `intervalSobolevZero_le_intervalSobolevGraph`: `I : Opens ℝ` | ruled (pending_decisions.md R4; docs/SPEC_CHANGES.md interval carrier entry; plan.md section 14) |
| `intervalSobolevZero_le_intervalSobolevGraph`: `p : ENNReal`, including infinity | ruled (plan.md section 14; integration-by-parts and closure proof above) |
| `intervalSobolevZero_le_intervalSobolevGraph`: `[Fact (1 ≤ p)]` | source |
| `mem_intervalSobolevZero_Ioo_iff`: `{a : ℝ}` | ruled (plan.md section 7, disclosed bounded-interval stepping stone) |
| `mem_intervalSobolevZero_Ioo_iff`: `{b : ℝ}` | ruled (plan.md section 7, disclosed bounded-interval stepping stone) |
| `mem_intervalSobolevZero_Ioo_iff`: `hab : a < b` | source |
| `mem_intervalSobolevZero_Ioo_iff`: `{p : ENNReal}` | standing |
| `mem_intervalSobolevZero_Ioo_iff`: `[Fact (1 ≤ p)]` | source |
| `mem_intervalSobolevZero_Ioo_iff`: `hp_top : p ≠ ⊤` | source |
| `mem_intervalSobolevZero_Ioo_iff`: `x : IntervalJet (a,b) p` | source |
| Endpoint conclusion: `x ∈ intervalSobolevGraph (a,b) p` | source |
| Endpoint conclusion: existential `u_tilde : ℝ → ℝ` | source |
| Endpoint conclusion: `ContinuousOn u_tilde (Icc a b)` | source |
| Endpoint conclusion: `x.fst =ᵐ[volume.restrict (Ioo a b)] u_tilde` | source |
| Endpoint conclusion: `u_tilde a = 0` | source |
| Endpoint conclusion: `u_tilde b = 0` | source |
| Graph carrier and membership equivalence: arbitrary jet `x` | source |
| Graph carrier and membership equivalence: universal `φ : ℝ → ℝ` | source |
| Graph carrier and membership equivalence: `ContDiff ℝ 1 φ` | source |
| Graph carrier and membership equivalence: `HasCompactSupport φ` | source |
| Graph carrier and membership equivalence: `tsupport φ ⊆ I` | source |
| Both test-integral dummy binders: `t : ℝ` | typing |
| Zero-space generating set: arbitrary jet `x` | source |
| Zero-space generating set: existential `φ : ℝ → ℝ` | source |
| Zero-space generating set: `ContDiff ℝ 1 φ` | source |
| Zero-space generating set: `HasCompactSupport φ` | source |
| Zero-space generating set: `tsupport φ ⊆ I` | source |
| Zero-space generating set: `x.fst =ᵐ[volume.restrict I] φ` | source |
| Zero-space generating set: `x.snd =ᵐ[volume.restrict I] deriv φ` | source |
| `Opens` carrier field, in every occurrence of I | ruled (plan.md section 14; docs/SPEC_CHANGES.md interval carrier entry) |
| `Opens.is_open'`, including `isOpen_Ioo` in the endpoint theorem | source |
| `IntervalJet` first coordinate: a real Lᵖ a.e. class | source |
| `IntervalJet` second coordinate: a real Lᵖ a.e. class | source |
| `WithLp 1` product wrapper and its fixed outer exponent 1 | typing |
| Graph submodule `carrier`: all test identities | source |
| Graph submodule `zero_mem'` | typing |
| Graph submodule `add_mem'` (all jets x,y and their membership proofs) | typing |
| Graph submodule `smul_mem'` (all real c, jets x and membership proofs) | typing |
| Zero submodule `carrier`: closure of the test-jet span | source |
| Zero submodule inherited `zero_mem'` | typing |
| Zero submodule inherited `add_mem'` | typing |
| Zero submodule inherited `smul_mem'` | typing |
| Membership proof attached to an element of either submodule subtype | typing |

`IntervalJet` alone has no p≥1 hypothesis: it is only an ambient type alias,
not an assertion of Banachness at p<1. Every Sobolev submodule and every theorem
in scope supplies `[Fact (1 ≤ p)]`. The core source rows for the zero carrier
refer to its finite-p source meaning; its infinity parameter is classified
separately above as the disclosed extension. No project-defined extra structure
or hidden premise occurs in the exported statement closures.

## Definition verdicts, separately

| Definition | Body | Carrier/type | Representatives | Characterization | Choice |
|---|---|---|---|---|---|
| `IntervalJet` | PASS: literal `WithLp 1 (Lp × Lp)` | PASS: real a.e. classes on restricted Lebesgue measure; sum norm for p≥1 | PASS: two Lᵖ quotient classes | PASS: exact sum-product ambient space | PASS: no arbitrary mathematical choice |
| `intervalSobolevGraph` | PASS: every C¹ compactly supported test inside I | PASS: linear subspace of the sum product | PASS: both integrals invariant under a.e. equality | PASS: weak derivative graph, with derivative uniqueness on open I | PASS: coerced representatives cannot change membership |
| `intervalSobolevZero` | PASS: closure of span, with span redundant | PASS: closed submodule with inherited sum norm | PASS: test coordinates specified by a.e. equality | PASS: closure in graph agrees with ambient closure; infinity extension is disclosed | PASS: existential test witnesses do not select a noncanonical value |

These verdicts concern the source range and the explicitly justified extensions.
The Lean docstrings' brief attribution to Brezis must be read together with the
note's explicit finite-p/source qualification. The 4 December Spec-move entry
in `docs/SPEC_CHANGES.md` explains why the definitions now reside in
`lean/AnalysisBase/Spec/Sobolev/Interval.lean`; the note's reference to their
production module is historical location information, not a mathematical difference.

## Note against Lean; witnesses and trap checks

I checked the definitions in the Spec module, all seven theorem/instance
signatures in `lean/AnalysisBase/Sobolev/IntervalDual.lean`, and their current
exported signatures and local closures. There is no challenge for this note.
`mem_intervalSobolevGraph_iff` is a literal unfolding. The closedness theorem
uses the intersection of kernels described above; the completeness instances
use completeness of closed subspaces. The zero-space results actually assert
closedness, completeness, and inclusion, rather than assuming those conclusions.

In the endpoint theorem `u_tilde` may depend on a,b,p and x. Its restriction to
[a,b] is uniquely determined by x.fst; values outside that interval are irrelevant
and may vary. Both endpoints are demanded, and equality is a.e. on the open
interval. No bound, constant, or approximating sequence is improperly made
uniform. The other conclusions have no free numerical constants or witness
choices. Their domain/exponent dependencies are exactly the displayed parameters.

Vacuity: I=(0,1), p=2 and x=0 satisfy both memberships, with representative 0.
Nonzero smooth bumps inside (0,1) give nonzero test jets. The definitions are not
all of the ambient space: (u,g)=(0,1) on (0,1) fails the weak identity against a
nonnegative test of positive integral. Empty I gives the legitimate zero space;
the endpoint result excludes a≥b explicitly.

Junk values: `ContDiff ℝ 1 φ` guarantees differentiability everywhere, so
`deriv φ` is never used as a nondifferentiability fallback. Hölder with compact
support makes both displayed integrands integrable even on unbounded I and at
p=1 or p=∞. Thus integral nonintegrability defaults cannot make the graph
vacuous. The finite Lᵖ class norms are not infinite ENNReal values converted to
zero. There is no division by zero in these target statements.

Known traps: both `HasCompactSupport φ` AND `tsupport φ ⊆ I` are required;
compactness is ambient compactness, not support in a restricted-measure sense.
No assertion identifies (L∞)* with L¹. No vector target silently lacks
completeness: the target is ℝ. No weak subsequence is extracted from L¹
boundedness. The finite-p trace exclusion is mathematically necessary for this
closure, as the cusp example above demonstrates. Readability is standard:
weak derivative, test function, closed subspace, and continuous zero trace.

## Mechanical checks and limits

`python3 tools/mfg.py coherence` completed using the current export. It printed
no warning or failure naming this note or these declarations, and no nullary
Prop warning for their closures. The local closure inspection found only the
three displayed data definitions and proof declarations; proof declarations
are not unproved assumptions. The command exited 1 for 27 unrelated generated
book mismatches and an out-of-date ledger, plus five unrelated open-task warnings
and the aggregate notice of 423 upstream declarations without notes. Those are
not a clean project-wide check, and no files were regenerated.

No other comparison or seeded-test expected result was read. No audit record,
source, note, Lean file, or challenge was changed. This is a source-fidelity
review against the current export, not a new kernel replay or build.

## Comparison form validation

The required read-only check, using the exact tool path supplied in the audit
request, accepted this comparison with `the form is right (PASS)`:

```text
python3 'tools/mfg.py' audit-form reviews/Interval-Sobolev-Spaces.codex.comparison.md
```
