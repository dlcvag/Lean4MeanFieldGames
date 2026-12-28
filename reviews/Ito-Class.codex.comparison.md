# Fidelity audit of Ito-Class

## Premises and quantifiers reconstructed from the source

I used Øksendal, *Stochastic Differential Equations*, the copy registered in
`paper_registry/Oksendal2003.toml` at `literature/books/foundations/Oksendal2003.pdf`.
Page numbers here are printed pages.

* Fix a complete probability space (Chapter 2, pp. 8–10) and the continuous
  version of Brownian motion (§2.2, p. 15). In the scalar construction on
  pp. 22–23 this is real Brownian motion starting at zero, with P and E
  denoting the corresponding probability and expectation. Take any finite
  deterministic times 0 ≤ S < T.
* Definitions 3.1.2–3.1.3 (p. 25) take the history at each t ≥ 0 generated
  by **all** coordinates up to and including t, with null sets included.
  Adaptedness for an increasing family means measurability of the section
  at **every** t for that time's σ-algebra.
* Definition 3.1.4 (p. 25) tests each real function f on [0,∞) × Ω.
  Membership in V(S,T) requires exactly joint Borel × ambient measurability,
  adaptedness, and finite E[∫ from S to T of f(t,ω)² dt]. Only the last
  test is local to the interval. Neither path continuity nor boundedness of
  f is required. The first two tests concern actual functions.
* Section 3.3, p. 34, relaxes (ii) to the existence of a filtration H for
  which B is a martingale and f is adapted. For a specified such H one can
  test membership relative to H. The original definition fixes the Brownian
  history. The extension retains (i) and (iii).

Verdict: PASS

The two definitions recover exactly the image of Definition 3.1.4 in the
interval L² space. The distinction between this image and a test on an
individual function matters. The note states the existential test and
expressly describes the degenerate product outside the source setting.

## Source against note

The registry hash matches the PDF, and `MR2001996` in
`bibliography/mfgv10_nn.bib` identifies the sixth edition. All three
conditions and the citation on p. 25 check out. The Statement at
`vault/AnalysisBase/Stochastic/Ito-Class.md:15–22` changes functions to
classes, fixes the filtration as a parameter, allows general measures and
includes S = T. The interval construction is recorded in
`docs/SPEC_CHANGES.md` (16 December 2026) and the owner's decision ST2 in
`docs/STOCHASTIC_PLAN.md` (17 December) confirms the L² closure design.
The note's reference to awaiting confirmation predates ST2.

To recover §3.1 take the completed space and augmented Brownian history.
No B is needed to test f once the history is given. Fixing a filtration
also serves the several-coordinate use on p. 34. No claim that an arbitrary
filtration is suitable for integration against a given B follows.

The remark about ignoring values outside the interval (line 39) holds for
the **class and integral**. It does not waive the two global conditions
for a particular book representative. For example, on Wiener space with
S = 0, T = 1, change zero just at t = 2 to B₃ − B₂. This is jointly
measurable and has the zero class, but its section at 2 is independent
of the history and nonconstant, hence fails (ii). The zero representative
still witnesses membership. The same distinction applies on a single time
slice inside the interval. Conversely an admissible restriction can be
extended by zero off the interval, preserving both conditions.

## Binders and hypotheses

Shared variables are listed once for both declarations. The submodule laws
are obligations discharged in the body. There is no project structure
argument or separate challenge.

| Binder or hypothesis | Classification |
|---|---|
| S in nonnegative reals, both definitions | source |
| T in nonnegative reals, both definitions | source |
| S = T allowed and no order proof required | ruled (plan.md section 14, restricted measure) |
| Ω, sample type of arbitrary universe | standing |
| mΩ, ambient measurable space on Ω | standing |
| ℱ, filtration supplied independently of B | ruled (docs/SPEC_CHANGES.md, 16 December 2026, §3.1 and plan.md section 14) |
| Filtration.seq, σ-algebra at each t ≥ 0 | source |
| Filtration.mono', increasing with time | source |
| Filtration.le', each σ-algebra contained in mΩ | source |
| P, measure without completeness or probability constraint | ruled (plan.md section 14, general measures) |
| F, candidate real L² class for the restricted product | ruled (docs/SPEC_CHANGES.md, 16 December 2026, itoClass) |
| ∃ f, real process on all nonnegative times and Ω | source |
| Measurable (Function.uncurry f) | source |
| Adapted ℱ f | source |
| ∀ t ≥ 0, section f t measurable for ℱ t | source |
| F agrees with uncurried f product-almost everywhere | ruled (docs/SPEC_CHANGES.md, 16 December 2026, representative convention) |
| Zero witness in zero_mem' | typing |
| F in add_mem', first member with its witness | typing |
| G in add_mem', second member with its witness | typing |
| c in smul_mem', arbitrary real scalar | typing |
| F in smul_mem', member with its witness | typing |

## Note against Lean and definition checks

I checked `lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:61–83` and
the dependency definitions at the pin.

### timeVolume

* **Body — pass.** The coercion from nonnegative reals is a Borel
  embedding onto a closed half-line. By `Measure.comap_apply`, the mass of
  a Borel set A after restriction is the real Lebesgue mass of the image
  of A ∩ [S,T]. The pullback cannot fail its embedding conditions.
* **Carrier — pass.** A measure on the whole nonnegative time axis keeps
  one process type across intervals. Its mass is max(T − S, 0) in real
  arithmetic. Endpoints have zero mass. S = T gives zero, and the extra
  Lean case T < S gives the empty restriction, outside the Statement.
* **Representatives — pass.** The measure uses only the two endpoints,
  with no choice of process or a.e. version.
* **Characterization — pass.** The formula on all Borel sets identifies
  the required dt uniquely, including at S = 0. Half-open elementary
  intervals therefore give the same time integrals.
* **Choice — pass.** No free normalization, fallback or selected witness.

### itoClass

* **Body — pass.** Lines 75–76 require one and the same witness for joint
  measurability, adaptedness and a.e. equality. Mathlib's
  `Probability/Process/Adapted.lean:59` quantifies over every time.
  `Filtration` adds neither right continuity nor completion. The general
  measure argument is direct. Zero, sums and scalar multiples of witnesses
  retain both measurability properties and agree a.e. with the corresponding
  L² operations. This proves all submodule laws without a probability or
  completeness hypothesis.
* **Carrier — pass.** The exponent is 2 and the product order is time
  first. For s-finite P, time is finite and Tonelli applied to the
  nonnegative square identifies the squared norm with the iterated
  integral, even when testing for infinity. Joint measurability into ℝ
  supplies strong measurability. No totalized real integral is used to
  infer finiteness.
* **Representatives — pass.** Changing the representative of F preserves
  the equality test by transitivity. Two candidate witnesses agree a.e.
  on the interval. Neither must coincide pointwise with the representative
  Mathlib displays for F.
* **Characterization — pass.** Each source function gives a class by
  Tonelli and witnesses its membership. Conversely every witness inherits
  finite L² norm by a.e. equality and thus satisfies (iii) for s-finite P.
  The first two tests are explicit. This proves both directions for the
  quotient and explains why the raw-function converse above would be wrong.
* **Choice and junk — pass.** No representative is selected to test
  adaptedness. In Mathlib `MeasureTheory/Measure/Prod.lean:172`,
  `Measure.prod` returns zero for a non-s-finite **second** measure. Then
  L² has one element, witnessed by zero. Counting measure on ℝ cannot be
  s-finite since each finite summand charges at most countably many
  singletons. For f = 1 on [0,1] its iterated square integral is infinite
  and its class is zero. The Statement and the current docstring at
  lines 67–72 explicitly handle this case, as recorded on 19 December
  in `docs/SPEC_CHANGES.md`. It cannot arise for a probability law.

## Stress tests and evidence

On a one-point probability space with constant filtration, f = 1 on
[0,1] gives norm one. On Wiener space the same witness works, and
f(t,ω) = B₁(ω) on [0,1] gives a genuine exclusion. An adapted representative
would agree with B₁ almost surely for almost every t < 1 by Tonelli,
contradicting the positive conditional variance 1 − t. Thus the test is
neither empty nor automatic. There is no derivative, division, support
condition, duality assertion, vector target issue or weak L¹ compactness
argument. The real L² formulation is readable and gives the full class
needed for the integral. There is no theorem witness or hidden estimate.

The note's Behaviour line 32 describes closedness and finite-measure density
as proved. In this checkout `docs/ledger.csv` lists `Ito-Class-Closed` and
`Elementary-Processes-Dense` as stated, with open challenges. This is a
proof-status caveat, independent of the definition. Mathematically, an
L²-convergent sequence admits an a.e. convergent subsequence. Taking its
pointwise limit where it converges and zero elsewhere preserves joint
measurability and each section's measurability by the Cauchy criterion.
This gives closedness even for the general measure. For finite P the
bounded adapted approximation on pp. 27–28 gives density. Neither result
is a premise of the carrier.

`mfg.py coherence` gave no statement warning or nullary Prop here. It
reported stale book and status editions and a project-wide count of 452
upstream declarations without notes. The upstream listing named no
example for Ito-Class. I checked the measure, filtration and adaptedness
semantics directly. The two edition failures concern generated output.
