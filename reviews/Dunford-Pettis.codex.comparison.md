# Dunford-Pettis — codex fidelity comparison

Date: 2026-11-27.

Source reconstruction (recorded before opening the production Lean or challenge)

Source: H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Theorem 4.30, p. 115; Problem 23 definition p. 466 and C3 p. 468; checked in `literature/books/foundations/Brezis2011.pdf`. The bibliography key `brezisFunctionalAnalysisSobolev2010` points to this 2011 book; the key suffix is not its publication year. PDF page numbers are printed page numbers + 15.

Standing setting: (Ω, M, μ) is a sigma-finite measure space (Chapter 4 opening, printed p. 89); functions are real valued, and functions equal almost everywhere are identified (p. 90). For every sequence f_n∈L^1 assume: (a) a finite uniform L^1 bound; (b) for every ε>0 there exists δ>0 such that every measurable A with μ(A)<δ has ∫_A|f_n|<ε for all n; (c) for every ε>0 there exists measurable ω with μ(ω)<∞ such that ∫_{Ω\ω}|f_n|<ε for all n. Then there exist one strictly increasing k and g∈L^1 such that ∫ f_{k(n)}h→∫gh for every h∈L^∞. The set theorem is an iff; C3 is exactly this sequential sufficiency statement. The same subsequence works for all tests. Neither condition (b) nor (c) alone substitutes for all three conditions.

Order disclosure: citation metadata/Fidelity citation lines were used to locate the source before this reconstruction; the complete note, production Lean, and challenge were not opened until afterward.

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| universe level | typing | Universe of the measure-space carrier. |
| `α : Type*` | source | Arbitrary underlying set Ω. |
| `MeasurableSpace α` | standing | The source sigma algebra. |
| `μ : Measure α` | source | The source measure, with sigma finiteness retained separately. |
| `SigmaFinite μ` | standing | Chapter 4 p. 89 and explicitly Problem 23 p. 466. |
| `f : ℕ → α → ℝ` | source | Sequence of real representatives. |
| `hf : ∀ n, Integrable (f n) μ` | source | Each sequence member lies in L¹. |
| `hbdd` | source | Uniform finite L¹ bound, required separately from small-set control. |
| `C : ℝ` in `hbdd` | source | Existential finite bound, independent of n. |
| `n : ℕ` in `hf` and `hbdd` | typing | Universal sequence index. |
| `hui : UnifIntegrable f 1 μ` | source | Uniform absolute continuity of the integrals on small sets, condition (b) of Problem 23. |
| ε>0 in the expanded `hui` | source | For every positive tolerance. |
| δ>0 in the expanded `hui` | source | One positive threshold for all sequence terms and sets. |
| index i and set A in the expanded `hui` | source | Uniformity in all terms and all sets of measure at most δ; equivalent to measurable-set version. |
| `htight` | source | Uniform smallness outside one finite-measure set, condition (c). |
| `ε : ℝ` in `htight` | source | Every real tolerance. |
| `0 < ε` in `htight` | source | Only positive tolerances. |
| `s : Set α` in `htight` | source | One existential set chosen before n. |
| `MeasurableSet s` in `htight` | source | The source set ω is measurable. |
| `μ s < ∞` in `htight` | source | The common set has finite measure. |
| `n : ℕ` in `htight` | source | The same s controls every term. |
| `φ : ℕ → ℕ` in the conclusion | source | One existential subsequence before all bounded test functions. |
| `g : α → ℝ` in the conclusion | source | One existential L¹ limit before all tests. |
| `StrictMono φ` | source | Genuine strictly increasing subsequence. |
| `Integrable g μ` | source | The limit lies in L¹, not merely in a larger measure space. |
| `h : α → ℝ` in the conclusion | source | Every real bounded measurable test, up to a.e. equality. |
| `MemLp h ∞ μ` | source | Essential boundedness and a.e. measurability, exactly h∈L∞. |
| `k : ℕ` in the conclusion | typing | Index tending to infinity along the selected subsequence. |
| `x : α` in all integrals | typing | Bound integration variable. |

Verdict: PASS

Source against note. Theorem 4.30 is the set-compactness iff, whereas the precise sequential conclusion here is independently printed in Problem 23 C3. The note identifies that distinction and quotes all three conditions from Problem 23's definition. Its boundedness, small-set condition and finite-measure-tail condition are neither collapsed nor silently weakened. The sigma-finite standing assumption is explicitly retained. This is the full sequential sufficiency theorem; it does not claim to encode the converse set criterion.

Definitions against the source. At the current Mathlib pin, `UnifIntegrable f 1 μ` is convergence to zero, as the allowed set measure tends to zero, of the supremum of all restricted L¹ seminorms. `unifIntegrable_iff` expands it into ∀ε>0 ∃δ>0 ∀i A, μ(A)≤δ → eLpNorm(f_i,1,μ|A)≤ε. `unifIntegrable_iff'` proves equivalence with requiring A measurable. Thus the measurable-hull convention adds no assumption. At exponent 1 these finite restricted seminorms equal the integrals of |f_i|. Strict <ε and <δ in Brezis are equivalent to the non-strict versions by shrinking tolerances/thresholds (for example, start with ε/2 and δ/2). This is not Mathlib's separate `UniformIntegrable` bundle: the needed norm bound is explicitly `hbdd` here.

Note against Lean and quantifiers. A single φ and g precede `∀ h`, so the subsequence cannot be chosen separately for each test. Strict monotonicity implies the index tends to infinity, matching the prose's subsequence. `htight` chooses s after ε and before n, as required. `SigmaFinite μ` validates the identification (L¹)′=L∞ used to call the conclusion weak L¹ convergence; the cited Brezis Theorem 4.14 is on pp. 99–100. Nothing identifies (L∞)′ with L¹.

Mathematical check. Tightness first allows restriction to a common finite-measure set with uniformly small L¹ error. `hbdd` and Markov's inequality make the sets {|f_n|>M} uniformly small in measure, so `hui` makes amplitude truncation uniformly small in L¹. The bounded, finite-support truncations are bounded in L² and have weakly compact images in L¹. The weak-compact approximation criterion of Problem 23 B1, or its diagonal sequential version, gives weak subsequential compactness of the original sequence. Testing the resulting L¹ limit with all L∞ functions is exactly the conclusion. This verifies that both hypotheses needed on an infinite measure space are doing their proper jobs.

Constants and witness dependencies. The norm bound C is uniform in n; δ depends on ε and the family, but not i or A. The tightness set s may depend on ε and the family, but not n. The final φ and g may depend on all input data and are independent of the later h. No universal rate, dimension-only constant or pointwise bound is asserted.

Vacuity and junk integrals. A constant integrable function on a probability space, e.g. f_n=1 on [0,1], satisfies boundedness, uniform integrability (δ=ε) and tightness (s=Ω); φ=id and g=1 work. `hf` makes the absolute-value integrals and all restrictions integrable; `Integrable g` is a conclusion. Every permitted h is a.e. measurable and essentially bounded, so f_n h and gh are integrable by the L¹×L∞ estimate. Consequently neither the hypotheses nor the scalar limits can be satisfied through Bochner integral fallback zeros. Changing representatives affects none of these integrals or properties.

Known-trap stress tests. Boundedness alone does not suffice: f_n=(n+1)1_(0,1/(n+1)) on (0,1) has norm 1 and is tight, but fails `hui` and has no weakly convergent L¹ subsequence (tests away from zero force any limit to be zero, while the constant test retains mass 1). Small-set control without tightness also does not suffice: translates 1_[n,n+1] on ℝ have norm 1 and uniform small-set control, but escape every finite-measure tight set; bounded-support tests force a zero putative limit and the constant test contradicts it. Nor can `hbdd` be omitted: on one atom of measure 1, f_n=n has small-set control and tightness but unbounded norms. Each is correctly excluded by the formal premises. The scalar target avoids unassumed vector-space geometry. There are no derivative or compact-support-density claims. The statement remains readable and has the full source sequential conclusion.

Definitions and closure. At this pin, `MemLp f p μ` is defined as `eLpNorm f p μ < ∞`. Crucially, `eLpNorm` itself is ∞ when f is not almost everywhere strongly measurable; thus `MemLp` includes measurability, not just a numeric bound. For 0<p<∞ the norm is the p-th root of the nonnegative integral of |f|^p; at ∞ it is the essential supremum. `Integrable` explicitly includes almost-everywhere strong measurability and finiteness of the integral of the norm. `Lp` consists of a.e.-equivalence classes with finite norm. These are upstream definitions, not project-defined bundles. The exported local statement closure contains only the theorem, so there are no project structure fields or argument-free assumptions to expand. All assertions involving representatives are a.e.-invariant (a countable intersection handles a sequence). These theorem notes do not require separate definition verdicts; body, carrier, representative independence and choice dependence of the used definitions were nevertheless checked.

Mechanical checks. `python3 -B tools/mfg.py coherence` emitted no warning or failure naming this note, and no argument-free-Prop warning for its closure. Its global exit 1 was caused by “the built book edition is out of date”; three unrelated paper-task warnings and the aggregate notice of 388 undocumented upstream declarations were also printed. This is not a passing global coherence check. Production and challenge exported statement expressions are identical; source signatures and the note’s displayed signature also agree. No new build or kernel replay is claimed.

