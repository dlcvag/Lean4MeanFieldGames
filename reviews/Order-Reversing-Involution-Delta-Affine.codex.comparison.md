# Fidelity comparison: Order-Reversing-Involution-Delta-Affine

## Source premises reconstructed before reading Lean

Source read first: literature/books/Tran2021/appendix-L-characterization.tex. Appendix C fixes real Euclidean space and the class of lower semicontinuous convex extended-real functions, including the two constant infinities, asserting that only the constant bottom can attain minus infinity. Throughout, T maps this class to itself, reverses pointwise order, and T(T(phi)) = phi for every member. The envelope in C.2 is the greatest member below the pointwise infimum. These are standing hypotheses, not conclusions to assume separately. The printed description of the class needs checking against its asserted exclusion of partial minus-infinity functions.

Lemma C.6, lines 186–230: for every z and real c there exist a vector a and real s with T(D_z+c)(x)=a·x+s for all x; conversely for every a,s there exist z,c with T(a·x+s)=D_z+c as functions. Witnesses may depend on the input delta/affine function and on T, but not on the evaluation point. No positive dimension is used in the printed statement.

## Binder and hypothesis inventory

Common rows apply to both directions; the remaining rows distinguish their inputs and witnesses.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing — dimension of the real Euclidean space |
| `T : (ℝⁿ → EReal) → (ℝⁿ → EReal)` | typing — total extension of the source map; only class inputs are constrained |
| `hT : IsOrderReversingInvolution T` | source — the standing assumptions of Theorem C.1 |
| `hT.1`: for every `φ ∈ CvxClass n`, `T φ ∈ CvxClass n` | source — the source declares a self-map of the class |
| `hT.2.1`: for every `φ ∈ CvxClass n`, `T (T φ) = φ` | source — involution on the class |
| `hT.2.2`: for every `φ`, every `ψ`, their class memberships and `φ ≤ ψ` imply `T ψ ≤ T φ` | source — reversal of pointwise order |
| Binder `φ` inside the closure, involution and order-reversal conjuncts | source — every member of the source class |
| Premise `φ ∈ CvxClass n` inside those conjuncts | source — restricts the assertions to the declared domain |
| Binder `ψ` inside order reversal | source — every second class member |
| Premise `ψ ∈ CvxClass n` inside order reversal | source — the second function belongs to the domain |
| Premise `φ ≤ ψ` inside order reversal | source — the pair to which reversal applies |
| `CvxClass`: convexity of each class member (`ERealConvex`) | standing — convex functions; no hidden smoothness |
| `CvxClass`: lower semicontinuity of each class member | standing — Appendix C opening convention |
| `CvxClass`: each member either avoids bottom everywhere or is constant bottom | ruled (plan.md section 7, Restricted statements and project lemmas) — explicitly disclosed corrected class; misprint 34 in paper_registry/misprints/Tran2021.md and finding TRAN-APP-C-CVX-CLASS |
| `ERealConvex` binder `u` | standing — every first endpoint of a convex combination |
| `ERealConvex` binder `v` | standing — every second endpoint of a convex combination |
| `ERealConvex` binder `t : ℝ` | standing — every convex-combination weight |
| `ERealConvex` premise `0 ≤ t` | standing — includes the zero endpoint |
| `ERealConvex` premise `t ≤ 1` | standing — includes the unit endpoint |
| `ERealConvex` premise excluding `F u = top` and `F v = bottom` | standing — undefined mixed-infinity sum; automatic for the corrected class |
| `ERealConvex` premise excluding `F u = bottom` and `F v = top` | standing — the other ordering; automatic for the corrected class |
| Delta-to-affine input `z : ℝⁿ` | source — arbitrary delta location |
| Delta-to-affine input `c : ℝ` | source — arbitrary finite height |
| Delta-to-affine output `a : ℝⁿ` | source — existential slope |
| Delta-to-affine output `s : ℝ` | source — existential finite intercept |
| Affine-to-delta input `a : ℝⁿ` | source — arbitrary slope |
| Affine-to-delta input `s : ℝ` | source — arbitrary finite intercept |
| Affine-to-delta output `z : ℝⁿ` | source — existential delta location |
| Affine-to-delta output `c : ℝ` | source — existential finite height |
| Evaluation point `x` in the two function equalities and defining functions | source — equality everywhere, not just at the support |

## Source → note → Lean

The two targets at `lean/AnalysisBase/Convex/LegendreCharacterizationLemmas/Basic.lean:538`
and line 547 match the challenge at lines 50 and 59. They assert both directions of Lemma C.6,
with equality of functions. In the first direction a,s may depend on T,z,c; in the second
z,c may depend on T,a,s. No witness depends on the eventual evaluation point. No surjectivity,
continuity or existing affine representation of T is assumed.

`deltaFn z c` is exactly c at z and top elsewhere; `affineFn a s` is the real inner product
plus s, cast to `EReal` (specification lines 59–67). Their carriers and bodies match D_z+c and
l_a+s, including the off-support value. They are representative-independent; the classical
case split only decides point equality and does not choose function values. There is no
extended-real indeterminate addition: c and s are real. Both functions belong to the class.

Independent check of the rigidity argument: the preimage of a finite-height delta cannot be
top or bottom, because an order anti-isomorphism swaps these extremes. If that preimage
were not affine, two affine minorants with distinct slopes would have images above the same
delta. Such nonextreme images are deltas at the same point and are therefore comparable;
order reflection would make distinct-slope affine functions comparable, a contradiction.
Conversely, an image of an affine function which is not a delta has two distinct points of
finite value (after excluding extremes). Delta majorants there have affine preimages below
the original affine function, hence parallel and comparable; their deltas at distinct points
are incomparable, again a contradiction. This supplies both conclusions, not just closure.
For n=0 each finite function is both affine and delta, and a decreasing bijection of the
extended real line preserves its finite elements, so no positive-dimension hypothesis is needed.
For the Legendre witness the outputs are a=z,s=−c and z=a,c=−s, respectively.

## Definitions, source correspondence and independent checks

The citation key `tranHamiltonJacobiEquationsTheory2021` resolves in
`bibliography/mfgv10_nn.bib` to Tran's 2021 AMS book. The indicated TeX passage was read directly.
The local definition closure was inspected, rather than trusting the names of its predicates.
`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:41` defines the class, and line 47
defines the three conjuncts of `IsOrderReversingInvolution`. In particular, it does not assume
the representation theorem, preservation of delta functions, or affinity of parameter maps.
An arbitrary map on the class extends to all functions (for example by setting its value off
the class to zero); the closure conjunct keeps every subsequent application inside the class.
Thus this total-function carrier does not impose an extra mathematical condition.

The source's printed class description is defective, as already recorded in misprint 34 and
`paper_registry/Tran2021.toml` finding `TRAN-APP-C-CVX-CLASS`. For n≥1 the function equal to
−∞ at 0 and +∞ elsewhere has a closed convex epigraph but is not constant bottom; its
biconjugate is constant bottom. The note explicitly uses the corrected class, not the literal
larger class. This audit accepts the disclosed restriction under section 7, and does not claim
that the uncorrected printed assertion has been proved. On the corrected class the convexity
inequality agrees with ordinary epigraph convexity: for nonnegative weights only finite/top
values are mixed, while the constant-bottom case is separate. Weights 0 and 1 produce the
usual endpoint inequalities. There is no hypothesis about differentiability or integrability.

Definition checks for this theorem's closure: **body — PASS** for the explicit class and
order-reversing involution just described; **carrier — PASS**, real Euclidean space and the
full extended reals, including constant top and bottom; **representative independence — PASS**,
these are pointwise functions, not equivalence classes; **characterization — PASS for the
explicitly corrected class**, not for the defective literal source class; **arbitrary choice —
PASS**, no choice-defined parameter map or zero fallback occurs in the statement. The
`noncomputable` markers on suprema and coordinate equivalences do not specify arbitrary values.

The Legendre transform is a genuine witness to `hT`: the finite-dimensional Fenchel–Moreau
theorem gives involutivity on proper closed convex functions; constant top and bottom are
exchanged directly. It reverses order by reversing each term in the defining supremum.
Thus the assumptions are satisfiable and do not smuggle in the desired classification.
Neither the compact-support trap, the L-infinity duality trap nor weak compactness in L1 is
involved. The real finite-dimensional target is explicit.

## Mechanical warnings and scope of verification

The existing production/challenge exports were read without rebuilding. Applying the same
`coherence.disguised_theorems` check used by `mfg.py coherence` to this note produced no
argument-free-Prop warning. Its listed local definition closure was also checked against the
source files. Generated proof constants in that closure are typing witnesses, not additional
premises. No full coherence run, build, audit-recording command or commit was performed.
No other system's comparison was read. `mfg.py audit-form` is the final form check.

Verdict: PASS — both quantified delta/affine correspondence assertions match Lemma C.6, including finite witnesses and equality at all points.
