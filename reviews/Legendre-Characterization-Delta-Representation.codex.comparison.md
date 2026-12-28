# Fidelity comparison: Legendre-Characterization-Delta-Representation

## Source premises reconstructed before reading Lean

Source read first: literature/books/Tran2021/appendix-L-characterization.tex. Appendix C fixes real Euclidean space and the class of lower semicontinuous convex extended-real functions, including the two constant infinities, asserting that only the constant bottom can attain minus infinity. Throughout, T maps this class to itself, reverses pointwise order, and T(T(phi)) = phi for every member. The envelope in C.2 is the greatest member below the pointwise infimum. These are standing hypotheses, not conclusions to assume separately. The printed description of the class needs checking against its asserted exclusion of partial minus-infinity functions.

Proposition C.5, lines 174–182 and 314–340: there exist real c0, positive c1, invertible matrix B and vectors v0,v1, depending only on T, such that for every z,x and every real c, T(D_z+c)(x)=(Bz+v1)·x+v0·z−c1*c+c0. D_z is zero at z and plus infinity elsewhere. The proof applies affine geometry in dimension n+1; its need for n≥1 must be checked explicitly.

## Binder and hypothesis inventory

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
| `hn : 1 ≤ n` | standing — positive Euclidean dimension, made explicit and justified by the n=0 counterexample in the note |
| Existential `c₀ : ℝ` | source — real intercept depending only on T |
| Existential `c₁ : ℝ` | source — height scale depending only on T |
| Existential `B : Matrix (Fin n) (Fin n) ℝ` | source — spatial matrix depending only on T |
| Existential `v₀ : ℝⁿ` | source — height-row vector depending only on T |
| Existential `v₁ : ℝⁿ` | source — spatial translation depending only on T |
| Conclusion `0 < c₁` | source — positivity is proved, not assumed |
| Conclusion `IsUnit B.det` | source — invertibility is proved, not assumed |
| Universal conclusion binder `z : ℝⁿ` | source — every delta location |
| Universal conclusion binder `c : ℝ` | source — every real height |
| Universal conclusion binder `x : ℝⁿ` | source — every evaluation point |

## Source → note → Lean

`lean/AnalysisBase/Convex/LegendreCharacterizationLemmas/AffineRepresentation.lean:140`
matches challenge line 122. Its entire tuple of five parameters is existentially quantified
before z,c,x. The target assumes only `hT` and positive dimension; it does not assume a delta
representation, line preservation, or a fixed proposition asserting Proposition C.5. The
formula has Bz+v₁ as slope and v₀·z−c₁c+c₀ as intercept, exactly as in the source and note.
The Statement correctly allows c₀ of either sign; the summary's compressed wording should
not be read as requiring c₀>0.

Independent proof check: C.6 identifies delta/affine parameters uniquely. The parameter map
G₁ on ℝⁿ×ℝ is an injective map preserving whole lines (via the segment result and its inverse).
Affine geometry yields an affine map with invertible linear part. Varying only height keeps
the affine slope fixed; its block form is (z,c)↦(Bz+v₁,v₀·z−c₁c+c₀). Invertibility of the
full block triangular map gives invertible B and nonzero c₁; strict reversal of the order
on heights gives c₁>0. The proof may choose parameter witnesses internally, but the statement
uses only an existential and does not depend on which `Classical.choose` was taken.

`deltaFn` has finite height c at z and top elsewhere. `matMulVec` is ordinary matrix action
in Euclidean coordinates. Their bodies, carriers and representative independence pass;
no derivative, integral, division or infinity-to-real conversion is in this target. The
Legendre transform supplies B=I,c₁=1,c₀=0,v₀=v₁=0, so none of its conclusions is vacuous.

The positive-dimension condition is essential, not an arbitrary omitted endpoint. In dimension
zero all functions are scalar extended-real values. Define T(r)=−r/2 for r≥0 and T(r)=−2r
for r<0, swapping infinities. This is decreasing and involutive but not affine in r: T(0)=0,
T(1)=−1/2 and T(−1)=2. It has neither the C.5 linear height representation nor the C.1
form c₀−r. The note explicitly records this convention and counterexample. For positive n,
the affine-geometry argument is in dimension n+1≥2. No higher dimension restriction is added.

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

Verdict: PASS — Proposition C.5 is obtained from the actual involution hypotheses, with one globally valid parameter tuple and the necessary positive-dimension convention.
