# Fidelity comparison: Legendre-Characterization-From-Delta-Representation

## Source premises reconstructed before reading Lean

Source read first: literature/books/Tran2021/appendix-L-characterization.tex. Appendix C fixes real Euclidean space and the class of lower semicontinuous convex extended-real functions, including the two constant infinities, asserting that only the constant bottom can attain minus infinity. Throughout, T maps this class to itself, reverses pointwise order, and T(T(phi)) = phi for every member. The envelope in C.2 is the greatest member below the pointwise infimum. These are standing hypotheses, not conclusions to assume separately. The printed description of the class needs checking against its asserted exclusion of partial minus-infinity functions.

Lemma C.3, lines 104–129: fix real c0,c1 with c1>0, invertible B and v0,v1, and assume the delta formula for every z,c,x. Then for every phi in the class and every x, T(phi)(x)=c1*phi*((B^T*x+v0)/c1)+v1·x+c0. The same parameters work for all phi and x. No regularity/properness restriction on phi beyond the class is imposed.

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
| `c₀ : ℝ` | source — arbitrary real constant, not required positive |
| `c₁ : ℝ` | source — scale parameter |
| `B : Matrix (Fin n) (Fin n) ℝ` | source — real square matrix |
| `v₀ : ℝⁿ` | source — first translation/slope vector |
| `v₁ : ℝⁿ` | source — second translation/slope vector |
| `hc₁ : 0 < c₁` | source — strictly positive scale |
| `hB` (named `_hB` in C.3): `IsUnit B.det` | source — invertibility; over ℝ equivalent to nonzero determinant |
| `hrep`: the displayed delta representation for every z,c,x | source — the premise of C.3 and C.4, not an extra premise of C.1 or C.5 |
| `z : ℝⁿ` quantified within `hrep` | source — all delta locations |
| `c : ℝ` quantified within `hrep` | source — all finite delta heights |
| `x : ℝⁿ` quantified within `hrep` | source — all evaluation points |
| `φ : ℝⁿ → EReal` | source — arbitrary function to which the formula is applied |
| `hφ : φ ∈ CvxClass n` | source — the class membership specified in C.3 |
| Conclusion evaluation point `x : ℝⁿ` | source — every point, independent of the fixed parameters |

## Source → note → Lean

`lean/AnalysisBase/Convex/LegendreCharacterizationLemmas/AffineRepresentation.lean:305`
matches challenge line 137 and the note's formula exactly. The transpose is on B, the argument
of φ* is c₁⁻¹ Bᵀx+c₁⁻¹v₀, the output affine term uses v₁, and c₀ is added after the
positive scaling. All parameters are fixed before φ and x are quantified. There are no new
output constants. Although the proof does not need matrix invertibility, the source explicitly
assumes it, so `_hB` is a source premise rather than excess.

The representation premise is appropriate for this preparatory lemma: C.5 separately obtains
it from `hT`, and C.1 does not assume it. This is not the final characterization disguised as a
conditional lemma. No properness hypothesis excludes top/bottom or other class members.
Independent derivation: for a proper φ, use its finite domain and express φ as the closed
envelope of the deltas D_z+φ(z). Apply C.2 and the assumed delta formula. The supremum becomes
sup_z(⟨z,Bᵀx+v₀⟩−c₁φ(z))+⟨v₁,x⟩+c₀, giving the stated formula by c₁>0.
Points outside the finite domain contribute bottom to the conjugate. Constant infinities
are handled separately. In the inspected proof, `toReal` occurs only on points proved finite
(the subtype excludes top and properness excludes bottom), so it does not replace infinity
by zero.

The note's vacuity paragraph says no division appears, but its actual Statement and Lean do
contain c₁⁻¹. This is a minor explanatory error, not a defect in the Statement: `hc₁` explicitly
excludes zero. Positive real multiplication of either infinite value has its ordinary
extended-real meaning, and adding the finite affine term creates no opposite-infinity sum.
The Legendre witness has B=I,c₁=1,c₀=0,v₀=v₁=0. Dimension zero is valid here because the affine
height formula is a premise, not something inferred from arbitrary scalar involutions.

The transform unfolds through `euclideanLegendre` and `conjugate` to
sup_y (⟨x,y⟩−φ(y)), with the finite real inner product cast to `EReal` before subtraction.
The continuous dual equals the full linear dual in this finite-dimensional setting; no
L-infinity duality identification is being made. `matMulVec` is the standard coordinate
matrix action transported by `EuclideanSpace.equiv`. Thus its body, carrier, representative
independence, characterization and lack of arbitrary choice all pass. There is no coercion
of an infinite conjugate to a real number. Constant top has conjugate bottom and constant
bottom has conjugate top, with legitimate extended-real values.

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

Verdict: PASS — Lemma C.3 is stated with its exact parameters and quantifier dependencies; positive scaling guards the inverse and all extended-real operations.
