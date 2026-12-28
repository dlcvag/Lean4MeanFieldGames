# Fidelity comparison: Legendre-Characterization-Normalization

## Source premises reconstructed before reading Lean

Source read first: literature/books/Tran2021/appendix-L-characterization.tex. Appendix C fixes real Euclidean space and the class of lower semicontinuous convex extended-real functions, including the two constant infinities, asserting that only the constant bottom can attain minus infinity. Throughout, T maps this class to itself, reverses pointwise order, and T(T(phi)) = phi for every member. The envelope in C.2 is the greatest member below the pointwise infimum. These are standing hypotheses, not conclusions to assume separately. The printed description of the class needs checking against its asserted exclusion of partial minus-infinity functions.

Lemma C.4, lines 133–170: under the same universally quantified delta representation with positive c1 and invertible B, involutivity forces B symmetric, c1=1 and v0=v1, and for every phi and x the resulting formula is T(phi)(x)=phi*(B*x+v0)+v0·x+c0. Parameters are the given ones, not newly selected separately for each phi.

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
| Conclusion binder `φ : ℝⁿ → EReal` | source — every member of the class |
| Conclusion premise `φ ∈ CvxClass n` | source — the stated domain of the transformation |
| Conclusion binder `x : ℝⁿ` | source — every evaluation point |

## Source → note → Lean

`lean/AnalysisBase/Convex/LegendreCharacterizationLemmas/AffineRepresentation.lean:545`
and challenge line 157 have the same signature. The conjunction concludes Bᵀ=B, c₁=1,
v₀=v₁ and the unscaled formula for every φ and x. It constrains the parameters supplied to
`hrep`, not merely some new convenient parameters. The source's informal existential wording
is correctly read as fixing witnesses to its representation before deriving their normalization.

Independent algebraic check: C.3 sends an affine function a·x+C to a delta at
z=(Bᵀ)⁻¹(c₁a−v₀), with height c₀−c₁C+v₁·z. Applying T again and comparing with the original
affine function gives coefficient c₁² on C, so c₁²=1 and positivity gives c₁=1. Comparing
slopes for every a then gives B(Bᵀ)⁻¹=I and v₁=B(Bᵀ)⁻¹v₀. Hence B=Bᵀ and v₁=v₀.
Substitution into C.3 gives the last conjunct. This also corrects the informal source proof's
premature appearance of B instead of Bᵀ before symmetry has been established; the theorem's
statement is unaffected. The source proof's transposition slip is at
`literature/books/Tran2021/appendix-L-characterization.tex:166–170` (the displayed simplification
following c₁=1); it is not used as a premise here. This is a source-proof misprint to add to the source list: the printed `B x` at line 167 should still be `Bᵀ x` at that stage. The list is left unchanged because this audit is restricted to the requested comparison files.

The result is valid also for n=0: the matrix and vector conditions are trivial and varying C
still forces c₁=1. Invertibility and positivity guard the inverses used in the argument.
The final formula itself uses no inverse. The explicit Legendre parameters demonstrate
satisfiability. These are the complete conclusions of Lemma C.4, not a weakened normalization.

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

Verdict: PASS — all three normalization conclusions and the resulting formula match Lemma C.4 on the disclosed class, with no additional assumptions.
