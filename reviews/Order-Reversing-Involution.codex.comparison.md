# Fidelity comparison: Order-Reversing-Involution

Source premises reconstructed before opening note or Lean: `literature/books/Tran2021/appendix-L-characterization.tex:20–53,90–107`. The carrier Cvx(R^n) consists of lower semicontinuous extended-real convex functions, with the convention that attainment of minus infinity forces the identically minus-infinity function. The constant plus-infinity function is allowed. Legendre conjugacy is sup over every y in R^n of y dot x minus phi(y). T maps this whole carrier to itself, is involutive on every member, and reverses every pointwise order comparison. For an arbitrarily indexed family of carrier members, the checked infimum is its convex envelope within the lower-semicontinuous convex carrier. Delta at z is zero exactly at z, plus infinity otherwise; affine functions have arbitrary real slope and intercept. Matrices act by usual row-by-column multiplication. The theorem's symmetric invertible matrix is a conclusion about T, not a restriction on the elementary multiplication operation.

Inspected definition: `lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:45`.

| Binder or hypothesis | Classification |
|---|---|
| n, finite Euclidean dimension | typing |
| T, transformation of extended-real functions | source |
| map-preservation clause: every phi | source |
| map-preservation premise: phi in CvxClass | source |
| involution clause: every phi | source |
| involution premise: phi in CvxClass | source |
| order clause: every phi | source |
| order clause: every psi | source |
| order premise: phi in CvxClass | source |
| order premise: psi in CvxClass | source |
| order premise: phi<=psi pointwise | source |
| pointwise order: every evaluation point x | source |
| CvxClass: phi, an extended-real function | source |
| CvxClass field: ERealConvex phi | source |
| CvxClass field: LowerSemicontinuous phi | source |
| CvxClass field: either every phi(x) differs from minus infinity or phi is identically minus infinity | standing |
| ERealConvex: u, first point | source |
| ERealConvex: v, second point | source |
| ERealConvex: t, scalar weight | source |
| ERealConvex: 0<=t | source |
| ERealConvex: t<=1 | source |
| ERealConvex: not (phi(u)=plus infinity and phi(v)=minus infinity) | source |
| ERealConvex: not (phi(u)=minus infinity and phi(v)=plus infinity) | source |
| CvxClass no-bottom branch: every point x | source |

Source against note: the source specifies a map of the carrier into itself and two axioms. The Lean extends T to all functions but separately imposes preservation of the carrier, so only its restriction matters. An arbitrary map on the carrier can be extended to all functions (for example by a fixed carrier value off it); the three clauses inspect no off-carrier values because the preservation clause ensures T(phi) is again in the carrier. The corrected CvxClass convention is explicitly linked in the note.

Note against Lean: all three clauses are present, and the order reversal is T(psi)<=T(phi) under phi<=psi. Involution is equality of functions, not equality at a chosen point. The table expands the full CvxClass closure, including the bottom convention and convexity guards; there is no hidden properness assumption.

Definition checks: **body PASS**; **carrier PASS**, extension to a total map loses no source transformation; **representatives PASS**, maps agreeing on CvxClass satisfy the same predicate; **characterization PASS**, exactly a self-inverse antitone self-map of the class; **choice PASS**, no extension is chosen by this definition. From involution, injectivity and surjectivity on the carrier follow without extra hypotheses.

Vacuity: Fenchel conjugacy gives a witness, including interchange of the two constant infinities. Identity fails order reversal already on the constant functions 0 and 1, so the predicate is not automatic even in dimension zero. The claimed affine modifications in Behaviour are valid: for symmetric invertible B and fixed v,c, define Tf(x)=f*(Bx+v)+v dot x+c. Changing variables q=Bx+v gives (Tf)*(p)=f(B^(-1)(p-v))-v dot B^(-1)(p-v)-c, and substitution p=Bx+v yields T²f=f. Antitonicity follows from conjugacy. Symmetry is essential for that change-of-variables formula. No unproved argument-free Prop is assumed; the universally quantified involution law is a genuine hypothesis about T, as in the source.

Mechanical check: `mfg.py coherence` printed no warning for this note, and no argument-free Prop warning for its closure. These definitions do not assert an existence theorem or hide a weaker challenge target. No build was needed or run. The compact-support, scalar-duality and L¹ weak-compactness traps do not enter; finite-dimensional real carriers provide all required completeness where norms or duality occur.

Verdict: PASS
