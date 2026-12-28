# Fidelity comparison: Legendre-Characterization-Class

Source premises reconstructed before opening note or Lean: `literature/books/Tran2021/appendix-L-characterization.tex:20–53,90–107`. The carrier Cvx(R^n) consists of lower semicontinuous extended-real convex functions, with the convention that attainment of minus infinity forces the identically minus-infinity function. The constant plus-infinity function is allowed. Legendre conjugacy is sup over every y in R^n of y dot x minus phi(y). T maps this whole carrier to itself, is involutive on every member, and reverses every pointwise order comparison. For an arbitrarily indexed family of carrier members, the checked infimum is its convex envelope within the lower-semicontinuous convex carrier. Delta at z is zero exactly at z, plus infinity otherwise; affine functions have arbitrary real slope and intercept. Matrices act by usual row-by-column multiplication. The theorem's symmetric invertible matrix is a conclusion about T, not a restriction on the elementary multiplication operation.

Inspected definition: `lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:40`.

| Binder or hypothesis | Classification |
|---|---|
| n, finite Euclidean dimension | typing |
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

Source against note: the source's first sentence calls the class all l.s.c. convex extended-real functions; its immediately following sentence says only the constant minus-infinity member can attain minus infinity. Those statements are incompatible for the weak extended-real convexity used here. The note explicitly reports this and defines the class satisfying the latter convention, not the literal first sentence in isolation. I checked misprint 34 in `paper_registry/misprints/Tran2021.md` and finding TRAN-APP-C-CVX-CLASS in `paper_registry/Tran2021.toml`. The standing row is the source's explicit line-21 convention, treated as a carrier condition, not a purported consequence of convexity. It is not an unlogged stronger premise slipped into a theorem.

Counterexample validating the documented correction: for n>=1 let phi(0)=-infinity and phi(x)=+infinity for x!=0. Its finite sublevel sets are {0}, so it is lower semicontinuous. The guarded convex inequality holds: mixed opposite-infinity endpoint values are excluded, and the remaining inequalities are automatic. Its conjugate is identically +infinity and its biconjugate identically -infinity. Thus it belongs to the literal first-sentence class but violates the source's next assertions. The note's corrected class excludes it.

Note against Lean: the body has precisely the three conjuncts described, including the disjunction of no-bottom and constant-bottom. No properness requirement excludes constant plus infinity. The ERealConvex body in `lean/AnalysisBase/Spec/Convex/Basic.lean:52` was also inspected; its two opposite-infinity guards are explicit in the table.

Definition checks: **body PASS**; **carrier PASS** as the explicitly corrected class; **representatives PASS**, pointwise functions with no quotient; **characterization PASS** of the documented intended source convention, not of its inconsistent literal first sentence; **choice PASS**, a set predicate with no selection. Constants of both infinities, finite affine functions and point indicators witness nonemptiness. The concave function -|x|² is excluded for positive dimension. Arbitrary suprema stay in the class: if every member is constant bottom the result is bottom; otherwise a no-bottom member prevents bottom values, and convexity/lower semicontinuity persist under suprema. This also verifies the Behaviour claim used by the envelope definition. No partial derivative, integral, or real supremum fallback occurs.

Mechanical check: `mfg.py coherence` printed no warning for this note, and no argument-free Prop warning for its closure. These definitions do not assert an existence theorem or hide a weaker challenge target. No build was needed or run. The compact-support, scalar-duality and L¹ weak-compactness traps do not enter; finite-dimensional real carriers provide all required completeness where norms or duality occur.

Verdict: PASS
