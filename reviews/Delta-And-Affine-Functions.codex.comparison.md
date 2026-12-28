# Fidelity comparison: Delta-And-Affine-Functions

Source premises reconstructed before opening note or Lean: `literature/books/Tran2021/appendix-L-characterization.tex:20–53,90–107`. The carrier Cvx(R^n) consists of lower semicontinuous extended-real convex functions, with the convention that attainment of minus infinity forces the identically minus-infinity function. The constant plus-infinity function is allowed. Legendre conjugacy is sup over every y in R^n of y dot x minus phi(y). T maps this whole carrier to itself, is involutive on every member, and reverses every pointwise order comparison. For an arbitrarily indexed family of carrier members, the checked infimum is its convex envelope within the lower-semicontinuous convex carrier. Delta at z is zero exactly at z, plus infinity otherwise; affine functions have arbitrary real slope and intercept. Matrices act by usual row-by-column multiplication. The theorem's symmetric invertible matrix is a conclusion about T, not a restriction on the elementary multiplication operation.

Inspected definition: `lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:59`.

| Binder or hypothesis | Classification |
|---|---|
| n, finite Euclidean dimension | typing |
| deltaFn: z, support point | source |
| deltaFn: c, real height | source |
| deltaFn: x, evaluation point | source |
| affineFn: a, real Euclidean slope | source |
| affineFn: s, real intercept | source |
| affineFn: x, evaluation point | source |

Source against note: lines 90–98 define D_z and allow addition of every real c; line 238 defines l_a(x)=a dot x. The note correctly uses one affine intercept s rather than the source remark's inconsistent c/s indexing. The source text at lines 238–252 was checked, not inferred from the library.

Note against Lean: deltaFn compares x=z and returns the real c cast to EReal there, plus infinity elsewhere. affineFn computes the real inner product plus s before casting. There is no multiplication by a divergent value or convention about infinity plus negative infinity.

Definition checks: **body PASS** for both; **carrier PASS**, arbitrary finite-dimensional Euclidean points and finite real heights/slopes; **representatives PASS**, these are pointwise functions, no a.e. quotient (a delta value at its support must not be discarded as a null-set change); **characterization PASS**, equality holds at every point; **choice PASS**, classical decidability of equality only implements the case distinction and does not select a datum.

Behaviour proof sketch: the delta's finite sublevel sets are empty or {z}; affine functions are continuous and convex. Both never attain bottom and meet the corrected CvxClass. Conjugating a delta leaves only y=z, giving z dot x-c. Conjugating an affine function gives -s at x=a; for x!=a, taking y=t(x-a) with t tending to infinity makes the conjugate plus infinity. Distinct delta points have different finite domains, and their heights recover c. Distinct slopes/intercepts are recovered by evaluation at zero and basis vectors. Dimension zero is harmless: there is only one point/slope and the real height/intercept still distinguishes functions. These witnesses verify nonvacuity and all Behaviour claims; no integrals or derivatives occur.

Mechanical check: `mfg.py coherence` printed no warning for this note, and no argument-free Prop warning for its closure. These definitions do not assert an existence theorem or hide a weaker challenge target. No build was needed or run. The compact-support, scalar-duality and L¹ weak-compactness traps do not enter; finite-dimensional real carriers provide all required completeness where norms or duality occur.

Verdict: PASS
