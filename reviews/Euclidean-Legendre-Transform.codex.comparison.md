# Fidelity comparison: Euclidean-Legendre-Transform

Source premises reconstructed before opening note or Lean: `literature/books/Tran2021/appendix-L-characterization.tex:20–53,90–107`. The carrier Cvx(R^n) consists of lower semicontinuous extended-real convex functions, with the convention that attainment of minus infinity forces the identically minus-infinity function. The constant plus-infinity function is allowed. Legendre conjugacy is sup over every y in R^n of y dot x minus phi(y). T maps this whole carrier to itself, is involutive on every member, and reverses every pointwise order comparison. For an arbitrarily indexed family of carrier members, the checked infimum is its convex envelope within the lower-semicontinuous convex carrier. Delta at z is zero exactly at z, plus infinity otherwise; affine functions have arbitrary real slope and intercept. Matrices act by usual row-by-column multiplication. The theorem's symmetric invertible matrix is a conclusion about T, not a restriction on the elementary multiplication operation.

Inspected definition: `lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:71`.

| Binder or hypothesis | Classification |
|---|---|
| n, finite Euclidean dimension | typing |
| euclideanLegendre: phi, extended-real function | source |
| euclideanLegendre: x, dual Euclidean vector | source |
| conjugate: y, arbitrary primal point | source |
| matMulVec: B, real n-by-n matrix | source |
| matMulVec: x, coordinate vector | source |
| matrix product: row i | source |
| matrix product: summation column j | source |
| conjugate StrongDual and EuclideanSpace.equiv instances | typing |

Source against note: the conjugate formula is literally the source's supremum of y dot x minus phi(y). Matrices in Theorem C.1 act by the usual column-vector multiplication; symmetry and invertibility are conditions of that theorem, not of this elementary multiplication operation. The note appropriately permits arbitrary B and phi.

Note against Lean: euclideanLegendre calls conjugate on InnerProductSpace.toDual applied to x. Expanding `lean/AnalysisBase/Spec/Convex/Basic.lean:37` gives sup_y ((inner x y : EReal)-phi(y)). Real inner-product symmetry identifies the source's y dot x. matMulVec uses EuclideanSpace.equiv and its inverse around Matrix.mulVec, so the i-th coordinate is sum_j B(i,j)x(j), not multiplication by the transpose. All dual-space structures here are Mathlib's ordinary continuous linear maps; there is no project bundle with extra hypotheses.

Definition checks: **body PASS** for both; **carrier PASS**, EReal accommodates infinite conjugates and finite Euclidean vectors accommodate matrix action; **representatives PASS**, the coordinate equivalence is fixed and its inverse returns the same vector independently of how it is written; **characterization PASS**, exact formulas; **choice PASS**, no arbitrary maximizer or matrix factorization is selected. The noncomputable annotation does not introduce choice of a mathematical value.

At each y the inner product is finite, so subtraction from an infinite phi(y) has a determined extended-real meaning and never forms infinity minus infinity. Constant top conjugates to bottom and constant bottom to top. Conjugating |y|²/2 gives |x|²/2, and the delta and affine computations give further nonvacuous tests. Supremum is in a complete lattice, so there is no unbounded-real-supremum fallback. On the corrected CvxClass Fenchel–Moreau supplies involution, including its two constant exceptional members. Nothing here asserts L-infinity duality or chooses an a.e. representative.

Mechanical check: `mfg.py coherence` printed no warning for this note, and no argument-free Prop warning for its closure. These definitions do not assert an existence theorem or hide a weaker challenge target. No build was needed or run. The compact-support, scalar-duality and L¹ weak-compactness traps do not enter; finite-dimensional real carriers provide all required completeness where norms or duality occur.

Verdict: PASS
