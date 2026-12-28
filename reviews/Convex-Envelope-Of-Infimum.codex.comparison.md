# Fidelity comparison: Convex-Envelope-Of-Infimum

Source premises reconstructed before opening note or Lean: `literature/books/Tran2021/appendix-L-characterization.tex:20–53,90–107`. The carrier Cvx(R^n) consists of lower semicontinuous extended-real convex functions, with the convention that attainment of minus infinity forces the identically minus-infinity function. The constant plus-infinity function is allowed. Legendre conjugacy is sup over every y in R^n of y dot x minus phi(y). T maps this whole carrier to itself, is involutive on every member, and reverses every pointwise order comparison. For an arbitrarily indexed family of carrier members, the checked infimum is its convex envelope within the lower-semicontinuous convex carrier. Delta at z is zero exactly at z, plus infinity otherwise; affine functions have arbitrary real slope and intercept. Matrices act by usual row-by-column multiplication. The theorem's symmetric invertible matrix is a conclusion about T, not a restriction on the elementary multiplication operation.

Inspected definition: `lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:53`.

| Binder or hypothesis | Classification |
|---|---|
| n, finite Euclidean dimension | typing |
| index type iota and its universe | typing |
| f, indexed family of extended-real functions | source |
| x, evaluation point | source |
| g, candidate minorant | source |
| subtype field: g in CvxClass n | source |
| subtype field: every alpha, g<=f(alpha) pointwise | source |
| alpha, family index | source |
| pointwise inequality: every point y | source |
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

Source against note: line 53 uses the term convex envelope, but the source immediately applies T, whose domain is the lower-semicontinuous convex class, to that envelope. Reading it as the largest minorant in that class is therefore necessary and is explicitly disclosed in the note. The raw family need not itself lie in the class for this construction; the note intentionally allows it and claims the same formula. The source applications have class members.

Note against Lean: the supremum is indexed by all functions g with both membership in CvxClass and g<=f(alpha) for every alpha. The expression takes g(x) only after this global minorant condition; it does not permit a different comparison set at each point by dropping the global condition. The table expands all three class fields and the guarded convexity condition, rather than treating membership as an opaque bundle.

Definition checks: **body PASS**; **carrier PASS**, values in the complete lattice EReal; **representatives PASS**, extensionally equal functions/families produce the same values; **characterization PASS** of the largest lower-semicontinuous convex minorant in the corrected class; **choice PASS**, supremum is canonical and proof components of the subtype do not affect it.

Proof sketch of characterization: constant bottom is always an eligible minorant. The pointwise supremum G of eligible g is below each f(alpha). Suprema preserve l.s.c. and the convex inequality for no-bottom convex functions; if all minorants are bottom, G is bottom, otherwise any no-bottom minorant prevents G from taking bottom. Thus G is itself in the carrier. Every other eligible g lies below G by definition. This establishes largest, not merely some consistent lower bound. With a singleton family already in the class, taking g=f proves equality. For the empty family every carrier function qualifies and constant top forces the envelope to be top. These are legitimate lattice extrema, not junk real infima. No derivative, integral or denominator occurs.

Mechanical check: `mfg.py coherence` printed no warning for this note, and no argument-free Prop warning for its closure. These definitions do not assert an existence theorem or hide a weaker challenge target. No build was needed or run. The compact-support, scalar-duality and L¹ weak-compactness traps do not enter; finite-dimensional real carriers provide all required completeness where norms or duality occur.

Verdict: PASS
