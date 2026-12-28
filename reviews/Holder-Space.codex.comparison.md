# Codex fidelity comparison

## Source premises reconstructed before reading the note or Lean

Read the local sources first: `literature/books/foundations/GilbargTrudinger2001.pdf`, section 4.1, printed pages 52–53, equations (4.4)–(4.7), and `literature/books/foundations/Evans2010.pdf`, section 5.1, printed pages 254–255. Gilbarg–Trudinger allow a set D in Euclidean space for the uniform seminorm, with 0 < alpha <= 1, and define the function spaces on an open Euclidean domain (and its closure); their default shorthand uses 0 < alpha < 1. Evans starts with an open U in R^n and 0 < gamma <= 1 (confirmed on the rendered page). Functions are actual real-valued functions, not almost-everywhere classes. For every pair of distinct points the difference quotient is bounded by a single finite constant. The norm is the supremum norm plus that seminorm; membership in the bounded normed space requires both terms finite. No normalized bound of one is assumed. The exponent and domain are fixed before quantifying over functions. Completeness is a conclusion for real-valued functions, not a premise of a mere product estimate.

The source definition is of the entire bounded Hölder space, not its unit ball. A bounded bilinear operation on target spaces is an abstract extension to be justified separately, not a printed assertion about arbitrary bundles.

## Verdict and counterexample

Verdict: FAIL

Item 1 asserts that this space is Banach for an arbitrary real normed target Y. That is false. Take X to be a singleton, alpha = 1, and Y the real vector space c00 of finitely supported real sequences with the supremum norm. Every function on X is constant, its Hölder seminorm is zero, and evaluation identifies HolderSpace isometrically with Y. The vectors y_N with coordinates 1/i for 1 <= i <= N and zero otherwise form a Cauchy sequence. Their only possible coordinatewise limit has coordinates 1/i for all i >= 1, and is not finitely supported. Hence Y, and therefore HolderSpace, is not complete. These data satisfy every displayed hypothesis of the note and the abbreviation.

`lean/AnalysisBase/Interface/Holder.lean:163` correctly requires `[CompleteSpace Y]` for `holderSpace_completeSpace`. TauCeti's corresponding instance in `.lake/packages/TauCeti/TauCeti/Analysis/Holder/Normed.lean:311` does too. The note has generalized the books' real-valued Banach conclusion without its necessary target hypothesis. This is the vector-valued target-space trap, not a false Lean definition. Qualify the completeness sentence by completeness of Y; do not restrict the whole carrier, since the space and product make sense for incomplete targets.

## Binder and bundle inventory

Each row below classifies a separate parameter or field; E,F,G are the interface names for the note's G1,G2,G3. The classifications concern the actual definitions, not the missing completeness premise of the false prose claim.

| Binder or hypothesis | Classification |
|---|---|
| alpha : NNReal, including its nonnegativity proof | ruled (plan.md section 14, functional-analysis setting; exponent extension justified below) |
| X : Type | typing |
| MetricSpace X | ruled (plan.md section 14; metric Hölder operator setting) |
| Y : Type | typing |
| NormedAddCommGroup Y | ruled (plan.md section 14; normed targets) |
| NormedSpace real Y | ruled (plan.md section 14; real normed targets) |
| f : HolderSpace alpha X Y, in toBCF | source |
| E : Type, for compBilinear | typing |
| NormedAddCommGroup E | ruled (plan.md section 14; bilinear norm estimate) |
| NormedSpace real E | ruled (plan.md section 14; real bilinear estimate) |
| F : Type, for compBilinear | typing |
| NormedAddCommGroup F | ruled (plan.md section 14; bilinear norm estimate) |
| NormedSpace real F | ruled (plan.md section 14; real bilinear estimate) |
| G : Type, for compBilinear | typing |
| NormedAddCommGroup G | ruled (plan.md section 14; bilinear norm estimate) |
| NormedSpace real G | ruled (plan.md section 14; real bilinear estimate) |
| B : E →L[real] F →L[real] G | ruled (plan.md section 14; bilinear extension of scalar product) |
| HolderSpace.toHolderSubmodule | typing |
| Underlying subtype value: bounded continuous function X → Y | source |
| Underlying subtype property: MemHolder alpha f | source |
| ContinuousMap.toFun, the actual function | source |
| ContinuousMap.continuous_toFun | source |
| BoundedContinuousFunction.map_bounded', existence of a finite bound on all pairwise distances | source |
| holderSubmodule.carrier, exactly MemHolder | source |
| holderSubmodule.zero_mem' | typing |
| holderSubmodule.add_mem' | typing |
| holderSubmodule.smul_mem' | typing |
| MemHolder witness C : NNReal | source |
| HolderWith C alpha f: inequality for all x,y | source |
| B's underlying curried function | ruled (plan.md section 14; bilinear extension) |
| B's outer additivity field | ruled (plan.md section 14; bilinearity) |
| B's outer real homogeneity field | ruled (plan.md section 14; bilinearity) |
| B's outer continuity field | ruled (plan.md section 14; bounded bilinear map) |
| B(v)'s additivity field, for each v | ruled (plan.md section 14; bilinearity) |
| B(v)'s real homogeneity field, for each v | ruled (plan.md section 14; bilinearity) |
| B(v)'s continuity field, for each v | ruled (plan.md section 14; bounded bilinear map) |

There are no hidden unit-ball constraints or completeness fields in HolderSpace. The nonnegative exponent is a subtype, not an unmentioned strictly positive hypothesis. Universe levels and inherited algebra/topology laws carry only the indicated typing and normed-space meaning.

## Definition verdicts and comparison

Body: PASS. `HolderSpace` at interface line 49 is exactly the TauCeti wrapper; `toBCF` at line 54 forgets the Hölder proof, and `compBilinear` at line 238 evaluates B pointwise. The underlying submodule in TauCeti `Analysis/Holder/Basic.lean:45` has precisely `MemHolder` as carrier.

Carrier/type: PASS for bounded continuous Hölder functions in a real normed target; FAIL for the note's additional assertion that this carrier is always Banach. Pairwise boundedness in the bounded-continuous-function structure is equivalent to bounded norms by choosing a basepoint when X is nonempty; on an empty X it is vacuous and the function space is the zero space.

Representative independence: PASS. These are actual pointwise functions, not quotient representatives; TauCeti's extensionality lemma identifies elements agreeing at every point. All additional stored proofs are proof-irrelevant.

Characterization: PASS for the space, norm and two maps, FAIL for the claimed unconditional completeness. The norm is genuinely supremum plus least Hölder constant, rather than merely an upper bound. At alpha = 0 continuity remains an explicit requirement and the seminorm is oscillation. At alpha > 0 diagonal pairs contribute no restriction; the off-diagonal quotient formula is valid. The empty-domain supremum is interpreted as zero in nonnegative quantities. On connected open Euclidean sets, alpha > 1 forces constancy by subdivision of local line segments and connectedness, as the note says.

Arbitrary choice: PASS. No function is replaced by a chosen representative or default value. The infimum defining the seminorm is canonical. `nnHolderNorm` is obtained from an extended nonnegative infimum and could turn infinity into zero outside MemHolder, but membership here ensures finiteness and attainment; that fallback cannot occur. B's continuous-linear-map bundling uses operator bounds, not a chosen output value.

## Source, generality and strength

The bibliography keys identify the local books correctly. Visual inspection of GT page 53 and Evans page 254 confirms the unscaled supremum-plus-seminorm convention, and Evans includes the Lipschitz endpoint. The notes' statement that no local copies exist is stale provenance, not the reason for this FAIL.

The valid abstract extension has an identified use in Hölder operator spaces, including parabolic spaces and matrix/vector products. Independent proof sketch: bounded continuous Hölder functions are closed under addition and scalar multiplication by the triangle inequality. The supremum term detects zero, and the least constants satisfy the norm axioms. For B, expand B(f(x),g(x))-B(f(y),g(y)) into two bilinear increments. This bounds its seminorm by ||B||(||f||inf [g]+[f]||g||inf); adding the supremum bound is at most ||B|| ||f|| ||g||. This works for every nonnegative exponent, including zero, and for incomplete normed targets. Thus the abstract definition and product satisfy section 14, but the attempted generalization of completeness does not. With Y complete, uniform limits exist and the Hölder difference bounds pass to the limit, proving completeness in the Hölder norm.

No existential constant in item 3 can depend on f or g beyond the displayed norms: its operator bound is exactly ||B||. Zero and nonzero constant functions witness nonvacuity. No integral, derivative, restricted-measure support, duality assertion or weak compactness principle occurs. The named maps are readable and genuinely implement the advertised operations. There is no challenge for this definition; the missing completeness premise is not repaired by a challenge elsewhere.

## Mechanical checks and scope

`mfg.py coherence` was run without write options. It reported two global problems: the built book edition and built status edition are out of date. It also reported 475 upstream declarations without notes. It printed no statement-specific warning for this target and no argument-free Prop warning in its closure. These global generation issues are not evidence of a mathematical defect here. No records, generated files, Lean files or notes were changed; no build or kernel replay was performed. This is a source/statement fidelity audit, not a new proof-check receipt. No other system's comparison was read. The completed comparison was checked with `mfg.py audit-form`.
