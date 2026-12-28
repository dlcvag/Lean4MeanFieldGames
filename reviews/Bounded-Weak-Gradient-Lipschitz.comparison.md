# Fidelity comparison: Bounded-Weak-Gradient-Lipschitz

Auditor: codex (OpenAI); 2026-11-24.

## Source premises reconstructed first

Sources inspected before opening the Lean or challenge: `literature/books/foundations/EvansGariepy2015.pdf`, §4.2.3, Theorem 4.5, printed pp.155–156, and `literature/books/foundations/Evans2010.pdf`, §5.8.2(b), Theorem 4, printed pp.294–295. Citation metadata and citation-bearing sentences were used to locate these passages; the formal statements had not been read.

Evans–Gariepy fixes an open subset U of R^n and real-valued f, understood up to almost-everywhere modification for Sobolev membership. The printed theorem is the equivalence of local Lipschitz regularity and W^{1,infinity}_loc(U). In the reverse implication, on each closed ball compactly contained in U, the weak gradient is essentially bounded; mollification preserves its gradient bound and integration along segments gives a Lipschitz representative. The global consequence on U=R^n is: for every locally integrable real f and locally integrable weak gradient g, and every L≥0 with |g|₂≤L almost everywhere, there exists a representative f̃=f a.e. satisfying |f̃(x)−f̃(y)|≤L|x−y|₂ for all x,y. L is input data, not a new dimension-dependent constant. No global boundedness of f is necessary (affine functions are allowed). Evans's printed Theorem 4 itself assumes bounded open U with C¹ boundary and discusses W^{1,infinity}; its proof on R^n and subsequent remark provide the local argument. Thus the global sharp formulation is a consequence of the source's argument, not verbatim Theorem 4.

## Comparison and verdict

Verdict: PASS

The statement is the global sharp-gradient consequence of the sources' local Sobolev/Lipschitz characterization. The note explicitly specifies R^n and the Euclidean gradient norm, rather than silently treating an arbitrary domain as convex. Its Fidelity sentence should be read as a consequence/formulation of the cited argument: Evans's printed theorem has a bounded C¹ domain, and Evans–Gariepy's theorem is local. Neither printed theorem literally has this exact list of binders. The global Euclidean formulation is admissible under plan.md section 14; the proof below checks it independently. The source citations and page numbers are present in the local PDFs and both bibliography keys exist in `bibliography/mfgv10_nn.bib`.

`lean/AnalysisBase/Sobolev/LipschitzWeak.lean:306` and `Challenges/AnalysisBase/Sobolev/LipschitzWeak.lean:46` have the same signature. The note's Statement matches them: locally integrable scalar u, locally integrable vector g, its Euclidean bound, and the weak identity for every coordinate and every compactly supported C¹ test. The conclusion is a representative, not a false assertion that the original pointwise function is Lipschitz. The generated `.ofLp i` is ordinary coordinate evaluation of the Euclidean vector. No additional hypothesis is hidden in a project structure; no project-defined structure or predicate occurs in this statement.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | source | Euclidean dimension; n=0 is the harmless point-space case checked below. |
| `L : ℝ≥0` | ruled | Sharp global bound extracted from the mollification/segment argument; plan.md section 14 permits this explicit Euclidean formulation, justified below. The subtype encodes L≥0. |
| `u : EuclideanSpace ℝ (Fin n) → ℝ` | ruled | Global real scalar function; plan.md section 14, same Euclidean formulation and proof below. |
| `g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` | source | A representative of the n-component weak gradient. |
| `hu : LocallyIntegrable u volume` | source | Local integrability is part of the source's weak-derivative setting; no global boundedness is added. |
| `hg : LocallyIntegrable g volume` | source | Local integrability of the weak derivatives; automatic for a measurable gradient bounded on compact sets. |
| `hbdd : ∀ᵐ x, ‖g x‖ ≤ L` | ruled | Global version of the local essential-gradient bound; plan.md section 14 and the proof below. |
| `x` in `hbdd` | source | The gradient estimate holds for almost every Euclidean point. |
| `hweak` | source | Distributional integration-by-parts characterization of the weak gradient. |
| `i : Fin n` in `hweak` | source | Every coordinate, rather than a chosen coordinate. |
| `φ : EuclideanSpace ℝ (Fin n) → ℝ` in `hweak` | source | Every scalar test function. |
| `ContDiff ℝ 1 φ` | source | C¹ regularity of the test function; the source uses C_c¹ tests. |
| `HasCompactSupport φ` | source | Compact support in the whole Euclidean domain. |
| `x` in the two integrals | typing | Bound integration variable over R^n. |
| `v` existentially quantified in the conclusion | source | The Lipschitz representative of u. |
| The two points quantified by `LipschitzWith L v` | source | The estimate holds for every pair of Euclidean points. |
| `x` quantified by `u =ᵐ[volume] v` | source | Equality is almost everywhere, not pointwise. |

## Independent proof and dependence

Take nonnegative smooth unit-mass mollifiers η_ε with compact support. Local integrability makes u_ε=u*η_ε defined everywhere. Testing the weak identity against translates of η_ε gives Du_ε=g*η_ε. Convexity of the Euclidean norm yields |Du_ε(x)|₂≤L at every x. Integrate this derivative along the segment joining any x and y, obtaining |u_ε(x)−u_ε(y)|≤L|x−y|₂. At Lebesgue points, u_ε→u. Passing to the limit gives the same estimate on a full-measure dense set; completeness of R extends it uniquely to all of R^n. This is precisely the global representative in the conclusion. The proof uses only the source's convolution argument, not a global bound on u or finite measure of R^n. It justifies the section 14 rows and the use for global gradient estimates in PDE.

The witness v may depend on u, g, n and L; in fact continuous representatives agreeing a.e. are unique because Euclidean volume has full support. No arbitrary new constant is chosen: the Lipschitz constant is exactly the input L, with no factor sqrt(n). The formal proof follows the same argument and uses `LipschitzOnWith.extend_real` on the set of a.e. convergence.

## Definitions, vacuity, junk values, and known traps

Definition body: PASS. `LocallyIntegrable` is local Bochner integrability; `EuclideanSpace` carries the l² norm, and `LipschitzWith` is the actual distance inequality. Carrier/type: PASS, real scalar functions on the explicit Euclidean space, with an n-component Euclidean gradient. Representative independence: PASS for the weak-derivative premises and a.e. conclusion; changes on null sets preserve the weak identity. The conclusion correctly asks for a new representative. Characterization: PASS, the weak identity tests every coordinate and every compactly supported C¹ function, not just selected tests. Arbitrary choice: PASS, the extension may be chosen in the proof but satisfies the complete Lipschitz and a.e. properties; no unconstrained selected value appears in the statement.

`ContDiff ℝ 1 φ` ensures the `fderiv` in the integrals is the genuine derivative. Both φ and its derivative are bounded on compact support, and the derivative vanishes off the support of φ. Multiplication by locally integrable u and g therefore gives integrable integrands. Neither integral can silently be the nonintegrable fallback zero. There is no division in the statement. The support condition is on all of R^n; no omitted `tsupport φ ⊆ Ω` is needed because Ω=R^n.

For any vector a and scalar b with |a|₂≤L, u(x)=a·x+b and g(x)=a satisfy all premises and yield u itself as representative. L=0 gives constants. When n=0, the space is a singleton, coordinate quantification is empty, and every scalar function on that point is 0-Lipschitz; the theorem remains meaningful. No claim about scalar L-infinity duals, L¹ weak compactness, or a vector-valued Sobolev target is made. The result has the full claimed representative and sharp constant, not a weak substitute. Its hypotheses all have standard mathematical meanings.

## Mechanical warnings and scope of verification

The parent auditor ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because generated book/status editions were stale, with three unrelated GPSM task warnings and a global notice concerning 388 undocumented upstream declarations. It printed no warning specific to this statement and no zero-argument `Prop` warning for its closure. This is not a claim that the whole coherence gate passed. The source, statement, challenge, relevant definitions, and proof text were inspected; this audit did not rebuild Lean or record an approval.
