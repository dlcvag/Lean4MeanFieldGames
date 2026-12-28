# Fidelity comparison: StrictConvexOn-Of-Gradient-StrictMono-Inner

Auditor: codex. Date: 2026-11-28.

## Premises reconstructed before opening Lean or challenges

EkelandTemam1999.pdf, Chapter I §5.2, printed pp. 23–25 (PDF pp. 38–40), inspected as images: F is real-valued and Gateaux differentiable on a convex subset A of V. Proposition 5.4 starts on p. 24 and its strict version on p. 25 equates strict convexity with F(v)>F(u)+<F'(u),v-u> for every distinct u,v in A. Proposition 5.5 on p. 25 is the monotone derivative characterization of ordinary convexity. The strict-monotone converse is a consequence: for all distinct x,y in A, <F'(x)-F'(y),x-y> > 0 implies strict convexity. Source derivatives are genuine derivatives, not totalized values at nondifferentiable points. All points and segment parameters are universally quantified; there is no uniform positive monotonicity constant. For a gradient representation, the pairing is respectively the coordinate dot product or real Hilbert inner product; the representation must be the actual derivative.

Sources checked locally under `literature/books/foundations/`; bibliography keys were checked in `bibliography/mfgv10_nn.bib`. This section was written before reading the formal declarations. Other reviewers' comparisons were not read.

## Binder inventory

| Binder or hypothesis | Classification |
|---|---|
| universe of E | typing |
| E : Type* | source |
| NormedAddCommGroup E (functional-analysis setting, plan.md §14) | ruled |
| InnerProductSpace ℝ E (functional-analysis setting, plan.md §14) | ruled |
| s : Set E (coordinate space for dot product) | source |
| hs : Convex ℝ s | source |
| f : E → ℝ | source |
| g : E → E, representing the derivative | typing |
| hf : genuine ambient HasFDerivAt at every x∈s, rather than the source Gateaux premise | excess |
| x in hf | source |
| membership x∈s in hf | source |
| hmono : strict monotonicity, absent as such from cited Proposition 5.4 | excess |
| x in hmono | source |
| membership x∈s in hmono | source |
| y in hmono | source |
| membership y∈s in hmono | source |
| x≠y in hmono | source |
| StrictConvexOn: every distinct x,y∈s | source |
| StrictConvexOn: every a>0 and b>0 with a+b=1 | source |

The `excess` classifications concern fidelity to the printed source under the required classification scheme, not logical redundancy or a false mathematical implication. The strict-monotone consequence needs disclosure as a project consequence; the Fréchet restriction needs the explicit source-versus-restricted-case explanation required by plan.md §7. Neither section 14's setting rule nor a standard normed-space typeclass authorizes silently strengthening differentiability.

## Mathematical and formal comparison

The human Statement matches both the production and challenge signatures in `AnalysisBase.Convex.StrictMonotoneGradient`. Every point in the whole convex set has an explicit derivative witness. The monotonicity is strictly positive for every distinct pair, with no uniform modulus or strong-convexity constant. The conclusion is genuine `StrictConvexOn`, including convexity of the set and the strict chord inequality. There are no project-defined structures in its closure.

Independent proof: for x≠y put γ(t)=y+t(x−y) and h(t)=f(γ(t)). Genuine derivatives give h'(t)=df(γ(t))(x−y). For t₂>t₁, strict monotonicity at γ(t₂),γ(t₁), whose difference is (t₂−t₁)(x−y), implies h'(t₂)>h'(t₁). The mean value theorem on the two sides of an interior point gives the strict chord inequality for h and hence f. This argument works in a real normed space without completeness or finite dimension and provides the proof sketch for the functional-analysis setting of **plan.md §14**. For the inner-product version, df(x)(v)=<g(x),v>; bilinearity turns the difference pairing into the stated inner product. No general Riesz existence theorem on an incomplete space is assumed, because the representative g is supplied.

No fderiv-default issue arises: `HasFDerivAt` is evidence of the derivative itself. There are no integrals or divisions in the signature. Nonvacuity: f(x)=||x||²/2 on a real Hilbert space, or Σxᵢ²/2 in coordinates, gives positive pairings for distinct points. This also instantiates the abstract normed-space theorem. Empty and singleton convex sets, including dimension zero, satisfy the usual strict convexity convention; this does not erase the nontrivial cases. There are no existential constants or witnesses in the conclusion. All objects are ordinary functions and continuous linear functionals; no arbitrary representatives or hidden choice affects their meaning. The formal implication is readable and mathematically sound.

## Source mismatch and counterexample to equivalence of premises

The citation “Proposition 5.4, printed p. 25” points to the strict **supporting-plane** equivalence (the proposition starts on p. 24). The derivative-monotonicity equivalence is Proposition **5.5**, and it is printed for ordinary convexity. The strict-monotone converse in this note is a valid consequence, not a statement printed verbatim in either proposition. The note lacks the project-lemma tag and explicit no-printed-source disclosure required for that case. More significantly, the source uses **Gateaux** differentiability; the note requires **Fréchet** differentiability. The Fidelity section never says that it proves less in this respect, as required by the restricted-case ruling of §7.

The distinction can occur even in the two-dimensional setting of this note. Let B(x,y)=x³y/(x⁶+y²) off (0,0), with B(0,0)=0, and F(x,y)=x²+y²+B(x,y). Take s=[-1,1]×{0}. At the origin every directional derivative of B is zero (along (ta,tb), B/t→0, including b=0). At (a,0) with a≠0 it is smooth, and DF(a,0)=(2a,1/a³); at the origin DF=(0,0). Consequently the derivative pairing for two distinct points (a,0),(b,0) of s is exactly 2(a−b)²>0. F|s=x² is strictly convex and the Gateaux premises hold at every point of s. Yet B(x,x³)=1/2 for x≠0, so F is not even continuous at the origin and cannot satisfy the note's HasFDerivAt there. This example is expressed equally by coordinate dot products and the standard real inner product.

Verdict: FAIL

The Lean implication itself is true and agrees with the note. The failure is source fidelity and missing restricted-case/project-consequence disclosure. The counterexample above refutes equivalence of source and formal differentiability premises, **not the formal theorem**. State the source's Gateaux hypothesis and the loss of scope explicitly, identify the strict-monotone implication as a proved consequence, and supply the required project-lemma metadata; then the mathematical proof sketch supports a fresh audit without weakening the existing Lean theorem.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with exit 1 because the generated book is out of date. It printed no warning for this statement, no zero-argument Prop warning in this batch, and five unrelated FGU/GPSM task-status warnings. No book or audit record was changed. This review inspected sources, definitions and declarations; it did not rebuild or replay proofs. Other reviewers' comparisons were not read. None of the restricted-measure compact-support, L-infinity-dual, vector-target or L1 weak-compactness traps is used here.

Additional source convention check: Chapter I introduction, printed p. 3 (PDF p. 18), explicitly says all vector spaces in the chapter are real; its convex-set definition includes the empty set. These agree with the scalar field and empty-set treatment above.
