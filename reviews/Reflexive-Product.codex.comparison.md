# Independent fidelity comparison (codex, 2026-11-27)

## Source reconstruction, recorded before reading the note body or Lean

Only citation metadata was consulted to locate sources. No other system's comparison or seeded-test answer was read. Bibliography keys were checked against `bibliography/mfgv10_nn.bib`; the Brezis key ending in 2010 identifies the 2011 Springer book in `literature/books/foundations/Brezis2011.pdf`.

Standing conventions: real scalars; continuous linear dual E'; weak convergence means convergence against every member of that dual, not weak-star convergence. Norm convergence uses the original norm. Chapter 3 works with Banach spaces unless explicitly stated otherwise. Brezis §3.5 defines reflexivity by the canonical bidual map; Theorem 3.17 characterizes it by weak compactness of the closed unit ball. The proof of Proposition 8.1(b), p. 204, explicitly uses reflexivity of Lp(I)×Lp(I) for 1<p<∞. I have not located a separately numbered general two-space product theorem in Chapter 3. The general consequence to compare is: for every pair of real reflexive Banach spaces E,F, E×F with a product norm is reflexive. Its full dual splits as E'×F' and its bidual as E''×F'', with the canonical map acting coordinatewise. No separability, common dimension or uniform bound across varying spaces is assumed. This is a consequence, not a verbatim numbered theorem.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe parameter(s) | typing | Type universes do not restrict the mathematical spaces. |
| X : Type* | ruled | General reflexive real space in the product principle; plan.md section 14 and proof below. |
| Y : Type* | ruled | A second, possibly different, real reflexive space; plan.md section 14 and proof below. |
| [NormedAddCommGroup X] | standing | Normed additive structure of first space. |
| [NormedSpace ℝ X] | standing | Real scalar convention. |
| [NormedAddCommGroup Y] | standing | Normed additive structure of second space. |
| [NormedSpace ℝ Y] | standing | Real scalar convention. |
| hX : Surjective J_X | source | Reflexivity of the first factor in the product principle used by Brezis. |
| hY : Surjective J_Y | source | Reflexivity of the second factor. |
| Φ : (X × Y) double continuous dual, unfolded conclusion | source | Arbitrary bidual functional. |
| (x,y) : X × Y representing Φ, unfolded existential | source | Representation of that functional in the product. |

Verdict: PASS

## Source against note; note against Lean

The note accurately calls this a standard unnumbered fact used by Brezis, rather than attributing it to a nonexistent numbered theorem. The concrete use is Proposition 8.1(b), printed p. 204, for Lp(I)×Lp(I). The general pair of spaces is the reusable functional-analysis setting permitted by plan.md section 14; the independent argument below verifies that extension. This is not a claim that the book prints exactly this Lean signature. The note also states the sup norm convention and identifies its use for products in the stationary paper.

Production `Reflexive.lean` and its challenge have the same statement. Normed carriers with surjective canonical evaluation are already complete, so no Banach hypothesis is lost. The product is exactly two factors, consistent with the Statement; the separate finite-product note covers arbitrary finite families.

## Independent proof of the generalized setting

For Φ∈(X×Y)'', define Φ_X on X' by Φ_X(f)=Φ(f∘π_X) and Φ_Y(g)=Φ(g∘π_Y). These maps are continuous and linear because the coordinate projections are bounded for the maximum norm. Choose x and y representing these two bidual functionals. Every h∈(X×Y)' decomposes as h_X∘π_X+h_Y∘π_Y, where h_X(a)=h(a,0), h_Y(b)=h(0,b). It follows that Φ(h)=h_X(x)+h_Y(y)=h(x,y). Thus the canonical evaluation map is onto. This works for arbitrary different real reflexive factors and supplies the required section 14 proof sketch.

## Definitions, witnesses and traps

The pair (x,y) depends on Φ and the two spaces. There is no dimension restriction, separability condition, uniform constant or chosen equivalent norm in the claim. Mathlib's canonical map is evaluation, not just any onto linear map. No project-defined bundle is used. The maximum product norm is equivalent to other usual two-factor norms, whose continuous duals agree; reflexivity is unchanged.

Take X=Y=ℝ, or one zero factor, for non-vacuity. There is no integral, derivative, denominator or a.e. representative issue. The result cannot be extrapolated to an infinite supremum-norm product of real lines, since ℓ∞ is not reflexive; the finite scope is explicit. It makes no unsupported Lp duality or L1 compactness claim. The mathematical target is complete and readable. Adding the p. 204 locator to the note would improve its bibliography without changing the statement.

## Mechanical warnings and audit limits

`python3 tools/mfg.py coherence` completed with no warning naming this statement and no zero-argument Prop warning for its closure. It exited 1 because the built book edition and `docs/ledger.csv` are out of date. The three task warnings concerned GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; the aggregate notice reported 388 upstream declarations without notes. Those are not hidden hypotheses of this theorem. Nothing was regenerated. This is a fidelity audit, not a new kernel replay or proof approval; the actual production and challenge texts were inspected. No other comparison was read.

Final mechanical cross-check: the production and challenge declaration signatures are textually identical after whitespace normalization. The repository's `comparison_verdict` and `comparison_table_problems` validators accept this report's single verdict and binder table. These are read-only checks, not audit-recording commands.
