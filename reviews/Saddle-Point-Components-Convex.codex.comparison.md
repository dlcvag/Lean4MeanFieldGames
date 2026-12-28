# Fidelity comparison — codex — 2026-11-23

## Source premises reconstructed before inspecting Lean

The citation key `Ekeland` resolves in `bibliography/mfgv10_nn.bib` to Ekeland and Témam, *Convex Analysis and Variational Problems* (SIAM, 1999). I visually inspected the local scanned `literature/books/foundations/EkelandTemam1999.pdf`: printed pages 166, 168–171 and 173–174 are PDF pages 181, 183–186 and 188–189. This source reconstruction was written before opening the note's statement, the production Lean or its challenge; only citation-bearing lines had been extracted to locate the source.

Definition VI.1.1, p.166, takes a real-valued Lagrangian on A×B. A saddle pair (ū,p̄) belongs to A×B and satisfies L(ū,p) ≤ L(ū,p̄) ≤ L(u,p̄) for every u∈A and every p∈B. The initial definition allows arbitrary sets. Before Proposition VI.1.5, p.168 imposes standing hypotheses: V and Z are real reflexive Banach spaces; A⊆V and B⊆Z are nonempty, closed, convex sets; for every u∈A, p↦L(u,p) is concave and upper semicontinuous on B; for every p∈B, u↦L(u,p) is convex and lower semicontinuous on A. L is real-valued, never extended-real. Proposition VI.1.4 identifies the saddle set with A₀×B₀, its coordinate projections. These standing hypotheses must not be inferred from a later Lean signature.

Proposition VI.1.5, p.169, asserts under those standing hypotheses that A₀×B₀ is convex. Equivalently each coordinate set is convex, including the empty saddle case. The source proof fixes any two saddle pairs, their common value α, and an arbitrary convex coefficient; slice convexity/concavity bounds the interpolated values. No witness of saddle existence is asserted, and no global constants are chosen.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe level u₁ for V | typing | Lean universe bookkeeping. |
| universe level u₂ for Z | typing | Lean universe bookkeeping. |
| V : Type* | ruled | plan.md section 14 permits the real-vector-space generalization of the source Banach setting; independent proof below. |
| Z : Type* | ruled | plan.md section 14 permits the real-vector-space generalization; independent proof below. |
| [AddCommGroup V] | standing | Additive structure of the source real space. |
| [Module ℝ V] | standing | The real scalar structure. |
| [AddCommGroup Z] | standing | Additive structure of the source real space. |
| [Module ℝ Z] | standing | The real scalar structure. |
| A : Set V | source | First admissible set. |
| B : Set Z | source | Second admissible set. |
| hA : Convex ℝ A | standing | Source (1.13). |
| hB : Convex ℝ B | standing | Source (1.14). |
| L : V → Z → ℝ | source | Real Lagrangian; values away from A×B do not enter the claim. |
| hL_conv : ∀ p∈B, ConvexOn ℝ A (L · p) | standing | Source (1.16), with semicontinuity dropped. |
| hL_conc : ∀ u∈A, ConcaveOn ℝ B (L u ·) | standing | Source (1.15), with semicontinuity dropped. |
| p : Z in hL_conv | source | Quantified point in this occurrence. |
| p∈B in hL_conv | source | Membership hypothesis in this occurrence. |
| u : V in the slice lambda of hL_conv | typing | First-variable convex slice argument. |
| u : V in hL_conc | source | Quantified point in this occurrence. |
| u∈A in hL_conc | source | Membership hypothesis in this occurrence. |
| p : Z in the slice lambda of hL_conc | typing | Second-variable concave slice argument. |
| A₀ : Set V (local let) | source | First saddle-coordinate projection, VI.1.4–1.5. |
| u : V in the A₀ comprehension | source | Quantified point in this occurrence. |
| u∈A in the A₀ comprehension | source | Membership hypothesis in this occurrence. |
| p : Z in the A₀ existential witness | source | Quantified point in this occurrence. |
| p∈B in the A₀ existential witness | source | Membership hypothesis in this occurrence. |
| x : V in the A₀ defining saddle predicate | source | Quantified point in this occurrence. |
| x∈A in the A₀ defining saddle predicate | source | Membership hypothesis in this occurrence. |
| y : Z in the A₀ defining saddle predicate | source | Quantified point in this occurrence. |
| y∈B in the A₀ defining saddle predicate | source | Membership hypothesis in this occurrence. |
| B₀ : Set Z (local let) | source | Second saddle-coordinate projection, VI.1.4–1.5. |
| p : Z in the B₀ comprehension | source | Quantified point in this occurrence. |
| p∈B in the B₀ comprehension | source | Membership hypothesis in this occurrence. |
| u : V in the B₀ existential witness | source | Quantified point in this occurrence. |
| u∈A in the B₀ existential witness | source | Membership hypothesis in this occurrence. |
| x : V in the B₀ defining saddle predicate | source | Quantified point in this occurrence. |
| x∈A in the B₀ defining saddle predicate | source | Membership hypothesis in this occurrence. |
| y : Z in the B₀ defining saddle predicate | source | Quantified point in this occurrence. |
| y∈B in the B₀ defining saddle predicate | source | Membership hypothesis in this occurrence. |
| x : V in the Convex ℝ A₀ conclusion | standing | Quantified point in this occurrence. |
| x∈A₀ in the Convex ℝ A₀ conclusion | standing | Membership hypothesis in this occurrence. |
| y : V in the Convex ℝ A₀ conclusion | standing | Quantified point in this occurrence. |
| y∈A₀ in the Convex ℝ A₀ conclusion | standing | Membership hypothesis in this occurrence. |
| a : ℝ in the Convex ℝ A₀ conclusion | standing | First convex coefficient. |
| b : ℝ in the Convex ℝ A₀ conclusion | standing | Second convex coefficient. |
| 0≤a in the Convex ℝ A₀ conclusion | standing | Nonnegativity of the first coefficient. |
| 0≤b in the Convex ℝ A₀ conclusion | standing | Nonnegativity of the second coefficient. |
| a+b=1 in the Convex ℝ A₀ conclusion | standing | Normalization of the two coefficients. |
| x : Z in the Convex ℝ B₀ conclusion | standing | Quantified point in this occurrence. |
| x∈B₀ in the Convex ℝ B₀ conclusion | standing | Membership hypothesis in this occurrence. |
| y : Z in the Convex ℝ B₀ conclusion | standing | Quantified point in this occurrence. |
| y∈B₀ in the Convex ℝ B₀ conclusion | standing | Membership hypothesis in this occurrence. |
| a : ℝ in the Convex ℝ B₀ conclusion | standing | First convex coefficient. |
| b : ℝ in the Convex ℝ B₀ conclusion | standing | Second convex coefficient. |
| 0≤a in the Convex ℝ B₀ conclusion | standing | Nonnegativity of the first coefficient. |
| 0≤b in the Convex ℝ B₀ conclusion | standing | Nonnegativity of the second coefficient. |
| a+b=1 in the Convex ℝ B₀ conclusion | standing | Normalization of the two coefficients. |
| x : V×Z in the Convex ℝ (A₀×B₀) conclusion | standing | Quantified point in this occurrence. |
| x∈A₀×B₀ in the Convex ℝ (A₀×B₀) conclusion | standing | Membership hypothesis in this occurrence. |
| y : V×Z in the Convex ℝ (A₀×B₀) conclusion | standing | Quantified point in this occurrence. |
| y∈A₀×B₀ in the Convex ℝ (A₀×B₀) conclusion | standing | Membership hypothesis in this occurrence. |
| a : ℝ in the Convex ℝ (A₀×B₀) conclusion | standing | First convex coefficient. |
| b : ℝ in the Convex ℝ (A₀×B₀) conclusion | standing | Second convex coefficient. |
| 0≤a in the Convex ℝ (A₀×B₀) conclusion | standing | Nonnegativity of the first coefficient. |
| 0≤b in the Convex ℝ (A₀×B₀) conclusion | standing | Nonnegativity of the second coefficient. |
| a+b=1 in the Convex ℝ (A₀×B₀) conclusion | standing | Normalization of the two coefficients. |

## Source against note; note against Lean

The note explicitly removes the source's reflexivity, completeness, closedness, nonemptiness and semicontinuity assumptions and states the algebraic result on arbitrary real vector spaces. This is an allowed generalization under plan.md section 14: it serves the registered book's saddle-point theory and needs no analytic geometry. The note defines the coordinate sets by the cross inequality; feasibility makes that equivalent to the source definition. Its three convexity conclusions match production `lean/AnalysisBase/Convex/SaddlePoints.lean:74` and the independent target in `Challenges/AnalysisBase/Convex/SaddlePoints.lean`, binder for binder. No contrary restriction or additional premise is hidden in a bundle.

Independent proof of the generalization: two saddle pairs (u₁,p₁),(u₂,p₂) have the same saddle value, and exchanging coordinates gives saddle pairs (u₂,p₁),(u₁,p₂). For a,b≥0, a+b=1, convexity in the first variable gives L(au₁+bu₂,y)≤aL(u₁,y)+bL(u₂,y)≤L(x,p₁) for all feasible x,y. Thus (au₁+bu₂,p₁) is a feasible saddle pair. Concavity in the second variable proves the corresponding assertion for B₀. The product of the two convex sets is convex. This proves the exact stronger statement without topology or existence assumptions.

Witness dependence: the companion of an interpolated first coordinate may be p₁, and the companion of an interpolated second coordinate may be u₁. Both depend only on the chosen input saddle pairs. The theorem makes no uniform choice and asserts no saddle existence. Empty A or B gives empty coordinate sets, correctly convex; this boundary case does not render the general claim vacuous. With A=B=ℝ and L(u,p)=u²−p² the saddle set is {(0,0)}; with L=0 it is all A×B, giving a nonsingleton test. There are no derivatives, integrals, infima, divisions or choice defaults in the statement.

## Definitions, traps, and mechanical checks

`IsSaddlePointOn` is the upstream predicate in `Mathlib/Order/SaddlePoint.lean`: for every x∈A and y∈B, L(ū,y)≤L(x,p̄). It does not itself assert feasibility. Every saddle pair in this statement is separately required to belong to A×B, so substitution of x=ū and y=p̄ recovers exactly the source's two inequalities. Body: correct. Carrier: real-valued functions on the stated spaces. Representative independence: no quotient or representative occurs. Characterization: equivalent, not merely sufficient. Arbitrary choice: none in the predicate. There is no project-defined structure or bundle in this signature, so there are no concealed project fields to classify. `ConvexOn` and `ConcaveOn` include convexity of their carrier and the usual affine-combination inequalities; strict variants also require unequal points and strictly positive coefficients. These upstream predicates introduce no fixed proposition as a hypothesis.

The read-only `python3 tools/mfg.py coherence` run for this batch produced no statement-specific warning and no zero-argument `Prop` warning for this theorem. Its exit status was 1 because the built book edition is out of date; separate warnings concerned the unrelated GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters tasks, and it reported 331 upstream declarations without notes. No build, audit-recording command, ledger write, or other system's comparison was used for this assessment.

The compact-support-on-restricted-domains, scalar L∞ duality, vector-valued Lp target, and L¹ weak-subsequence traps are inapplicable to this real-valued convex-optimization statement. The result is a full stated implication/equivalence, not a proof-internal lemma substituted for the source's conclusion.

Verdict: PASS — The source, explicitly generalized note, production signature and independent challenge agree; the removed analytic assumptions are unnecessary by the proof above.
