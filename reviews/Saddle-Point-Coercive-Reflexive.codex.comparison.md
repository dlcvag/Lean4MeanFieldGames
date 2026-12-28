# Fidelity comparison — codex — 2026-11-23

## Source premises reconstructed before inspecting Lean

The citation key `Ekeland` resolves in `bibliography/mfgv10_nn.bib` to Ekeland and Témam, *Convex Analysis and Variational Problems* (SIAM, 1999). I visually inspected the local scanned `literature/books/foundations/EkelandTemam1999.pdf`: printed pages 166, 168–171 and 173–174 are PDF pages 181, 183–186 and 188–189. This source reconstruction was written before opening the note's statement, the production Lean or its challenge; only citation-bearing lines had been extracted to locate the source.

Definition VI.1.1, p.166, takes a real-valued Lagrangian on A×B. A saddle pair (ū,p̄) belongs to A×B and satisfies L(ū,p) ≤ L(ū,p̄) ≤ L(u,p̄) for every u∈A and every p∈B. The initial definition allows arbitrary sets. Before Proposition VI.1.5, p.168 imposes standing hypotheses: V and Z are real reflexive Banach spaces; A⊆V and B⊆Z are nonempty, closed, convex sets; for every u∈A, p↦L(u,p) is concave and upper semicontinuous on B; for every p∈B, u↦L(u,p) is convex and lower semicontinuous on A. L is real-valued, never extended-real. Proposition VI.1.4 identifies the saddle set with A₀×B₀, its coordinate projections. These standing hypotheses must not be inferred from a later Lean signature.

Proposition VI.2.2, p.173, assumes all standing hypotheses (1.13)–(1.16) and also ∃p₀∈B such that L(u,p₀)→+∞ as u∈A and ‖u‖→∞, and ∃u₀∈A such that L(u₀,p)→−∞ as p∈B and ‖p‖→∞. There is no boundedness assumption on A or B. It concludes existence of at least one feasible saddle pair (ū,p̄), and equality of its real value to min over A of sup over B and max over B of inf over A, with the outer extrema attained at the saddle pair. The two anchors may depend on all input data and are separate existential witnesses. The saddle pair may also depend on all data, including anchors and coercivity; no uniform dimension-only constant or uniqueness is asserted. The proof truncates to balls, obtains bounded saddle pairs by the anchor estimates, and passes to weak limits using reflexivity and semicontinuity.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe level u₁ for V | typing | Lean universe bookkeeping. |
| universe level u₂ for Z | typing | Lean universe bookkeeping. |
| V : Type* | standing | Source first real reflexive Banach space. |
| Z : Type* | standing | Source second real reflexive Banach space. |
| [NormedAddCommGroup V] | standing | First normed additive structure. |
| [NormedSpace ℝ V] | standing | First real scalar structure. |
| [NormedAddCommGroup Z] | standing | Second normed additive structure. |
| [NormedSpace ℝ Z] | standing | Second real scalar structure. |
| hV : Surjective (inclusionInDoubleDual ℝ V) | standing | Reflexivity of V; completeness follows, as proved below. |
| hZ : Surjective (inclusionInDoubleDual ℝ Z) | standing | Reflexivity of Z; completeness follows. |
| A : Set V | source | First admissible set. |
| B : Set Z | source | Second admissible set. |
| L : V → Z → ℝ | source | Real-valued Lagrangian; exterior values do not constrain A×B. |
| hA_ne : A.Nonempty | standing | Source (1.13). |
| hA_closed : IsClosed A | standing | Source (1.13). |
| hA_conv : Convex ℝ A | standing | Source (1.13). |
| hB_ne : B.Nonempty | standing | Source (1.14). |
| hB_closed : IsClosed B | standing | Source (1.14). |
| hB_conv : Convex ℝ B | standing | Source (1.14). |
| hL_conv : ∀ p∈B, ConvexOn ℝ A (L · p) | standing | Source (1.16). |
| hL_lsc : ∀ p∈B, LowerSemicontinuousOn (L · p) A | standing | Source (1.16), relative semicontinuity on A. |
| hL_conc : ∀ u∈A, ConcaveOn ℝ B (L u ·) | standing | Source (1.15). |
| hL_usc : ∀ u∈A, UpperSemicontinuousOn (L u ·) B | standing | Source (1.15), relative semicontinuity on B. |
| hcoer_u : ∃p₀∈B, ∀M, ∃R, ∀u∈A, R<‖u‖ → M<L(u,p₀) | source | Exact quantified form of source (2.10). |
| hcoer_p : ∃u₀∈A, ∀M, ∃R, ∀p∈B, R<‖p‖ → L(u₀,p)<M | source | Exact quantified form of source (2.11). |
| p : Z in hL_conv | standing | Quantified point in this occurrence. |
| p∈B in hL_conv | standing | Membership hypothesis in this occurrence. |
| u : V in the slice lambda of hL_conv | typing | Argument of this first-variable slice. |
| p : Z in hL_lsc | standing | Quantified point in this occurrence. |
| p∈B in hL_lsc | standing | Membership hypothesis in this occurrence. |
| u : V in the slice lambda of hL_lsc | typing | Argument of this first-variable slice. |
| u : V in hL_conc | standing | Quantified point in this occurrence. |
| u∈A in hL_conc | standing | Membership hypothesis in this occurrence. |
| p : Z in the slice lambda of hL_conc | typing | Argument of this second-variable slice. |
| u : V in hL_usc | standing | Quantified point in this occurrence. |
| u∈A in hL_usc | standing | Membership hypothesis in this occurrence. |
| p : Z in the slice lambda of hL_usc | typing | Argument of this second-variable slice. |
| p₀ : Z in hcoer_u (existential anchor) | source | Quantified point in this occurrence. |
| p₀∈B in hcoer_u (existential anchor) | source | Membership hypothesis in this occurrence. |
| M : ℝ in hcoer_u | source | Universally quantified lower threshold, after fixing p₀. |
| R : ℝ in hcoer_u | source | Existential radius after M; may depend on M and fixed data. |
| u : V in hcoer_u | source | Quantified point in this occurrence. |
| u∈A in hcoer_u | source | Membership hypothesis in this occurrence. |
| R<‖u‖ in hcoer_u | source | Hypothesis that this tested u is beyond the chosen radius. |
| u₀ : V in hcoer_p (existential anchor) | source | Quantified point in this occurrence. |
| u₀∈A in hcoer_p (existential anchor) | source | Membership hypothesis in this occurrence. |
| M : ℝ in hcoer_p | source | Universally quantified upper threshold, after fixing u₀. |
| R : ℝ in hcoer_p | source | Existential radius after M; may depend on M and fixed data. |
| p : Z in hcoer_p | source | Quantified point in this occurrence. |
| p∈B in hcoer_p | source | Membership hypothesis in this occurrence. |
| R<‖p‖ in hcoer_p | source | Hypothesis that this tested p is beyond the chosen radius. |
| u_bar : V in the existential conclusion | source | Quantified point in this occurrence. |
| u_bar∈A in the existential conclusion | source | Membership hypothesis in this occurrence. |
| p_bar : Z in the existential conclusion | source | Quantified point in this occurrence. |
| p_bar∈B in the existential conclusion | source | Membership hypothesis in this occurrence. |
| x : V in the conclusion saddle predicate | source | Quantified point in this occurrence. |
| x∈A in the conclusion saddle predicate | source | Membership hypothesis in this occurrence. |
| y : Z in the conclusion saddle predicate | source | Quantified point in this occurrence. |
| y∈B in the conclusion saddle predicate | source | Membership hypothesis in this occurrence. |
| u : V in the first equality, right-hand inf-sup | source | Quantified point in this occurrence. |
| u∈A in the first equality, right-hand inf-sup | source | Membership hypothesis in this occurrence. |
| p : Z in the first equality, right-hand inf-sup | source | Quantified point in this occurrence. |
| p∈B in the first equality, right-hand inf-sup | source | Membership hypothesis in this occurrence. |
| u : V in the second equality, left-hand inf-sup | source | Quantified point in this occurrence. |
| u∈A in the second equality, left-hand inf-sup | source | Membership hypothesis in this occurrence. |
| p : Z in the second equality, left-hand inf-sup | source | Quantified point in this occurrence. |
| p∈B in the second equality, left-hand inf-sup | source | Membership hypothesis in this occurrence. |
| p : Z in the second equality, right-hand sup-inf | source | Quantified point in this occurrence. |
| p∈B in the second equality, right-hand sup-inf | source | Membership hypothesis in this occurrence. |
| u : V in the second equality, right-hand sup-inf | source | Quantified point in this occurrence. |
| u∈A in the second equality, right-hand sup-inf | source | Membership hypothesis in this occurrence. |

## Source against note; note against Lean

The complete source existence assertion, two independent coercivity anchors, and minimax equality are present. The note's formula uses extended-real extrema; its feasible saddle pair supplies attainment of the two outer extrema as in the printed Min and Max. At a saddle (ū,p̄), supₚ L(ū,p)=L(ū,p̄)=infᵤ L(u,p̄), so the omission of the words “Min/Max” from the formula does not omit attainment. The production theorem at `lean/AnalysisBase/Convex/MinimaxCoercive.lean:583` and its independent target in `Challenges/AnalysisBase/Convex/MinimaxCoercive.lean` agree binder for binder. In particular R follows M, while the anchor precedes M, and both signs of coercivity are correct. No boundedness or finite-dimensionality assumption is smuggled in.

The note calls V,Z reflexive normed spaces and defines that by surjectivity of the canonical bidual map. This loses none of the source's Banach assumption: over ℝ, Hahn–Banach makes J:V→V** an isometry; V** is Banach since it is a continuous dual with complete scalar target. If J is onto, a Cauchy sequence in V maps to a convergent one in V**, its limit is J(v), and the isometry implies convergence to v. The same argument applies to Z. The canonical map really is x↦(f↦f(x)), as checked in `Mathlib/Analysis/Normed/Module/DoubleDual.lean`; it is not an arbitrary abstract isomorphism with a bidual. For Banach spaces this reflexivity convention is equivalent to the source's weak compactness convention (also recalled at printed p.34).

Independent substance check: norm-closed convex sets are weakly closed. Restrict A and B to sufficiently large closed balls containing the two anchors. Reflexivity makes these bounded domains weakly compact; convex lower semicontinuous/concave upper semicontinuous slices are weakly semicontinuous. The bounded minimax theorem supplies a saddle on each truncation. Comparisons with the fixed anchors and boundedness below/above of the coercive anchor slices bound both coordinates uniformly. A weakly convergent subnet, or a subsequence by reflexive weak sequential compactness, converges to feasible ū,p̄. Holding each comparison point fixed, it is eventually in the truncations, and semicontinuity passes the inequalities to the limit. This gives a genuine saddle and hence both extended-real equalities. Reflexivity, rather than L¹ boundedness alone, is the reason weak compactness is available.

Witness dependence: p₀ and u₀ may depend on L,A,B,V,Z. Their radii may additionally depend on each scalar threshold M; they may not depend on the tested u or p. The final saddle pair can depend on all input data. No uniqueness or uniform rate is claimed. A nonvacuous example is V=Z=ℝ, A=B=ℝ, L(u,p)=u²−p² with anchors p₀=u₀=0 and saddle (0,0). For instance choose R=max(1,|M|+1) to witness both coercivities. If an admissible set is bounded, its corresponding at-infinity condition may hold vacuously beyond a radius; this is intentional and recovers the compact bounded-domain case, while nonemptiness remains explicit.

`EReal` has genuine ±∞ extrema, so individual unbounded slices cannot trigger the junk value of real `iSup`/`iInf`. The final saddle value is coerced from ℝ and is therefore finite. There are no derivatives, integrals, variable denominators, `toReal` fallbacks or arbitrary-choice values in the statement. The proof's choices of truncation saddles are ordinary existential witnesses, not default outputs replacing failed existence.

Citation correction: the note correctly cites Proposition VI.2.2 at printed p.173, but the standing hypotheses (1.13)–(1.16) are on printed p.168, not pp.169–170 as stated in its Fidelity paragraph. This locator error does not alter the correctly stated premises or mathematical verdict.

## Definitions, traps, and mechanical checks

`IsSaddlePointOn` is the upstream predicate in `Mathlib/Order/SaddlePoint.lean`: for every x∈A and y∈B, L(ū,y)≤L(x,p̄). It does not itself assert feasibility. Every saddle pair in this statement is separately required to belong to A×B, so substitution of x=ū and y=p̄ recovers exactly the source's two inequalities. Body: correct. Carrier: real-valued functions on the stated spaces. Representative independence: no quotient or representative occurs. Characterization: equivalent, not merely sufficient. Arbitrary choice: none in the predicate. There is no project-defined structure or bundle in this signature, so there are no concealed project fields to classify. `ConvexOn` and `ConcaveOn` include convexity of their carrier and the usual affine-combination inequalities; strict variants also require unequal points and strictly positive coefficients. These upstream predicates introduce no fixed proposition as a hypothesis.

The read-only `python3 tools/mfg.py coherence` run for this batch produced no statement-specific warning and no zero-argument `Prop` warning for this theorem. Its exit status was 1 because the built book edition is out of date; separate warnings concerned the unrelated GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters tasks, and it reported 331 upstream declarations without notes. No build, audit-recording command, ledger write, or other system's comparison was used for this assessment.

The compact-support-on-restricted-domains, scalar L∞ duality, vector-valued Lp target, and L¹ weak-subsequence traps are inapplicable to this real-valued convex-optimization statement. The result is a full stated implication/equivalence, not a proof-internal lemma substituted for the source's conclusion.

Verdict: PASS — All standing and coercivity premises, their dependency order, saddle existence and the attained minimax value match the source; the omitted explicit completeness is logically redundant.
