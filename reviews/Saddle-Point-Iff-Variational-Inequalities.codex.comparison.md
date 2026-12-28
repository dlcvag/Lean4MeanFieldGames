# Fidelity comparison — codex — 2026-11-23

## Source premises reconstructed before inspecting Lean

The citation key `Ekeland` resolves in `bibliography/mfgv10_nn.bib` to Ekeland and Témam, *Convex Analysis and Variational Problems* (SIAM, 1999). I visually inspected the local scanned `literature/books/foundations/EkelandTemam1999.pdf`: printed pages 166, 168–171 and 173–174 are PDF pages 181, 183–186 and 188–189. This source reconstruction was written before opening the note's statement, the production Lean or its challenge; only citation-bearing lines had been extracted to locate the source.

Definition VI.1.1, p.166, takes a real-valued Lagrangian on A×B. A saddle pair (ū,p̄) belongs to A×B and satisfies L(ū,p) ≤ L(ū,p̄) ≤ L(u,p̄) for every u∈A and every p∈B. The initial definition allows arbitrary sets. Before Proposition VI.1.5, p.168 imposes standing hypotheses: V and Z are real reflexive Banach spaces; A⊆V and B⊆Z are nonempty, closed, convex sets; for every u∈A, p↦L(u,p) is concave and upper semicontinuous on B; for every p∈B, u↦L(u,p) is convex and lower semicontinuous on A. L is real-valued, never extended-real. Proposition VI.1.4 identifies the saddle set with A₀×B₀, its coordinate projections. These standing hypotheses must not be inferred from a later Lean signature.

Proposition VI.1.6, pp.169–170, adds to (1.13)–(1.16) that each p-slice for u∈A and each u-slice for p∈B is Gâteaux differentiable. For every fixed feasible pair (ū,p̄), the pair is a saddle point if and only if DᵤL(ū,p̄)[u−ū]≥0 for every u∈A and DₚL(ū,p̄)[p−p̄]≤0 for every p∈B. Each derivative is a continuous linear functional on the corresponding ambient real Banach space, determined by directional limits; the inequalities test all feasible directions. Equation (1.20) prints ∂/∂v although the differentiated second argument is p. There is no assertion of existence or uniqueness of a saddle point.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe level u₁ for V | typing | Lean universe bookkeeping. |
| universe level u₂ for Z | typing | Lean universe bookkeeping. |
| V : Type* | ruled | plan.md section 14 permits real normed spaces instead of reflexive Banach spaces; proof below needs only line derivatives. |
| Z : Type* | ruled | Same plan.md section 14 generalization, proved below. |
| [NormedAddCommGroup V] | standing | Source normed additive structure, retaining a meaningful continuous dual. |
| [NormedSpace ℝ V] | standing | Source real scalar structure. |
| [NormedAddCommGroup Z] | standing | Source normed additive structure. |
| [NormedSpace ℝ Z] | standing | Source real scalar structure. |
| A : Set V | source | First admissible set. |
| B : Set Z | source | Second admissible set. |
| hA : Convex ℝ A | standing | Source (1.13). |
| hB : Convex ℝ B | standing | Source (1.14). |
| L : V → Z → ℝ | source | Differentiable convex-concave part; source Lagrangian. |
| hL_conv : ∀ p∈B, ConvexOn ℝ A (L · p) | source | Convexity of each first-variable slice. |
| hL_conc : ∀ u∈A, ConcaveOn ℝ B (L u ·) | source | Concavity of each second-variable slice. |
| Lu' : V → Z → StrongDual ℝ V | source | Gâteaux differential with respect to the first argument, a continuous linear functional. |
| hLu : ∀ p∈B, ∀ u∈A, ∀ v:V, HasDerivAt (t ↦ L(u+t•v,p)) (Lu'(u,p)[v]) 0 | source | Actual directional derivative equality; Definition I.5.2 is equivalent, as explained below. |
| Lp' : V → Z → StrongDual ℝ Z | source | Gâteaux differential with respect to the second argument. |
| hLp : ∀ u∈A, ∀ p∈B, ∀ q:Z, HasDerivAt (t ↦ L(u,p+t•q)) (Lp'(u,p)[q]) 0 | source | Actual directional derivative equality in the second argument. |
| ubar : V | source | Arbitrary proposed first saddle coordinate. |
| hu : ubar∈A | source | Feasibility required in the source assertion. |
| pbar : Z | source | Arbitrary proposed second saddle coordinate. |
| hp : pbar∈B | source | Feasibility required in the source assertion. |
| p : Z in hL_conv | source | Quantified point in this occurrence. |
| p∈B in hL_conv | source | Membership hypothesis in this occurrence. |
| u : V in the slice lambda of hL_conv | typing | Argument of the first-variable function whose convexity is asserted. |
| u : V in hL_conc | source | Quantified point in this occurrence. |
| u∈A in hL_conc | source | Membership hypothesis in this occurrence. |
| p : Z in the slice lambda of hL_conc | typing | Argument of the second-variable function whose concavity is asserted. |
| p : Z in hLu | source | Quantified point in this occurrence. |
| p∈B in hLu | source | Membership hypothesis in this occurrence. |
| u : V in hLu | source | Quantified point in this occurrence. |
| u∈A in hLu | source | Membership hypothesis in this occurrence. |
| v : V in hLu | source | Every ambient first-variable direction, Definition I.5.2. |
| t : ℝ in the derivative lambda of hLu | typing | Real line parameter for the first directional limit. |
| u : V in hLp | source | Quantified point in this occurrence. |
| u∈A in hLp | source | Membership hypothesis in this occurrence. |
| p : Z in hLp | source | Quantified point in this occurrence. |
| p∈B in hLp | source | Membership hypothesis in this occurrence. |
| q : Z in hLp | source | Every ambient second-variable direction, Definition I.5.2. |
| t : ℝ in the derivative lambda of hLp | typing | Real line parameter for the second directional limit. |
| u : V in the first conclusion inequality | source | Quantified point in this occurrence. |
| u∈A in the first conclusion inequality | source | Membership hypothesis in this occurrence. |
| p : Z in the second conclusion inequality | source | Quantified point in this occurrence. |
| p∈B in the second conclusion inequality | source | Membership hypothesis in this occurrence. |
| x : V in the conclusion saddle predicate | source | Quantified point in this occurrence. |
| x∈A in the conclusion saddle predicate | source | Membership hypothesis in this occurrence. |
| y : Z in the conclusion saddle predicate | source | Quantified point in this occurrence. |
| y∈B in the conclusion saddle predicate | source | Membership hypothesis in this occurrence. |

## Source against note; note against Lean

The note's Statement retains all convexity, derivative and feasibility premises and states a general real normed-space version. The production `isSaddlePointOn_iff_variational_inequalities` in `lean/AnalysisBase/Convex/SaddlePoints.lean` and the independent challenge in `Challenges/AnalysisBase/Convex/SaddlePoints.lean` have matching signatures and conclusions. The first inequality is ≥0 for minimization and the second ≤0 for maximization, with derivatives both evaluated at the same feasible pair. The source's ∂/∂v misprint in (1.20) is corrected openly; the formal second differential acts on Z and on p−p̄, exactly as intended.

I additionally checked Definition I.5.2 on printed p.23 (PDF p.38): the source defines directional derivatives by λ→0+ in every ambient direction v and requires one element of V* representing all these limits. This is equivalent to the formal two-sided `HasDerivAt` condition: replace v by −v to obtain the left derivative, and use linearity F′(−v)=−F′(v). Thus two-sided derivatives do not add an unrecorded smoothness hypothesis. `StrongDual` is exactly the upstream continuous linear dual (`V →L[ℝ] ℝ`), with linearity and continuity required by the source's dual convention. No Fréchet differentiability is assumed.

Independent proof of the generalization allowed by plan.md section 14: For any convex slice f and feasible ū,u, apply minimality to ū+t(u−ū), 0<t≤1, divide by positive t, and pass to the directional limit at 0 to get Df(ū)[u−ū]≥0. Conversely convexity gives f(u)−f(ū)≥Df(ū)[u−ū], so that inequality implies minimality. Apply the same argument to −L(ū,·) for dual maximality. No reflexivity, completeness, closedness or semicontinuity is used; normed spaces suffice for the continuous linear dual and derivative notation. The nonempty-set assumptions are supplied whenever the claim is instantiated by hu and hp. These are classical first-order saddle characterizations, not Sobolev-space assertions to which the concrete-domain rule applies.

Witness dependence: the derivative maps are fixed before all direction tests. At a feasible pair their values are uniquely determined continuous linear functionals, and may depend on that pair and on L; they cannot be selected anew for each direction. The prose introduces their existence inside the corresponding slice bullet, but these unique on-domain derivatives assemble into the single maps used in its conclusion (off-domain values are unconstrained and never used). Thus that ordering does not weaken the formal quantifiers. The theorem asserts equivalence at every feasible proposed pair, not existence. There is no constant with hidden dependence.

Vacuity and junk check: on V=Z=ℝ, A=B=ℝ, take L(u,p)=u²−p², with first derivative v↦2uv and second derivative q↦−2pq. All hypotheses hold and (0,0) is a saddle; at (1,0), the primal inequality fails for u=0, as it should. Actual `HasDerivAt` evidence rules out zero `fderiv` junk at nondifferentiable points. No Bochner integral, division by a variable, real-valued unbounded infimum, or `Classical.choose` occurs in the headline. The proof's difference quotients use t>0, so its division is also legitimate.

Documentation follow-up: no Ekeland source-misprint file currently exists under `paper_registry/misprints/`. The corrected reading is explicit in the note and mathematically verified here, but the centralized errata list required by the project is missing. This report records that omission without editing another file; it does not change the theorem's mathematical fidelity verdict.

## Definitions, traps, and mechanical checks

`IsSaddlePointOn` is the upstream predicate in `Mathlib/Order/SaddlePoint.lean`: for every x∈A and y∈B, L(ū,y)≤L(x,p̄). It does not itself assert feasibility. Every saddle pair in this statement is separately required to belong to A×B, so substitution of x=ū and y=p̄ recovers exactly the source's two inequalities. Body: correct. Carrier: real-valued functions on the stated spaces. Representative independence: no quotient or representative occurs. Characterization: equivalent, not merely sufficient. Arbitrary choice: none in the predicate. There is no project-defined structure or bundle in this signature, so there are no concealed project fields to classify. `ConvexOn` and `ConcaveOn` include convexity of their carrier and the usual affine-combination inequalities; strict variants also require unequal points and strictly positive coefficients. These upstream predicates introduce no fixed proposition as a hypothesis.

The read-only `python3 tools/mfg.py coherence` run for this batch produced no statement-specific warning and no zero-argument `Prop` warning for this theorem. Its exit status was 1 because the built book edition is out of date; separate warnings concerned the unrelated GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters tasks, and it reported 331 upstream declarations without notes. No build, audit-recording command, ledger write, or other system's comparison was used for this assessment.

The compact-support-on-restricted-domains, scalar L∞ duality, vector-valued Lp target, and L¹ weak-subsequence traps are inapplicable to this real-valued convex-optimization statement. The result is a full stated implication/equivalence, not a proof-internal lemma substituted for the source's conclusion.

Verdict: PASS — The corrected source characterization is fully present, including both directions, true directional derivatives, feasibility, and the correct signs; the generalization is justified above.
