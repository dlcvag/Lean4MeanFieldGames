# Fidelity comparison — codex — 2026-11-23

## Source premises reconstructed before inspecting Lean

The citation key `Ekeland` resolves in `bibliography/mfgv10_nn.bib` to Ekeland and Témam, *Convex Analysis and Variational Problems* (SIAM, 1999). I visually inspected the local scanned `literature/books/foundations/EkelandTemam1999.pdf`: printed pages 166, 168–171 and 173–174 are PDF pages 181, 183–186 and 188–189. This source reconstruction was written before opening the note's statement, the production Lean or its challenge; only citation-bearing lines had been extracted to locate the source.

Definition VI.1.1, p.166, takes a real-valued Lagrangian on A×B. A saddle pair (ū,p̄) belongs to A×B and satisfies L(ū,p) ≤ L(ū,p̄) ≤ L(u,p̄) for every u∈A and every p∈B. The initial definition allows arbitrary sets. Before Proposition VI.1.5, p.168 imposes standing hypotheses: V and Z are real reflexive Banach spaces; A⊆V and B⊆Z are nonempty, closed, convex sets; for every u∈A, p↦L(u,p) is concave and upper semicontinuous on B; for every p∈B, u↦L(u,p) is convex and lower semicontinuous on A. L is real-valued, never extended-real. Proposition VI.1.4 identifies the saddle set with A₀×B₀, its coordinate projections. These standing hypotheses must not be inferred from a later Lean signature.

Proposition VI.1.7, pp.170–171, writes L=m+ℓ. For every u∈A, p↦ℓ(u,p) is concave and Gâteaux differentiable; for every p∈B, u↦ℓ(u,p) is convex and Gâteaux differentiable. The corresponding slices of m are concave and convex, respectively, without differentiability. For every feasible (ū,p̄), saddlehood is equivalent to Dᵤℓ(ū,p̄)[u−ū]+m(u,p̄)−m(ū,p̄)≥0 for every u∈A and −Dₚℓ(ū,p̄)[p−p̄]+m(ū,p̄)−m(ū,p)≥0 for every p∈B. The printed (1.23) repeats m(u,p̄), and (1.24) has an incorrect m-difference and stray u; the proof on pp.170–171 establishes the corrected expressions above. For example ℓ=0 and m(u,p)=−p² has a saddle at (0,0), and would violate a second inequality with +m(0,p)−m(0,0). Derivative witnesses depend on ℓ and the fixed pair, not on the chosen test direction. There is no saddle-existence conclusion.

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
| M : V → Z → ℝ | source | Differentiable convex-concave part; the source calls it ℓ. |
| N : V → Z → ℝ | source | Source nonsmooth term m; finite real values on A×B. |
| hM_conv : ∀ p∈B, ConvexOn ℝ A (M · p) | source | Convexity of each first-variable slice. |
| hM_conc : ∀ u∈A, ConcaveOn ℝ B (M u ·) | source | Concavity of each second-variable slice. |
| Mu' : V → Z → StrongDual ℝ V | source | Gâteaux differential with respect to the first argument, a continuous linear functional. |
| hMu : ∀ p∈B, ∀ u∈A, ∀ v:V, HasDerivAt (t ↦ M(u+t•v,p)) (Mu'(u,p)[v]) 0 | source | Actual directional derivative equality; Definition I.5.2 is equivalent, as explained below. |
| Mp' : V → Z → StrongDual ℝ Z | source | Gâteaux differential with respect to the second argument. |
| hMp : ∀ u∈A, ∀ p∈B, ∀ q:Z, HasDerivAt (t ↦ M(u,p+t•q)) (Mp'(u,p)[q]) 0 | source | Actual directional derivative equality in the second argument. |
| hN_conv : ∀ p∈B, ConvexOn ℝ A (N · p) | source | Source (1.22), first-variable convexity. |
| hN_conc : ∀ u∈A, ConcaveOn ℝ B (N u ·) | source | Source (1.22), second-variable concavity. |
| ubar : V | source | Arbitrary proposed first saddle coordinate. |
| hu : ubar∈A | source | Feasibility required in the source assertion. |
| pbar : Z | source | Arbitrary proposed second saddle coordinate. |
| hp : pbar∈B | source | Feasibility required in the source assertion. |
| p : Z in hM_conv | source | Quantified point in this occurrence. |
| p∈B in hM_conv | source | Membership hypothesis in this occurrence. |
| u : V in the slice lambda of hM_conv | typing | Argument of the first-variable function whose convexity is asserted. |
| u : V in hM_conc | source | Quantified point in this occurrence. |
| u∈A in hM_conc | source | Membership hypothesis in this occurrence. |
| p : Z in the slice lambda of hM_conc | typing | Argument of the second-variable function whose concavity is asserted. |
| p : Z in hN_conv | source | Quantified point in this occurrence. |
| p∈B in hN_conv | source | Membership hypothesis in this occurrence. |
| u : V in the slice lambda of hN_conv | typing | Argument of the first-variable function whose convexity is asserted. |
| u : V in hN_conc | source | Quantified point in this occurrence. |
| u∈A in hN_conc | source | Membership hypothesis in this occurrence. |
| p : Z in the slice lambda of hN_conc | typing | Argument of the second-variable function whose concavity is asserted. |
| p : Z in hMu | source | Quantified point in this occurrence. |
| p∈B in hMu | source | Membership hypothesis in this occurrence. |
| u : V in hMu | source | Quantified point in this occurrence. |
| u∈A in hMu | source | Membership hypothesis in this occurrence. |
| v : V in hMu | source | Every ambient first-variable direction, Definition I.5.2. |
| t : ℝ in the derivative lambda of hMu | typing | Real line parameter for the first directional limit. |
| u : V in hMp | source | Quantified point in this occurrence. |
| u∈A in hMp | source | Membership hypothesis in this occurrence. |
| p : Z in hMp | source | Quantified point in this occurrence. |
| p∈B in hMp | source | Membership hypothesis in this occurrence. |
| q : Z in hMp | source | Every ambient second-variable direction, Definition I.5.2. |
| t : ℝ in the derivative lambda of hMp | typing | Real line parameter for the second directional limit. |
| u : V in the conclusion lambda (u,p) ↦ M(u,p)+N(u,p) | typing | First input of the summed Lagrangian. |
| p : Z in the conclusion lambda (u,p) ↦ M(u,p)+N(u,p) | typing | Second input of the summed Lagrangian. |
| u : V in the first conclusion inequality | source | Quantified point in this occurrence. |
| u∈A in the first conclusion inequality | source | Membership hypothesis in this occurrence. |
| p : Z in the second conclusion inequality | source | Quantified point in this occurrence. |
| p∈B in the second conclusion inequality | source | Membership hypothesis in this occurrence. |
| x : V in the conclusion saddle predicate | source | Quantified point in this occurrence. |
| x∈A in the conclusion saddle predicate | source | Membership hypothesis in this occurrence. |
| y : Z in the conclusion saddle predicate | source | Quantified point in this occurrence. |
| y∈B in the conclusion saddle predicate | source | Membership hypothesis in this occurrence. |

## Source against note; note against Lean

The note's Statement retains all convexity, derivative and feasibility premises and states a general real normed-space version. The production `isSaddlePointOn_add_iff_mixed_variational_inequalities` in `lean/AnalysisBase/Convex/SaddlePoints.lean` and the independent challenge in `Challenges/AnalysisBase/Convex/SaddlePoints.lean` have matching signatures and conclusions. The source ℓ,m are renamed M,N. Multiplying the corrected source's second inequality by −1 gives exactly the note's and Lean's ≤0 condition with +N(ū,p)−N(ū,p̄). The two signs and the locations of ū,p̄ are correct. Both mixed inequalities are present. The source's printed errors are openly identified in the note and independently confirmed from the scan and proof. For a mathematical check against literal (1.24), M=0,N(u,p)=−p² at (0,0) gives the true condition −p²≤0; the wrongly printed opposite sign would demand p²≤0.

I additionally checked Definition I.5.2 on printed p.23 (PDF p.38): the source defines directional derivatives by λ→0+ in every ambient direction v and requires one element of V* representing all these limits. This is equivalent to the formal two-sided `HasDerivAt` condition: replace v by −v to obtain the left derivative, and use linearity F′(−v)=−F′(v). Thus two-sided derivatives do not add an unrecorded smoothness hypothesis. `StrongDual` is exactly the upstream continuous linear dual (`V →L[ℝ] ℝ`), with linearity and continuity required by the source's dual convention. No Fréchet differentiability is assumed.

Independent proof of the generalization allowed by plan.md section 14: For a feasible segment ū+t(u−ū), 0<t≤1, minimizing M+N and convexity of N give 0≤[M(ū+t(u−ū),p̄)−M(ū,p̄)]/t+N(u,p̄)−N(ū,p̄). Let t↓0 to obtain the first mixed inequality. Conversely convexity of M gives M(u,p̄)−M(ū,p̄)≥DᵤM(ū,p̄)[u−ū], so the mixed inequality implies primal minimality. Apply the identical argument to −M(ū,·) and −N(ū,·) for dual maximality. These arguments require neither reflexivity, completeness, closedness nor semicontinuity. The nonempty-set assumptions are supplied whenever the claim is instantiated by hu and hp. These are classical first-order saddle characterizations, not Sobolev-space assertions to which the concrete-domain rule applies.

Witness dependence: the derivative maps are fixed before all direction tests. At a feasible pair their values are uniquely determined continuous linear functionals, and may depend on that pair and on M; they cannot be selected anew for each direction. The prose introduces their existence inside the corresponding slice bullet, but these unique on-domain derivatives assemble into the single maps used in its conclusion (off-domain values are unconstrained and never used). Thus that ordering does not weaken the formal quantifiers. The theorem asserts equivalence at every feasible proposed pair, not existence. There is no constant with hidden dependence.

Vacuity and junk check: on V=Z=ℝ, A=B=ℝ, take M(u,p)=up and N(u,p)=|u|−|p|. The first derivative is v↦pv, the second q↦uq, and (0,0) is a saddle. N is genuinely nonsmooth, so the statement has not silently substituted a smooth special case. Actual `HasDerivAt` evidence rules out zero `fderiv` junk at nondifferentiable points. No Bochner integral, division by a variable, real-valued unbounded infimum, or `Classical.choose` occurs in the headline. The proof's difference quotients use t>0, so its division is also legitimate.

Documentation follow-up: no Ekeland source-misprint file currently exists under `paper_registry/misprints/`. The corrected reading is explicit in the note and mathematically verified here, but the centralized errata list required by the project is missing. This report records that omission without editing another file; it does not change the theorem's mathematical fidelity verdict.

## Definitions, traps, and mechanical checks

`IsSaddlePointOn` is the upstream predicate in `Mathlib/Order/SaddlePoint.lean`: for every x∈A and y∈B, L(ū,y)≤L(x,p̄). It does not itself assert feasibility. Every saddle pair in this statement is separately required to belong to A×B, so substitution of x=ū and y=p̄ recovers exactly the source's two inequalities. Body: correct. Carrier: real-valued functions on the stated spaces. Representative independence: no quotient or representative occurs. Characterization: equivalent, not merely sufficient. Arbitrary choice: none in the predicate. There is no project-defined structure or bundle in this signature, so there are no concealed project fields to classify. `ConvexOn` and `ConcaveOn` include convexity of their carrier and the usual affine-combination inequalities; strict variants also require unequal points and strictly positive coefficients. These upstream predicates introduce no fixed proposition as a hypothesis.

The read-only `python3 tools/mfg.py coherence` run for this batch produced no statement-specific warning and no zero-argument `Prop` warning for this theorem. Its exit status was 1 because the built book edition is out of date; separate warnings concerned the unrelated GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters tasks, and it reported 331 upstream declarations without notes. No build, audit-recording command, ledger write, or other system's comparison was used for this assessment.

The compact-support-on-restricted-domains, scalar L∞ duality, vector-valued Lp target, and L¹ weak-subsequence traps are inapplicable to this real-valued convex-optimization statement. The result is a full stated implication/equivalence, not a proof-internal lemma substituted for the source's conclusion.

Verdict: PASS — The corrected source characterization is fully present, including both directions, true directional derivatives, feasibility, and the correct signs; the generalization is justified above.
