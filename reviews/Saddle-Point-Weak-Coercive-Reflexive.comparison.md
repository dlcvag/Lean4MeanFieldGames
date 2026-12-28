# Fidelity comparison: Saddle-Point-Weak-Coercive-Reflexive

Auditor: codex. Source-premise reconstruction recorded before opening the target Lean or challenge. Only source locators/front matter were consulted to locate these passages; no other auditor comparison was read.

## Source premises and quantifiers (first pass)

Ekeland–Témam, literature/books/foundations/EkelandTemam1999.pdf, VI §2.2 Proposition 2.4, printed pp.176–177 (PDF pp.191–192). Standing (1.13)–(1.16), p.168: V,Z reflexive Banach spaces; A⊆V and B⊆Z closed, convex, nonempty; L:A×B→R; for every p∈B the u-slice is convex lower semicontinuous, and for every u∈A the p-slice concave upper semicontinuous. (2.36): either A bounded OR there exists p0∈B such that L(u,p0)→+infinity as u∈A, ||u||→infinity. (2.37): either B bounded OR inf_{u∈A} L(u,p)→−infinity as p∈B, ||p||→infinity. The infimum may be −infinity. The conclusion is existence of u∈A,p∈B with L(u,q)≤L(u,p)≤L(v,p) for all v∈A,q∈B. The witnesses depend on all the spaces, sets and L; no uniform bound is claimed.

## Comparison and verdict

Verdict: PASS — The two coercivity alternatives, semicontinuity directions, reflexivity assumptions and extended-real minimax conclusion match Proposition VI.2.4.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Source correspondence / justification |
|---|---|---|
| universe u_1 | typing | Universe level of a carrier type; no mathematical restriction. |
| universe u_2 | typing | Universe level of a carrier type; no mathematical restriction. |
| V : Type* | source | Primal real reflexive Banach space. |
| Z : Type* | source | Dual-variable real reflexive Banach space. |
| [NormedAddCommGroup V] | standing | Normed additive structure. |
| [NormedSpace ℝ V] | standing | Real scalar structure. |
| [NormedAddCommGroup Z] | standing | Normed additive structure. |
| [NormedSpace ℝ Z] | standing | Real scalar structure. |
| hV : Surjective κV | source | Reflexivity; automatically implies completeness, as explained below. |
| hZ : Surjective κZ | source | Reflexivity for the second space. |
| A : Set V | source | Primal constraint. |
| B : Set Z | source | Dual constraint. |
| L : V → Z → ℝ | source | Finite real-valued Lagrangian on the product; off-domain values are irrelevant. |
| hA_ne | source | (1.13) nonempty. |
| hA_closed | source | (1.13) closed. |
| hA_conv | source | (1.13) convex. |
| hB_ne | source | (1.14) nonempty. |
| hB_closed | source | (1.14) closed. |
| hB_conv | source | (1.14) convex. |
| hL_conv | source | (1.16) convex in u. |
| p in hL_conv | source | Every dual slice. |
| p∈B in hL_conv | source | Every dual slice. |
| hL_lsc | source | (1.16) lower semicontinuous in u. |
| p in hL_lsc | source | Every dual slice. |
| p∈B in hL_lsc | source | Every dual slice. |
| hL_conc | source | (1.15) concave in p. |
| u in hL_conc | source | Every primal slice. |
| u∈A in hL_conc | source | Every primal slice. |
| hL_usc | source | (1.15) upper semicontinuous in p. |
| u in hL_usc | source | Every primal slice. |
| u∈A in hL_usc | source | Every primal slice. |
| hcoer_u: bounded A alternative | source | First branch of (2.36). |
| p₀ in coercive alternative | source | One fixed dual point exists before M is quantified. |
| p₀∈B | source | (2.36) membership. |
| M : ℝ in hcoer_u | source | Every target level. |
| R : ℝ in hcoer_u | source | Radius may depend on M,p₀,L,A. |
| u in hcoer_u | source | Every primal point. |
| u∈A in hcoer_u | source | Relative coercivity domain. |
| R<‖u‖ in hcoer_u | source | Outside the selected radius. |
| M<L u p₀ | source | Limit +infinity in (2.36). |
| hcoer_p: bounded B alternative | source | First branch of (2.37). |
| M : ℝ in hcoer_p | source | Every target level. |
| R : ℝ in hcoer_p | source | Radius chosen before p, may depend on M and the fixed data. |
| p in hcoer_p | source | Every dual point. |
| p∈B in hcoer_p | source | Relative coercivity domain. |
| R<‖p‖ in hcoer_p | source | Outside the selected radius. |
| inf_{u∈A} L(u,p)<M in hcoer_p | source | Extended-real limit −infinity, including slices with infimum −infinity. |
| u in every infimum | source | Primal infimum over exactly A. |
| u∈A in every infimum | source | Primal infimum over exactly A. |
| p in every supremum | source | Dual supremum over exactly B. |
| p∈B in every supremum | source | Dual supremum over exactly B. |
| u_bar | source | Attained primal witness. |
| u_bar∈A | source | Attained primal witness. |
| p_bar | source | Attained dual witness. |
| p_bar∈B | source | Attained dual witness. |
| x in saddle predicate | source | Every competing primal point. |
| x∈A in saddle predicate | source | Every competing primal point. |
| y in saddle predicate | source | Every competing dual point. |
| y∈B in saddle predicate | source | Every competing dual point. |

## Source against note; note against Lean

The actual production signature at lean/AnalysisBase/Convex/MinimaxCoercive.lean:776 agrees with the challenge at :56. It preserves both bounded-set alternatives. In particular it does not replace infimal coercivity in p by the stronger assertion that a single u₀ makes L(u₀,p) tend to −infinity. No hidden finiteness assumption is imposed on infimal slices. The `EReal` annotations in the actual Lean source apply to all nested infima/suprema, even where generated pretty-printing suppresses them.

The note says reflexive normed spaces while the source says reflexive Banach spaces. There is no enlargement in substance: the canonical map into the bidual is an isometry (Hahn–Banach), its surjectivity makes it an onto isometry with a complete space, and hence the original normed space is complete. Each space has this assumption separately. Convex norm-closed sets are weakly closed; convex l.s.c. and concave u.s.c. slices have weakly closed sublevel/superlevel sets. These are the precise reasons reflexivity supplies the weak compactness needed in the source proof.

## Mathematical reconstruction and dependence

Choose a slice p₀ whose primal sublevels are bounded, or use boundedness of A. Its l.s.c. convex coercive slice attains a finite minimum; thus g(p₀)=inf_A L(·,p₀) is finite. The one-sided minimax result supplies a minimizing u_bar and equality inf sup = sup inf. The function g is concave and u.s.c.; its upper level sets are bounded by (2.37), or B is already bounded. A maximizing net/compactness argument in the reflexive weak topology therefore attains sup_B g at p_bar: restrict to the nonempty weakly compact upper level set g≥g(p₀). The function g is bounded above pointwise by the finite number L(u₀,p) for any fixed u₀∈A, so its attained maximum cannot be +infinity, and g(p₀) bounds that maximum below. Thus the minimax value is finite. Saddle inequalities and both displayed equalities follow. This explains why allowing g(p)=−infinity elsewhere does not make the conclusion empty.

All witnesses may depend on V,Z,A,B,L and the coercivity data; no uniform modulus is claimed. p₀ precedes M and cannot be chosen afresh for each level; both radii precede the points over which their estimates must hold. No project structure or bundle occurs. `IsSaddlePointOn` is upstream and its two membership requirements are explicitly supplied for the witnesses.

## Vacuity, junk values and coverage

Example: V=Z=R, A=B=R, L(u,p)=u²−p² satisfies the unbounded coercive branches and has saddle (0,0). Singletons A=B={0} witness the bounded branches. Suprema and infima are in EReal, so unboundedness is represented by genuine infinities, never real `sInf`'s default zero. The attained value is a real number. There is no derivative, integral or division. No invalid L¹ weak-subsequence argument is used; reflexivity and weak compactness are explicit. The theorem proves existence with attainment and minimax equality, not merely an inequality. It is readable and has the source's scope. A sentence in the note's proof idea suggesting a uniform bound on g from L(u_bar,p₀) before establishing minimax finiteness should be read through the minimax argument above; it does not change the Statement.

## Mechanical warnings and audit boundary

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because `docs/ledger.csv` is out of date. It printed unrelated proved/open-task warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, plus the aggregate notice that 388 upstream declarations have no note. It printed no warning for this target and no zero-argument Prop warning in this run. The source-level definition closure was independently inspected above; absence of a warning is not being substituted for that inspection, especially where exported formal status is stale.

This is a fidelity audit, not a fresh build or a new proof-check receipt. No build, audit/approve/review command, source edit, ledger rewrite, or git mutation was performed. No other auditor comparison or seeded-test answer was read. Only the requested comparison files were edited; the audit recorder owns version fingerprints and recording.
