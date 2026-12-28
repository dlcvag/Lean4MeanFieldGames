# Fidelity comparison: Saddle-Point-Set-Eq-Prod

Auditor: codex. Source-premise reconstruction recorded before opening the target Lean or challenge. Only source locators/front matter were consulted to locate these passages; no other auditor comparison was read.

## Source premises and quantifiers (first pass)

Ekeland–Témam, literature/books/foundations/EkelandTemam1999.pdf, Chapter VI §1, Proposition 1.4, printed p. 168 (PDF page 183), with the saddle convention of pp. 166–167. For arbitrary sets A,B and a real-valued L on A×B, a saddle pair (u,p) belongs to A×B and satisfies L(u,q)≤L(u,p)≤L(v,p) for every q∈B,v∈A. The set of all such pairs is a Cartesian product A0×B0 for subsets of A,B. No convexity, topology, nonemptiness or coercivity is assumed here; the reflexive/closed/convex hypotheses begin only AFTER Proposition 1.4 on p.168. The projections provide canonical A0,B0, including when the saddle set is empty.

## Comparison and verdict

Verdict: PASS — The note, production declaration and challenge agree. The preorder generalization is valid, and the domain-membership guards prevent vacuous saddle points.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Source correspondence / justification |
|---|---|---|
| universe u_1 | typing | Universe level of a carrier type; no mathematical restriction. |
| universe u_2 | typing | Universe level of a carrier type; no mathematical restriction. |
| universe u_3 | typing | Universe level of a carrier type; no mathematical restriction. |
| E : Type* | source | Ambient first set. |
| F : Type* | source | Ambient second set. |
| β : Type* | ruled | plan.md section 14: reusable abstract result; real source values are generalized to an order codomain. Independent proof below. |
| [Preorder β] | ruled | plan.md section 14; only transitivity is used in the rectangle proof below. |
| A : Set E | source | Primal domain, allowed empty. |
| B : Set F | source | Dual domain, allowed empty. |
| L : E → F → β | source | The function on A×B, extended off the product with irrelevant values. |
| A₀ (local let) | source | Canonical first projection of the saddle set. |
| B₀ (local let) | source | Canonical second projection. |
| u in A₀ | source | Primal point. |
| u ∈ A in A₀ | source | Explicit domain membership. |
| p in ∃ p ∈ B for A₀ | source | Dual witness. |
| p ∈ B in A₀ | source | Explicit domain membership. |
| p in B₀ | source | Dual point. |
| p ∈ B in B₀ | source | Explicit domain membership. |
| u in ∃ u ∈ A for B₀ | source | Primal witness. |
| u ∈ A in B₀ | source | Explicit domain membership. |
| q : E×F in saddle set | source | Candidate pair. |
| q.1 ∈ A | source | Primal membership. |
| q.2 ∈ B | source | Dual membership. |
| x in IsSaddlePointOn | source | Every competing primal point. |
| x ∈ A | source | Primal domain restriction. |
| y in IsSaddlePointOn | source | Every competing dual point. |
| y ∈ B | source | Dual domain restriction. |

## Source against note; note against Lean

The source's real-valued rectangle result is recovered by β=R. The note explicitly states the preorder generalization and defines the projections rather than leaving their existence implicit. lean/AnalysisBase/Convex/SaddlePoints.lean:55 and Challenges/AnalysisBase/Convex/SaddlePoints.lean:22 have identical target signatures. `IsSaddlePointOn` was checked in Mathlib/Order/SaddlePoint.lean:48: it means ∀x∈A ∀y∈B, L(u,y)≤L(x,p), and does not include membership of u,p. Membership is correctly imposed in all three sets here. On a member pair, plugging x=u or y=p makes this equivalent to the source's two inequalities.

## Independent proof of the generalization

Suppose (u,p₁) and (u₂,p) are saddle pairs. For any x∈A,y∈B, the first saddle inequality gives L(u,y)≤L(u₂,p₁), and the second gives L(u₂,p₁)≤L(x,p). Transitivity proves that (u,p) is a saddle pair. This is exactly the reverse inclusion from the product of projections; the forward inclusion and projection-subset assertions are immediate. No antisymmetry, completeness of the order, arithmetic, topology or convexity is used. The abstraction is a readable common order lemma for primal/dual optimal components, including extended-real codomains used elsewhere in this chapter, so section 14 applies.

## Semantic checks

There are no project-specific bundles or hidden fields. The local lets define unique sets from A,B,L; their existential elements may depend on those data and have exactly the source's scope. Empty A or B makes both sides empty, correctly rather than vacuously admitting outside points. For constant L on nonempty domains every pair is saddle, so nonempty examples exist. The conclusion is the full rectangle equality, not merely one inclusion or existence of a saddle. There are no derivatives, integrals, infinities converted to reals, or arbitrary choice values. The cross-inequality and its membership guards are readable and exactly preserve the minimization/maximization orientation.

## Mechanical warnings and audit boundary

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because `docs/ledger.csv` is out of date. It printed unrelated proved/open-task warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, plus the aggregate notice that 388 upstream declarations have no note. It printed no warning for this target and no zero-argument Prop warning in this run. The source-level definition closure was independently inspected above; absence of a warning is not being substituted for that inspection, especially where exported formal status is stale.

This is a fidelity audit, not a fresh build or a new proof-check receipt. No build, audit/approve/review command, source edit, ledger rewrite, or git mutation was performed. No other auditor comparison or seeded-test answer was read. Only the requested comparison files were edited; the audit recorder owns version fingerprints and recording.
