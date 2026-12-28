# Fidelity comparison: Frechet-Superdifferential

Auditor: codex. Source reconstruction written before opening the Lean declarations or reading the full notes.

## Source premises and quantifiers

Checked `literature/books/Tran2021/chapter1-HJ.tex`, Definition 1.7, lines 392–399: Ω is an open subset of R^n; u:Ω→R is arbitrary (no continuity is assumed here); x is any point of Ω; p ranges over R^n. The approach y→x is punctured and stays in Ω. D⁻ comprises exactly the p for which liminf (u(y)−u(x)−p·(y−x))/|y−x| ≥ 0; D⁺ uses limsup ≤ 0. Thus for each ε>0 there exists δ>0 (depending on u,x,p,ε) such that every y with 0<|y−x|<δ satisfies respectively remainder ≥ −ε|y−x| or remainder ≤ ε|y−x|. Membership predicates are the corresponding conditions on p.

## Binder and hypothesis table

Rows include the binders inside the defining predicate, not just the outer signature.

| Binder or hypothesis | Classification |
| --- | --- |
| Universe level of E | typing |
| E : Type*, real inner product carrier in place of R^n | ruled (plan.md section 14, functional analysis and target spaces; justification below) |
| [NormedAddCommGroup E] | typing |
| [InnerProductSpace ℝ E] | ruled (plan.md section 14, functional analysis and target spaces; justification below) |
| u : E → ℝ | source |
| x : E | source |
| p : E (set-builder variable) | source |
| ε : ℝ | source |
| 0 < ε | source |
| h : E, eventually in 𝓝 0 | source |

No project-defined bundle or structure is used. The normed group instance is the mathematical infrastructure for the declared real inner product space; it does not hide a regularity hypothesis on u. “source” for ε and h refers to the equivalent quantified meaning of the source limit, proved below.

## Source against note; note against Lean

The Statement accurately states the set of all members of the upper-limit ≤ 0 differential. In `lean/AnalysisBase/Spec/Convex/FrechetDifferentials.lean`, `IsSupergradient` is exactly `∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (0 : E), u (x + h) ≤ u x + inner ℝ p h + ε * ‖h‖`. `frechetSuperdiff` is exactly the set-builder over that predicate. `∀ᶠ h in 𝓝 0` means the inequality holds on some neighbourhood of zero; it does not require one neighbourhood to work for every ε. There is no reversal of sub/super, and no global supporting-plane inequality substituted for a local differential.

Independent equivalence and generalization proof: put y=x+h. For h≠0 the norm is strictly positive, so division by ‖h‖ turns the displayed ε-inequality into the corresponding bound on the remainder quotient. The bound for every ε>0 is equivalent to the indicated extended-real lower/upper-limit inequality: in the converse direction use ε/2 in the limit criterion to obtain the weak bound with ε. At h=0 the undivided inequality is equality, so adding zero to the punctured neighbourhood changes nothing. For a zero-dimensional space the punctured filter is empty; the lower limit is +∞ and upper limit −∞, giving the same membership. No finite-dimensional compactness, completeness or Riesz representation is needed for this argument. Inner-product vectors p are the stated carrier, not a claim that every functional on an incomplete space is represented. This is the permitted reusable inner-product-space formulation (plan.md section 14); its identified use is the differential testing in Hamilton–Jacobi theory.

For x in an open Ω, choose a ball B(x,r)⊆Ω. Intersect every testing neighbourhood with that ball. Any two total extensions of u|Ω then give the same predicate. This proves that total functions recover the full source definition at every interior point, rather than excluding functions originally defined only on Ω. The note explicitly discloses this encoding and the abstract carrier.

## Separate definition verdicts

- Body: PASS. Exact signed ε-condition and exact set-builder.
- Carrier/type: PASS. Set E contains precisely the eligible vectors, not slopes from another space. The real inner-product generalization is justified above.
- Independence of representatives: PASS. These are actual pointwise functions, not almost-everywhere equivalence classes; on the source's open domain the extension-independence proof applies.
- Characterization: PASS. The two directions of the limit equivalence establish equality with the source notion, not just consistency or one implication.
- Arbitrary choice/junk: PASS. No derivative, integral, division, infimum, supremum or chosen witness occurs in the body. The explanatory punctured quotient is never evaluated at zero.

## Nonvacuity, readability, and limits

For u=0, p=0 satisfies the inequality with equality, at every x. On R at zero, −|y| has precisely p∈[−1,1]; testing h>0 and h<0 yields both endpoints, and |p|≤1 directly verifies the bound. The opposite cusp has no such vector: take ε<1 and the two signs of h to force incompatible inequalities. Thus the predicate is neither always true nor always false; empty differentials are intentional. The zero-dimensional case also behaves correctly.

The Statement is readable standard mathematics. Ancillary prose about a singleton differential at every differentiability point must be read with a represented derivative (in particular in Euclidean or complete Hilbert space); a bare incomplete inner product space need not represent every continuous linear functional. This qualification does not affect the audited definition's Statement or its limit characterization; no completeness-dependent theorem is certified here.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` was attempted without `--write`. It exited before producing diagnostics: `PermissionError` opening `~/WorkLocal/lean4mfg/memory.lock`. Consequently this is not a claim of a clean mechanical coherence run. Manual inspection of the complete project-definition dependency bodies found no zero-argument Prop constant, hidden theorem assumption, project structure field, `Classical.choose`, or fallback definition. The imported coercivity structure in `StaticViscosity.lean` is not used by these definitions and contributes no hypotheses. No challenge is assigned. No build, recording command, or writing git command was run; other auditors' comparisons and seeded fixtures were not read.

The compact-support/restricted-measure trap, L∞ duality trap, L¹ weak-compactness trap, and vector-valued integration trap do not occur: these are pointwise real-valued predicates without integrals, measures, or compactness claims. There is no target theorem replaced by a weak auxiliary conclusion. Quantifier order and differential signs, rather than proof success, determine this audit. The definitions choose no witnesses; the only local witness is a neighbourhood, which may depend on u,x,p,ε and need not be uniform in any of them.

Citation checked against the local TeX, not merely the note's citation: Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), canonical bibliography entry `tranHamiltonJacobiEquationsTheory2021` in `bibliography/mfgv10_nn.bib`. The notes have empty `sources` metadata but identify the actual source and passage in Fidelity; this audit does not invent a bibliography key or change metadata.

Verdict: PASS
The definition's body and carrier faithfully encode the cited differential, with the disclosed and justified inner-product and total-function formulation.
