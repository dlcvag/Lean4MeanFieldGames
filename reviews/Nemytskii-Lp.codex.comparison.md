# Fidelity comparison: Nemytskii-Lp

Auditor: codex. Date: 2026-11-27.

## Source premises reconstructed before formal inspection

Source inspected: literature/books/foundations/EkelandTemam1999.pdf, printed p.77 (PDF p.92), Proposition IV.1.1. On a Borel subset Omega of R^n, E,F Banach, g Caratheodory, finite exponents >=1, the proposition ASSUMES the superposition maps L^p into L^r and proves continuity. Thus it is not itself a proof of a growth-based mapping theorem. The attribution to Krasnoselskii there is not a locally available second source. Independently reconstruct the intended mapping result: finite r,s>=1; H measurable in x at each v and continuous in v for a.e. x; |H(x,v)|<=|a(x)|+C||v||^(r/s) for all v outside one null set; a in L^s; C>=0. For every u in L^r, H(.,u(.)) is in L^s. Brezis2011.pdf Exercise 4.20 (printed p.124) confirms the scalar autonomous case on finite measure with constant a. Constants a,C belong to H's growth bound and cannot depend on u.

These premises were written before opening the Lean statement or challenge. Citation metadata and source-location prose were consulted to locate the sources; no other comparison was read.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason / scope |
|---|---|---|
| α | ruled | General measure space; plan.md section 14; independent argument below. |
| {_ : MeasurableSpace α} | typing | The sigma algebra needed for μ. |
| μ : Measure α | ruled | Arbitrary measure under plan.md section 14; no geometry used. |
| E : Type* | ruled | Normed group input; docs/SPEC_CHANGES.md, 3 November 2026 Nemytskii entry. |
| [NormedAddCommGroup E] | ruled | Same docs/SPEC_CHANGES.md entry removes finite dimension and scalar structure; argument below. |
| H : α → E → ℝ | source | Caratheodory integrand; real output is the scalar case, with the input generalization recorded above. |
| hmeas : ∀ v, AEStronglyMeasurable (H · v) μ | standing | Caratheodory measurability, in the a.e. representative convention. |
| v : E in hmeas | source | Every fixed input value; no shared exceptional set across all v is asserted here. |
| hcont : ∀ᵐ x, Continuous (H x) | source | One null set outside which the entire input map is continuous. |
| r : ℝ | source | Finite input exponent, as in both cited finite-exponent results. |
| s : ℝ | source | Finite output exponent. |
| hr : 1 ≤ r | source | Source exponent range. |
| hs : 1 ≤ s | source | Source exponent range. |
| a : α → ℝ | ruled | L^s envelope replaces constant term in Brezis 4.20; plan.md section 14 general-measure growth estimate, proved below. |
| ha : MemLp a (ENNReal.ofReal s) μ | ruled | Integrable envelope in that plan.md section 14 extension; independent proof below. |
| C : ℝ | source | Uniform growth constant; can be replaced by its absolute value. |
| hgrowth : ∀ᵐ x, ∀ v, abs(H x v) ≤ a x + C * norm(v)^(r/s) | ruled | Growth version of Brezis 4.20 under plan.md section 14, not an extra premise attributed to Ekeland IV.1.1; proof below. |
| x : α in a.e. hypotheses | typing | Measured variable, with the indicated a.e. quantifier. |
| v : E in hgrowth | source | Growth bound uniform in the input; same exceptional null set for every v. |
| u : α → E | source | Arbitrary member of the input L^r class. |
| hu : MemLp u (ENNReal.ofReal r) μ | source | Input membership includes a.e. strong measurability. |
| x : α in the conclusion | typing | Composition argument. |

## Comparison and independent argument

Verdict: PASS

The note, `lean/AnalysisBase/Lp/Nemytskii.lean:77`, and its challenge agree on the full mapping conclusion and all hypotheses. It proves membership, including measurability, rather than merely a formal integral bound.

The printed Ekeland proposition has a mapping assumption, not this growth assumption. The note explicitly identifies that distinction, and the locally available Brezis Exercise 4.20 gives the autonomous scalar growth version. The unavailable Krasnoselskii reference is not treated as independently verified evidence. This is a sufficient-growth corollary/extension, not a claim to formalize every map covered by Ekeland's abstract automatic-continuity result. The note's Statement uses a normed abelian group, correctly including Z; the Fidelity paragraph's reference to a normed space is a narrower illustrative description, not a hidden vector-space hypothesis. The 3 November ruling expressly permits the group formulation. No project-defined bundle hides additional hypotheses.

Independent general-measure mapping argument: approximate an a.e. strongly measurable u by simple functions. Only countably many values of those simple functions are used, so the exceptional sets in slice measurability can be combined into one null set. A.e. continuity then makes H(.,u(.)) a.e. strongly measurable. Since r/s>0, the s-th power of norm(u)^(r/s) is norm(u)^r. Thus abs(a)+abs(C)*norm(u)^(r/s) belongs to L^s and dominates the composition. This needs neither finite total measure, completeness of E, scalar multiplication on E, nor finite dimension. It applies on restricted Lebesgue spaces and to MFG integrands, the intended section 14 use. Putting v=0 in hgrowth also forces a≥0 a.e.; no unstated positivity assumption is necessary. Allowing negative C only strengthens the actual bound and causes no loophole.

All real exponents are finite, and hr,hs give nonzero positive denominators and nonzero ENNReal.ofReal exponents. `MemLp` uses the pinned Mathlib definition `eLpNorm < infinity`; eLpNorm is infinity on non-a.e.-strongly-measurable functions. This is actual measurable integrability, not a totalized-integral assertion. A.e.-equal input representatives give a.e.-equal outputs. The theorem's meaning depends on no arbitrary representative or choice. H=0, a=0, C=0 is a witness for every allowed space and exponent. For nontrivial sharp growth take E=R and H(x,v)=abs(v)^(r/s), a=0, C=1. There is no compact-support assumption, duality assertion or weak-L^1 compactness claim.

The growth data a,C are fixed before u and independent of u. There is no new constant or chosen witness in the conclusion. This is the stated finite r,s mapping result; an infinity exponent cannot be inserted into the real ratio r/s. Separate endpoint formulations with appropriate boundedness data are outside the claim. The exact mapping property needed for continuity is present. The theorem remains readable as the usual Caratheodory growth estimate.

## Mechanical checks and review scope

Ran `python3 -B tools/mfg.py coherence` without `--write`. It reported no statement-specific warning for this note, and no no-argument Prop in any of the ten audited statement closures. The run exited 1 because the built book edition is out of date. Its three open-task warnings concern GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; none is a premise or dependency of this statement. The aggregate message that 388 upstream declarations lack notes is a documentation backlog, not an extra hypothesis or a semantic pass certificate. These global issues were not changed.

This is a source/statement fidelity audit, not a fresh Lean build or an audit-record operation. The production signatures and definitions were read directly and compared with their challenges where present. No other review comparison or seeded-test fixture was read. Only the ten requested comparison files were written; no audit, approve, review, commit or other Git write was run.
