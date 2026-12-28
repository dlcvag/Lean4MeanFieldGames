# Fidelity comparison: Nemytskii-Continuous

Auditor: codex. Date: 2026-11-27.

## Source premises reconstructed before formal inspection

Source inspected: literature/books/foundations/EkelandTemam1999.pdf, printed p.77 (PDF p.92), Proposition IV.1.1; printed p.76 establishes Lebesgue integration. E,F are Banach spaces; Omega is a Borel subset of R^n with Lebesgue measure. For every fixed v, x↦g(x,v) is measurable; for almost every x, v↦g(x,v) is continuous. For every measurable u, G(u)(x)=g(x,u(x)). For arbitrary finite 1<=p,r<infinity, IF G maps all L^p(Omega;E) into L^r(Omega;F), THEN G is norm-continuous. Equivalently, every sequence u_n→u in L^p maps to a sequence converging in L^r. No uniform Lipschitz constant is promised. Brezis2011.pdf Exercise 4.20, printed p.124, is a scalar finite-measure special case: continuous a:R→R, |a(t)|<=C(|t|^(p/q)+1), finite p,q>=1, implies continuity L^p→L^q. The Ekeland proposition itself does not state that growth bound; a growth-based version requires its own mapping argument.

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
| u : ℕ → α → E | source | Arbitrary input sequence. |
| u₀ : α → E | source | Specified limit in L^r. |
| hu : ∀ n, MemLp (u n) (ENNReal.ofReal r) μ | source | Every term belongs to the input space. |
| n : ℕ in hu and both Tendsto expressions | source | Natural sequence index. |
| hu₀ : MemLp u₀ (ENNReal.ofReal r) μ | source | The limit belongs to the input space. |
| hlim : eLpNorm (u n - u₀) r μ → 0 | source | Norm convergence in the input space. |
| x : α in the output difference | typing | Composition argument. |

## Comparison and independent argument

Verdict: PASS

The note, `lean/AnalysisBase/Lp/Nemytskii.lean:163`, and challenge agree: every L^r-convergent sequence maps to an L^s-convergent sequence. The omitted membership conjunct in the conclusion is supplied by the mapping theorem with exactly the same hypotheses, so sequential continuity is full continuity in these norm/metric topologies, not merely convergence of a potentially nonintegrable difference.

The printed Ekeland proposition has a mapping assumption, not this growth assumption. The note explicitly identifies that distinction, and the locally available Brezis Exercise 4.20 gives the autonomous scalar growth version. The unavailable Krasnoselskii reference is not treated as independently verified evidence. This is a sufficient-growth corollary/extension, not a claim to formalize every map covered by Ekeland's abstract automatic-continuity result. The note's Statement uses a normed abelian group, correctly including Z; the Fidelity paragraph's reference to a normed space is a narrower illustrative description, not a hidden vector-space hypothesis. The 3 November ruling expressly permits the group formulation. No project-defined bundle hides additional hypotheses.

Independent general-measure mapping argument: approximate an a.e. strongly measurable u by simple functions. Only countably many values of those simple functions are used, so the exceptional sets in slice measurability can be combined into one null set. A.e. continuity then makes H(.,u(.)) a.e. strongly measurable. Since r/s>0, the s-th power of norm(u)^(r/s) is norm(u)^r. Thus abs(a)+abs(C)*norm(u)^(r/s) belongs to L^s and dominates the composition. This needs neither finite total measure, completeness of E, scalar multiplication on E, nor finite dimension. It applies on restricted Lebesgue spaces and to MFG integrands, the intended section 14 use. Putting v=0 in hgrowth also forces a≥0 a.e.; no unstated positivity assumption is necessary. Allowing negative C only strengthens the actual bound and causes no loophole.

All real exponents are finite, and hr,hs give nonzero positive denominators and nonzero ENNReal.ofReal exponents. `MemLp` uses the pinned Mathlib definition `eLpNorm < infinity`; eLpNorm is infinity on non-a.e.-strongly-measurable functions. This is actual measurable integrability, not a totalized-integral assertion. A.e.-equal input representatives give a.e.-equal outputs. The theorem's meaning depends on no arbitrary representative or choice. H=0, a=0, C=0 is a witness for every allowed space and exponent. For nontrivial sharp growth take E=R and H(x,v)=abs(v)^(r/s), a=0, C=1. There is no compact-support assumption, duality assertion or weak-L^1 compactness claim.

Independent continuity argument: from every subsequence extract a further subsequence whose L^r distances to u₀ have summable norms. Its pointwise distances have a scalar L^r sum w, by Minkowski and monotone convergence, and tend to zero a.e. Hence norm(u_n)≤norm(u₀)+w on this subsequence. The growth condition gives an L^s majorant for the compositions; continuity in v and dominated convergence of the s-th powers give convergence in L^s. The subsequence criterion proves convergence of the original sequence. Completeness of E is unnecessary: the limit u₀ is already supplied and the dominating sum is scalar. This proves the section 14 generalization independently of the implementation.

There is no promised modulus or uniform Lipschitz constant; convergence can depend on H, a, C, μ, r,s and the input sequence/limit. The output limit is specifically H(.,u₀), not an arbitrary witness. The finite-output restriction is substantive: on (0,1), H(x,v)=sin(v/x), u_n=1/(n+1), u₀=0 gives uniform input convergence but output essential sup norm equal to 1. Thus this result must not be silently read as L^infinity continuity. The note states this boundary explicitly. No conclusion is weakened to a selected subsequence.

## Mechanical checks and review scope

Ran `python3 -B tools/mfg.py coherence` without `--write`. It reported no statement-specific warning for this note, and no no-argument Prop in any of the ten audited statement closures. The run exited 1 because the built book edition is out of date. Its three open-task warnings concern GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; none is a premise or dependency of this statement. The aggregate message that 388 upstream declarations lack notes is a documentation backlog, not an extra hypothesis or a semantic pass certificate. These global issues were not changed.

This is a source/statement fidelity audit, not a fresh Lean build or an audit-record operation. The production signatures and definitions were read directly and compared with their challenges where present. No other review comparison or seeded-test fixture was read. Only the ten requested comparison files were written; no audit, approve, review, commit or other Git write was run.
