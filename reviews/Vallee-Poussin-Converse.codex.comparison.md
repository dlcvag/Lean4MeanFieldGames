# Fidelity comparison: Vallee-Poussin-Converse

Auditor: codex. Date: 2026-11-27.

## Source premises reconstructed before formal inspection

Source inspected: literature/books/foundations/Brezis2011.pdf, Problem 23 D2, printed p.469, with D's finite-total-measure assumption on p.468 and equi-integrability definition on p.466. For every equi-integrable F⊂L^1 there exist a single convex increasing G:[0,infinity)→[0,infinity) and a single finite bound C such that G(t)/t→infinity and ∫G(|f|)<=C for every f∈F. Equi-integrability includes uniform L^1 boundedness and uniform small-set absolute continuity. G and C may depend on the whole family and measure, but not on its individual member. Strict increase is stronger than the printed increase and needs justification; adding t preserves the uniform integral bound because the family is L^1 bounded.

These premises were written before opening the Lean statement or challenge. Citation metadata and source-location prose were consulted to locate the sources; no other comparison was read.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason / scope |
|---|---|---|
| α : Type* | standing | The arbitrary measure-space carrier of Problem 23. |
| {_ : MeasurableSpace α} | typing | Sigma algebra on the carrier. |
| μ : Measure α | standing | Source measure. |
| [IsFiniteMeasure μ] | source | Part D explicitly assumes finite total measure. |
| ι : Type* | typing | Indexing a family rather than a subset. |
| f : ι → α → ℝ | source | Arbitrary scalar family F. |
| hf : ∀ i, Integrable (f i) μ | source | F is a subset of L^1. |
| i : ι in membership and uniform bounds | source | All members, with constants independent of i. |
| hui : UniformIntegrable f 1 μ | source | Equi-integrability in the finite-measure setting. |
| hui: UnifIntegrable f 1 μ | source | Uniform small-set absolute continuity. |
| hui: ∃ B : ℝ≥0, ∀ i, eLpNorm (f i) 1 μ ≤ B | source | Single uniform L^1 bound, not separate bounds per member. |
| G : ℝ → ℝ, existential in the conclusion | typing | Real extension of the source half-line witness; its requirements are listed below. |
| ∀ t, 0≤t → 0≤G t | source | Source nonnegative codomain. |
| t : ℝ and 0≤t in nonnegativity | source | All nonnegative inputs. |
| ConvexOn ℝ (Set.Ici 0) G | source | Source convexity on the half-line. |
| StrictMonoOn G (Set.Ici 0) | ruled | Stronger increasing witness under plan.md section 14 strongest-conclusion policy; construction below. |
| Tendsto (fun t => G t / t) atTop atTop | source | Source superlinear growth. |
| t : ℝ in the limit | source | Positive-infinity asymptotic variable. |
| C : ℝ, existential after G | source | A bound depending on the family and G, uniform in i. |
| ∀ i, lintegral (ofReal (G (abs(f i)))) ≤ ofReal C | source | Uniform bound for every member using that same G,C. |
| x : α in the integral | typing | Integration variable. |

## Comparison and independent argument

Verdict: PASS

The note and `lean/AnalysisBase/Lp/ValleePoussin.lean:111` agree exactly with the challenge. Brezis D2 asks for increasing and convex G; the formal result strengthens increasing to strictly increasing. That is legitimate: adding t to a nondecreasing witness changes the bound by at most the uniform L^1 bound. The note discloses the strengthening. The function's negative-real extension is irrelevant. `hf` is redundant given current Mathlib's `hui`, but is expressly a source assumption F⊂L^1, hence is not excess. No project-defined bundle appears.

Definitions checked: Mathlib `UniformIntegrable` really includes both uniform absolute continuity and uniform boundedness. Its second conjunct bounds eLpNorm by one nonnegative real number; it cannot encode unbounded L^1 norms. On finite measure its meaning equals Brezis's equi-integrability; the spatial condition is automatic. ConvexOn and StrictMonoOn constrain the entire nonnegative half-line, not just values attained by f. G is therefore a genuine superlinear function, not a lookup table on the family.

Independent construction and witness dependence: amplitude tails tend uniformly to zero. Choose thresholds a_n≥n+1 so that sup_i ∫_{abs(f_i)≥a_n} abs(f_i)≤2^(-n). Set G(t)=t+Σ_n max(t-a_n,0). The sum is locally finite, so G is finite and continuous, convex, nonnegative for t≥0, and strictly increasing. For any integer N, once t≥2 max_{n<N} a_n, G(t)/t≥1+N/2, establishing superlinearity. Tonelli bounds ∫G(abs(f_i)) by B+Σ_n 2^(-n), where B is the family's uniform L^1 bound. Thus G and C are chosen using the entire family and measure before i; no member-dependent witness can satisfy the formal quantifier order. This also independently proves the stricter conclusion permitted by section 14.

Although continuity is not a separate conclusion conjunct, a finite convex nondecreasing function on [0,infinity) is continuous there: convexity gives interior continuity and the secant bound at 0 together with monotonicity gives right-continuity. Thus the integral really is of a measurable nonnegative function. Its lower integral is bounded by a finite `ofReal C`, ruling out zero fallback. Division at zero in the asymptotic ratio has no effect on atTop. Choice of thresholds in a proof is legitimate existence reasoning; no canonical G is claimed, and the specification itself uses no arbitrary selected function.

The zero family satisfies all premises and admits G(t)=t+t^2 on the nonnegative half-line and C=0; the empty index type is also harmless. A merely L^1-bounded family of concentrating spikes does not satisfy hui, so the known L^1 compactness trap is excluded. No duality, compact support, or vector-completeness claim is made. The complete converse criterion is present, with readable mathematical assumptions.

## Mechanical checks and review scope

Ran `python3 -B tools/mfg.py coherence` without `--write`. It reported no statement-specific warning for this note, and no no-argument Prop in any of the ten audited statement closures. The run exited 1 because the built book edition is out of date. Its three open-task warnings concern GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; none is a premise or dependency of this statement. The aggregate message that 388 upstream declarations lack notes is a documentation backlog, not an extra hypothesis or a semantic pass certificate. These global issues were not changed.

This is a source/statement fidelity audit, not a fresh Lean build or an audit-record operation. The production signatures and definitions were read directly and compared with their challenges where present. No other review comparison or seeded-test fixture was read. Only the ten requested comparison files were written; no audit, approve, review, commit or other Git write was run.
