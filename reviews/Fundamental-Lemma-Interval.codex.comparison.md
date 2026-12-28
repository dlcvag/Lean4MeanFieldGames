# Fundamental-Lemma-Interval — codex comparison

Verdict: PASS — mathematical statement assessment, subject to the procedural limitation below.

Process limitation: I read the notes (including generated signatures) and then the Lean before writing this reconstruction. This does not satisfy the requested premises-first chronology. The mathematical assessment below is not a claim of procedural compliance; an independent fresh audit is needed for that requirement. No other comparison or audit fixture was read.

Source status: `sources: []`, with the project-lemma tag. No printed theorem is claimed; the applicable basis is plan.md section 7's project-lemma ruling and the independent proof sketch below, rather than a verified literature attribution.

Mechanical check: `mfg.py coherence` reported no argument-free Prop warning for these declarations. It reported unrelated generated-book mismatches and a stale ledger; no generated files were changed. No build or kernel check was performed in this statement audit.

Premises and quantifiers: real endpoints 0,T; scalar continuous h tested against every globally smooth scalar η vanishing at both endpoints. The vector form uses a real Banach target, continuity only on (0,T), and every globally smooth η whose topological support is compact and contained in (0,T). The auxiliary claim needs a normed additive group target, continuity on the interval and a.e. zero there.

Independent proof: continuous nonzero data at an interior point remains separated from zero on a smaller open interval of positive Lebesgue measure, proving the auxiliary claim. For the vector claim a continuous linear functional separating a nonzero value, followed by a nonnegative smooth bump on a sufficiently small interval, produces a nonzero integral, a contradiction. Compact interior support makes the product continuous with compact support and integrable. Endpoint-vanishing scalar tests include these bumps, proving the scalar form. These arguments justify the full target-space generality.

The three signatures agree between `lean/AnalysisBase/FunctionalAnalysis/FundamentalLemmaInterval.lean` and its named challenge. The Statement distinguishes global scalar continuity from interior vector continuity. Its auxiliary claim is explained in Proof idea. T≤0 has empty conclusion, explicitly acknowledged; T>0 and the zero function give genuine witnesses. Compact support alone is not being confused with interior support: tsupport inclusion is explicit. Scalar tests are integrable on the compact interval; vector tests have compact interior support, so neither uses junk integrals. Completeness is explicitly provided for the Bochner integral. There are no existential constants or uniformity claims. This is the advertised continuous interval lemma, not a claim of the full distributional theorem. No scalar duality or weak-L1 compactness assertion is made.

Coherence additionally warns that FUNDAMENTAL-LEMMA-INTERVAL-CONTINUOUS remains open despite proved status; this does not affect the mathematics.

| Binder or hypothesis | Classification |
|---|---|
| E : Type (auxiliary) | ruled (plan.md section 7, project-lemma ruling) |
| NormedAddCommGroup E | ruled (plan.md section 7, project-lemma ruling) |
| t : ℝ (auxiliary endpoint) | ruled (plan.md section 7, project-lemma ruling) |
| Φ : ℝ → E (auxiliary) | ruled (plan.md section 7, project-lemma ruling) |
| hΦ_cont : ContinuousOn Φ (Ioo 0 t) | ruled (plan.md section 7, project-lemma ruling) |
| h_ae : a.e. s, s ∈ Ioo 0 t → Φ s = 0 | ruled (plan.md section 7, project-lemma ruling) |
| s : ℝ in h_ae and conclusion | ruled (plan.md section 7, project-lemma ruling) |
| s ∈ Ioo 0 t in auxiliary implication | ruled (plan.md section 7, project-lemma ruling) |
| F : Type (vector target) | ruled (plan.md section 7, project-lemma ruling) |
| NormedAddCommGroup F | ruled (plan.md section 7, project-lemma ruling) |
| NormedSpace ℝ F | ruled (plan.md section 7, project-lemma ruling) |
| CompleteSpace F | ruled (plan.md section 7, project-lemma ruling) |
| T : ℝ (scalar and vector) | ruled (plan.md section 7, project-lemma ruling) |
| Φ : ℝ → F | ruled (plan.md section 7, project-lemma ruling) |
| hΦ : ContinuousOn Φ (Ioo 0 T) | ruled (plan.md section 7, project-lemma ruling) |
| H : universal vector integral identity | ruled (plan.md section 7, project-lemma ruling) |
| η : ℝ → ℝ in both test hypotheses | ruled (plan.md section 7, project-lemma ruling) |
| ContDiff ℝ ∞ η | ruled (plan.md section 7, project-lemma ruling) |
| HasCompactSupport η (vector) | ruled (plan.md section 7, project-lemma ruling) |
| tsupport η ⊆ Ioo 0 T (vector) | ruled (plan.md section 7, project-lemma ruling) |
| h : ℝ → ℝ | ruled (plan.md section 7, project-lemma ruling) |
| hh : Continuous h | ruled (plan.md section 7, project-lemma ruling) |
| H : universal scalar integral identity | ruled (plan.md section 7, project-lemma ruling) |
| η 0 = 0 (scalar) | ruled (plan.md section 7, project-lemma ruling) |
| η T = 0 (scalar) | ruled (plan.md section 7, project-lemma ruling) |
| t : ℝ in scalar/vector conclusion | ruled (plan.md section 7, project-lemma ruling) |
| t ∈ Ioo 0 T in conclusion | ruled (plan.md section 7, project-lemma ruling) |

No project-defined structure bundles occur beyond the explicitly inspected Bregman definition where applicable. Standard Mathlib typeclasses carry their usual algebraic, topological and measure-theoretic laws.
