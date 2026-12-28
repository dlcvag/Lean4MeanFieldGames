# Fidelity comparison: Nemytskii-Mixed-Nonneg-Vec-Lp

Auditor: codex (OpenAI). Date: 2026-11-29. Independent source-first review; no other comparison consulted.

## Source reconstruction (recorded first)

Source premises reconstructed before opening the Lean or challenge: `literature/books/foundations/EkelandTemam1999.pdf`, printed pp.75–77 (PDF pages 90–92, inspected as images), Chapter IV section 1.2, Proposition 1.1. Omega is a Borel subset of R^n with Lebesgue measure; E and F are Banach spaces. For every fixed xi, x -> g(x,xi) is measurable; for almost every x, xi -> g(x,xi) is continuous. The exponents satisfy 1 <= p,r < infinity. The premise is that the superposition map G maps ALL of L^p(Omega;E) into L^r(Omega;F); the conclusion is norm continuity of G. No polynomial growth inequality, second exponent, nonnegative-density restriction, or quantitative boundedness estimate occurs in this proposition. Thus a mixed-growth membership result must be assessed as a separately justified project lemma, not as a transcription of Proposition 1.1.

## Comparison and verdict

Verdict: FAIL

This is a fidelity/target-coverage failure under plan.md section 14's explicit endpoint rule, not a counterexample to the finite-exponent Lean implication. The note and actual Lean statement agree and the finite statement is mathematically correct. The note honestly distinguishes the project membership lemma from Ekeland–Temam's different continuity theorem. However, it retains only finite s although the membership assertion holds at s=infinity too; it gives no endpoint failure or source justification for that restriction. The available `Nemytskii-Linfty` companion states scalar **linear** growth, not this mixed polynomial-growth result. No mixed infinity target was found in the Nemytskii Lean/challenge files.

Counterexample to coverage, and to treating finiteness as essential: take Omega=R with Lebesgue measure, E=R, V=R, a=b=2, C=1, g=0, F(x,p,m)=p²+m², P=M=1. All section/continuity/growth assumptions hold (also on the nonnegative half-space). Inputs and output 2 belong to L^infinity, while P and M belong to no finite L^(2s) on R. Consequently no allowed real s instantiation of this theorem covers this legitimate endpoint case. The mixed quadratic growth is not a globally linear-growth hypothesis on E×R. This example refutes endpoint completeness, not the finite theorem. A new endpoint result or a combined statement would address the failure; none was written here.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Ω : Type* | ruled | plan.md section 14: arbitrary measure spaces for Lp estimates; argument below. |
| E : Type* | ruled | plan.md section 14: normed-group input suffices for simple approximation and norm powers. |
| [MeasurableSpace Ω] | typing | Measurable base structure. |
| μ : Measure Ω | ruled | plan.md section 14: arbitrary measure, with no finite-mass or sigma-finiteness requirement. |
| [NormedAddCommGroup E] | ruled | plan.md section 14: estimates and simple approximations need neither a vector-space structure nor completeness. |
| V : Type* | ruled | plan.md section 14: normed target for an estimate; proof below. |
| [NormedAddCommGroup V] | ruled | plan.md section 14: no integration of V-valued functions is asserted, so completeness is unnecessary. |
| F : Ω → E → ℝ → V | ruled | plan.md section 14: concrete mixed-growth superposition lemma for momentum/density inputs. |
| hmeas | ruled | plan.md section 14: a.e. strong section measurability replaces source measurability; every p and m≥0 has this property. |
| hcont | source | Carathéodory continuity outside one null set; restricted to the physical half-space, using the retraction argument below. |
| a : ℝ | ruled | plan.md section 14: first growth power in the project Lp estimate. |
| b : ℝ | ruled | plan.md section 14: second growth power in the project Lp estimate. |
| s : ℝ (hence s<∞) | excess | The source finite-exponent restriction belongs to a different continuity theorem. For this membership theorem infinity also works; plan.md section 14 requires that endpoint and no mixed endpoint companion was found. |
| ha : 0<a | ruled | plan.md section 14: positive power converts L^(as) membership to L^s membership of the norm power. |
| hb : 0<b | ruled | plan.md section 14: same for the density power. |
| hs : 1≤s | standing | Banach Lp exponent range, including 1; finiteness is separately flagged above. |
| g : Ω → ℝ | ruled | plan.md section 14: spatial envelope for the growth estimate. |
| hg : MemLp g (ofReal s) μ | ruled | plan.md section 14: exactly the integrability of the envelope needed for domination. |
| C : ℝ | ruled | plan.md section 14: one uniform growth constant, independent of x,p,m; arbitrary sign is harmless by absolute-value domination. |
| hgrowth | ruled | plan.md section 14: the displayed mixed polynomial bound is the project premise, with one null exceptional set independent of p,m. |
| P : Ω → E | source | Arbitrary strongly measurable input representative. |
| hP : MemLp P (ofReal (a*s)) μ | ruled | plan.md section 14: first input exponent dictated by the growth bound. |
| M : Ω → ℝ | ruled | plan.md section 14: second, scalar density input. |
| hM : MemLp M (ofReal (b*s)) μ | ruled | plan.md section 14: second input exponent dictated by the growth bound. |
| hM_nn : 0≤M a.e. | ruled | plan.md section 14: physical nonnegative-density variant, proved by retraction; no regularity of F at negative densities is needed. |

Own proof sketch for all permitted generalizations: a.e. strongly measurable (P,M) admits simple approximations converging a.e. Each approximation takes finitely many values, and the union over all approximations is countable. Thus section measurability supplies simultaneous measurable versions on a common full-measure set for just those values. Continuity then makes the corresponding compositions converge to F(x,P(x),M(x)). This proves a.e. strong measurability without separability or completeness of the whole input/output space. For finite s, (||P||^a)^s=||P||^(as) and (|M|^b)^s=|M|^(bs). The function |C| (||P||^a+|M|^b+|g|) belongs to L^s and dominates the output norm. This also handles arbitrary signs of C and g. For the half-space variant replace m by max(m,0); this is a continuous retraction, the clamped power is bounded by |m|^b, and clamping M agrees with M a.e. For s=infinity the same measurability argument and the essential bound |C|(||P||_infinity^a+||M||_infinity^b+||g||_infinity) prove the omitted endpoint directly.

The conclusion is only membership, with no existential constant or uniform numerical bound being falsely advertised. The given C may depend on F,a,b,s,g and the underlying space, but not on the point or the evaluated p,m. P and M are chosen after the growth hypothesis. No choice of representatives affects membership because a.e. equal inputs give a.e. equal compositions. Quantifier order is important: `hgrowth` is a.e. x, then all p,m, and hcont likewise has a single full-measure set; hmeas may have different exceptional sets for individual fixed sections, which is sufficient by the countable approximation argument.

Vacuity and junk values: choose F=0, g=0, C=1 and P=M=0 on any measure space for a concrete witness. Positive a,b and s>=1 make all `ofReal` exponents finite and strictly positive; negative powers and division by zero do not occur. Real powers of m are evaluated in the growth premise only for m>=0, and the input is nonnegative a.e.; arbitrary negative-density values do not influence the conclusion. `MemLp` includes a.e. strong measurability and finite eLpNorm, so this is not a junk-integral assertion. The target-space trap is addressed by the measurability argument; no scalar-duality, L1 weak compactness or compact-support inference is made.

Actual source inspection: the relevant signatures in `lean/AnalysisBase/Lp/NemytskiiMixed.lean` match `Challenges/AnalysisBase/Lp/NemytskiiMixed.lean` and the note, including all sign and half-space conditions. There are no project-defined bundles or nullary propositions in their statements. `mfg.py coherence` printed no declaration-specific or nullary-Prop warning for this note. Its only failure was the stale ledger, with unrelated open-task warnings and an aggregate upstream-note count. This review did not rebuild or claim a fresh challenge check. All non-endpoint hypotheses are readable mathematical conditions, and the note correctly claims membership rather than the source's full continuity theorem.
