# Fidelity comparison: Interval-Sobolev-Spaces

Auditor: codex (OpenAI), 2026-12-04. Scope: the ten declarations requested; no challenge.

## Source premises recorded before opening the Lean

Source: bibliography key `brezisFunctionalAnalysisSobolev2010` identifies Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*. Checked the local main-checkout `literature/books/foundations/Brezis2011.pdf`, printed pp. 202–204 and 217–218. The worktree itself has no literature directory. Only citation discovery was performed in the note before this reconstruction; no Lean or other audit comparison was read.

Section 8.2 fixes an open interval I=(a,b), possibly unbounded, and 1 ≤ p ≤ ∞. Functions are real-valued Lebesgue equivalence classes. For each u in Lp(I), membership in W1p means there exists g in Lp(I) such that, for every compactly supported C1 test function phi on I, integral(u phi') = -integral(g phi). The derivative g is unique almost everywhere (footnote 2). The norm is ||u||p+||g||p. Proposition 8.1 asserts completeness for all these p, reflexivity only for 1<p<∞, and separability only for p<∞; its proof realizes W1p as the closed graph in Lp×Lp. No finite-measure assumption is imposed.

Section 8.3 defines W01p only for 1 ≤ p < ∞ as the closure of Cc1(I) in W1p, with the inherited norm, and asserts that it is Banach. Footnote 10 explicitly does not define it for p=∞. Theorem 8.12 quantifies over every u in W1p(I) at these finite exponents and says membership in W01p is equivalent to zero boundary values of the continuous representative. It covers bounded and unbounded intervals. On a bounded interval the endpoints are finite real numbers a<b and the condition is u(a)=u(b)=0; it is not a condition on arbitrary representatives of an Lp class. Neither definition has a chosen derivative fallback. These are the source premises against which the implementation is to be checked.

## Comparison and binder inventory

Read after the reconstruction: the complete note; `lean/AnalysisBase/Spec/Sobolev/Interval.lean`; the definitions, seven requested results, and supporting proofs in `lean/AnalysisBase/Sobolev/IntervalDual.lean`. Visually checked PDF pages 217–218 (printed 202–203) and 232 (printed 217), including footnote 10.

The source fixes an interval, whereas the note explicitly states an open subset of the real line. These are not literally the same premise: disconnected open sets are included. The relevant authorization is the specific open-set change recorded in `docs/SPEC_CHANGES.md`, entry of 2 December 2026 for `Spec/Sobolev/Interval.lean`, in addition to section 14's open Euclidean Sobolev setting. The note's last phrase “as in Brezis” should be read as referring to openness, not as a claim that Brezis assumes arbitrary open sets. The actual Statement is explicit, and this generalization is sound by the proof sketch below. No connectedness is needed by these graph/closure results. The trace equivalence does require an interval and has exactly that premise.

In the table, J denotes `IntervalJet`; G denotes `intervalSobolevGraph`; Z denotes `intervalSobolevZero`; MG denotes `mem_intervalSobolevGraph_iff`; CG and CZ denote the two `isClosed_...` results; BG and BZ denote the two `instCompleteSpace...` instances; L denotes `intervalSobolevZero_le_intervalSobolevGraph`; T denotes `mem_intervalSobolevZero_Ioo_iff`. Repeated internal binders of G and MG, and of Z's generator predicate, are expanded below. The ambient/product and submodule structures add no unlisted project-specific hypothesis.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| J: `I : Opens ℝ` | ruled | `docs/SPEC_CHANGES.md`, 2 December 2026 open-set carrier entry; plan.md section 14. |
| J: `p : ENNReal` | typing | Extended nonnegative exponent type; the ambient type exists beyond the advertised normed range, but all Sobolev assertions require p≥1. |
| G: `I : Opens ℝ` | ruled | `docs/SPEC_CHANGES.md`, 2 December 2026 open-set carrier entry. |
| G: `p : ENNReal` | typing | Encodes finite p and infinity. |
| G: `[Fact (1 ≤ p)]`, including its `out` field | source | Section 8.2 exponent range. |
| Z: `I : Opens ℝ` | ruled | `docs/SPEC_CHANGES.md`, 2 December 2026 open-set carrier entry. |
| Z: `p : ENNReal`, including infinity | ruled | plan.md section 14 endpoints; disclosed closure extension, proved below, not Brezis's definition at infinity. |
| Z: `[Fact (1 ≤ p)]`, including `out` | source | Lower exponent bound. |
| MG: `{I : Opens ℝ}` | ruled | `docs/SPEC_CHANGES.md`, 2 December 2026 open-set carrier entry. |
| MG: `{p : ENNReal}` | typing | Extended exponent encoding. |
| MG: `[Fact (1 ≤ p)]`, including `out` | source | Section 8.2 exponent range. |
| MG: `x : IntervalJet I p` | source | Arbitrary pair (u,g) of Lp classes in the weak-derivative identity. |
| CG: `I : Opens ℝ` | ruled | `docs/SPEC_CHANGES.md`, 2 December 2026 open-set carrier entry. |
| CG: `p : ENNReal` | typing | Extended exponent encoding. |
| CG: `[Fact (1 ≤ p)]`, including `out` | source | Proposition 8.1. |
| BG: `I : Opens ℝ` | ruled | `docs/SPEC_CHANGES.md`, 2 December 2026 open-set carrier entry. |
| BG: `p : ENNReal` | typing | Extended exponent encoding. |
| BG: `[Fact (1 ≤ p)]`, including `out` | source | Proposition 8.1. |
| CZ: `I : Opens ℝ` | ruled | `docs/SPEC_CHANGES.md`, 2 December 2026 open-set carrier entry. |
| CZ: `p : ENNReal`, including infinity | ruled | plan.md section 14 endpoints; disclosed closure extension. |
| CZ: `[Fact (1 ≤ p)]`, including `out` | source | Lower exponent bound. |
| BZ: `I : Opens ℝ` | ruled | `docs/SPEC_CHANGES.md`, 2 December 2026 open-set carrier entry. |
| BZ: `p : ENNReal`, including infinity | ruled | plan.md section 14 endpoints; disclosed closure extension. |
| BZ: `[Fact (1 ≤ p)]`, including `out` | source | Lower exponent bound. |
| L: `I : Opens ℝ` | ruled | `docs/SPEC_CHANGES.md`, 2 December 2026 open-set carrier entry. |
| L: `p : ENNReal`, including infinity | ruled | plan.md section 14 endpoints; disclosed closure extension. |
| L: `[Fact (1 ≤ p)]`, including `out` | source | Lower exponent bound. |
| T: `{a : ℝ}` | ruled | Finite left endpoint: plan.md section 7, restricted-statements decision of 22 November 2026; disclosed bounded case. |
| T: `{b : ℝ}` | ruled | Finite right endpoint: same plan.md section 7 decision. |
| T: `hab : a < b` | source | Nonempty open interval, ordered endpoints. |
| T: `{p : ENNReal}` | typing | Exponent encoding. |
| T: `[Fact (1 ≤ p)]`, including `out` | source | Section 8.3. |
| T: `hp_top : p ≠ ⊤` | source | Section 8.3 definition and footnote 10. |
| T: `x : IntervalJet (Ioo a b) p` | source | Arbitrary pair of Lp classes; graph membership is retained on the RHS. |
| T: existential `u_tilde : ℝ → ℝ` | source | Continuous representative; values outside [a,b] irrelevant. |
| T: `ContinuousOn u_tilde (Icc a b)` | source | Boundary values of the continuous representative, not arbitrary Lp representatives. |
| T: `x.fst =ᵐ[volume.restrict (Ioo a b)] u_tilde` | source | Representative of the value class. |
| T: `u_tilde a = 0` | source | Left boundary value in Theorem 8.12. |
| T: `u_tilde b = 0` | source | Right boundary value in Theorem 8.12. |
| T: `x ∈ G` on RHS | source | Theorem 8.12 assumes u∈W1p; equivalence here quantifies over ambient jets and includes this condition. |
| Open carrier: underlying set and `IsOpen` proof field | ruled | `docs/SPEC_CHANGES.md`, 2 December 2026 open-set carrier entry; no hidden interval or finite-measure field. |
| J: first coordinate `x.fst : Lp ℝ p (volume.restrict I)` | source | Value class u. |
| J: second coordinate `x.snd : Lp ℝ p (volume.restrict I)` | source | Candidate derivative class g. |
| Both Lp coordinates: a.e. measurable class with finite eLpNorm | source | Exactly membership in Lp, also at infinity. |
| Scalar ℝ and restricted Lebesgue measure | standing | Brezis's real one-dimensional setting. |
| G carrier: bound `x : J` | source | Pair (u,g) in Lp×Lp. |
| G/MG: universal `φ : ℝ → ℝ` | source | Arbitrary Cc1 test, zero extended from I. |
| G/MG: `ContDiff ℝ 1 φ` | source | C1 test regularity. |
| G/MG: `HasCompactSupport φ` | source | Compact topological support. |
| G/MG: `tsupport φ ⊆ I` | source | Support compactly inside the domain. |
| G carrier: weak integration-by-parts identity for every such φ | source | Defining weak-derivative equation. |
| Z generator: bound `x : J` | typing | Encodes the set of test jets in the ambient type. |
| Z generator: existential `φ : ℝ → ℝ` | source | A test function whose jet is x. |
| Z generator: `ContDiff ℝ 1 φ` | source | C1 test regularity. |
| Z generator: `HasCompactSupport φ` | source | Compact support. |
| Z generator: `tsupport φ ⊆ I` | source | Support stays inside I. |
| Z generator: `x.fst =ᵐ[volume.restrict I] φ` | source | Value class of the test function. |
| Z generator: `x.snd =ᵐ[volume.restrict I] deriv φ` | source | Derivative class of that same test function. |
| G/Z subtype element: value in J and proof of membership | typing | Subspace carrier; no additional mathematical constraint beyond its displayed definition. |
| G: `zero_mem'` | typing | Proved submodule law, not an assumed theorem. |
| G: `add_mem'` (x,y and their membership proofs) | typing | Proved linear closure law. |
| G: `smul_mem'` (scalar c, x and membership proof) | typing | Proved linear closure law. |
| Z: inherited zero/add/scalar closure fields | typing | Supplied by span and topological closure; no additional assumption. |

`Interval.C1Test`, `Interval.W1p` and `Interval.weakDerivGraph` share the Spec file but are not the definitions used by these ten declarations. The tested graph expands its test conditions directly; there is no extra project bundle hiding a hypothesis. `WithLp` and `Lp` are upstream carriers, not new project structures.

## Definition verdicts

**IntervalJet.** Body: PASS, literally `WithLp 1 (Lp × Lp)` with both measures equal to restricted Lebesgue measure. Carrier/type: PASS, a product of a.e. classes, with exact sum norm in the stated p≥1 range. Representative independence: PASS, inherited from Lp. Characterization: PASS, it is an ambient jet space, not asserted to consist only of genuine derivatives. Choice dependence: PASS, no mathematical choice in the definition. Its type does not enforce p≥1, but no theorem here promises a Banach norm below that range.

**intervalSobolevGraph.** Body: PASS, the negative sign and universal test quantifier match the source. Carrier/type: PASS, a real submodule of J, with the inherited sum norm. Representative independence: PASS, both products are integrable and invariant under a.e. replacement. Characterization: PASS, on open I the derivative class is unique by testing its difference against compactly supported smooth functions locally; hence projection to u identifies this graph with the ordinary Sobolev space. Compactly supported C1 functions on an open I extend by zero to global C1 functions, so the global test formulation loses no tests. Choice dependence: PASS, no chosen weak derivative or default zero is used.

**intervalSobolevZero.** Body: PASS, closure of the span of exactly the Cc1 jets. Carrier/type: PASS, ambient closure agrees with closure inside G because every generator is in G and G is closed. Representative independence: PASS, the generator conditions use a.e. equality. Characterization: PASS for Brezis's finite-exponent definition, and PASS for the explicitly disclosed infinity closure extension (not a claim that it is the full zero-trace Lipschitz space). The span does not enlarge the generator set: sums and scalar multiples of test jets are test jets, with compact support still inside I. Choice dependence: PASS, no arbitrary derivative representative or `Classical.choose` determines membership. The conventional choice involved in coercing Lp to functions is eliminated by a.e. invariance.

## Theorem verdicts, proof sketches, and dependencies

All seven requested results pass their mathematical comparison:

- MG is the exact membership equivalence, with all four test binders preserved. It introduces no witness or constant.
- CG states closedness, not an assumed closed-graph property. For each test φ, the two pairings are continuous linear functionals on Lp by Hölder, including p=1 and p=∞. G is the intersection of their sum kernels. This proves closedness on any open I, without boundedness or connectedness.
- BG states completeness of the actual graph subtype. The ambient product is Banach for p≥1 and G is closed. Limits depend only on the input Cauchy object and fixed I,p; there is no extra regularity assumption or numerical constant.
- CZ is closedness of topological closure in a normed ambient space. BZ follows by closed-subspace completeness. These arguments also prove the disclosed infinity extension; they do not assert separability or a boundary characterization at infinity.
- L follows because integration by parts puts every Cc1 test jet in G, and a closed linear G contains their span and closure. Openness supplies the intended Sobolev interpretation; all pairing integrals are genuine integrable products. No extension operator, bound, or chosen witness appears in the conclusion.
- T retains G membership and existential continuous-representative equality a.e. Its representative may depend on a,b,p,x, as the source allows. Its values on [a,b] are unique since equality a.e. between continuous functions on a nonempty interval implies equality on its closure; arbitrary values outside [a,b] do not affect the assertion. There are no uniform constants in the conclusion. For the forward direction, convergence of test jets in W1p gives uniform convergence of representatives on [a,b] by the one-dimensional Sobolev estimate, so both boundary values vanish. Conversely, a zero-trace representative can be extended by zero, cut off and smoothed to give Cc1 approximations in the value and derivative Lp norms for finite p. The Lean proof uses precisely the finite-exponent zero-boundary approximation theorem, converting these two convergences into convergence in the sum product norm. Thus it is a full equivalence in the advertised bounded setting.

These sketches independently justify the open-set and infinity generalizations used in the table under plan.md section 14. They use concrete real domains and the very same ambient spaces needed for the dual statements named in the note; they introduce no abstract differentiability setting.

Source versus note: no claim is made to prove the reflexivity/separability parts of Proposition 8.1. The bounded trace characterization is expressly identified as less than Theorem 8.12 on all intervals, as section 7 permits. Note versus Lean: the Statement's signs, norm, restricted measure, support, a.e. equivalence, endpoint order, and finite-exponent trace range all agree. The infinity extension is a disclosed definition with its elementary closed-subspace consequences, not a substituted claim of Brezis's theorem. Some Lean docstrings still cite Section 8.3 without repeating this endpoint qualification; the note supplies it explicitly.

## Vacuity, junk values, known traps, and scope

Zero jets belong to both spaces for every allowed I,p; on (0,1) at p=2 there are also nonzero smooth bump jets in both. A constant nonzero value with zero derivative on (0,1) is in G but not Z, since its continuous representative has nonzero endpoint values. Thus neither the weak equation nor the boundary test is vacuous, and Z is not accidentally all of G. Empty open sets yield the harmless zero Lp space; T excludes the degenerate interval through a<b.

`deriv φ` is used only with C1 tests, so its nondifferentiability fallback cannot trivialize a test. A continuous compactly supported test and its derivative belong to every conjugate Lq space on restricted Lebesgue measure. Hölder therefore proves integrability of uφ' and gφ even on unbounded I; Bochner-integral zero defaults cannot make the equation true spuriously. No division appears in the audited definitions or conclusions. The a.e. equality to a continuous representative prevents arbitrary endpoint assignments from satisfying T.

The finite p condition in T is necessary for this closure definition. For example, on (0,1), u(t)=min(t,1-t) has zero endpoint values and weak derivative +1 to the left of 1/2 and -1 to the right. No continuous derivative can approximate this step in essential-sup norm to error less than 1: continuity forces incompatible one-sided limits at 1/2. Hence this zero-trace W1∞ jet is not in the Cc1-jet closure. This confirms the note's endpoint warning rather than furnishing a failure of any requested result.

The compact-support trap is avoided by explicit `tsupport φ ⊆ I`; compactness alone is not substituted for it. There is no scalar-duality identification, vector-valued completeness assumption, or weak subsequence claim for bounded L1 sequences here. The statements are readable ordinary Sobolev mathematics with a transparent jet encoding. The reflexivity and unbounded trace results are not silently replaced by weaker lemmas.

## Mechanical check limitation

Ran `python3 tools/mfg.py coherence` without `--write`. It exited before analysis with `PermissionError` opening `~/WorkLocal/lean4mfg/memory.lock`, outside the writable sandbox. Consequently there was no statement-specific warning output to address, and this report does not claim a clean mechanical closure scan. I did not bypass the shared memory lock. Manual examination of the displayed definitions and theorem signatures found no argument-free project Prop being assumed and no hidden theorem field; the sole hypothesis instance is `Fact (1 ≤ p)`. The complete exported closure has not been mechanically checked in this session. No build or kernel replay was performed, and this is a fidelity verdict rather than certification of a fresh build.

Verdict: PASS

The ten declarations match the note and the cited finite-exponent source definitions/results, with the disclosed bounded trace restriction, recorded open-set carrier, and justified infinity closure extension. No excess premise, junk-value dependence, or false mathematical assertion was found. The unavailable coherence scan remains the verification limitation stated above.
