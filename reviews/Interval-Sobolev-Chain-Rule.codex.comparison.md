# Fresh independent Codex fidelity comparison

Audit date: 2026-11-23. This report replaces prior text without reading it. The source-premises section below was written to this comparison file before opening any of the eight target notes (including metadata), challenge files, or production Lean. Source locations were supplied externally. No existing comparison or audit fixture was consulted. Rules read: plan.md sections 7 and 14.

## Source premises recorded first

Source: Brezis (2011), local literature/books/foundations/Brezis2011.pdf, bibliography key brezisFunctionalAnalysisSobolev2010. Section 8.2 definition printed p. 202 (PDF p. 217): I=(a,b) is a nonempty open interval, possibly unbounded; 1 <= p <= infinity. u is in W^{1,p}(I) iff u is in L^p(I) and there is g in L^p(I) such that integral u phi' = -integral g phi for EVERY phi in C_c^1(I). The derivative is unique almost everywhere. Test functions need support compactly contained in I, not merely ambient compact support. Remark 1 permits C_c^infinity tests equivalently. Continuous/absolutely continuous representatives describe the same Sobolev class.

Corollary 8.11 printed p. 215 (PDF p. 230, rendered and inspected) and proof p. 216: for every G in C^1(R) with G(0)=0 and every u in W^{1,p}(I), 1 <= p <= infinity, G composed with u is in W^{1,p}(I) and its weak derivative equals (G' composed with u)u'. Footnote 9 explicitly removes G(0)=0 when I is bounded, or when p=infinity even on an unbounded interval. In the finite-p unbounded case the condition is essential. The proof needs only boundedness of G' on the bounded range of u, not global boundedness. The derivative is a specified expression, not an existentially chosen function. No quantitative constant is in the conclusion; any auxiliary bound depends on G and the range/norm of u. A bounded-interval specialization must be disclosed and must retain p=infinity.

## Independent source confirmation before project inspection

The delegated reviewer independently reread the extracted text of the actual Brezis PDF at pp. 202, 210, 215-216 before opening either target note or any Lean. In particular, the Sobolev class requires both the function and weak derivative in L^p, all p from 1 through infinity are included, the chain rule only needs C^1 regularity (no global derivative bound), and G(0)=0 is unnecessary on bounded intervals. Lemma 8.3 has a genuine zero-extension conclusion on a half-line; the same-interval product rule is only a consequence of the product theorem, not an identical restatement of that lemma. This confirmation was appended before project inspection.

## Comparison and verdict

Verdict: PASS

The note's mathematical Statement, independent challenge, and production theorem agree with the disclosed bounded-interval case of Brezis Corollary 8.11. The note's authorship is `antigravity`, outside the auditor's OpenAI family. This verdict audits fidelity and does not claim a new build or authorize an audit record.

### Binder and hypothesis table

The table covers the outer binders and the separately quantified test functions in both the input and conclusion. There is no project-defined structure or bundle in this target. `MemLp` is upstream, and at the pinned version its actual body is `eLpNorm f p mu < infinity`; the seminorm's nonmeasurable branch is infinity, so finite seminorm also entails almost-everywhere strong measurability. Its semantic components are unpacked below rather than treated as hidden assumptions.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `a : R`, finite left endpoint | ruled | The decision in plan.md section 7, “Restricted statements and project lemmas,” permits this explicitly disclosed bounded-interval restriction. The source also covers unbounded intervals. |
| `b : R`, finite right endpoint | ruled | Same section 7 decision; the Statement and Fidelity name the bounded interval. |
| `hab : a < b` | standing | The source's open interval is nonempty. This also fixes the orientation of interval integrals. |
| `p : ENNReal` | typing | Extended nonnegative reals encode finite real exponents and infinity uniformly. |
| `hp : 1 <= p` | source | The source requires 1 through infinity, including both endpoints; no `p != infinity` is present. |
| `u : R -> R` | source | Arbitrary representative of the source Sobolev function on the interval. Values off the interval do not enter. |
| `g : R -> R` | source | The weak derivative representative from the definition on p. 202 is named explicitly. |
| `G : R -> R` | source | The scalar nonlinearity of Corollary 8.11. |
| `hu : MemLp u p (volume.restrict (Ioo a b))` | source | Exactly the source's u in L^p(I), with both measurability and finite norm. |
| Measurability entailed by `hu` | source | An L^p representative must be measurable modulo a null set; real-valued strong measurability gives the same completed Lebesgue class. |
| Finite `eLpNorm u p` entailed by `hu` | source | Finite L^p norm, or finite essential supremum at p=infinity. |
| `hg : MemLp g p (volume.restrict (Ioo a b))` | source | The weak derivative is required to belong to L^p(I), not merely exist as a distribution. |
| Measurability entailed by `hg` | source | The derivative representative is measurable modulo a null set. |
| Finite `eLpNorm g p` entailed by `hg` | source | The source's L^p condition on the derivative, including essential boundedness at infinity. |
| `hu_weak` | source | The full distributional derivative identity from the source definition, quantified over every admissible test. |
| Input test binder `phi : R -> R` inside `hu_weak` | source | Every scalar test function is considered; there is no selected finite family of tests. |
| Input `ContDiff R 1 phi` | source | C^1 regularity in the source's C_c^1(I). |
| Input `HasCompactSupport phi` | source | Compactness of the test function's topological support. |
| Input `tsupport phi` contained in `Ioo a b` | source | Genuine support containment in the open interval, required for C_c^1(I). |
| `hG : ContDiff R 1 G` | source | Exactly G in C^1(R); no global Lipschitz or bounded-derivative hypothesis is added. |
| Output test binder `phi : R -> R` | source | The weak derivative conclusion holds for every test function. |
| Output `ContDiff R 1 phi` | source | C^1 test regularity. |
| Output `HasCompactSupport phi` | source | Compact topological support. |
| Output `tsupport phi` contained in `Ioo a b` | source | Support lies inside I, so boundary terms vanish. |
| `x : R` bound in every input/output interval integral and function lambda | typing | Dummy integration or function-argument variable; the integrals use Lebesgue measure and the lambdas prescribe the displayed functions. |
| Lebesgue measure, real topology and real scalar/norm instances | standing | The source's one-dimensional real Sobolev setting; no abstract vector-valued generalization is made. |

No row is excess. No `G(0)=0` hypothesis is needed: source footnote 9 expressly omits it on a bounded interval, and the conclusion includes integrability of G composed with u.

### Source against note; note against Lean

The note explicitly states finite real a<b and explains that the source covers a general interval. It therefore satisfies the section 7 decision for a restricted result, rather than presenting bounded intervals as full coverage of Corollary 8.11. This result must not close coverage of the source's unbounded-interval theorem. The full range 1<=p<=infinity remains. The two output `MemLp` conclusions and the test identity express precisely membership in W^{1,p} and the asserted derivative. Multiplication association in the exported note, challenge, and production conclusion changes no mathematical content.

The direct formulation with u and g avoids a new Sobolev-space wrapper or a project bundle that could conceal an additional premise. A C_c^1(I) test extends by zero to a C^1 function on R because its support is compactly contained in I; conversely the Lean tests restrict to source tests. Interval integrals over a..b and integrals against Lebesgue measure restricted to (a,b) agree since a<b and endpoint sets have measure zero. Global function carriers impose no off-interval integrability requirement.

Read production `lean/AnalysisBase/Sobolev/IntervalCalculus.lean:426`, the challenge's corresponding declaration, its local `exists_ac_rep_of_weakDeriv_Ioo` and `weakDeriv_of_ac_rep_Ioo` helpers, and bounded-multiplier helpers. The production proof obtains an absolutely continuous representative from the given weak identity and genuine L^1 data; it does not assume the desired chain rule. It proves both output L^p conditions by boundedness on the representative's compact range, and uses an actual derivative to identify the composition's weak derivative.

### Independent proof and dependencies of constants/witnesses

From u,g in L^p(I) and finite measure, both are in L^1(I). The weak derivative identity supplies an absolutely continuous representative U on [a,b], with U'=g almost everywhere. Its range is compact. Since G and G' are continuous, G composed with U and G' composed with U are bounded on that range. Thus G composed with u belongs to L^p(I), including p=infinity, and the bounded multiplier G' composed with u times g belongs to L^p(I). On the compact range, G is Lipschitz; composition with U is absolutely continuous and has derivative G'(U)g almost everywhere. Integration by parts against an interior test gives the displayed identity.

There is no existential witness or numerical constant in the conclusion. The derivative is the prescribed expression. Proof-only bounds may depend on G, a,b and the range of U (hence u); the theorem does not claim a uniform constant independent of u or G. Selection of U during the proof does not affect the assertion.

### Definition checks

- Body: PASS. No new definition is being audited; the explicit weak-derivative identity and upstream `MemLp` express the source notions.
- Carrier/type: PASS. Real functions on R are restricted to I by the measure and tests; their irrelevant exterior values create no extra premise.
- Representative independence: PASS. If u or g changes on an interval-null set, composition and products agree almost everywhere, as do the finite integrals and L^p membership statements.
- Characterization: PASS. The input clauses together characterize a W^{1,p} representative with weak derivative g; they are not merely one sufficient smooth subclass. The output has the same characterization.
- Arbitrary choice: PASS. No chosen representative or derivative-selection function appears in the conclusion. Weak derivatives are unique almost everywhere.

### Vacuity, junk values, traps, and limits of verification

For any a<b and 1<=p<=infinity, choose u=0, g=0, and G(s)=s+1. The hypotheses hold, including the weak identity; the conclusion gives the constant-one function with derivative zero on the bounded interval. This explicitly exercises the omission of G(0)=0. Choosing u(x)=x and g(x)=1 with G(s)=s^2 gives the nonconstant derivative 2x. These are mathematical witnesses, not newly compiled Lean examples.

Every derivative of G or a test is genuine because `ContDiff R 1` implies differentiability. The target never evaluates `deriv u` on an arbitrary Sobolev representative. Each integrated input is an L^1 function multiplied by a bounded continuous test or test derivative on [a,b]. The output L^p clauses similarly make both conclusion integrands integrable. Hence no zero fallback for a nonintegrable Bochner integral proves the claim. No division occurs. Explicit `tsupport` containment closes the compact-support trap. Scalar duality, vector-target completeness, and weak compactness of bounded L^1 sequences are not invoked.

A minor explanatory sentence in the note says that “smooth functions u on (a,b) satisfy all hypotheses.” Read literally this is too broad: u(x)=1/(x-a) is smooth on (a,b) but not generally in L^p. The Statement itself explicitly requires hu and hg, so this sentence does not weaken or falsify the audited theorem. Smooth functions on a neighborhood of [a,b], with their ordinary derivative, give the intended examples.

The root's read-only coherence run found no target warning and no zero-argument Prop warning for this note. Its nonzero exit was solely the out-of-date built book; unrelated warnings do not affect this audit. No build, challenge check, kernel replay, audit/approval recording, or git write was run for this comparison. The verdict concerns fidelity of the inspected source, note, and current declaration; it is not fresh compilation evidence.

