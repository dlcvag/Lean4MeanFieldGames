# Interval-Sobolev-Extension — fidelity comparison

Auditor: codex (OpenAI), 2026-11-23. Independent statement-fidelity audit under plan.md section 7. No other comparison was read.

## Source premises reconstructed first

This section was written from the original source before opening the note body, its Lean implementation, or its challenge. Citation checked: bibliography key `brezisFunctionalAnalysisSobolev2010` denotes H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), available at `literature/books/foundations/Brezis2011.pdf`. Chapter 8 section 8.2 begins on printed p. 202: I is a nonempty open interval, possibly unbounded; functions are real-valued Lebesgue-a.e. classes; W^{1,p} means u and a distributional derivative g lie in L^p, with the integration-by-parts identity for every C_c^1(I) test. The W^{1,p} norm is the sum of the two L^p norms (p. 203). Theorem 8.2 and Remark 5 identify a unique continuous representative on the closure; point values refer to it, never to arbitrary a.e. representatives.

Theorem 8.6, printed pp. 209-211: for every interval I and every 1 <= p <= infinity, there exists a bounded linear operator P:W^{1,p}(I)->W^{1,p}(R) such that, for all u, Pu restricts a.e. to u, ||Pu||_p <= C||u||_p and ||Pu||_{W^{1,p}} <= C||u||_{W^{1,p}}. The constants depend only on |I|, not on u or p; footnote 6 gives 4 and 4(1+1/|I|) for the two bounds. The proof supplies reflection and cutoff; it does not require u itself to have zero trace. The source also covers unbounded intervals. For bounded I=(a,b), translation and scaling reduce the construction to (0,1). The choice of cutoff may be fixed once, independent of u and p.

## Binder and hypothesis inventory

Both named theorem targets are inventoried. The reflection cutoff is an auxiliary choice in the construction theorem, not an extra requirement placed on the input of the uniform existence theorem. Fixed real-scalar, topology and Lebesgue-measure instances are standing source conventions. There are no project-defined structures or bundles; U and G are local explicit `let` definitions. Repeated test scopes are listed separately.

| Binder or hypothesis | Classification | Reason / source correspondence |
|---|---|---|
| Norm theorem: `L : ℝ` | ruled | Finite interval length; plan.md section 7, bounded-interval decision of 22 November 2026. Statement and Fidelity explicitly disclose this restriction. |
| Norm theorem: `hL : 0 < L` | standing | Length of a nonempty source interval. |
| Norm theorem: `∃ C : ℝ` | source | Finite bound depending only on interval length. |
| Norm theorem: `0 < C` | source | A valid nonnegative operator bound can be enlarged to be positive. |
| Norm theorem: `a : ℝ` | ruled | Finite endpoint; plan.md section 7, bounded-interval decision of 22 November 2026. |
| Norm theorem: `b : ℝ` | ruled | Finite endpoint; plan.md section 7, bounded-interval decision of 22 November 2026. |
| Norm theorem: `b - a = L` | source | The constant is shared by intervals of the same length. |
| Norm theorem: `p : ℝ≥0∞` | source | Arbitrary source exponent, quantified after C. |
| Norm theorem: `1 ≤ p` | source | Full source range, including infinity. |
| Norm theorem: `u : ℝ → ℝ` | source | Sobolev function / weak-derivative representative. |
| Norm theorem: `g : ℝ → ℝ` | source | Sobolev function / weak-derivative representative. |
| Norm theorem: `MemLp u p (volume.restrict (Ioo a b))` | source | The corresponding L^p part of W^{1,p}. |
| Norm theorem: `MemLp g p (volume.restrict (Ioo a b))` | source | The corresponding L^p part of W^{1,p}. |
| Norm theorem: weak-derivative identity | source | The defining distributional identity for u and g. |
| Norm theorem input identity: `φ : ℝ → ℝ` | source | Universally quantified test function. |
| Norm theorem input identity: `ContDiff ℝ 1 φ` | source | C^1 test regularity. |
| Norm theorem input identity: `HasCompactSupport φ` | source | Compact test support. |
| Norm theorem input identity: `tsupport φ ⊆ Ioo a b` | source | Test support lies inside the open interval. |
| Norm theorem: `∃ U : ℝ → ℝ` | source | Extended function / weak derivative witness. |
| Norm theorem: `∃ G : ℝ → ℝ` | source | Extended function / weak derivative witness. |
| Norm theorem: `MemLp U p volume` | source | Extension belongs to W^{1,p}(R). |
| Norm theorem: `MemLp G p volume` | source | Extension belongs to W^{1,p}(R). |
| Norm theorem global identity conclusion: `φ : ℝ → ℝ` | source | Universally quantified test function. |
| Norm theorem global identity conclusion: `ContDiff ℝ 1 φ` | source | C^1 test regularity. |
| Norm theorem global identity conclusion: `HasCompactSupport φ` | source | Compact test support. |
| Norm theorem restriction: `x : ℝ` | source | Every interior evaluation point. |
| Norm theorem restriction: `x ∈ Ioo a b` | source | The extension restricts to the original function/derivative on I; pointwise representative choice refines a.e. restriction. |
| Reflection theorem: `a : ℝ` | ruled | Finite endpoint; plan.md section 7, bounded-interval decision of 22 November 2026. |
| Reflection theorem: `b : ℝ` | ruled | Finite endpoint; plan.md section 7, bounded-interval decision of 22 November 2026. |
| Reflection theorem: `hab : a < b` | standing | Nonempty interval. |
| Reflection theorem: `p : ℝ≥0∞` | source | Sobolev exponent. |
| Reflection theorem: `hp : 1 ≤ p` | source | Full range 1<=p<=infinity. |
| Reflection theorem: `η : ℝ → ℝ` | source | The fixed cutoff in the reflection/cutoff construction in the source proof, pp. 209-211; the displayed implementation uses a single surrounding cutoff rather than a two-piece partition. |
| Reflection theorem: `hη : ContDiff ℝ 1 η` | source | C^1 cutoff regularity, as used by the source construction. |
| Reflection theorem: `hη_supp : HasCompactSupport η` | source | Compact support of the cutoff used for the bounded-interval extension. |
| Reflection theorem: `hη_sub : tsupport η ⊆ Ioo (2*a-b) (2*b-a)` | source | The surrounding reflection region in this coordinate form of the source cutoff construction; ensures cutoff never samples unprescribed exterior data nontrivially. |
| Reflection theorem: `hη_one : ∀ x∈Icc a b, η x=1` | source | The cutoff leaves the original interval unchanged, required for the source restriction identity. |
| Cutoff identity: `x : ℝ` | source | Every point of the original closed interval. |
| Cutoff identity: `x ∈ Icc a b` | source | The source extension is unchanged on the original interval. |
| Reflection conclusion: `∀ u : ℝ → ℝ` | source | All input Sobolev functions and weak derivatives for the same cutoff. |
| Reflection conclusion: `∀ g : ℝ → ℝ` | source | All input Sobolev functions and weak derivatives for the same cutoff. |
| Reflection conclusion: `MemLp u p ...` | source | Input function and derivative lie in L^p(I). |
| Reflection conclusion: `MemLp g p ...` | source | Input function and derivative lie in L^p(I). |
| Reflection conclusion: weak-derivative premise | source | W^{1,p} membership, expanded inline. |
| Reflection input identity: `φ : ℝ → ℝ` | source | Universally quantified test function. |
| Reflection input identity: `ContDiff ℝ 1 φ` | source | C^1 test regularity. |
| Reflection input identity: `HasCompactSupport φ` | source | Compact test support. |
| Reflection input identity: `tsupport φ ⊆ Ioo a b` | source | Test support lies inside the open interval. |
| Reflection conclusion: `let U : ℝ → ℝ` | typing | Names the explicitly displayed reflection-and-cutoff function; introduces no premise or choice. |
| Reflection conclusion: `let G : ℝ → ℝ` | typing | Names its explicitly displayed derivative formula; introduces no premise or choice. |
| Formula for U: `x : ℝ` | typing | Evaluation point in the explicit function definition. |
| Formula for G: `x : ℝ` | typing | Evaluation point in the explicit derivative definition. |
| Reflection conclusion: `MemLp U p volume` | source | The global Sobolev membership conclusion of the source construction. |
| Reflection conclusion: `MemLp G p volume` | source | The global Sobolev membership conclusion of the source construction. |
| Reflection global identity conclusion: `φ : ℝ → ℝ` | source | Universally quantified test function. |
| Reflection global identity conclusion: `ContDiff ℝ 1 φ` | source | C^1 test regularity. |
| Reflection global identity conclusion: `HasCompactSupport φ` | source | Compact test support. |
| Reflection restriction: `x : ℝ` | source | Arbitrary original-interval point. |
| Reflection restriction: `x ∈ Ioo a b` | source | Restriction identity for every interior point. |
| Linearity conclusion: `c₁ : ℝ` | source | The arbitrary real scalars in linearity of the source extension operator. |
| Linearity conclusion: `c₂ : ℝ` | source | The arbitrary real scalars in linearity of the source extension operator. |
| Linearity conclusion: `u₁ : ℝ → ℝ` | source | The two input pairs in the explicit linearity identity; the algebra is valid even without their Sobolev premises. |
| Linearity conclusion: `u₂ : ℝ → ℝ` | source | The two input pairs in the explicit linearity identity; the algebra is valid even without their Sobolev premises. |
| Linearity conclusion: `g₁ : ℝ → ℝ` | source | The two input pairs in the explicit linearity identity; the algebra is valid even without their Sobolev premises. |
| Linearity conclusion: `g₂ : ℝ → ℝ` | source | The two input pairs in the explicit linearity identity; the algebra is valid even without their Sobolev premises. |
| Linearity conclusion: `x : ℝ` | source | Pointwise form of equality of linear combinations. |

## Source against note; note against Lean

The source reference is correct: Theorem 8.6, printed p. 209, with its proof through p. 211. The note's title and Statement explicitly cover bounded intervals and its Fidelity explains that the source includes unbounded intervals. This is an admitted stepping stone under plan.md section 7's decision of 22 November 2026. No valid exponent endpoint is dropped. The note describes the two formal declarations accurately: the first gives the uniform length-dependent bounds, the second gives a particular reflection formula and its pointwise linearity. The note does not pretend that a bundled operator P itself appears in Lean.

The production signatures at `lean/AnalysisBase/Sobolev/IntervalExtension.lean:538` and `:750` agree with their independent challenge signatures. In the norm theorem, the order is L, then C, then all endpoints with b-a=L, then all p>=1, then all admissible input pairs. Thus C really is independent of position, exponent, function and weak derivative. The note's ordinary norms equal `eLpNorm` because all functions have `MemLp`; `ENNReal.ofReal C` is legitimate because C>0.

The explicit construction reflects u evenly and g with the derivative sign reversed on either exterior side. It multiplies by eta and applies the product rule eta' times reflected u plus eta times signed reflected g. On the interior eta=1 and eta'=0, so U=u and G=g pointwise, even for representatives modified on null sets. At a,b, representative modifications do not matter to any L^p statement; continuity of the chosen raw representative is not silently assumed.

The source proof uses a partition into two one-sided cutoff pieces; the displayed direct two-sided reflection is an equivalent realization of its reflection/cutoff argument, not a new regularity assumption on u. A C^1 cutoff equal to one on [a,b] and compactly supported in the larger interval always exists, independently of the input. Those conditions restrict an auxiliary construction parameter only. They do not weaken the quantified existence assertion.

## Independent proof sketch and quantifier/constant check

Let U0 be the continuous/absolutely-continuous representative of u on [a,b]. Reflect it evenly across each endpoint on (2a-b,2b-a). The reflected function is continuous across the joins and piecewise absolutely continuous; hence it is absolutely continuous on compact subintervals, with derivative g reflected with signs. Multiplication by a C^1 cutoff supported inside that larger interval and zero extension gives the claimed global weak derivative, since the cutoff vanishes near the outer endpoints. Replacing U0 by the original u changes only a null set and so leaves all distributional and L^p conclusions unchanged. This also proves independence of input representatives.

Fix one cutoff on a unit interval and rescale/translate it for every (a,b). Its supremum and derivative bound are at most a universal M0 and M1/L. Reflection produces three copies, so for p>=1 including infinity, the reflected L^p norms are bounded by 3 times the original norms. Thus

- ||U||_p <= 3 M0 ||u||_p;
- ||G||_p <= 3(M1/L)||u||_p + 3 M0 ||g||_p.

Choose one positive C depending only on L which dominates these coefficients and their sum. The same cutoff formula is linear in both inputs; U depends on u, while G depends linearly on the pair (u,g). This supplies a bounded linear operator on Sobolev a.e. classes after using uniqueness of weak derivatives. The proof in the file also chooses the fixed rescaled cutoff for the norm witnesses, so the separated claims do not conceal incompatible witness choices. No bound is claimed uniformly over arbitrary cutoff functions in the reflection theorem.

## Definitions, vacuity, junk values, and known traps

Definition-body check: PASS, the two local formulas are exactly the reflected function and its product-rule derivative. Carrier check: PASS, real representatives on R, with input hypotheses only on I. Representative-independence check: PASS, reflections preserve Lebesgue null sets and exterior values are multiplied by zero; endpoints are null. Characterization check: PASS, output `MemLp` clauses plus the full global weak identity establish W^{1,p}(R), and pointwise agreement is an explicitly chosen representative refinement of the source's restriction. Choice check: PASS, the public formulas have no `Classical.choose`; eta is a visible auxiliary argument. The existential U,G are legitimate theorem witnesses, not unexplained zero fallbacks.

All input test integrals are integrable: finite interval, p>=1, and bounded C^1 tests/derivatives. Global output test products are integrable by local Hölder and the asserted global L^p membership. `deriv eta` and `deriv phi` are genuine from C^1 hypotheses. On the region where reflected arguments could lie outside (a,b), both eta and eta' vanish; the definition therefore cannot depend nontrivially on uncontrolled exterior data. The proof's factor 1/L has nonzero denominator because L>0. No integral or `.toReal` fallback is used to fake an extension.

Nonvacuity: take (a,b)=(0,1), u=1, g=0, and a smooth cutoff equal to one on [0,1] and supported in (-1,2). The formulas give U=eta, G=eta', a nonzero valid extension at every p, including infinity. This also demonstrates that no zero-trace assumption is imposed. The domain test clauses explicitly require `tsupport phi` inside (a,b). All targets are scalar; no inappropriate vector-valued duality, L^infinity-dual or L^1 weak-subsequence assertion occurs. The unbounded-interval cases are the only disclosed source cases not provided here.

Verdict: PASS
Both declarations faithfully express the disclosed bounded-interval extension, with correct reflection signs, support control, linearity and length-only constant dependence.

## Mechanical warnings and review boundary

The read-only batch run of `python3 tools/mfg.py coherence` printed no warning for either declaration and no nullary-`Prop` warning. Its unrelated nonzero exit reports the existing out-of-date built book edition, which was left untouched. No rebuild, audit-recording command or other-system comparison was used.
