# Fresh independent Codex fidelity comparison

Audit date: 2026-11-23. This report replaces prior text without reading it. The source-premises section below was written to this comparison file before opening any of the eight target notes (including metadata), challenge files, or production Lean. Source locations were supplied externally. No existing comparison or audit fixture was consulted. Rules read: plan.md sections 7 and 14.

## Source premises recorded first

Source: Brezis (2011), local literature/books/foundations/Brezis2011.pdf, bibliography key brezisFunctionalAnalysisSobolev2010. Section 8.2 definition printed p. 202 (PDF p. 217): 1 <= p <= infinity, an open interval I (possibly unbounded), u in L^p(I), and a weak derivative u' in L^p(I), tested against every C_c^1(I) function. Genuine support containment in I is essential. Remark 1 permits C_c^infinity tests.

Lemma 8.3 and its setup printed p. 210 (PDF p. 225): after reducing a bounded interval to I=(0,1), fix eta in C^1(R), 0<=eta<=1, eta=1 for x<1/4 and eta=0 for x>3/4. For each u in W^{1,p}(I), extend u and u' by zero for x>1 to (0,infinity). Then eta times the extended u is in W^{1,p}(0,infinity), with derivative eta' times the extended u plus eta times the extended u'. Eta itself is not compactly supported on R since it equals one throughout the negative half-line. The cutoff avoids a jump at the extended endpoint, and eta phi belongs to C_c^1((0,1)) for every test phi on (0,infinity).

Corollary 8.10 printed p. 215 (PDF p. 230, rendered and inspected) states the broader product rule: for every u,v in W^{1,p}(I), 1<=p<=infinity, uv is in W^{1,p}(I), with weak derivative u'v+uv', plus integration by parts for all x,y in the closure of I. A smooth-cutoff product on a fixed bounded interval is a consequence, not the printed zero-extension lemma itself; scope and any absent extension conclusion must be disclosed. The derivative is prescribed by the formula, not selected existentially. No quantitative constant is asserted.

## Independent source confirmation before project inspection

The delegated reviewer independently reread the extracted text of the actual Brezis PDF at pp. 202, 210, 215-216 before opening either target note or any Lean. In particular, the Sobolev class requires both the function and weak derivative in L^p, all p from 1 through infinity are included, the chain rule only needs C^1 regularity (no global derivative bound), and G(0)=0 is unnecessary on bounded intervals. Lemma 8.3 has a genuine zero-extension conclusion on a half-line; the same-interval product rule is only a consequence of the product theorem, not an identical restatement of that lemma. This confirmation was appended before project inspection.

## Comparison and verdict

Verdict: PASS

The note truthfully presents a project lemma: multiplication by an arbitrary C^1 function on a bounded interval, with no extension conclusion. Its mathematical Statement, challenge signature, and production theorem agree. The note is tagged `project-lemma`, explicitly says the source does not print this form, and explains exactly what the cited zero-extension lemma says instead. The note's authorship is `antigravity`, outside the auditor's OpenAI family.

### Binder and hypothesis table

There is no project-defined structure or bundle in the target. The upstream `MemLp` at this pin is defined by finite `eLpNorm`; since that seminorm is infinity on a non-almost-everywhere-strongly-measurable input, it includes measurability. Its semantic content is unpacked here as well as every outer and test-function binder.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `a : R`, finite left endpoint | ruled | The decision in plan.md section 7, “Restricted statements and project lemmas,” permits the disclosed bounded-interval project lemma; the independent proof is below. |
| `b : R`, finite right endpoint | ruled | Same section 7 decision; boundedness is stated in the Statement and Fidelity and is used to bound the multiplier. |
| `hab : a < b` | standing | A nonempty interval, with positively oriented interval integrals. |
| `p : ENNReal` | typing | Encodes real finite exponents together with infinity. |
| `hp : 1 <= p` | source | The complete range in the source Sobolev definition and product theorem, including p=1 and p=infinity. |
| `u : R -> R` | source | A scalar Sobolev representative on I. |
| `g : R -> R` | source | Explicit representative of the weak derivative from the source's W^{1,p} definition. |
| `eta : R -> R` | ruled | The project-lemma decision in plan.md section 7 allows the disclosed consequence of Corollary 8.10 for an arbitrary C^1 multiplier; it is not the particular cutoff of Lemma 8.3. Proof below. |
| `hu : MemLp u p (volume.restrict (Ioo a b))` | source | u belongs to L^p(I), as in the Sobolev definition. |
| Measurability entailed by `hu` | source | Measurability modulo a Lebesgue-null set, part of L^p membership. |
| Finite `eLpNorm u p` entailed by `hu` | source | The source's finite norm condition, or essential boundedness for infinity. |
| `hg : MemLp g p (volume.restrict (Ioo a b))` | source | The weak derivative lies in L^p(I). |
| Measurability entailed by `hg` | source | The weak derivative representative is measurable modulo a null set. |
| Finite `eLpNorm g p` entailed by `hg` | source | The source's finite derivative norm condition. |
| `hweak` | source | The source definition's full weak derivative identity. |
| Input test binder `phi : R -> R` inside `hweak` | source | Quantification over every test, not a specially selected family. |
| Input `ContDiff R 1 phi` | source | C^1 regularity of the test. |
| Input `HasCompactSupport phi` | source | Compactness of its topological support. |
| Input `tsupport phi` contained in `Ioo a b` | source | Support lies genuinely inside I, as required for C_c^1(I). |
| `h_eta : ContDiff R 1 eta` | ruled | The section 7 project-lemma decision permits the explicitly disclosed C^1 multiplier consequence; this is enough for bounded eta and eta' on [a,b], as shown below. |
| Output test binder `phi : R -> R` | source | Every admissible test occurs in the resulting weak derivative identity. |
| Output `ContDiff R 1 phi` | source | C^1 test regularity. |
| Output `HasCompactSupport phi` | source | Compact topological support. |
| Output `tsupport phi` contained in `Ioo a b` | source | Interior support removes boundary terms. |
| `x : R` bound in every input/output interval integral and function lambda | typing | Dummy integration or function-argument variable; the integrals use Lebesgue measure and the lambdas prescribe the displayed functions. |
| Lebesgue measure and real scalar/topological/norm instances | standing | The one-dimensional real setting used by Brezis. |

No row is excess. In particular, no cutoff normalization, compact support of eta, or bound on eta outside [a,b] is silently assumed.

### Source against note; note against Lean

Brezis Lemma 8.3 uses a particular cutoff on I=(0,1) and proves that a zero-extended product is Sobolev on (0,infinity). This target proves only a product rule on the original interval. The note's Fidelity explicitly records that distinction, names Corollary 8.10 as the underlying product theorem, says this exact form is not printed, and carries `project-lemma`. The Statement names the bounded interval. These satisfy the project-lemma decision in plan.md section 7. It must not be counted as the full source's extension result or as the full arbitrary-Sobolev-multiplier product theorem.

The independent challenge and production theorem have the same binders and conclusions: eta*u in L^p, eta'*u+eta*g in L^p, and the prescribed weak identity. The function called a cutoff in the declaration name may be any C^1 real function; the note's title and Statement say this, and the target does not demand it vanish near a boundary. The exponent infinity is retained. Interval endpoints contribute only null sets, so interval-integral notation agrees with restricted Lebesgue integration on (a,b).

The global C^1 test with compact support inside I is equivalent to a source C_c^1(I) test, by zero extension/restriction. The use of `tsupport` rather than just ambient compact support is essential and is present. No project-defined predicate or bundle hides additional assumptions.

Read production `lean/AnalysisBase/Sobolev/IntervalExtension.lean:98`, the corresponding challenge declaration, the bounded-multiplier and integrability helper statements, and the proof's use of the test eta*phi. The production proof explicitly derives L^1 membership from `MemLp` on a finite interval before splitting integrals; it does not cancel junk integral values.

The challenge and production docstrings, as well as the legacy alias, still label this “Lemma 8.3.” That is an imprecise provenance label, because the source lemma includes a half-line extension. The reviewed note now states the difference explicitly and does not claim the extra conclusion. This report's pass is for that disclosed project lemma; it does not endorse treating the old label as an exact source identification.

### Independent proof and dependencies of constants/witnesses

On compact [a,b], eta and eta' are bounded because eta is C^1 on R. Therefore multiplication by either preserves L^p(I) for every 1<=p<=infinity. This yields eta*u in L^p and eta'*u+eta*g in L^p. For an arbitrary admissible phi, psi=eta*phi is C^1, has compact support contained in the support of phi, and hence is another valid input test. Apply the given weak identity to psi and use psi'=eta'*phi+eta*phi'. Every term is integrable because u,g are L^1(I) and their continuous multipliers are bounded on [a,b]. Expanding and moving the eta'*u*phi term to the right gives exactly the output identity.

Equivalently eta restricted to I is in W^{1,p}(I), so this is the v=eta case of Corollary 8.10, omitting that theorem's additional integration-by-parts conclusion. This proves the disclosed project lemma without pretending it is the source's full zero-extension lemma.

The conclusion contains no existential witness or numerical constant. The derivative is the specified function eta'*u+eta*g. Proof-only multiplier bounds depend on eta and [a,b], which is appropriate; no uniform estimate independent of those data is claimed. There is no selected extension or arbitrary representative in the output.

### Definition checks

- Body: PASS. There is no new definition here. Explicit L^p and weak derivative clauses express the source Sobolev membership.
- Carrier/type: PASS. Global real functions carry representatives, while the measure and tests confine the statement to the bounded real interval.
- Representative independence: PASS. Replacing u or g on a null set changes every output product only on a null set and leaves integrals and L^p membership unchanged.
- Characterization: PASS. The input is full W^{1,p} membership with weak derivative g, not a smooth subclass of u. The output clauses characterize the stated product's Sobolev membership and derivative.
- Arbitrary choice: PASS. No arbitrary cutoff is selected by the theorem: eta is universally quantified and explicitly C^1; no chosen weak derivative is hidden.

### Vacuity, junk values, traps, and limits of verification

For any a<b and 1<=p<=infinity, take u=1, g=0, eta(x)=x. The input weak identity is the vanishing integral of phi' for every interior compactly supported test. The conclusion gives eta*u=x and derivative one, so it is a nonconstant example. Taking u=g=0 gives a second immediate witness for every C^1 eta. These are mathematical witnesses; no new Lean file or build was created.

`ContDiff R 1 eta` and the corresponding test hypothesis ensure `deriv eta` and `deriv phi` are genuine everywhere. The target never uses the pointwise derivative of arbitrary u. On the bounded interval, p>=1 makes u and g integrable, including at p=infinity. Products with eta, eta', phi and phi' are integrable by compact-interval boundedness; the explicit output `MemLp` clauses ensure the same in the conclusion. The Bochner integral's nonintegrable zero convention cannot make the hypothesis or conclusion vacuous. There is no division, no assumed zero-argument Prop, and no assumption of a derivative or bound that is actually the intended conclusion.

Support containment is explicit; there is no erroneous identification of ambient compact support with C_c^1(I). The statement is scalar, invokes no duality identification and no weak subsequence claim in L^1. The omission of the source's zero extension is disclosed and permitted by the project-lemma decision, not concealed as source coverage.

The root's read-only coherence check reported no warning for this note and no zero-argument Prop warning. Its nonzero exit was solely an out-of-date built book, with unrelated warnings outside these targets. No build, challenge check, kernel replay, audit/approval recording, or git write was run for this comparison. The verdict addresses fidelity of the inspected current source, note, and declaration, not fresh compilation evidence.

