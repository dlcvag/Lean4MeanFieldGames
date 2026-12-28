# Fidelity comparison: Nemytskii-Mixed-Lp

Date: 2026-11-23. Auditor: codex (OpenAI family).

## Source-first reconstruction

This section was written before opening this note, its metadata, its challenge, its Lean implementation, or any previous comparison. Only AGENTS.md, plan.md sections 7 and 14, and the source images were consulted. Source: Ekeland–Temam, bibliography key `Ekeland`, `literature/books/foundations/EkelandTemam1999.pdf`, Proposition IV.1.1, printed page 77, with standing context and proof on printed pages 75–78 (PDF pages 90–93). I inspected all four source images.

The chapter first takes points in real Euclidean space, open domains, and Lebesgue measure; page 76 defines real L^a for 1 <= a < infinity and L^infinity with their usual norms. Proposition IV.1.1 explicitly permits a Borel subset Omega of R^n, hence does not impose openness or boundary regularity. Let E and F be Banach spaces and let g: Omega x E -> F be Caratheodory: for every fixed state xi, x -> g(x,xi) is measurable, and outside one null set x -> [xi -> g(x,xi)] has a continuous state section. For every measurable u: Omega -> E, define the measurable composition G(u)(x)=g(x,u(x)). Fix exponents p,r with 1 <= p,r < infinity. Assume the universal mapping property: for every u in L^p(Omega;E), G(u) lies in L^r(Omega;F). The conclusion is that this induced map G is continuous in the norm topologies.

Quantifier order: Omega,E,F,p,r,g are fixed first; the composition and mapping condition cover every measurable representative / every L^p class; continuity holds at every input class and for every norm-convergent sequence. The source does not assume finite measure, separability of E/F, a uniform Lipschitz estimate, a particular growth bound, or a rate of convergence. Any continuity modulus may depend on g, the exponents, the measure/domain and the chosen input, and then on epsilon; no universal modulus is promised. The source proof selects a subsequence with summably small L^p differences, uses a measurable pointwise maximizer to construct one L^p input dominating all output differences, and concludes by dominated convergence and the subsequence criterion.

The proposition itself is a single-input, single-input-exponent theorem. A product with distinct input exponents and an explicit polynomial growth estimate would require an additional argument; the printed proposition does not itself state such a mixed theorem. The proof/source context must be distinguished from any project corollary. Endpoints p=1 and r=1 are included; p=infinity and r=infinity are not asserted by the source. Any project's exclusion of an endpoint nevertheless needs the explanation required by plan.md section 14. Values and quantifiers at zero, empty domains and zero-dimensional targets need checking after the actual statement is opened.

## Material checked and source-to-note comparison

The note is `vault/AnalysisBase/Lp/Nemytskii-Mixed-Lp.md`, authored by `antigravity`, a different model family from this auditor. I read its Statement, Fidelity and generated signature, the actual declaration `AnalysisBase.Lp.memLp_nemytskii_mixed` at `lean/AnalysisBase/Lp/NemytskiiMixed.lean:414`, its independent challenge in `Challenges/AnalysisBase/Lp/NemytskiiMixed.lean`, the implementation's auxiliary arguments, and `AnalysisBase/Lp/DominatedSubsequence.lean`. A read-only extraction confirms the actual declaration and challenge have identical signatures after whitespace normalization. I did not read any previous comparison or seeded-audit material. No build or audit-recording command was run.

The note has the `project-lemma` tag and explicitly says that its two-input growth theorem is not printed in the literature. It accurately states the source's Borel-Euclidean/Banach, single-exponent-pair, mapping-implies-continuity theorem. It therefore meets the project-lemma identification rule of the decision of 22 November 2026, plan.md section 7. It does not prove or cover the full printed Proposition IV.1.1; the source's universal mapping property without a growth condition is not established by this note. The citation is related background, not a claim of full source coverage. The separate mixed inputs serve the stated momentum/density use in MFG; real outputs serve Hamiltonians and couplings.

Source detail: on printed p. 77 the proof labels the output-difference norm `L^r(Ω;E)`, although `G` takes values in `F`; this is a codomain-label misprint, with the intended space `L^r(Ω;F)` already unambiguous in the proposition. No formal statement here follows that misprint. Updating the source misprint registry lies outside the five-comparison write scope, so this observation is reported to the coordinating agent.

## Binder audit

Each top-level binder and hypothesis has its own row. Nested state, base and sequence binders are also made explicit. No project-defined structure, bundle, predicate, or hidden field occurs in the statement: it uses only functions and upstream Mathlib predicates. Standard normed-group and measurable-space structures are upstream, not project bundles.

| Binder or hypothesis | Classification |
|---|---|
| Universe `u_1` for the base type | typing |
| Universe `u_2` for the input type | typing |
| `Ω : Type*`, arbitrary base rather than a Euclidean Borel subset — plan.md section 14; independent proof below | ruled |
| `E : Type*`, input carrier — plan.md section 14; independent proof below | ruled |
| `[MeasurableSpace Ω]`, measurable structure for μ and all a.e. assertions | typing |
| `μ : Measure Ω`, arbitrary measure, with no finiteness or sigma-finiteness — plan.md section 14; independent proof below | ruled |
| `[NormedAddCommGroup E]`, normed abelian input group rather than a Banach space — plan.md section 14; independent proof below | ruled |
| `F : Ω → E → ℝ → ℝ`, two state arguments — decision of 22 November 2026, plan.md section 7 (project lemma) | ruled |
| `hmeas`, a.e. strong measurability of every fixed-state section — decision of 22 November 2026, plan.md section 7 (project lemma) | ruled |
| `hcont`, one a.e. set of continuous state sections — decision of 22 November 2026, plan.md section 7 (project lemma) | ruled |
| `a : ℝ`, first growth power — decision of 22 November 2026, plan.md section 7 (project lemma) | ruled |
| `b : ℝ`, second growth power — decision of 22 November 2026, plan.md section 7 (project lemma) | ruled |
| `s : ℝ`, finite output exponent only; an endpoint that remains true is excluded without the note explanation required by plan.md section 14 | excess |
| `ha : 0 < a` — decision of 22 November 2026, plan.md section 7 (project lemma) | ruled |
| `hb : 0 < b` — decision of 22 November 2026, plan.md section 7 (project lemma) | ruled |
| `hs : 1 ≤ s`, lower range of this growth theorem — decision of 22 November 2026, plan.md section 7 (project lemma) | ruled |
| `g : Ω → ℝ`, fixed additive growth function — decision of 22 November 2026, plan.md section 7 (project lemma) | ruled |
| `hg : MemLp g (ofReal s) μ`, integrability of the growth function — decision of 22 November 2026, plan.md section 7 (project lemma) | ruled |
| `C : ℝ`, one fixed growth constant — decision of 22 November 2026, plan.md section 7 (project lemma) | ruled |
| `hgrowth`, one a.e. set on which the bound holds for every state — decision of 22 November 2026, plan.md section 7 (project lemma) | ruled |
| `P : Ω → E`, first input function — decision of 22 November 2026, plan.md section 7 (project lemma) | ruled |
| `hP : MemLp P (ofReal (a*s)) μ` — decision of 22 November 2026, plan.md section 7 (project lemma) | ruled |
| `M : Ω → ℝ`, second input function — decision of 22 November 2026, plan.md section 7 (project lemma) | ruled |
| `hM : MemLp M (ofReal (b*s)) μ` — decision of 22 November 2026, plan.md section 7 (project lemma) | ruled |
| Bound `p : E` in `hmeas`, every first state — decision of 22 November 2026, plan.md section 7 (project lemma) | ruled |
| Bound `m : ℝ` in `hmeas`, every second state — decision of 22 November 2026, plan.md section 7 (project lemma) | ruled |
| Bound `x : Ω` in each section function of `hmeas` | typing |
| Bound `x : Ω` under the a.e. quantifier in `hcont` | typing |
| Bound `pm : E × ℝ` in `hcont`, state pair | typing |
| Bound `x : Ω` under the a.e. quantifier in `hgrowth` | typing |
| Bound `p : E` in `hgrowth`, every first state on the common full-measure set — decision of 22 November 2026, plan.md section 7 (project lemma) | ruled |
| Bound `m : ℝ` in `hgrowth`, every second state on the common full-measure set — decision of 22 November 2026, plan.md section 7 (project lemma) | ruled |
| Bound `x : Ω` in the concluding composition | typing |

## Independent proof and justification of the broader setting

For an a.e. strongly measurable state pair `(P,M)`, choose a strongly measurable representative and its sequence of finite-valued simple-function approximations. For each simple function the composition is a finite piecewise combination of a.e. strongly measurable fixed-state sections on measurable level sets. Countably many approximants allow their exceptional sets to be combined. On the common set where the state section is continuous, their compositions converge pointwise to `F(x,P(x),M(x))`. The limit is a.e. strongly measurable. This also explains why different sectionwise exceptional sets in `hmeas` cause no diagonal-measurability gap: only countably many fixed states are used for each input. No global separability of E or V is needed.

For nonnegative A,B, the elementary estimate `C*(A+B+g(x)) ≤ |C|*(A+B+|g(x)|)` holds even if C or g has either sign. Consequently the growth condition gives a nonnegative majorant
`|C|*(‖P(x)‖^a + |M(x)|^b + |g(x)|)`.
Since a,b>0 and s≥1 are finite, `‖P‖^a` lies in L^s whenever P lies in L^(a*s), and similarly for M. This is the identity between the integrands `(‖P‖^a)^s` and `‖P‖^(a*s)` on nonnegative bases. The sum majorant lies in L^s, which proves membership. This argument works for 0<a*s<1 or 0<b*s<1 as well: those inputs are the usual measurable functions with integrable positive powers; no norm triangle inequality for those input exponents is invoked.

These proofs justify every plan.md section 14 generalization row independently: arbitrary measures require no domain geometry, no finite measure or sigma-finiteness, and normed abelian groups supply all the operations used. The same proofs supply the independent mathematical evidence required by the project-lemma ruling in plan.md section 7.

## Note-to-Lean, definitions, and nonvacuity

The note's quantifiers agree with the actual signature: C and g are fixed before all input functions, and the growth condition holds outside one null set for every state. The prose's phrase “for all states and almost every x” is read with that common-null-set convention, as the generated signature makes explicit. Positive a,b and s≥1 imply positive finite a*s,b*s,s, so `ENNReal.ofReal` neither collapses an exponent to zero nor reaches infinity. The note does not impose a*s≥1 or b*s≥1; neither does Lean. Its use of L^p for positive exponents is standard, including the quasi-normed range, and it states membership rather than a norm assertion for p<1. The p=1 output endpoint is included.

I checked the pinned upstream definitions in `Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean` and `StronglyMeasurable/AEStronglyMeasurable.lean`. `AEStronglyMeasurable` means a.e. agreement with a strongly measurable representative. At this pin, `eLpNorm` is infinity for a function that is not a.e. strongly measurable; for a measurable function it is zero at exponent zero, the integral-power quantity at positive finite exponent, and essential supremum at infinity. `MemLp` is the strict finiteness of that eLpNorm, hence includes a.e. strong measurability here. The hypotheses and the composition argument exclude all problematic branches. `eLpNorm` is extended-valued rather than a real-valued integral with a zero fallback; the output membership argument makes its values finite. No derivative, Bochner integral, division-by-zero fallback, or invented project definition is involved.

Replacing P or M by a.e. equal representatives changes the composition only on their union of exceptional sets. The formulation is independent of representatives and of the simple approximations used internally. C is a supplied witness, fixed uniformly over x and states; no hidden dependence on P or M is permitted. There is no existential conclusion whose dependence has been weakened.

The assumptions are satisfiable on a nonzero measure space: take Ω=(0,1) with Lebesgue measure, E=ℝ, a=b=s=1, C=1, g=0, and F(x,p,m)=m. Its sections are measurable and continuous, and the growth inequality is immediate. P=0 and M=1 are admissible, with a nonzero output; for continuity use M_n=M₀=1 and P_n=P₀=0. The nonnegative restrictions, when present, are satisfied. Zero measure and trivial groups also give the expected true edge cases; the theorem is not relying on them.

The hypotheses are readable mathematical conditions, and the source relation is disclosed rather than a weak target being substituted for the printed theorem. The target-space concern is addressed by the proof above: no scalar multiplication, inner product, reflexivity or completeness of E/V is used. There is no compact-support claim, duality assertion, or inference of weak compactness from an L^1 bound.

## Mechanical warnings and scope

The coordinator supplied the read-only coherence result: no warning for these targets and no nullary-Prop closure warning. The aggregate report had unrelated stale-book failure, three unrelated GPSM task warnings, and 331 aggregate undocumented-upstream warnings; none was identified for these five targets. I inspected the actual statement predicates and found no project-defined nullary proposition or concealed theorem assumption. A fresh build and challenge execution are outside this audit scope; signature identity was checked read-only, and no claim of a new kernel check is made.

## Endpoint finding and decision

The membership result is true at the omitted infinity endpoint. If P,M,g are a.e. strongly measurable and essentially bounded, the same composition-measurability proof works, and
`ess sup ‖F(x,P(x),M(x))‖ ≤ |C|*((ess sup ‖P‖)^a + (ess sup |M|)^b + ess sup |g|)`.
Thus the finite-s-only API omits an applicable, valid L^infinity × L^infinity → L^infinity case. The note has no endpoint result, counterexample, or explanatory citation, only the fact that its real exponents are finite. Plan.md section 14 requires endpoints that remain true, with a separate result when necessary; the decision of 22 November 2026, plan.md section 7 expressly does not waive that requirement. This is a coverage/policy failure, not a false finite-exponent Lean theorem. The `s` binder is marked excess for that unapproved endpoint exclusion.

A concrete endpoint case that no finite exponent recovers is Lebesgue measure on ℝ, a=b=2, F(x,p,m)=p²+m², C=1, g=0, and P=M=1. Both inputs and the output 2 are essentially bounded, while none belongs to any finite positive L^q(ℝ). This illustrates the missing endpoint coverage; it does not refute the finite theorem.

There is also a concrete false sentence in the note's Fidelity vacuity check: “any nonnegative C with bounded F satisfies hgrowth.” On Ω=(0,1), take a=b=s=1, F(x,p,m)=1, g=0, C=0. F is bounded and C is nonnegative, but at p=m=0 the asserted inequality reads 1≤0. Even C=1 gives that contradiction with g=0. This counterexample refutes that explanatory sufficiency claim, not the theorem, which explicitly assumes hgrowth. A valid vacuity witness is given above.

The finite theorem, quantifiers, measurability and proof are sound on inspection. Approval fails because the note omits a valid required endpoint and contains the stated false sufficiency claim. Repair needs endpoint coverage and correction of that sentence; it does not require weakening the finite challenge.

Verdict: FAIL
