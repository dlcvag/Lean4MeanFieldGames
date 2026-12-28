# Comparison: Integral-Lsc-Narrow

Auditor: codex (OpenAI). Date: 2026-11-24.

Verdict: FAIL

The cited-source comparison cannot be completed: neither cited book is available in the local literature inventory. This is a source-verification failure, not a demonstrated false theorem. Independent mathematical inspection supports the Statement and finds its Lean/challenge translation faithful; in particular, it uses an extended integral with a genuine real lower bound, so the nonintegrable-Bochner-zero trap is absent.

## Source-first order and verification limitation

I read `plan.md` §§7 and 14, then inventoried `literature/` with `rg --files --hidden --no-ignore`, before reading any portion of this note, its front matter, Lean or challenge. The full inventory contains neither Santambrogio's *Optimal Transport for Applied Mathematicians* nor Ambrosio–Gigli–Savaré's *Gradient Flows*. The canonical bibliography identifies keys `Santambrogiobook` and `Ambrosiogiglisav`, but their bibliography entries are not the source text. I recorded this inability to reconstruct the source's premises and quantifiers in `/private/tmp/hopf-order-integral-premises.md` before opening the note. I did not substitute the note's summary for source evidence.

Only afterwards did I read the note, `lean/AnalysisBase/Transport/NarrowConvergence.lean`, the independent challenge and its configuration, and the local pinned Mathlib probability-measure definitions. No existing comparison or another auditor's text, and no `tests/fixtures/audit/` material, was read. This report was written in `/private/tmp` before replacing the requested comparison. No audit/approval record or other repository file was changed, and I performed no build.

The note now claims Santambrogio §1.1, Lemma 1.6, p.11 and Ambrosio–Gigli–Savaré §5.1, Lemma 5.1.7, p.108. These locations, their precise domains, and the alleged distinction between finite measures and probabilities remain **unverified**. In particular, I do not assert that either source assumes a metric/Polish space, uses an extended-valued integrand, covers all probabilities, or states topological rather than merely sequential lower semicontinuity. Source text is necessary to decide those points. The independent proof below is not evidence that these precise citations say what the note attributes to them.

## Binder and hypothesis inventory

There is no project-defined predicate or structure in the statement's closure: the metric, measure, probability and EReal constructions are upstream. The probability subtype's fields are nevertheless listed to expose mass normalization. Because the required classification vocabulary has no “unverified” class, source-dependent analytical premises whose provenance cannot be established are conservatively marked `excess` below. Here that records an evidence gap; it does **not** claim that the premise is mathematically unnecessary or absent from the unavailable books. No unconditional source-fidelity pass can be inferred from this table.

| Binder or hypothesis | Classification |
|---|---|
| Universe parameter `u_1` and carrier `{X : Type u_1}` | typing |
| `[MetricSpace X]`: concrete metric setting for integral semicontinuity; `plan.md` section 14, “The setting”, measure theory with general measures and hypotheses actually needed; independent proof below | ruled |
| `[MeasurableSpace X]`: the sigma-algebra instance required by the measures/integrals | typing |
| `[BorelSpace X]`: identifies that sigma-algebra with the metric Borel sigma-algebra; `plan.md` section 14, “The setting”, general measure theory; independent proof below | ruled |
| `{f : X → EReal}`: type of the integrand, allowing the intended extended values | typing |
| `hf : LowerSemicontinuous f`: source provenance not verifiable without either book | excess |
| `hbdd : ∃ c : ℝ, ∀ x : X, (c : EReal) ≤ f x`: precise uniform real-lower-bound premise not verifiable against the cited books | excess |
| Existential `c : ℝ` within `hbdd`, independent of `x` and the measure: source provenance unverified | excess |
| Universal `x : X` within `hbdd`: scope of the preceding unverified source premise | excess |
| Functional argument `μ : ProbabilityMeasure X`: claimed probability-measure domain unverified against the books | excess |
| Upstream probability subtype field `μ.val : Measure X` | typing |
| Upstream probability subtype field `μ.property : IsProbabilityMeasure μ.val`, whose substantive field is `μ.val Set.univ = 1`: source normalization unverified | excess |
| Integration variables `x : X` in both positive- and negative-part lower integrals | typing |
| Coercions `ProbabilityMeasure X → Measure X` and `ℝ≥0∞ → EReal` | typing |
| Implicit metric topology, induced narrow topology on `ProbabilityMeasure X`, and order topology on EReal | typing |
| Implicit evaluation measure and threshold in `LowerSemicontinuous` (every measure, every smaller level) | typing |

There are no hidden completeness, separability, compactness, moment, integrability or tightness assumptions. In particular, the earlier Polish-space theorem in the same file does not introduce a section-wide typeclass assumption into this theorem.

## Note against actual Lean and challenge

The actual declaration at `lean/AnalysisBase/Transport/NarrowConvergence.lean:305` and the challenge at `Challenges/AnalysisBase/Transport/NarrowConvergence.lean:44` have the same binders, premises and conclusion. The challenge imports Mathlib only. Its JSON names this target and the corresponding solution module; this audit does not claim a new successful challenge build.

The note's Statement quantifies over a metric Borel space and a fixed lower-semicontinuous EReal-valued `f`, with one real `c` below `f(x)` for **every** `x`. It asserts topological lower semicontinuity of the functional for **all** probability measures. Lean expresses precisely those quantifiers, with the lower bound chosen before the measure argument. It has no unjustified swap to a measure-dependent or almost-everywhere lower bound. `EReal.toENNReal` is the nonnegative part, so applying it to `f` and to `-f` produces the positive and negative parts specified in prose.

The local Mathlib file `.lake/packages/mathlib/Mathlib/MeasureTheory/Measure/ProbabilityMeasure.lean` defines the type as `{μ : Measure X // IsProbabilityMeasure μ}` at line 103. Its topology at line 308 is induced from finite-measure weak convergence, and `tendsto_iff_forall_integral_tendsto` at line 365 characterizes convergence by integration of all bounded continuous real functions. Thus the actual topology is narrow convergence, with no accidental total-variation or setwise strengthening. The integral target is EReal, so unbounded positive costs and value `+∞` are included. No exponent endpoint is omitted.

## Definition checks (separate judgments)

These judgments concern the mathematical definitions used in the note and actual Lean; they do not certify the unavailable source attributions.

- **Body — PASS:** The functional is the EReal coercion of the lower integral of the positive part minus the EReal coercion of the lower integral of the negative part. It is not a real Bochner integral or a conversion of an infinite integral to zero.
- **Carrier/type — PASS:** `ProbabilityMeasure X` is the subtype of nonnegative Borel measures of mass one. `f` and the functional have EReal codomain. The lower bound excludes `f=-∞` and makes the negative integral finite, while `+∞` remains permitted.
- **Representative independence — PASS:** The probability subtype uses the underlying measure directly; different proofs of mass one change nothing. There is no selected representative of an Lp equivalence class. For a fixed measure, almost-everywhere equal integrands have identical positive/negative lower integrals. Global lower semicontinuity itself is a pointwise property of the specified function, as stated.
- **Characterization — PASS mathematically; source attribution unverified:** Finiteness of the negative integral makes this exactly the well-defined extended Lebesgue integral of a function bounded below. The local topology characterization confirms the narrow topology. I cannot verify that both cited lemmas have exactly this domain and formulation without their text.
- **Choice dependence — PASS:** The existential lower bound `c` is used only to prove properties; it is not part of the functional. Every valid lower bound gives the same integral. No arbitrary selected probability, approximant, representative or lower-bound witness is returned.

## Independent mathematical proof and constants

The statement is true on the displayed metric Borel setting, which is a readable measure-theoretic setting under `plan.md` section 14. Here is a proof independent of the unavailable citations. Choose `C=max(-c,0)` and set `g=f+C≥0`, interpreted in `[0,+∞]`. The bound gives `f^-≤C`, so for every probability `μ`, `∫f^- dμ≤C<∞`. Consequently the positive-minus-negative expression equals `∫g dμ-C`, including when either positive integral is infinite.

Every nonnegative lower-semicontinuous function on a metric space is the increasing pointwise supremum of bounded nonnegative continuous functions. One explicit construction is the truncated infimal convolution `g_n(x)=min(n, inf_y(g(y)+n d(x,y)))`, with extended-real intermediate values and the finite truncation. These functions are bounded Lipschitz, increase with integer `n`, and converge to `g`: if their values stay below a level strictly smaller than `g(x)`, approximate competitors approach `x`, contradicting lower semicontinuity. The case `g≡+∞` gives `g_n=n`; the empty space is harmless because it carries no probability measure.

For each `n`, narrow convergence makes `μ↦∫g_n dμ` continuous. Monotone convergence gives `∫g dμ=sup_n∫g_n dμ`, a supremum of continuous functionals, hence topologically lower semicontinuous. Subtraction of the fixed finite real `C` preserves this property. This proves the displayed theorem without separability or completeness, and proves topological lower semicontinuity rather than only its sequential consequence. The checked implementation uses an equivalent construction through open-superlevel-set dyadic approximations and lower semicontinuity of open-set measure.

The witness `c` and derived constant `C` depend only on `f`, not on `μ` or on a convergent family. Approximants depend on `f`, the metric and their index; they are uniform with respect to the measure argument. There is no chosen constant or witness in the theorem's conclusion. The original source's dependency order remains unverified until its text is supplied.

## Vacuity, junk values, weak targets and known traps

For a concrete nonempty example take `X=ℝ`, `f=0`, `c=0`, with any Dirac probability. To test the extended endpoint take `f≡+∞`, still with `c=0`: the output is genuinely `+∞`, not zero. To test signed values take `f≡-2`, `c=-2`: the output is `-2`. These are mathematical witnesses, not newly compiled Lean tests. The empty-space case is vacuous only because no probability measure can have mass one there; it does not make the general theorem vacuous.

The bound is `∃ c : ℝ, ...`, not `BddBelow` in a type with bottom. It rules out negative infinity and gives `∫⁻(-f).toENNReal≤ENNReal.ofReal(-c)<∞`; therefore no `+∞-+∞` convention is used. Lower semicontinuity implies Borel measurability. No derivative, division or Bochner integral occurs in the target, so their default values cannot falsify its interpretation. The proof's bounded continuous test integrals are integrable against probabilities.

The Statement is a full lower-semicontinuity functional theorem and includes infinite positive integrals; it is not merely an inequality for continuous bounded costs or a pre-assumed liminf property. Whether its probability-measure scope loses part of a particular source's finite-measure theorem is exactly the citation issue still unresolved. The compact-support/domain-density, scalar L-infinity-duality, vector-valued target and L1 weak-subsequence traps do not arise here. There is no mathematical failure for which a counterexample can be supplied; none is claimed.

## Mechanical warnings and required resolution

The supplied read-only coherence output `/private/tmp/lean4mfg-fidelity-coherence.txt` reports 986 notes, two stale generated-edition errors, three unrelated GPSM task warnings and an aggregate missing-upstream-notes notice. It contains no zero-argument `Prop` warning for this theorem; direct inspection shows no project predicate of that form in its closure. This report does not turn a compile or coherence result into source evidence.

To resolve this failure, inspect the actual local cited books and reconstruct their premises and quantifiers first, then reassess the exact lemma/page claims, metric versus stronger setting, finite-measure versus probability domain, extended integral convention, and topological conclusion. No mathematical change to the present target is justified by the evidence obtained here.
