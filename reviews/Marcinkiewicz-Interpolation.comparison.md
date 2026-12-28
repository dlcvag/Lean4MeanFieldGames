# Fidelity comparison: Marcinkiewicz-Interpolation

Auditor: codex (OpenAI). Date: 2026-12-02.

## Source reconstruction, recorded before reading the note or Lean

Only citation metadata was inspected before this section was written. No previous comparison was read. Source: `literature/books/foundations/Folland1999.pdf`, second edition (1999), checked against its companion text and rendered pages. The bibliography key `FollandRealAnalysis` agrees with the book.

Theorem 6.28, printed pp. 203-205 (PDF pages 216-218); definitions immediately before it on printed p. 202. Take arbitrary measure spaces (X,M,mu) and (Y,N,nu). Universally quantify p0,p1,q0,q1 in [1,infinity], with p0<=q0, p1<=q1, q0 != q1, and 0<t<1. Set 1/p=(1-t)/p0+t/p1 and 1/q=(1-t)/q0+t/q1, with 1/infinity=0.

T is defined on L^{p0}(mu)+L^{p1}(mu), takes measurable scalar functions to measurable scalar functions, and is sublinear: |T(f+g)|<=|Tf|+|Tg| and |T(cf)|=c|Tf| for positive real c. Assume endpoint weak-type bounds [Tf]_{qj} <= Cj ||f||_{pj}, j=0,1, with fixed finite positive Cj. Weak type with output exponent infinity means strong type. The conclusion is membership Tf in L^q for every f in L^p, with ||Tf||_q<=Bp||f||_p. Bp depends only on the endpoint exponents, C0,C1 and p, not on f, the operator beyond these bounds, or the measure spaces. The source also specifies endpoint growth: Bp |p-pj| remains bounded as p tends to a finite pj, and Bp remains bounded toward an infinite pj. The source includes distinct input/output exponents, infinite endpoints, and p0=p1 (handled separately in the proof). No sigma-finiteness is assumed.


## Binder and hypothesis classification

There is no project-defined bundle in the exported statement closure: all assumptions are inline. The private proof helper `SublinearOn` has only `low_high_add_le`, which repeats hT_sub in extended norms, and is not a hypothesis of this target. Neither it nor private `HasWeakType` imports an additional assumption into the statement. The table also expands all nested quantified hypotheses.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Domain universe. |
| Universe `u_2` | typing | Target universe. |
| `α : Type u_1` | source | Underlying measure-space set. |
| `β : Type u_2` | ruled | `plan.md` section 14, Target spaces; norm-valued extension justified below. |
| `[MeasurableSpace α]` | source | Source sigma-algebra. |
| `μ : Measure α` | source | A measure; however the full source has a separately quantified output measure as well. |
| `[SFinite μ]` | excess | Neither stated nor a standing assumption in Folland 6.28; no relevant ruling was found in docs/SPEC_CHANGES.md or pending_decisions.md. |
| `[NormedAddCommGroup β]` | ruled | `plan.md` section 14, Target spaces; only norms are used in the estimate. |
| `p₀ : ℝ` | source | Finite lower exponent in the ordered diagonal case. |
| `p : ℝ` | source | Intermediate exponent. |
| `p₁ : ℝ` | excess | Forces a finite upper endpoint, whereas the source permits infinity and explicitly proves that case. No ruling was found; section 14 requires valid endpoints. |
| `hp₀_one : 1 ≤ p₀` | source | Lower endpoint at least 1. |
| `hpp₀ : p₀ < p` | source | Interior diagonal interpolation range after ordering the distinct diagonal endpoints. |
| `hpp₁ : p < p₁` | source | Other half of that interior range. |
| `A₀ : ℝ` | source | Lower weak-type constant. |
| `A₁ : ℝ` | source | Upper weak-type constant. |
| `hA₀ : 0 ≤ A₀` | ruled | `plan.md` section 14, reusable L^p estimates; allowing a zero bound is justified by the direct proof below. |
| `hA₁ : 0 ≤ A₁` | ruled | `plan.md` section 14 and the direct proof; zero constants cause no singularity. |
| `T : (α → ℝ) → α → β` | source | Operator variable in the real-input diagonal specialization, with total-function encoding; its restricted scope is discussed below. |
| `hT_sub` | source | Consequence of the source's subadditivity, only on the low/high decompositions used in the proof. |
| `fL : α → ℝ` within hT_sub | source | Low part of the decomposition. |
| `fH : α → ℝ` within hT_sub | source | High part of the decomposition. |
| `MemLp fL (ofReal p₁) μ` within hT_sub | source | Membership of the low part in the upper endpoint space. |
| `MemLp fH (ofReal p₀) μ` within hT_sub | source | Membership of the high part in the lower endpoint space. |
| `x` under `∀ᵐ` in hT_sub | standing | A.e. output evaluation; the source works with measurable functions up to null sets. |
| Norm inequality in hT_sub | source | Subadditivity of output magnitude. |
| `hT₀` | source | Lower endpoint weak-type bound and measurable output. |
| `g : α → ℝ` within hT₀ | source | Universally quantified endpoint input. |
| `MemLp g (ofReal p₀) μ` within hT₀ | source | Lower endpoint input space. |
| `AEStronglyMeasurable (T g) μ` within hT₀ | ruled | `plan.md` section 14, Target spaces; usual strong-measurable extension to normed targets. |
| Lower weak-size inequality within hT₀ | source | Endpoint bound by A₀ times the input norm. |
| `t : ℝ≥0∞` in hT₀'s supremum | typing | Positive finite thresholds plus zero-contribution endpoints. |
| `x : α` in hT₀'s level set | source | Distribution-set variable. |
| `hT₁` | source | Upper endpoint weak-type bound and measurable output. |
| `g : α → ℝ` within hT₁ | source | Universally quantified endpoint input. |
| `MemLp g (ofReal p₁) μ` within hT₁ | source | Upper endpoint input space. |
| `AEStronglyMeasurable (T g) μ` within hT₁ | ruled | `plan.md` section 14, Target spaces; same normed-target extension. |
| Upper weak-size inequality within hT₁ | source | Endpoint bound by A₁ times the input norm. |
| `t : ℝ≥0∞` in hT₁'s supremum | typing | Same threshold encoding. |
| `x : α` in hT₁'s level set | source | Distribution-set variable. |
| `f : α → ℝ` | source | Arbitrary intermediate-exponent input. |
| `hf : MemLp f (ofReal p) μ` | source | Intermediate L^p membership. |
| `hTf_meas : AEStronglyMeasurable (T f) μ` | ruled | `plan.md` section 14, Target spaces: source already assumes measurable outputs throughout its operator domain; here the appropriate normed-target measurability is required for this input. |

No arbitrary fixed Prop, hidden conclusion, or project-defined bundled analytic estimate is assumed. `SFinite` is an upstream mathematical class asserting a countable sum of finite measures; it is a substantive restriction, not mere typechecking.

## Source against note, and note against Lean

The note accurately states its restricted diagonal finite-exponent theorem. The production declaration at `lean/AnalysisBase/Lp/Marcinkiewicz.lean:924` and challenge have identical exported elaborated statements and universes, and match the note, including the explicit constant and the separate hTf_meas assumption. The source citation, Theorem 6.28 on pp. 203–205, is correct.

Nevertheless the target is not the full source theorem. Besides SFinite, it fixes q₀=p₀ and q₁=p₁, uses one measure space for input and output, and excludes infinite endpoints and the equal-input-exponent/off-diagonal case. The note declares several of these limitations, which is better than hiding them, but that is not a recorded ruling. The source's finite/infinite endpoints are proved on p. 205; its full two-space formulation is explicit on p. 203. Section 14's general-measure policy does not authorize replacing an arbitrary measure by SFinite just because the chosen Tonelli proof wants it. Its endpoint policy points in the opposite direction. The SFinite row alone forces FAIL under the requested binder rule, regardless of how one chooses to package the remaining diagonal corollary.

The hypothesis hTf_meas is not itself an excess scalar assumption: the source has already put T in the class of operators with measurable outputs on the whole endpoint sum, and every intermediate L^p input lies in that sum. The formal target weakens this to measurability of the particular input being estimated. Similarly, it needs neither full sublinearity on all pairs nor homogeneity: the direct diagonal proof below needs only the displayed low/high inequality. These are genuine weakenings of assumptions, not disguised assumptions of the desired strong bound.

## Counterexamples to fidelity / source coverage

These are counterexamples to equivalence of premises and coverage, not claims that the restricted Lean implication is mathematically false.

1. Let X be an uncountable set with its full sigma-algebra and counting measure μ. Let T be the identity on scalar functions, and take p₀=1, p=2, p₁=3, A₀=A₁=1. All Folland premises hold: the identity is linear and measurable, and Chebyshev gives both endpoint weak bounds. A one-point indicator is a nonzero admissible intermediate input. But μ is not SFinite. Indeed, if μ=Σ_n μ_n with each μ_n finite, then each μ_n has positive singleton mass at at most countably many points. The union of these countable sets is countable. At any point outside it, Σ_n μ_n({x})=0 while counting measure gives μ({x})=1. Thus the added hypothesis excludes a concrete, nontrivial source instance.

2. On (0,1) with Lebesgue measure take T=id, p₀=q₀=1 and p₁=q₁=infinity, and interpolate at p=q=2. The source's endpoint hypotheses and conclusion hold with constants 1; p₁=infinity cannot even be instantiated in this target because p₁ is a real. The issue is missing endpoint coverage, not divergence of the formula for a fixed finite p₁. Folland also uses this endpoint pair for the maximal operator on p. 206.

3. Off-diagonal coverage is genuinely a separate source case. On the one-point probability space T=id is weak type (1,2) and (2,4), with constants 1. Taking t=1/2 gives p=4/3 and q=8/3 in Theorem 6.28. The target can express only a p-to-p conclusion and has no q₀,q₁,q binders for this source instance.

## Independent check of the claimed estimate and permitted generalizations

For each real s>0 split f into f_L=f·1_{|f|≤s} and f_H=f·1_{|f|>s}. The finite-p moment ensures f_L∈L^{p₁} and f_H∈L^{p₀}; both remain strongly measurable. Subadditivity and the two weak estimates give

    μ{‖Tf‖>2s} ≤ A₀^{p₀}s^(−p₀) ∫_{|f|>s}|f|^{p₀}
                     + A₁^{p₁}s^(−p₁) ∫_{|f|≤s}|f|^{p₁}.

Multiply by 2^p p s^(p−1), integrate in s, and use layer cake. The inner scalar integrals are |f|^(p−p₀)/(p−p₀) and |f|^(p−p₁)/(p₁−p), respectively; at |f|=0 the original integrand vanishes and is handled separately rather than multiplying an undefined real expression. This gives exactly the p-th power of the displayed constant times ∫|f|^p. Taking the positive p-th root yields the claimed bound. Only the output magnitude is used, so normed-group outputs (including R^k) and a.e. inequalities are sufficient; neither Banach completeness nor scalar homogeneity is used. A₀=0 or A₁=0 causes no difficulty: the corresponding distribution bound and term vanish. This proves the ruled generalizations independently.

For the version written, SFinite suffices for the chosen nonnegative product integration. It is not mathematically forced by the original theorem; simple approximation/localization supplies the arbitrary-measure version. A proof-engineering convenience cannot be reclassified as source or typing.

## Constants, definitions, and junk-value checks

The output coefficient is explicit and depends only on p₀,p,p₁,A₀,A₁, not on f, T beyond its endpoint constants, μ, α or β. This matches the source's permissible dependency pattern in the diagonal subcase. For fixed finite endpoint exponents and constants, its endpoint singularity has order (p−p₀)^(−1/p) or (p₁−p)^(−1/p), which is compatible with the source's stated boundedness of Bp times the distance to a finite endpoint. It does not state the full off-diagonal or infinite-endpoint dependence.

Body of the distribution/weak-size expressions: PASS. Carrier: PASS for normed β, where the ordinary finite norm supplies the extended norm; there is no arbitrary `ContinuousENorm` issue here. Representative independence of norm and distribution values: PASS. No quotient-valued T is asserted: it acts on functions. The hypotheses do not assert a.e.-congruence of T as an operator, but the conclusion only concerns the specified representative; the source's genuine a.e.-defined operators satisfy this version. Characterization of weak type at the two finite endpoints: PASS. Arbitrary-choice check: PASS; no chosen constant or fallback output is used.

The exponent assumptions give p,p₀,p₁>0 and both denominator gaps strictly positive. All real powers have nonnegative bases; `ofReal` does not hide a negative coefficient. No conversion of an infinite norm or distribution value to real is used. Threshold 0 contributes 0 and threshold infinity has empty strict superlevel set. MemLp on input and output is genuine finite extended norm plus the measurability encoded in eLpNorm; hTf_meas prevents the nonmeasurable-input fallback. No junk Bochner integral or derivative occurs.

## Non-vacuity, readability, and known traps

On a one-point probability space, β=R, T=id, p₀=1,p=2,p₁=3 and A₀=A₁=1 satisfy every Lean hypothesis. Zero input or T=0 provides the zero-constant checks. Thus the target is not vacuous; its defect is unnecessary restriction and incomplete source coverage. Its hypotheses are readable standard mathematics and its constant is meaningful. No support-on-restricted-measure inference, false L^infinity duality, or L^1 weak compactness assertion occurs. Vector-valued output is used only through its norm, with explicitly required strong measurability, so it needs no unmentioned completeness hypothesis.

## Mechanical warnings and verification limits

`PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` was attempted without `--write`. Its current-export check completed, but it then failed before producing coherence findings because the sandbox cannot open `~/WorkLocal/lean4mfg/memory.lock`. No complete coherence pass is claimed. No build, audit recording, approval, review command, or git-writing command was run.

As a limited read-only substitute, the five relevant records were streamed from the existing production and challenge exports without loading the full export into memory. For this declaration the local closure contains only the target theorem, with no project-defined non-theorem entry. Running the actual `coherence.disguised_theorems` function on these selected records returned no warnings, for both production and challenge. Thus there is no argument-free Prop hypothesis or hidden project bundle to resolve. The existing exported elaborated statement and universe parameters match the challenge exactly. These checks are not a fresh kernel replay.

The per-target upstream-note check identifies the following documentation-backlog entries: `MeasureTheory.ae`, `Real`, `MeasureTheory.Measure`, `ENNReal.ofReal`, `iSup`, `Filter.Eventually`, `MeasureTheory.MemLp`, `ENNReal`, `MeasureTheory.AEStronglyMeasurable`, `MeasureTheory.eLpNorm`, `Set`. These are upstream primitives, not extra assumed propositions; their relevant semantics are addressed above. They do not supply a mathematical counterexample or a target-specific disguised-theorem warning. The note has no task field, so the unclosed-task warning rule has no task to flag for it.

Verdict: FAIL

The binder table contains an unruled excess SFinite assumption and a finite-upper-endpoint restriction; the explicit counting-measure and infinite-endpoint examples above satisfy the source but are excluded here. The diagonal estimate itself is mathematically sound and accurately described by the note, but that does not cure the fidelity failure. Remove the unnecessary measure restriction and provide the valid endpoint/source coverage, or obtain an explicit scoped ruling and label the missing source cases accordingly. This audit changes none of those statements.
