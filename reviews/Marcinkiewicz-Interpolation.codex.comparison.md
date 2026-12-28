# Fidelity comparison: Marcinkiewicz-Interpolation

Auditor: codex.

## Premises reconstructed before Lean

Read literature/books/foundations/Folland1999.txt, PDF page 216, printed p.203, Theorem 6.28 and preceding definitions on p.202. For arbitrary measure spaces X,Y, endpoint exponents pj,qj in [1,infinity], pj<=qj, q0 != q1, and 0<t<1, define reciprocal interpolated p,q. Any sublinear operator on L^p0+L^p1 with measurable output and both weak endpoint bounds is strong (p,q). Weak type at q=infinity means strong type. The bound B depends only on endpoint exponents, endpoint bounds and p, not on f or T or the measure spaces. The theorem also gives endpoint growth of B. A diagonal finite-exponent case must be explicitly identified as a restricted case and cannot count as the full off-diagonal theorem.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| α: input and output location type | ruled (pending_decisions.md, R11; plan.md section 7) |
| β: target type | ruled (plan.md section 14, The setting) |
| [MeasurableSpace α] | typing |
| μ: measure on α | source |
| [SFinite μ] | ruled (pending_decisions.md, R11; plan.md section 7) |
| [NormedAddCommGroup β] | ruled (plan.md section 14, The setting) |
| p₀: finite real lower exponent | ruled (pending_decisions.md, R11; plan.md section 7) |
| p: finite real intermediate exponent | ruled (pending_decisions.md, R11; plan.md section 7) |
| p₁: finite real upper exponent | ruled (pending_decisions.md, R11; plan.md section 7) |
| hp₀_one: 1 ≤ p₀ | ruled (pending_decisions.md, R11; plan.md section 7) |
| hpp₀: p₀ < p | ruled (pending_decisions.md, R11; plan.md section 7) |
| hpp₁: p < p₁ | ruled (pending_decisions.md, R11; plan.md section 7) |
| A₀: real weak bound | source |
| A₁: real weak bound | source |
| hA₀: 0 ≤ A₀ | source |
| hA₁: 0 ≤ A₁ | source |
| T: real-input, β-output operator on the same measure space | ruled (plan.md section 14, The setting) |
| hT_sub: norm subadditivity on endpoint decompositions | ruled (plan.md section 14, The setting) |
| hT_sub: every fL | source |
| hT_sub: every fH | source |
| hT_sub: fL in L^p₁ | source |
| hT_sub: fH in L^p₀ | source |
| hT_sub: almost every x | source |
| hT₀: every g in L^p₀ | source |
| hT₀: weak bound with supremum over every nonnegative extended threshold | source |
| hT₁: every g in L^p₁ | source |
| hT₁: weak bound with supremum over every nonnegative extended threshold | source |
| f: real input function | source |
| hf: f in L^p | source |
| hT₀: AEStronglyMeasurable output | ruled (plan.md section 14, The setting) |
| hT₁: AEStronglyMeasurable output | ruled (plan.md section 14, The setting) |
| hTf_meas: AEStronglyMeasurable (T f) | ruled (plan.md section 14, The setting) |

Verdict: PASS

The note, challenge and `lean/AnalysisBase/Lp/Marcinkiewicz.lean:924` have the same finite diagonal exponents, same-space operator, exact subadditivity premise, explicit output measurability and explicit bound. No project-defined bundle occurs in the signature: the weak-type expressions are inline. It is less general than Folland 6.28 in the endpoint exponents and measure spaces. R2 in pending_decisions.md originally disallowed treating the current result as a stepping stone, but the later R11 expressly permits retaining this diagonal note as one. The title and Fidelity section clearly distinguish it from the full theorem, and the note links that separate full target, which includes infinity. This satisfies the endpoint-separation requirement; it does not claim interpolation to the weak endpoints themselves.

There are two editorial inaccuracies outside the mathematical Statement: the note attributes the stepping-stone decision to R2 rather than the later R11, and its self-alias remains despite R11 saying to remove that alias. Neither changes its disclosed scope or logical statement. No files were changed to repair them.

Independent proof and generalization check: for each t>0 split f pointwise into fL=f on {|f|≤t} and zero elsewhere, and fH=f-fL. Then fL is in L^p₁ and fH in L^p₀ by the elementary power comparisons with |f|^p. Subadditivity gives the distribution inequality at 2t. Apply each weak estimate at t, multiply by 2^p p t^(p-1), and integrate t. Tonelli gives, for each a=|f(x)|, integral from a to infinity of t^(p-p₁-1) = a^(p-p₁)/(p₁-p), and integral from zero to a of t^(p-p₀-1) = a^(p-p₀)/(p-p₀). After multiplying by the relevant a^pj these yield exactly C^p=2^p p(A₀^p₀/(p-p₀)+A₁^p₁/(p₁-p)). This proof uses only output norms and measurable scalar level sets, so no linear structure or completeness of β is needed beyond its normed additive group structure. Positive homogeneity of T is unnecessary; the note correctly says subadditivity rather than hiding an assumption of homogeneity. This serves, for example, norm estimates for Euclidean-vector-valued operators and restricted cylinder measures, within section 14.

Constant dependence is exact: C depends only on p₀,p,p₁,A₀,A₁; not on f, T, α, β or μ. The bound is not asserted optimal. Folland's endpoint-growth assertion is not separately formalized here, but on this finite diagonal slice the explicit bound has the allowed growth (C times the distance to a finite endpoint remains bounded). All denominators and reciprocal exponents are nonzero, and all real-power bases are nonnegative. Even when A₀=A₁=0, the formula gives zero genuinely, forcing Tf=0 a.e.

Definition checks: body PASS for the inline distribution weak norm and `eLpNorm`; carrier PASS; representative independence PASS for measured level sets and norms under a.e. equality of their argument; characterization PASS for weak finite Lp via the distribution supremum; arbitrary-choice dependence PASS. T is intentionally an operator on raw functions, not asserted to descend to a quotient. The conclusion needs no unjustified quotient descent. `MemLp` includes output strong measurability and finite norm, so the theorem does not merely bound a junk norm of a nonmeasurable function. The explicit hTf_meas is required for general β and exactly matches the note. Threshold zero and infinity in the weak supremum contribute zero under ENNReal conventions and do not erase the positive finite thresholds that determine the norm.

Nonvacuity: μ Lebesgue measure, β=ℝ, T the identity, A₀=A₁=1 and p₀=1,p=2,p₁=3 satisfy the hypotheses; zero T also covers zero endpoint constants. No Bochner integral of a nonintegrable vector is used, no L∞ dual is identified with L1, no compact-support condition is involved and no L1 weak-subsequence argument is made. Normed-group generality is justified by the scalar proof above. The statement is readable and substantive for its expressly limited diagonal scope.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without write options. It reported the built book edition out of date, five unrelated open-task warnings (FGU and GPSM notes), and the global count of 421 undocumented upstream declarations. It printed no mechanical warning for this statement and no argument-free Prop warning for its closure. No other system's comparison was read. This is a fidelity audit of the inspected source, note, specification and theorem text, not a fresh kernel replay. No audit record or git write was made.
