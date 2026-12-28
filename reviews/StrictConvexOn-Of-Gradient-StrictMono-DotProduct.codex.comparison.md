# Fidelity comparison: StrictConvexOn-Of-Gradient-StrictMono-DotProduct

Auditor: codex (OpenAI), 2026-12-05.

## Source premises

Source premises reconstructed by viewing literature/books/foundations/EkelandTemam1999.pdf,
printed pp. 23–26 (PDF pages 38–41), Definition I.5.2 and Propositions I.5.4–5.5:
V is the real locally convex space of Chapter I, A is a convex subset,
and F is real-valued and Gâteaux differentiable on A. Every direction v
has directional derivative paired with F'(u) in V*. Proposition 5.4
quantifies over every u,v in A: strict convexity is equivalent to
F(v)>F(u)+<F'(u),v-u> whenever u≠v. Proposition 5.5 characterizes ordinary
convexity by nonnegative derivative differences paired with point differences.
The printed display (5.20) says V, although the function is on A; its segment
argument is on A. Neither proposition explicitly states the strictly monotone
converse under audit. The segment proof on p.26 is the relevant mathematical
basis for an independently justified project lemma, not a quotation of a theorem.

## Binder inventory

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ | ruled (plan.md section 7, disclosed coordinate specialization) |

| s : Set E (coordinate space in the coordinate version) | source |
| hs : Convex ℝ s | source |
| f : E → ℝ | ruled (plan.md section 7, explicitly stated Fréchet project lemma) |

| g : (Fin d → ℝ) → (Fin d → ℝ) | ruled (plan.md section 7, supplied coordinate-gradient project lemma) |
| hf : HasFDerivAt f (Σ i, g(x)(i) • proj i) x for x ∈ s | ruled (plan.md section 7, disclosed stronger differentiability and representation) |
| i : Fin d in the derivative sum | typing |
| hmono : dotProduct (g(x)-g(y)) (x-y)>0 for distinct x,y ∈ s | ruled (plan.md section 7, strict project lemma) |

| x in hf | source |
| x ∈ s in hf | source |
| x in hmono | source |
| x ∈ s in hmono | source |
| y in hmono | source |
| y ∈ s in hmono | source |
| x ≠ y in hmono | ruled (plan.md section 7, strict project lemma) |
| x in StrictConvexOn | source |
| x ∈ s in StrictConvexOn | source |
| y in StrictConvexOn | source |
| y ∈ s in StrictConvexOn | source |
| x ≠ y in StrictConvexOn | source |
| a : ℝ in StrictConvexOn | source |
| b : ℝ in StrictConvexOn | source |
| 0 < a in StrictConvexOn | source |
| 0 < b in StrictConvexOn | source |
| a+b=1 in StrictConvexOn | source |

## Source and note

The `Ekeland` bibliography entry identifies the 1999 SIAM book inspected
above. The note carries `project-lemma` and explicitly says no source prints
this statement. It accurately distinguishes Propositions 5.4 and 5.5 from
the strict-monotonicity converse. Its Statement names the stronger Fréchet
hypothesis, rather than claiming all Gâteaux cases. This meets plan.md
section 7's project-lemma and disclosed-restriction ruling.

## Independent proof and definition checks

For distinct x,y in s put v=y-x and φ(t)=f(x+tv) on [0,1]. Convexity
keeps this segment in s. The explicit derivative witnesses give continuity
on the closed interval and φ'(t)=df(x+tv)(v). For t₁<t₂, strict
monotonicity applied to the two segment points gives
(t₂-t₁)(φ'(t₂)-φ'(t₁))>0. Thus φ' is strictly increasing. For
0<t<1 apply the mean value theorem separately to [0,t] and [t,1].
The resulting interior points c₁<t<c₂ give strictly ordered secant slopes,
which rearrange to φ(t)<(1-t)φ(0)+tφ(1). This proves strict convexity
without continuity of df, completeness, openness of s, or finite dimension.
For an empty or singleton s, strict convexity has its ordinary vacuous
pairwise meaning and remains true.

`StrictConvexOn` in Mathlib/Analysis/Convex/Function.lean is convexity of s
AND the strict Jensen inequality for distinct points and strictly positive
weights with sum one. The inequality is not accidentally non-strict and
there is no claim of uniform/strong convexity. `HasFDerivAt` gives the actual
Fréchet approximation by a continuous linear map, not a value of totalized
`fderiv`. No integral or risky division occurs in the target. There are no
project structures or imported project predicates in the statement, hence
no hidden fields. Definition body/carrier, representative independence,
characterization and choice checks pass for these upstream encodings:
actual real-valued functions and linear maps, not chosen representatives.

Checked production `lean/AnalysisBase/Convex/StrictMonotoneGradient.lean`
against its same-named challenge file. The named signature agrees exactly
with the note. The conclusion has no constants or existential witnesses;
intermediate mean-value points may depend on x,y,t,f, as they should.
The pointwise derivative witnesses are universally supplied data, not
conclusion-dependent assumptions. The standard wording is readable and the
target gives the whole project lemma. The support, Lp duality, and bounded-L1
subsequence traps are inapplicable; vector geometry is accounted for below.

Here E is `Fin d → ℝ`; df(x)(v)=Σ_i g(x)_i v_i follows by evaluating
the sum of continuous coordinate projections. The difference evaluates
to exactly `dotProduct (g x-g y) (x-y)`. The function-space norm is the
finite sup norm, but differentiability agrees with Euclidean differentiability
because the norms are equivalent; the dot product is explicitly stated,
not inferred from the norm. No coordinate or sign is lost.
Nonvacuity: f(x)=Σ_i x_i²/2, g(x)=x yields Σ_i(x_i-y_i)²>0 for x≠y.
For d=0 the space is a singleton and the pairwise condition and conclusion
are both intentionally vacuous. This is a usable coordinate corollary,
not a substitute claimed to cover all locally convex spaces.

Verdict: PASS
The coordinate derivative and strict monotonicity are expressed exactly,
and the labeled project lemma follows by the independent segment proof.

## Mechanical checks and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because
the built book and status editions are out of date. Its five task warnings
concern FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth,
GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters.
It also reports 423 upstream declarations without notes. None of these is a
warning for this statement; no argument-free Prop warning was printed for
its closure. The definitions inspected here hide no fixed proposition as
an assumption. No other system's comparison or seeded-test answer was read.
This is a statement audit, not a fresh compilation or kernel replay.
