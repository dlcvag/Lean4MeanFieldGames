# Fidelity comparison: Absolute-Continuity-Epsilon-Delta

Auditor: codex. Date: 2026-11-24.

## Source premises recorded before opening Lean or challenge

Visually checked `literature/books/foundations/Friedman1982.pdf`, printed pp. 67–69 (PDF pp. 37–38; sideways paired-page scan), especially Definition 2.12.1, Lemma 2.12.1 and Theorem 2.12.2. The standing carrier is a set X with sigma-algebra A; mu and nu are signed measures on A. The source's convention for nu << mu is: for every measurable E, |mu|(E)=0 implies nu(E)=0; Lemma 2.12.1 makes this equivalent to |nu| << |mu|. Assume for EVERY measurable E that |mu|(E)<infinity implies |nu|(E)<infinity. There is no hypothesis of sigma-finiteness or finite total mass in Theorem 2.12.2. Then for EVERY epsilon>0 there exists delta>0 such that for EVERY measurable E, |mu|(E)<delta implies |nu|(E)<epsilon. Delta may depend on both measures and epsilon, but must be uniform in E. Nonnegative measures are a special case. Applying the nonnegative result to the two total variations gives the signed result, including possibly infinite total variations when finite-on-finite holds.

## Verdict

Verdict: PASS

Both declarations preserve the source's quantitative assertion and its uniformity in the measurable set. The general nonnegative-measure version retains finite-on-finite, and the finite signed-measure version explicitly discloses its specialization. The latter uses total-variation null sets, avoiding the stronger and incorrect-for-this-source cancellation-sensitive notion of absolute continuity between vector measures.

## Binder and hypothesis inventory: measure theorem

There is no project-defined structure or bundle in either statement. Measure, SignedMeasure, totalVariation, AbsolutelyContinuous, and measurable sets are upstream objects. Logical binders inside the absolute-continuity condition and the conclusion are expanded below.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level | typing | No mathematical restriction. |
| `α : Type*` | source | Arbitrary set X. |
| `[MeasurableSpace α]` | source | The source sigma-algebra A. |
| `μ : Measure α` | source | A general nonnegative measure, equivalently the measure serving as the source's first total variation. |
| `ν : Measure α` | source | A general nonnegative measure, equivalently the second total variation. |
| `hfin : ∀ E, MeasurableSet E → μ E < ∞ → ν E < ∞` | source | Exact finite-on-finite premise of Theorem 2.12.2. |
| `E : Set α` in hfin | source | Every measurable set, not just one chosen set. |
| `MeasurableSet E` in hfin | source | Source quantifies over its sigma-algebra. |
| `μ E < ∞` in hfin | source | Antecedent of the finiteness requirement. |
| `hac : ν ≪ μ` | source | Null-set absolute continuity. |
| Set binder `E : Set α` inside hac | source | Every μ-null set is tested; measurable-set and outer-measure formulations are equivalent. |
| Antecedent `μ E = 0` inside hac | source | The source nullness hypothesis. |
| `ε : ℝ` | source | Arbitrary real tolerance. |
| `hε : 0 < ε` | source | Strict positive tolerance. |
| Existential `δ : ℝ` | source | Positive real threshold selected after ε. |
| `0 < δ` | source | Required positivity, so ofReal does not truncate it. |
| Universal `E : Set α` in conclusion | source | Every test set, after δ has been selected. |
| `MeasurableSet E` in conclusion | source | Source's admissible test sets. |
| `μ E < ENNReal.ofReal δ` | source | Source's strict smallness hypothesis. |

## Binder and hypothesis inventory: signed-measure theorem

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level | typing | No mathematical restriction. |
| `α : Type*` | source | Carrier X. |
| `[MeasurableSpace α]` | source | Sigma-algebra A. |
| `μ : SignedMeasure α` | ruled | Finite real signed measures: explicitly disclosed restriction, under the owner's decision in plan.md section 7, 22 November 2026. |
| `ν : SignedMeasure α` | ruled | Same disclosed finite-signed-measure restriction and same plan.md section 7 decision. |
| `hac : ∀ E, MeasurableSet E → μ.totalVariation E = 0 → ν E = 0` | source | Exactly Definition 2.12.1. |
| `E : Set α` in hac | source | Every measurable set. |
| `MeasurableSet E` in hac | source | Source's sigma-algebra membership. |
| `μ.totalVariation E = 0` in hac | source | Nullness for total variation, not signed cancellation. |
| `ε : ℝ` | source | Arbitrary tolerance. |
| `hε : 0 < ε` | source | Positive tolerance. |
| Existential `δ : ℝ` | source | Uniform threshold. |
| `0 < δ` | source | Positive threshold. |
| Universal `E : Set α` in conclusion | source | All test sets, independent of the choice of δ. |
| `MeasurableSet E` in conclusion | source | Admissible test set. |
| `μ.totalVariation E < ENNReal.ofReal δ` | source | Smallness of total variation, as in Theorem 2.12.2. |

## Source against note; note against Lean

The cited theorem is present at the stated printed p. 68; Definition 2.12.1 is on p. 67. I additionally checked the signed-measure convention on printed p. 25 (PDF p. 16): extended real values, at most one infinity sign, with countable additivity. The local PDF therefore supports the note's explanation that Friedman's total variations need not be finite. The front matter's `sources: []` does not name a canonical key, but the body gives a precise verified printed source; this is not an unsourced project lemma.

Part (1) states the nonnegative measure form, which can be applied to the total variations of any source signed measures, so it preserves the full possibly-infinite quantitative strength without introducing an extended-signed-measure implementation. Part (2) plainly names finite signed measures in its Statement and explains the limitation in Fidelity. There is no hidden assumption of sigma-finiteness or globally finite μ or ν in part (1). The source's finite-on-finite condition is not silently replaced by finite total measure.

Compared production `lean/AnalysisBase/Lp/MeasureComplements.lean:503` and `:562` with challenge `Challenges/AnalysisBase/Lp/MeasureComplements.lean:80` and `:90`. Every binder, premise and conclusion agrees. Both the natural-language inequalities and Lean use strict inequalities. Positive real ε,δ embed faithfully under ENNReal.ofReal. Lean's measure absolute continuity on all sets is equivalent to the measurable-set criterion: a null arbitrary set has a measurable null superset; monotonicity then gives nullness for ν. This is a representation of the same condition, not an extra premise.

The signed hypothesis must not be replaced by `ν ≪ᵥ μ`. On {a,b}, take μ({a})=1, μ({b})=-1, ν({a})=1, ν({b})=0. Nullness for |μ| is ordinary empty-set nullness, so Friedman's condition holds; but μ({a,b})=0 and ν({a,b})=1, so vector-measure absolute continuity fails. The actual theorem uses the correct weaker source condition. This example confirms why the definition matters; it is not a counterexample to the audited statement.

## Independent proof and witness dependence

If uniformity fails at ε>0, choose measurable E_n with μ(E_n)<2^(-n) and ν(E_n)>=ε. Let F_k be the union of E_n for n>=k. Subadditivity gives μ(F_k) tending to zero; hence μ(intersection F_k)=0. Absolute continuity makes ν(intersection F_k)=0. The union F_0 has finite μ-measure, and finite-on-finite gives finite ν(F_0). Continuity of ν from above now makes ν(F_k) tend to zero, contradicting ν(F_k)>=ε. This proves (1) on an arbitrary measure space. For (2), the hypothesis implies |ν| << |μ|: partition a |μ|-null measurable set into its ν-positive and ν-negative parts, each still |μ|-null, so both Jordan contributions vanish. Apply (1); finite-on-finite is automatic for the finite measure |ν|. The production proof follows the equivalent Borel–Cantelli/reverse-Fatou route and explicitly establishes finite ν-mass of the union first.

δ may depend on μ,ν,ε and their fixed underlying space; it cannot depend on E. Both Lean existentials occur before the universal test-set binder. No unadvertised constant or canonical choice is asserted. The easy reverse implication justifying the word “characterization” follows by setting μ(E)=0 and letting ε decrease to zero; the displayed theorem itself is correctly only the stated forward implication.

## Definitions, vacuity and known traps

Bodies and carriers: nonnegative measures are countably additive ENNReal-valued measures, while SignedMeasure is finite real-valued and its total variation is nonnegative. The note explicitly distinguishes these carriers. Representative independence is inapplicable: these are measures, not equivalence classes of functions. Characterization agrees with the source's total-variation null-set convention. No arbitrary chosen density, zero derivative or nonintegrable Bochner integral occurs in the statement. Measures are compared in ENNReal without conversion of infinity to a real zero.

Nonvacuity: μ=ν=Lebesgue measure on R satisfies the general theorem, even though both total masses are infinite; take δ=ε. Zero measures and a Dirac measure also satisfy it. The signed two-point example above gives a nontrivial admissible signed pair. The finite-on-finite condition is mathematically necessary: with μ Lebesgue measure on (0,1) and dν=dx/x, ν<<μ but every interval (0,t) has infinite ν-measure and arbitrarily small μ-measure. That excluded case cannot slip through the theorem. No compact-support, L-infinity duality, vector-valued duality or weak-L1-subsequence trap is involved.

## Mechanical checks and limits

`python3 -B tools/mfg.py coherence` completed with 986 notes and two global failures, stale built book and status editions. Its task warnings concern only GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, and it reports 388 upstream declarations without notes in aggregate. There is no warning for either audited declaration and no nullary Prop warning. This report does not claim global coherence passes. Existing compiled exports were used; no new build, git write, or audit/approve/review operation was performed.
