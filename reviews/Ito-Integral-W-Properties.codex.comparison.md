# Fidelity comparison: Ito-Integral-W-Properties

## Source premises and quantifiers (recorded before opening Lean)

Source checked directly: `literature/books/foundations/Oksendal2003.pdf`,
Øksendal, sixth edition (2003), bibliography key `MR2001996` verified in
`bibliography/mfgv10_nn.bib`. Citation-location lookup exposed excerpts of the notes;
the reconstruction below comes from the source PDF, before opening any target
Lean file or challenge and before reading the notes in full.

Standing setting: a probability space (Ω,F,P), nonnegative time, a real Brownian
motion B, and an increasing filtration contained in F. Definition 3.1.2 (p. 25)
uses the natural Brownian filtration and includes null sets. Section 3.3 (p. 34)
permits a larger filtration H provided B remains an H-martingale and the
integrand is H-adapted. This does not itself impose right continuity on H.
The scalar integral is the setting of pp. 25–26 and the extension on p. 35.
For every finite deterministic interval 0 ≤ S ≤ T, V(S,T) consists of jointly
measurable adapted real processes f with E∫_S^T f² dt < ∞ (Definition 3.1.4).
W_H(S,T) retains joint measurability and adaptedness and requires ∫_S^T f² dt
finite almost surely (Definition 3.3.2). W_H means this for every finite horizon.
Elementary functions have left-endpoint measurable coefficients on deterministic
half-open cells; the bounded elementary case appears in Lemma 3.1.5. Formula
(3.1.10) gives their integral as the sum of coefficients times Brownian increments.

Definition 3.3.2 weakens the integrability condition of Definition 3.1.4, so for
every f in V(S,T), f lies in W_H(S,T). Formula (3.3.1) defines, for every f in
W_H and every finite horizon, the integral as the probability limit along any
admissible approximating sequence. Its class depends only on f, B and the
interval. Calling this an extension includes compatibility with Definition
3.1.6 on V. These inclusion and compatibility claims are implicit consequences,
not separately numbered theorems in the source.

## Audit comparison

Verdict: PASS

The three signatures at `Challenges/AnalysisBase/Stochastic/ItoIntegralW.lean:34`,
line 45 and line 60 match the note's three statements. The source's definition
of W gives V⊆W, (3.3.1) gives convergence to the defined integral, and its
status as an extension together with Definition 3.1.6 (p. 29) gives agreement
on V. The note expressly says these are not three separately numbered source
theorems. Unlike an auxiliary estimate unrelated to the displayed definition,
these are the defining properties of the cited extension itself.

The extra generality of item 1 is explicitly stated, and the note's ambient
S≤T restriction is stronger than its Lean target, which also handles reversed
intervals by zero time measure. Items 2 and 3 retain hST. Item 2 has precisely
the time measurability and energy assumptions of the convergence and uniqueness
targets, rather than a hidden requirement that the selected limit exists.
Rows shared by several targets below apply to each occurrence; rows marked
items 1/3 or item 1 are specific to those targets.

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| `Ω : Type*` | typing | Underlying sample space; the universe level has no mathematical restriction. |
| `mΩ : MeasurableSpace Ω` | standing | The ambient sigma-algebra F of the source probability space. |
| `ℱ : Filtration ℝ≥0 mΩ` | standing | The filtration in Definitions 3.1.2–3.1.3 and Section 3.3. |
| `ℱ.seq` | standing | One sigma-algebra for each nonnegative time. |
| `ℱ.mono'` | standing | The sigma-algebras increase with time. |
| `ℱ.le'` | standing | Each time sigma-algebra is contained in the ambient one. |
| `P : Measure Ω` (item 1) | ruled (plan.md, section 14) | The inclusion is generalized to s-finite measures; Tonelli proof below. |
| `[SFinite P]` (item 1) | ruled (plan.md, section 14) | Allows the product-measure/Tonelli interchange; automatically true for the source probability. |
| `S : ℝ≥0` (item 1) | source | Lower endpoint. |
| `T : ℝ≥0` (item 1) | source | Upper endpoint; no order hypothesis in Lean, and reversed intervals have zero restricted measure. |
| `f : ℝ≥0 → Ω → ℝ` (items 1 and 3) | source | The V integrand, with the next three source conditions. |
| `hfm` (items 1 and 3) | source | Joint measurability. |
| `hfa` (items 1 and 3) | source | Adaptedness, at every time. |
| `hf : MemLp ... 2 ...` (items 1 and 3) | source | Finite product square integral; equivalent to condition (iii) for a probability measure. |
| `P : Measure Ω` | standing | Probability follows from the Brownian law field; it is not an unrestricted infinite measure in these targets. |
| `B : ℝ≥0 → Ω → ℝ` | standing | The scalar Brownian integrator, starting at zero almost surely. |
| `hB : IsFilteredPreBrownianReal B ℱ P` | ruled (plan.md, section 14) | The source Brownian setting with path continuity omitted when unused; proof sketches below use finite-dimensional laws and independence only. |
| `hB.toIsPreBrownianReal` | standing | The inherited pre-Brownian law predicate, unpacked in the next row. |
| `hB.hasLaw`, for every finite time set `I` | standing | Finite-dimensional Brownian Gaussian laws; this includes zero initial value and normalization P(Ω)=1. |
| `HasLaw.aemeasurable` | standing | Measurability modulo null sets of the finite-dimensional observations. |
| `HasLaw.map_eq` | standing | Their pushforward is the Brownian Gaussian probability law. |
| `hB.adapted`, every `t` | standing | B(t) is measurable for ℱ(t), not merely for mΩ. |
| `hB.indep_sub`, every `s`, `t`, and `s ≤ t` | standing | The increment B(t)−B(s) is independent of the past ℱ(s); this is the Brownian filtration convention. |
| `S : ℝ≥0` | source | The deterministic lower endpoint in Chapter 3. |
| `T : ℝ≥0` | source | The deterministic finite upper endpoint. |
| `hST : S ≤ T` | source | Ordered integration interval; S=T is allowed. |
| `f : ℝ≥0 → Ω → ℝ` | ruled (plan.md, section 14) | The note explicitly weakens membership in W to time measurability and an actual energy approximation; the proof sketch verifies this generality. |
| `hf`, every `ω` | ruled (plan.md, section 14) | The time section is a.e. measurable for timeVolume(S,T); source joint measurability implies this, and it suffices for energy subadditivity. |
| `φ : ℕ → (ElementaryGen ℱ S T →₀ ℝ)` | source | An arbitrary sequence of bounded elementary approximants, not a sequence selected in advance to make the conclusion true. |
| `hφ` | source | The pathwise square error tends to zero in probability. |
| `ε : ℝ` and `0 < ε` inside `hφ` | source | Every positive energy tolerance, not one chosen tolerance. |
| `n : ℕ` in the convergence filter | source | The approximating sequence tends along all indices to infinity. |
| `t : ℝ≥0` inside the energy integral | typing | Time integration variable for the restricted Lebesgue measure. |
| `ω : Ω` inside the probability event | typing | Sample variable; the event measure is the outer measure if joint measurability has been weakened. |
| `ElementaryGen.a` | source | Left endpoint of a deterministic elementary cell. |
| `ElementaryGen.b` | source | Right endpoint of that cell. |
| `ElementaryGen.e` | source | Real coefficient as a function of the sample point. |
| `ElementaryGen.le_a : S ≤ a` | source | The cell starts in the integration interval. |
| `ElementaryGen.a_le_b : a ≤ b` | source | Nonnegative cell length; an empty cell contributes zero. |
| `ElementaryGen.b_le : b ≤ T` | source | The cell ends in the integration interval. |
| `ElementaryGen.measurable_e` | source | Measurable for ℱ(a), exactly the left-endpoint condition in (3.1.9). |
| `ElementaryGen.bounded_e` | source | There exists a finite real C bounding abs(e(ω)) for every ω; bounded elementary functions of Lemma 3.1.5. |
| `C`, `ω` inside `bounded_e` | source | C may depend on the generator; ω is universally quantified, not a random bound. |
| Finite support of each coefficient function on `ElementaryGen` | typing | Encodes a finite sum; overlapping cells refine to one deterministic partition. |
| `g`, `c` in each `Finsupp.sum` | typing | Generator and real coefficient of this finite linear combination. |
| `itoClassW`: joint measurability conjunct | source | Definition 3.3.2 retains Definition 3.1.4(i). |
| `itoClassW`: adaptedness conjunct, every `t` | source | Definition 3.3.2 retains the adaptedness requirement (ii)'. |
| `itoClassW`: a.e. finite nonnegative energy conjunct | source | Condition (iii)': the lower integral of f² is finite for P-almost every ω. |
| `X` in the defining existential for `itoIntegralW` | source | A probability limit; no moment assumption is inserted. |
| `φ` in that existential | source | An elementary approximating sequence, with the same energy condition as the theorem. |
| Energy approximation conjunct in that existential | source | Every positive real threshold has event probability tending to zero. |
| `TendstoInMeasure` conjunct in that existential | source | The elementary integrals converge to X in probability. |
| `h.choose` / zero branch in `itoIntegralW` | typing | Totalizes a chosen representative; substantive existence and uniqueness are justified below, not assumed as extra hypotheses. |
| `itoClass.carrier`, arbitrary `F : Lp ℝ 2 (timeVolume.prod P)` | source | Membership requires existence of a jointly measurable adapted representative, with L² integrability supplied by the carrier type. |
| Representative `f` and `Measurable (Function.uncurry f)` | source | Definition 3.1.4(i), globally in time and sample point. |
| `Adapted ℱ f`, every time `t` | source | Definition 3.1.4(ii), measurability for ℱ(t). |
| `F =ᵐ[timeVolume.prod P] Function.uncurry f` | typing | Connects the representative to its L² equivalence class. |
| `itoClass.zero_mem'` | typing | A proved submodule field: the zero process is jointly measurable and adapted. |
| `itoClass.add_mem'` | typing | A proved submodule field: sums of admissible representatives remain admissible. |
| `itoClass.smul_mem'` | typing | A proved submodule field: multiplication by a real constant preserves the two measurability properties. |
| `elementaryEmbedding.toFun`, `.map_add'`, `.map_smul'` | typing | The function and proved linear-map fields of finite linear combination; no extra analytic hypothesis. |
| `elementaryClosure` submodule fields | typing | Inherited from the range and its topological closure; not additional assumptions. |
| `itoIntegral` outer `MemLp` test | typing | Totalization branch, discharged by item 3’s hf. |
| `itoIntegral` inner closure-membership test | typing | Discharged by density of bounded elementary processes for the probability P. |
| `itoIntegralCLM` continuous-linear-map fields | typing | Provided by the norm-controlled extension constructor; its validity as the integral follows from the isometry. |

## Independent proof sketches and dependence

1. Measurable f² is nonnegative. For s-finite P, Tonelli identifies the
product square integral with the integral of the pathwise square energy.
MemLp at exponent 2 makes it finite, so the pathwise energy is finite P-a.e.
Joint measurability and adaptedness are already supplied. No probability
normalization is needed for this implication, which verifies the stated
section-14 generalization. If S>T or S=T, the time measure vanishes and the
same implication holds.

2. The convergence proof produces a measurable probability limit along the
given φ. Therefore the existential test defining `itoIntegralW` succeeds.
Whatever other sequence and limit `h.choose` selects, the uniqueness proof
identifies that limit with the first one a.e. Convergence in probability is
unchanged by an a.e. change of the limit. The integral's a.e. class can depend
on f, B, ℱ, P, S, T but not on φ or on the choice operation.

3. For probability P, jointly measurable adapted L² processes are approximated
in product L² by bounded elementary processes: truncate, use backward time
averages to retain adaptedness while obtaining time regularity, and then
sample at left endpoints on finer partitions. The time-boundary error tends
to zero. This also proves membership in `elementaryClosure`, so the second
zero branch of `itoIntegral` is excluded. The elementary isometry makes the
norm-controlled extension genuine. Its approximating integrals converge in
L²(P), hence in probability, to `itoIntegral`. Markov's inequality sends the
product L² approximation to the energy-in-probability premise of item 2.
Uniqueness of probability limits gives exactly the a.e. equality in item 3.
No strengthening to pointwise equality or global moments on W is made.

All premises have nonzero examples: on Wiener space use a constant integrand
on a nondegenerate interval. The zero integrand covers every interval endpoint.
The inclusion alone also admits zero processes on arbitrary s-finite measure
spaces. The result states the extension's universal property and compatibility,
not merely existence of a conveniently chosen limit. There is no unproved
integral property bundled as a premise.

## Definitions, representatives and junk values

`IsFilteredPreBrownianReal` is inspected at
`lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotion.lean:34`, including
its inherited Mathlib law field. Body: PASS, Brownian finite-dimensional laws,
adaptedness and independence from the past. Carrier: PASS, a predicate of B, ℱ
and P, not a nullary proposition. Representative independence: PASS for the
law and independence parts under a.e. modifications; adaptedness is deliberately
an actual measurability property and arbitrary modifications need not retain it.
Characterization: PASS for a filtered pre-Brownian motion; path continuity is
not hidden in this predicate. Choice: PASS, no chosen process or junk branch.
The source's larger-filtration martingale formulation is consistent with the
Brownian formulation: a continuous Brownian process that remains a martingale
has quadratic variation t and hence Brownian increments relative to that
filtration. For the natural Brownian filtration independence is immediate.

`timeVolume`, at `lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:64`, is
Lebesgue measure pulled back to nonnegative time and restricted to Icc(S,T).
Body: PASS. Carrier: PASS, a measure on the actual time axis. Representative
independence: PASS, no quotient choice. Characterization: PASS, endpoints are
Lebesgue-null, so Icc versus Ico does not change the energies. Choice: PASS,
there is no arbitrary fallback; S=T has genuinely zero measure.

The `ElementaryGen` structure and definitions at
`lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:85` through line 137 were
unfolded. Body: PASS, a bounded adapted half-open step process and the finite
sum of its coefficients times increments. Carrier: PASS, formal finite sums
are input and L²(P) classes are output. Representative independence: PASS in
the Brownian probability setting; refine overlapping cells to a common
partition and use the elementary isometry to see that identical time×sample
classes give identical integral classes. Characterization: PASS for bounded
elementary processes. Boundedness is the construction core of Lemma 3.1.5;
truncation gives the same closure and supplies approximations of every W
integrand. Choice: PASS on this domain. Bounded coefficients multiplied by
Gaussian increments are in L²(P), so `ElementaryGen.integral` cannot use its
zero fallback. Likewise bounded step functions on a finite interval with
probability P are in product L², so `toLp` uses its genuine branch. Chosen
representatives of L² outputs are used only in probability or a.e. statements.

The energy is a lower integral of `ENNReal.ofReal` of a square, so infinity
remains infinity. Time measurability makes the usual nonnegative integral
inequalities valid. No Bochner-integral zero convention or differentiation
operator is involved. `TendstoInMeasure` uses every positive distance threshold
and does not itself assume measurability of its limit; this is harmless for
the a.e. assertions and is why measurable limits are explicitly obtained in
the existence theorem. With only section measurability of f, the event measures
can be outer measures, which still satisfy the inclusions and finite-union
bounds in the argument.

The W definitions were read directly at
`lean/AnalysisBase/Spec/Stochastic/ItoIntegralW.lean:52` and line 62.
For `itoClassW`, body: PASS, joint measurability, adaptedness, and a.e. finite
nonnegative square energy. Carrier: PASS, actual processes rather than L²
classes. Representative independence: PASS as a process-class definition;
no quotient claim is made, and arbitrary nonmeasurable modifications are not
silently treated as members. Characterization: PASS, exactly Definition 3.3.2
for a fixed Brownian filtration. Choice: PASS, none.

For `itoIntegralW`, body: PASS on the stated domain, a probability limit along
an elementary energy approximation. Carrier: PASS, an Ω→ℝ function, with only
its a.e. class intrinsic. Representative independence: PASS under the stated
time-measurability hypothesis by the uniqueness argument below; neither a
particular sequence nor a particular L² representative changes its a.e. class.
Characterization: PASS on W, since truncation, delayed time regularization
and adapted step sampling supply elementary approximations, and the step
estimate gives their limit. Choice: PASS only at the a.e. level asserted here.
`Classical.choose` can choose a nonmeasurable representative on a noncomplete
space, but it is a.e. equal to a measurable limit. The statements do not
claim the chosen function is measurable at every point or continuous as a
process. The zero fallback is excluded whenever an approximating sequence
and its limit exist; for W these exist by the preceding argument. Outside
that domain the definition is a totalized function, not an asserted integral.

For `itoClass`, body and carrier: PASS, the subspace of L² classes admitting
jointly measurable adapted representatives. Representative independence: PASS,
existence of such a representative survives changing the displayed L²
representative on a product-null set. Characterization: PASS for V modulo
product-a.e. equality in the probability setting used in item 3. Choice: PASS,
no arbitrary representative is imposed by membership. `itoIntegralCLM` and
`itoIntegral` have body/carrier/representative/characterization/choice PASS
on this domain by the isometry and density argument above; outside it their
explicit zero branches have no asserted source meaning.


## Mechanical checks and scope

I confirmed that the compiled export was current before running
`python3 tools/mfg.py coherence`, without `--write`. It printed no warning
for this note or its statement closure, including no nullary Prop warning.
Its two failures concerned the stale built book and status editions. It also
reported the project-wide backlog of 430 upstream declarations without notes;
that aggregate message does not establish a defect in this statement. The
actual project definitions inspected here have parameters and do not assume
a fixed unproved theorem under a nullary Prop name.

All audited targets are currently challenge declarations, with `sorry` target
proofs; a search of production Lean found no implementations under these
names. This is a fidelity audit, not a claim that proofs, challenge comparisons
or kernel checks have completed. I did not compile or record an audit, read
another comparison, change a note, or write any git record. The PDF passages
were extracted and the relevant definition/local-martingale pages visually
checked. No use was made of the seeded-test fixtures. The compact support,
L∞ duality, vector-target and L¹ weak-compactness traps do not occur: the
arguments use real-valued L² estimates or convergence in probability, not
weak compactness of L¹-bounded families.

Form validation: `mfg.py audit-form` was run on this comparison together with
the other five requested comparisons; the final run accepted all six forms.
