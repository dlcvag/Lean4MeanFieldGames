# Fidelity comparison: Ito-Integral-W-Uniqueness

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

The sentence before (3.3.1), p. 35, quantifies over every admissible approximation
of the same f in W_H. If two elementary sequences approximate f in pathwise
square energy in probability, their integral limits agree almost surely. The
common almost-sure class depends only on f, B and the interval, not on either
sequence. Equality is not asserted pointwise on exceptional outcomes.

## Audit comparison

Verdict: PASS

`Challenges/AnalysisBase/Stochastic/ItoIntegralWUnique.lean:41` is the
sequence-independence assertion before (3.3.1). Source, note and challenge agree
on the shared f, two independently quantified approximating sequences, two
arbitrary probability limits and a.e. equality. As in the convergence note,
the Fidelity section explicitly identifies the weaker a.e. time-measurability
hypothesis. The conclusion does not hide a preferred sequence or require
pointwise equality on null sets.

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| `Ω : Type*` | typing | Underlying sample space; the universe level has no mathematical restriction. |
| `mΩ : MeasurableSpace Ω` | standing | The ambient sigma-algebra F of the source probability space. |
| `ℱ : Filtration ℝ≥0 mΩ` | standing | The filtration in Definitions 3.1.2–3.1.3 and Section 3.3. |
| `ℱ.seq` | standing | One sigma-algebra for each nonnegative time. |
| `ℱ.mono'` | standing | The sigma-algebras increase with time. |
| `ℱ.le'` | standing | Each time sigma-algebra is contained in the ambient one. |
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
| `ψ : ℕ → (ElementaryGen ℱ S T →₀ ℝ)` | source | A second arbitrary elementary approximation of the same f. |
| `hψ`, every `ε : ℝ`, `0 < ε` | source | Its square energy error tends to zero in probability. |
| `X : Ω → ℝ` | source | Any probability limit along φ. |
| `Y : Ω → ℝ` | source | Any probability limit along ψ. |
| `hX` | source | Integral convergence along φ to X; no integrability of X is inserted. |
| `hY` | source | Integral convergence along ψ to Y; no integrability of Y is inserted. |
| `X =ᵐ[P] Y` | source | Equality outside a P-null set, not pointwise uniqueness of chosen representatives. |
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

## Independent proof sketch and quantifier check

Time-section measurability gives
∫(φ_n−ψ_n)² ≤ 2∫(φ_n−f)²+2∫(ψ_n−f)². The same step estimate as in the
convergence argument implies I(φ_n)−I(ψ_n)→0 in probability. For any η>0,
the event abs(X−Y)≥3η lies in the union of the three deviation events for
X−I(φ_n), I(φ_n)−I(ψ_n), and I(ψ_n)−Y. Their probabilities tend to zero.
A countable union over positive rational η gives X=Y almost surely. Outer
measure subadditivity suffices even if X or Y is only a.e. measurable. This
proves the section-14 generalization to any time-section-measurable f admitting
the specified approximations. It does not infer a joint representative from
section measurability.

There is no existential constant. X and Y can be chosen by unrelated choices,
but their a.e. classes depend only on f, B, ℱ, P and the interval. Nonvacuity:
use canonical Brownian motion, f=1 on [0,1], and two elementary presentations
of that same process (one cell or a refinement); both integral limits are
B₁−B₀. The zero process and S=T also work. The premise hf is material: without
it, lower integrals of complementary nonmeasurable indicators can both vanish.
The actual challenge retains hf and therefore does not have that defect.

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
