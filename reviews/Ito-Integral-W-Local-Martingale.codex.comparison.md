# Fidelity comparison: Ito-Integral-W-Local-Martingale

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

After (3.3.1), p. 35, for every f in W_H there exists a version of its integral
whose paths are continuous in t. The integral process is a local martingale,
not necessarily a martingale. Exercise 7.12 (pp. 135–136) requires adaptedness
and existence of an increasing sequence of stopping times τ_k tending to infinity
almost surely, with each stopped process Z(t∧τ_k) a martingale. The same version
works for every t; the exceptional set for its modification equality can depend
on t, whereas path continuity is a process-level assertion. Localization may
depend on f, B and the filtration. No global deterministic bound on f or its
quadratic energy is required.

## Audit comparison

Verdict: PASS

The three targets at
`Challenges/AnalysisBase/Stochastic/ItoIntegralWLocalMartingale.lean:48`,
line 62 and line 77 cover the continuous modification and the local-martingale
assertion on p. 35. In particular target 2 states adaptedness and actual stopped
martingales, exactly as Exercise 7.12 defines them. Target 3 is an additional
Mathlib-compatible formulation; it does not replace the stronger source claim.
The null-set convention is explicit, and no right-continuity of the filtration
or progressive measurability of f is smuggled into the assumptions.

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
| `hBc`, a.e. `ω` | standing | Brownian paths are continuous a.s.; restored explicitly for the process-level theorem. |
| `f : ℝ≥0 → Ω → ℝ` | source | A process of W_H on every finite horizon. |
| `hf`, every `T : ℝ≥0` | source | Membership in W(0,T); adding T=0 to T>0 makes no extra demand. |
| `itoClassW`: joint measurability conjunct | source | Definition 3.3.2 retains Definition 3.1.4(i). |
| `itoClassW`: adaptedness conjunct, every `t` | source | Definition 3.3.2 retains the adaptedness requirement (ii)'. |
| `itoClassW`: a.e. finite nonnegative energy conjunct | source | Condition (iii)': the lower integral of f² is finite for P-almost every ω. |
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
| `X` in the defining existential for `itoIntegralW` | source | A probability limit; no moment assumption is inserted. |
| `φ` in that existential | source | An elementary approximating sequence, with the same energy condition as the theorem. |
| Energy approximation conjunct in that existential | source | Every positive real threshold has event probability tending to zero. |
| `TendstoInMeasure` conjunct in that existential | source | The elementary integrals converge to X in probability. |
| `h.choose` / zero branch in `itoIntegralW` | typing | Totalizes a chosen representative; substantive existence and uniqueness are justified below, not assumed as extra hypotheses. |
| Existential `M` in target 1 | source | A single version for the whole half-line, not separately selected versions for each time. |
| Conclusion `∀ t, Measurable (M t)` | source | Each coordinate of the version is a random variable. |
| Conclusion `∀ ω, Continuous (M · ω)` | source | Continuous version, made continuous also on an exceptional set by setting its paths to zero. |
| Conclusion `∀ t, M t =ᵐ[P] itoIntegralW ...` | source | Modification equality at each fixed time; not an exchange of the a.e. and time quantifiers. |
| `hnull` (targets 2 and 3) | standing | Definition 3.1.2 null-set convention, required only for ambient-measurable null sets. |
| `s`, `MeasurableSet s`, `P s = 0` inside hnull | standing | Every ambient measurable null event must lie in ℱ(0). |
| `M : ℝ≥0 → Ω → ℝ` (targets 2 and 3) | source | Every measurable continuous version, as given by target 1. |
| `hMm`, every `t` | source | The chosen version has ambient measurable coordinates. |
| `hMc`, every `ω` | source | Every path of the chosen version is continuous. |
| `hM`, every `t` | source | M is a version of the W integral at each fixed time. |
| Conclusion `Adapted ℱ M` | source | Adaptedness in Exercise 7.12; it is proved rather than assumed of M. |
| Conclusion witness `τ : ℕ → Ω → WithTop ℝ≥0` | source | A sequence of stopping times, with infinity allowed. |
| `∀ k, IsStoppingTime ℱ (τ k)` | source | For every k and finite t, the event τ_k≤t is in ℱ(t). |
| `∀ ω, Monotone (τ · ω)` | source | A globally nondecreasing localizing sequence; bad null paths can also use monotone hitting times. |
| `∀ᵐ ω, Tendsto (τ · ω) atTop (𝓝 ⊤)` | source | Localization exhausts the whole time axis almost surely. |
| `∀ k, Martingale (stoppedProcess M (τ k)) ℱ P` | source | Exactly the stopped-martingale assertion of Exercise 7.12. |
| `Locally`: witness τ and inherited `.isStoppingTime` | source | Mathlib’s alternative formulation also requires actual stopping times. |
| `Locally`: inherited `.tendsto_top` | source | Almost sure divergence of the localizing sequence. |
| `Locally`: `.mono` | source | Almost sure monotonicity, implied by the stronger global monotonicity above. |
| `Locally`: every n has the martingale property after indicator stopping | typing | Mathlib’s representation convention, derived from target 2 and M₀=0 a.s.; not substituted for the source target. |

## Independent proof sketch, witnesses and quantifier order

On each finite horizon approximate f in energy by bounded adapted elementary
processes. The stopped-energy maximal estimate makes their integral processes
Cauchy uniformly in time in probability. A sufficiently fast subsequence
converges uniformly a.s. on each compact interval. The elementary integral
paths are continuous wherever the Brownian paths are continuous. Patch the
limits on integer horizons using equality at countably many rational times
and continuity; set the process to zero on the measurable null exceptional
set. This gives one process M on the half-line with all paths continuous and
all coordinates measurable. It is a modification at each time of the chosen
W-integral. This does not claim that `itoIntegralW` itself has continuous
paths, nor does it exchange `∀ t, a.e. ω` for `a.e. ω, ∀ t` without continuity.

When hnull holds, any measurable version M of this process is adapted: at each
time it agrees a.e. with a limit of ℱ(t)-measurable elementary integrals, and
the ambient measurable failure set is in ℱ(0)⊆ℱ(t). Continuous versions are
indistinguishable by rational-time agreement. Put
τ_k=inf{t≥0: abs(M_t)≥k+1}, with empty hitting set giving infinity. On continuous
paths this is a stopping time without right-continuity of ℱ: the event τ_k≤t
is detected by the supremum on the compact interval [0,t], using a countable
dense set and the endpoint t. These times increase everywhere and tend to
infinity on every continuous path. M₀=0 a.s.; outside this null exceptional
set the stopped process is bounded by k+1.

To prove the martingale property, take the approximating continuous martingales
I_n on the horizon under consideration. Stop I_n both at τ_k and at its own
first hit of level k+2. The second stop is necessary: τ_k alone bounds M,
not I_n. Optional sampling, obtained by rounding finite stopping times up to
dyadic grids and using continuity, gives martingales bounded a.s. by k+2.
Uniform convergence of I_n to M makes the second stop inactive before τ_k
on each fixed horizon for all sufficiently large n. Dominated convergence
of integrals over every event in ℱ(s) gives the martingale property of
M stopped at τ_k. Modifications on measurable null sets are allowed by
hnull. Finally τ_k=0 can occur only where abs(M₀)≥k+1, a null set. The
indicator in Mathlib’s `Locally` therefore changes each stopped process only
on a null set. This proves target 3 from target 2.

M may depend on f, B, ℱ and P, and the stopping sequence may also depend on
the chosen continuous version M. A single sequence works for every time;
there is no horizon-dependent sequence hidden inside the martingale claim.
No uniform bound depending only on dimension or on a deterministic energy
budget is promised. Canonical Wiener space with its augmented filtration
and f=0 gives M=0 and τ_k=∞. The integrand f=1 gives the nontrivial Brownian
version and the usual increasing level-hitting times, so the hypotheses are
not empty.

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

`stoppedProcess` uses `(min t τ).untopA`. Its body: PASS; carrier: PASS;
representative behavior: PASS for indistinguishable continuous processes;
characterization: PASS as t↦M(t∧τ). Its apparent choice at infinity is inactive,
since min(t,τ)≤t<∞. Mathlib’s `Martingale` has body/carrier/characterization
PASS here: although integrability is not a separate field, setting the two
times equal identifies each coordinate a.e. with its integrable conditional
expectation (`Martingale.integrable` in the pinned Mathlib). Thus the
conditional-expectation zero convention cannot manufacture nonintegrable
martingales. Its measurability remains an actual requirement. `Locally` has
body/type/representative/characterization/choice PASS for the additional
formulation specifically described in the note, with all three localizing
sequence fields unpacked above.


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
