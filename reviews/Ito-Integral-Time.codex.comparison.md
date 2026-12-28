# Fidelity comparison: Ito-Integral-Time

## Source premises reconstructed before reading the note or Lean

Source inspected: `literature/books/foundations/Oksendal2003.pdf`, printed
pp. 23–26, 29–35 and 44–48. The book works on a probability space
(Ω,F,P), with a real standard Brownian motion B starting at zero. Time is
nonnegative. Integrands are jointly measurable and adapted to the Brownian
filtration, or to an enlarged filtration H with respect to which B remains
Brownian (Section 3.3 discusses the martingale condition). V(S,T) requires
E∫_S^T f² ds < ∞; W_H(S,T) instead requires ∫_S^T f² ds < ∞ almost surely.
The latter integral is defined by elementary approximation in probability.
The convention following Theorem 3.2.5, p. 33, and its extension on p. 35
select continuous versions. Identities of stochastic integrals are almost
sure identities, not identities at every sample point.

Exercise 3.1, p. 37, and Example 4.1.4, pp. 45–46: for every t≥0,
∫₀ᵗ s dB_s = tB_t − ∫₀ᵗ B_s ds almost surely. The integrand s is deterministic,
adapted and square integrable on every finite interval. The exercise asks for
a direct proof from Definition 3.1.6. No restriction t>0 is necessary.

## Citation and scope check

The citation key `MR2001996` resolves to Øksendal, *Stochastic Differential
Equations*, sixth edition, in `bibliography/mfgv10_nn.bib:11622`.
The local PDF is the sixth corrected printing, with the same numbered results;
printed pages, not PDF page numbers, are used here. On rechecking pp. 9–11,
the source assumes a complete probability space and defines a stochastic
process as a family of random variables; joint measurability is not automatic
from that definition. The source also completes the Brownian filtration on
p. 25. These facts were checked in addition to the source-first record above.

Verdict: PASS

The statement is the integral identity of Example 4.1.4 and Exercise 3.1,
with the correct sign and both endpoints. The pre-Brownian generalization
and the L²-valued representation of the integral are justified below.

## Binder and bundle-field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `Ω : Type*` | typing | Sample-space carrier; no topology or finiteness imposed. |
| `mΩ : MeasurableSpace Ω` | standing | The source sigma-algebra F. |
| `B : ℝ≥0 → Ω → ℝ` | source | Real Brownian motion, started at zero. |
| `ℱ : Filtration ℝ≥0 mΩ` | standing | Increasing sub-sigma-algebras of F; the history in Sections 3.1 and 3.3. |
| `P : Measure Ω` | standing | The source probability law; normalization follows from hB, not an omitted hypothesis. |
| `hB : IsFilteredPreBrownianReal B ℱ P` | standing | Brownian laws and compatibility with the filtration; expanded below. |
| `hB.toIsPreBrownianReal` | standing | Inherited Brownian finite-dimensional laws. |
| `hB.hasLaw`, for every finite time set `I` | standing | The law of the restricted process is the centered Gaussian projective family with covariance min(s,t). |
| `hB.adapted` | standing | For every time s, B_s is measurable for ℱ_s. |
| `hB.indep_sub`, every `s,t` and `s ≤ t` | standing | Every future increment is independent of the past sigma-algebra. |
| `hBm` | standing | Joint measurability provided by the source continuous version. |
| `t : ℝ≥0` | source | Every finite nonnegative upper time, including zero. |
| Sample `ω` in the a.s. conclusion; time `s` in the integral | source | Almost every sample at the fixed t; Lebesgue integration over [0,t]. |
| `ElementaryGen.a` | source | Left endpoint of an elementary interval. |
| `ElementaryGen.b` | source | Right endpoint of an elementary interval. |
| `ElementaryGen.e` | source | Real random elementary coefficient. |
| `ElementaryGen.le_a : S ≤ a` | source | Support lies inside the interval of integration. |
| `ElementaryGen.a_le_b : a ≤ b` | source | Ordered endpoints; a=b is a harmless zero summand. |
| `ElementaryGen.b_le : b ≤ T` | source | Upper endpoint lies inside the interval. |
| `ElementaryGen.measurable_e` | source | Coefficient is measurable at the left endpoint, not at the right endpoint. |
| `ElementaryGen.bounded_e : ∃ C, ∀ ω, abs(e ω) ≤ C` | source | Bounded elementary approximation used in pp. 26–28; C may depend on the generator. |
| Internal endpoints `S,T`; approximation index `n`; coefficients `c` | typing | Representations of the elementary approximants, not extra hypotheses on the theorem integrand. |

## Source against note; note against Lean

`Challenges/AnalysisBase/Stochastic/ItoIntegralTime.lean:30` asserts
Ito(s;0,t) = tB_t − ∫₀ᵗ B_s ds almost surely. The `itoIntegral` value is
coerced from L²(P) to a representative only within an a.s. equality.
The time integrand is deterministic, so right-endpoint time weights in the
note's proof do not anticipate Brownian randomness. The ordinary integral
is Lebesgue, not a nonexistent pathwise integral with respect to B.
The requested direct proof and the source's derivation by the Itô formula
are two proofs of the same statement; using one does not weaken the target.

### Independent proof and genuine integrability

On [0,t], E∫s² ds=t³/3, and deterministic step approximations show that the
class of s lies in the elementary closure. Also E∫B_s² ds=t²/2, by hBm and
the Brownian second moment. Cauchy–Schwarz on the finite interval therefore
makes B_s pathwise integrable for almost every sample, and its time integral
belongs to L²(P). On uniform partitions with N>0, summation by parts gives
∑ t_{j+1}ΔB_j = tB_t − ∑ B_{t_j}Δt_j (the lower time endpoint is zero).
The first sum converges to Ito(s) by the isometry. The time step approximation
to B has product-L² error tending to zero, hence its time integral converges
in L²(P) by Cauchy–Schwarz. Uniqueness of the L² limit proves the target.

This verifies the disclosed generalization from continuous B to jointly
measurable pre-Brownian B under `plan.md` section 14's measure/L² setting.
No pathwise Riemann-sum convergence is assumed. The only parameters are
B,ℱ,P,t; there are no freely chosen constants or witnesses in the conclusion.

### Brownian bundle, measure, and completeness

`lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotion.lean:34` extends
Mathlib's `IsPreBrownianReal`, whose `hasLaw` field is at
`.lake/packages/mathlib/Mathlib/Probability/BrownianMotion/Basic.lean:75`.
A pushforward with the specified Gaussian probability law has total mass one.
Thus hB forces P(Ω)=1, and B₀=0 almost surely; neither a zero measure nor an
empty probability space makes these statements vacuous. Independence is of
the entire past sigma-algebra, not just of individual past values.

The general measurable space and possibly uncompleted filtration are allowed
by `plan.md` section 14's measure-theory setting. Proof sketch for this
extension: bounded adapted elementary sums use only measurability, Gaussian
second moments and independence from the past. Their isometry and limits are
statements about equivalence classes or almost-sure equalities. Completion
adds representatives of null sets without changing these sums or limits.
No chosen representative is required to be measurable for every uncompleted
ℱ_t. For a continuous Brownian motion that is a martingale for the enlarged
history in Section 3.3, its quadratic variation is t; the continuous
martingale characterization gives Brownian independent increments for that
history. Thus the filtered formulation does not require the natural
filtration or discard the continuous enlarged-filtration case.

### Integral definitions: separate semantic verdicts

Inspected `lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:64`, `:85`,
`:108`, `:114`, `:121`, `:129`, `:135`, `:141`, `:149` and `:160`.
**Bodies: PASS.** The elementary process and its integral are respectively
e·1_[a,b) and e(B_b−B_a); `elementaryEmbedding` and `elementaryIntegral`
take the same finite linear combination. `elementaryClosure` is the
product-L² closure. `itoIntegralCLM` is extension along that embedding;
`itoIntegral` applies it to the process class when the domain conditions hold.
**Carrier/type: PASS:** L²(dt⊗P) maps to L²(P), as ruled in owner decision ST2,
`docs/STOCHASTIC_PLAN.md:14`. **Representative independence: PASS:** the
isometry makes every kernel element of the embedding integrate to zero,
so the extension is well defined and unique on the closure.
**Characterization: PASS on this integrand:** bounded deterministic step
approximations to s prove the actual domain membership, not merely the
possibility of an extension. **Choice/junk values: PASS:** Gaussian moments
and bounded elementary coefficients activate `MemLp.toLp`; hB gives the
isometry required by `extendOfNorm`; s belongs to the domain. No fallback
zero branch supplies the displayed nontrivial value. The representative
chosen by the L² coercion does not affect a.s. equality.

`timeVolume` is a comap of real Lebesgue measure to ℝ≥0 restricted to [0,t].
Its endpoints have zero mass, so closed rather than half-open intervals do
not change integrals. At t=0 the measure and both sides of the conclusion
are zero; no division by t appears in the statement.

### Vacuity, readability, and known traps

Canonical Wiener space is a witness; taking t=1 makes the stochastic
integral nonzero in L², with variance 1/3. Thus this is not a zero-fallback
identity. Hypotheses and the a.s. quantifier match the prose. The finite
horizon includes its lower endpoint. No arbitrary Banach target, scalar-dual
identification, compact-support issue, derivative fallback or L¹ weak
compactness is involved.

## Mechanical checks and audit boundary

The current export was verified current with the read-only export-current
check. I ran `tools/coherence.py`'s `disguised_theorems` evaluator, used by
`mfg.py coherence`, on these notes and their current exported declaration
closures: **no warnings for this note**. All project-defined fields in the
closure were inspected; there is no argument-free Prop serving as an assumed
theorem. The evaluator was called directly to avoid regenerating records or
building. No other system's comparison was read.

The additional upstream-note advisory of `mfg.py coherence --upstream`
applies here to `MeasureTheory.Filtration`.
These upstream declarations have no dedicated vault note in this checkout.
This is a documentation-coverage advisory, not a missing mathematical
hypothesis: their meanings are examined in the binder, derivative, integral
or partition checks above. No unclosed-proved-task warning applies, since
the audited targets are only stated.

These declarations are currently challenge statements with `sorry` proofs,
and the ledger records them as **stated**. A fidelity PASS does not certify
an implemented proof or a successful challenge comparison. No audit record,
approval, Git write, source change or build was made. The completed comparison
was checked with `mfg.py audit-form`.
