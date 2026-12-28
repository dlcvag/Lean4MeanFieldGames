# Fidelity audit: Continuous-Ito-Process

## Source premises reconstructed before reading the note or Lean

Source: Øksendal, *Stochastic Differential Equations*, sixth edition,
`literature/books/foundations/Oksendal2003.pdf`, bibliography key `MR2001996`
(checked in `bibliography/mfgv10_nn.bib`). The source works on a probability
space (Ω, F, P), with nonnegative real time and real or finite-dimensional
Euclidean random variables. Section 2.2, Definition 2.2.1, pp. 12–15, specifies
Brownian finite-dimensional laws; a continuous version can be chosen.
Definition 3.1.3, p. 25, defines adaptedness relative to an increasing family
of sub-σ-algebras. The natural Brownian filtration includes null sets.
Section 3.3, pp. 34–35, permits a larger filtration H provided B remains
an H-martingale; integrands must be adapted to this same H.

Definition 4.1.1 and (4.1.3)–(4.1.5), p. 44: fix scalar Brownian B and an admissible filtration H; v belongs to W_H, u is H-adapted and has finite absolute time integral on every finite interval almost surely. X_t = X_0 + ∫_0^t u ds + ∫_0^t v dB. Section 3.3, p. 35, gives a continuous version of the stochastic integral. A continuous representative of X then satisfies the equation for all t outside one null set; continuity is a version choice, not additional square-integrability in probability. No moment bound on X_0 is part of this definition.

This source reconstruction was written before opening the note body or any
of the seven target Lean declarations.

## Source against note; note against Lean

`lean/AnalysisBase/Spec/Stochastic/ContinuousItoProcess.lean:40` extends the
base predicate by exactly the note's three fields. Its `.mk` takes a proof
of the entire base predicate, not just its equation. Source p. 33 expressly
chooses a continuous version; p. 35 gives the analogous version for W.
Decision ST4 in `docs/STOCHASTIC_PLAN.md:16` explicitly requests this extension.
The book has no separately named class: the note says so, and the decision
supplies the provenance of the new interface rather than inventing a source
definition number. ST3 covers the inherited drift measurability requirement.


## Binder and hypothesis inventory

Rows cover the definition and its listed constructor/projections; repeated
implicit parameters retain the same classification. Nested project bundles
are expanded explicitly.

| Binder or hypothesis | Classification | Meaning or justification |
|---|---|---|
| `Ω : Type*` | source | The sample space, arbitrary; its universe level is only typing. |
| `mΩ : MeasurableSpace Ω` | source | The ambient σ-algebra F. |
| `ℱ : Filtration ℝ≥0 mΩ` | source | The specified increasing history H. |
| `ℱ.seq` | source | One sub-σ-algebra for every nonnegative time. |
| `ℱ.mono'` | source | For every s ≤ t, H_s ⊆ H_t. |
| `ℱ.le'` | source | For every t, H_t ⊆ F. |
| `P : Measure Ω` | ruled (decision ST4, docs/STOCHASTIC_PLAN.md:16) | Retained parameterized predicate; theorems supply the Brownian/probability context. |
| `X : ℝ≥0 → Ω → ℝ` | ruled (decision ST4, docs/STOCHASTIC_PLAN.md:16) | Retained raw process; regularity is added in the continuous predicate. |
| `u : ℝ≥0 → Ω → ℝ` | source | Specified real drift process. |
| `v : ℝ≥0 → Ω → ℝ` | source | Specified real diffusion process. |
| `B : ℝ≥0 → Ω → ℝ` | ruled (decision ST4, docs/STOCHASTIC_PLAN.md:16) | Retained explicit integrator parameter; Brownian admissibility is external. |
| `toIsItoProcess` in `.mk` | ruled (decision ST4, docs/STOCHASTIC_PLAN.md:16) | The entire base predicate, expanded below. |
| `measurable : Measurable (Function.uncurry X)` | ruled (decision ST4, docs/STOCHASTIC_PLAN.md:16) | One of the three specifically requested regularity properties. |
| `adapted : Adapted ℱ X` | ruled (decision ST4, docs/STOCHASTIC_PLAN.md:16) | X_t is H_t-measurable at every t. |
| `ae_continuous : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)` | ruled (decision ST4, docs/STOCHASTIC_PLAN.md:16) | One full-measure set of continuous paths; t ranges over the whole half-line. |
| `mem_itoClassW` | source | For every horizon T ≥ 0, the diffusion belongs to W(0,T). |
| Expanded W: joint measurability of v | source | Condition (i) of Definition 3.1.4. |
| Expanded W: adaptedness of v | source | Condition (ii)′ b). |
| Expanded W: a.e. finite squared time integral of v | source | Condition (iii)′, at each fixed horizon. |
| Horizon binder `T : ℝ≥0` in `mem_itoClassW` | source | All finite horizons; T=0 adds no energy condition. |
| `measurable_drift` | ruled (decision ST3, docs/STOCHASTIC_PLAN.md:15) | The owner explicitly requires joint measurability of u. |
| `adapted_drift` | source | Drift measurable with respect to the same filtration at every time. |
| `ae_lintegral_drift_lt_top` | source | A single full-measure set on which every finite-horizon drift norm integral is finite. |
| Sample variable ω in the a.e. fields | source | Almost every sample point under P. |
| Time binder t in drift integrability | source | Every nonnegative time, inside the a.e. quantifier. |
| `ae_eq` | ruled (decision ST4, docs/STOCHASTIC_PLAN.md:16) | The owner retains IsItoProcess with equality a.e. separately at each time. |
| Time binder t in `ae_eq` | source | Every nonnegative real time. |
| Sample variable ω and integration variable s in `ae_eq` | source | Equality P-a.e.; integration in s over [0,t]. |
| `timeVolume` endpoint/time arguments | typing | Lebesgue measure on the indicated Icc interval in ℝ≥0. |
| `itoIntegralW` candidate limit `Y : Ω → ℝ` | source | Existential limit in probability in (3.3.1), at the fixed interval. |
| `itoIntegralW` approximants `φ : ℕ → (ElementaryGen ℱ S T →₀ ℝ)` | source | Existential sequence of finite linear combinations of elementary generators. |
| `itoIntegralW` sequence index `k : ℕ` | typing | Index of the approximating sequence. |
| `itoIntegralW` threshold `ε : ℝ` | source | Every positive error threshold in convergence in probability. |
| `itoIntegralW` threshold hypothesis `0 < ε` | source | Convergence is tested at every strictly positive threshold. |
| `itoIntegralW` energy-error convergence premise | source | The time integral of the squared approximation error tends to zero in probability. |
| `itoIntegralW` `TendstoInMeasure` premise | source | The elementary stochastic integrals converge in probability to Y. |
| `ElementaryGen.a` | source | Left endpoint of an elementary interval. |
| `ElementaryGen.b` | source | Right endpoint of that interval. |
| `ElementaryGen.e` | source | Random coefficient. |
| `ElementaryGen.le_a : S ≤ a` | source | Generator interval lies after S. |
| `ElementaryGen.a_le_b : a ≤ b` | source | Nonnegative interval length. |
| `ElementaryGen.b_le : b ≤ T` | source | Generator interval lies before T. |
| `ElementaryGen.measurable_e` | source | Coefficient is measurable at its left endpoint, not its right endpoint. |
| `ElementaryGen.bounded_e` | source | Bounded elementary functions of Lemma 3.1.5 and the approximation steps, pp. 26–28. |
| `ElementaryGen.bounded_e` witness C | source | There exists a finite real bound for this coefficient; it need not be uniform in the approximating sequence. |
| `ElementaryGen.bounded_e` variable ω | source | The bound holds for every sample point. |
| Finite-support coefficients c and generator index g | typing | Algebraic encoding of the finite elementary sum. |
| `ElementaryGen.integral` `MemLp` test | typing | A guard for forming the L² class; finite Brownian increment moments and bounded e make it true on the intended domain. |

## Definition checks

- **Body: PASS.** All inherited fields and all three added fields are present.
- **Carrier/type: PASS.** A proposition about an actual real process; continuity
  is on ℝ≥0 and hence includes right continuity at zero. No claim concerns
  negative time or differentiability of a Brownian path.
- **Representative independence: PASS in the stated sense.** No quotient
  representative is used for X. Its regularity is tested on X itself. Replacing
  X by an arbitrary fixed-time modification can destroy path continuity; the
  definition appropriately does not identify such versions automatically.
- **Characterization: PASS under ST4.** On a filtered Brownian probability
  space it is the continuous, jointly measurable adapted representative
  satisfying the base equation. These are precisely the extra properties the
  note says it collects. Almost-sure path continuity is not merely continuity
  almost surely at each separate time.
- **Arbitrary choice/junk: PASS on the source domain.** The inherited equation
  uses only the a.e. class of each selected stochastic integral; the drift is
  integrable and the W integral is defined on the admitted coefficients.

Given a continuous version I of the source stochastic integral, let
Y_t=X_0+∫_0^t u ds+I_t. On a common full-measure set Y is continuous.
The base equality at rational nonnegative times, intersected over that
countable set with continuity of X and Y, gives X=Y for every time on the
same set. This checks that the fixed-time formulation recovers the source's
continuous-version interpretation, not a spiked modification. It does not
assert that the particular separately chosen `itoIntegralW` values themselves
form one continuous representative.

Joint measurability is separate for good reason: on an uncompleted space,
a.e. path continuity by itself need not make every modification jointly
measurable. No completeness or usual-conditions premise is silently inserted.
The zero process on Wiener space witnesses all fields. The projection to the
base bundle is not an existence result; `.mk` introduces no constants or
witnesses other than the supplied fields.

## Integral, quantifier and boundary checks

The absolute drift integrability is a lower integral, with all times inside
one a.e. statement. Joint measurability gives measurable time sections.
Consequently the finite norm integral implies Bochner integrability, so the
ordinary drift integral is not its zero fallback off that null set.
For the diffusion, intersect the full-measure sets for integer horizons.
For any real t choose an integer N≥t and use monotonicity of the nonnegative
energy integral. This proves the source's simultaneous condition (4.1.4).
T=0 contributes only the already required measurability and adaptedness;
Lebesgue measure of [0,0] is zero.

The stochastic integral dependency is not opaque: in
`lean/AnalysisBase/Spec/Stochastic/ItoIntegralW.lean:62` it chooses a limit of
`elementaryIntegral` along a sequence whose squared time error vanishes in
probability, and returns zero if no pair exists. The elementary bundle is
expanded in the table; its integral uses an L²-membership guard
(`lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:121`). On the intended
filtered Brownian probability space, bounded coefficients times Gaussian
increments are L². For diffusion in W, truncation followed by the bounded
adapted elementary approximation gives an admissible sequence. Localization
at finite path energy and the elementary martingale estimate make its
integrals converge in probability; applying the same estimate to differences
makes the limit unique a.e., as in source p. 35. Thus the fallback is inactive
there. All selections give the same a.e. equality at each fixed time.
This is a mathematical source check, not a claim to have rebuilt or proved
the project's related challenges; the challenge files inspected contain
`sorry` targets and cannot themselves certify existence or uniqueness.

Without Brownian admissibility, the totalized integral need not have this
meaning or this choice independence. The note explicitly leaves that
hypothesis to theorems; decision ST4 retains this unbundled base predicate.
The pass is for that disclosed interface, not an assertion that the predicate
alone certifies a Brownian integrator or a probability measure. The raw
predicate is also meaningful under P=0, where a.e. equations impose nothing;
that is outside the source's stochastic interpretation and gives no Brownian
witness. A genuine Wiener probability space, with u=v=X=0, provides a
nonvacuous witness inside the source setting.

The finite sums, real target and nonnegative time axis are readable. No
compact support, L∞ duality, weak compactness in L¹, derivative fallback or
unsupported infinite-dimensional stochastic integration is involved. These
are definitions, not weakened substitutes for Itô's formula. Constructors
only package the listed fields: they prove no existence theorem and introduce
no new numerical constants. The approximating bound C may depend on the
generator; no uniformity absent from the source has been silently imposed.

## Mechanical checks and audit scope

The existing export's signatures were compared with the current source text.
I ran the exact `coherence.disguised_theorems` routine used by `mfg.py coherence`
on this note's exported declaration closures: no zero-argument Prop warnings.
The companion `coherence.unclosed_tasks` routine, using the existing ledger,
also reported none. This read-only route avoided `coherence`'s automatic export
rebuild and record reads. No proof build, new kernel check, audit recording or
other auditor's comparison was used. The result is a statement-fidelity audit,
not evidence that the related challenges are proved. The comparison form is
checked with `mfg.py audit-form`.

Verdict: PASS
The added bundle implements the recorded ST4 design and the source's
continuous-version conventions, with no omitted inherited integrability field.
