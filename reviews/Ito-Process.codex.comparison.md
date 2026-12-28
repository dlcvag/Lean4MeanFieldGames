# Fidelity audit: Ito-Process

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

Definition 4.1.1 and (4.1.3)–(4.1.5), p. 44: fix scalar Brownian B and an admissible filtration H; real u is H-adapted with ∫_0^t |u| ds finite for all t almost surely; v belongs to W_H and has ∫_0^t v² ds finite for all t almost surely. The real process X satisfies X_t = X_0 + ∫_0^t u ds + ∫_0^t v dB. For a version-level formulation the equation is almost sure at each fixed time; for continuous representatives it is simultaneous. No L² expectation assumption is imposed on v or X_0.

This source reconstruction was written before opening the note body or any
of the seven target Lean declarations.

## Source against note; note against Lean

The note's four clauses agree with all five structure fields and the constructor
at `lean/AnalysisBase/Spec/Stochastic/ItoProcess.lean:53`. Its extra joint
measurability and weaker version-level reading are not inferred permissions:
`docs/STOCHASTIC_PLAN.md:15` (ST3) requires the former, and
`docs/STOCHASTIC_PLAN.md:16` (ST4) explicitly keeps this definition and puts
X's regularity in a separate structure. `docs/SPEC_CHANGES.md:1389` alone
would not be an approval; the later recorded owner decisions are decisive.
The source's Brownian/probability setting is disclosed as external to the
parameterized equation predicate, as are the absence of regularity of X_0
and the separate fixed-time a.e. equalities.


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

- **Body: PASS.** Diffusion energy, drift integrability and the integrated
  equation have the correct signs, time intervals and coefficients.
- **Carrier/type: PASS under ST3–ST4.** A proposition on raw processes is the
  ruled interface. It does not assert that X is measurable or adapted.
- **Representative independence: PASS on the source domain.** For fixed
  jointly measurable adapted coefficients, changing the selected stochastic
  integral by a fixed-time a.e. equal version does not change `ae_eq`.
  The predicate is not a quotient of arbitrary nonmeasurable coefficient
  representatives, nor is such a quotient claimed.
- **Characterization: PASS for the ruled version-level definition.** It
  records exactly the displayed integral relation and integrability clauses.
  It is intentionally weaker than the source's convention of selecting a
  continuous process, and ST4 requires that distinction to remain explicit.
- **Arbitrary choice/junk: PASS on the admissible Brownian domain.** See the
  dependency and integrability argument below. No unconditional stochastic
  characterization for arbitrary B or P is inferred.

For precision, fixed-time equality is genuinely weaker than indistinguishability:
on a product of Wiener space and a uniform U∈(1,2), the process
X_t=1_{t=U} equals zero a.s. for each fixed t, starts at zero and satisfies the
zero-coefficient base predicate, but every path has a spike. This is the
ruled distinction, not a proof of path continuity; the separate continuous
predicate excludes it. A constant nonmeasurable X_0 is likewise not excluded
by the base relation, exactly as the Fidelity paragraph warns.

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
The statement matches the source's integral and integrability conditions with
the explicitly recorded ST3–ST4 changes. Its pass does not promote fixed-time
a.e. equality into a simultaneous pathwise equation.
