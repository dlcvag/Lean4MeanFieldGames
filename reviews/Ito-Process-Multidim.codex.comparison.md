# Fidelity audit: Ito-Process-Multidim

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

Section 4.2, pp. 48–49, (4.2.1)–(4.2.3): fix an m-dimensional Brownian motion B, a common admissible filtration H, n drift processes u_i and n×m diffusion processes v_ij. For every i and j, u_i and v_ij satisfy the scalar conditions of Definition 4.1.1. For each coordinate i and time t, X_i(t) = X_i(0) + ∫_0^t u_i ds + Σ_j ∫_0^t v_ij dB_j. Joint coordinate Brownian laws, not merely separate Gaussian marginals, are required. No expectation of the squared diffusion energy need be finite.

This source reconstruction was written before opening the note body or any
of the seven target Lean declarations.

## Source against note; note against Lean

The matrix integral relation in source (4.2.1)–(4.2.3), pp. 48–49, is
transcribed coordinate by coordinate at
`lean/AnalysisBase/Spec/Stochastic/ItoProcessMultidim.lean:53`. All n×m entries
are tested against the same filtration. The stochastic sum ranges over m,
not n, and uses B_j with v_ij. The note explicitly inherits the choices of
`Ito-Process`; ST3–ST4 in `docs/STOCHASTIC_PLAN.md:15`–16 explain those choices.
`docs/SPEC_CHANGES.md:1404` records this coordinate extension, but its disclaimer
of approval is not used as an owner ruling. The general Itô formula is not
claimed by this definition alone.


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
| `n : ℕ` | source | State dimension; the zero-dimensional boundary is discussed below. |
| `m : ℕ` | source | Noise dimension, independent of n. |
| `X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)` | ruled (decision ST4, docs/STOCHASTIC_PLAN.md:16) | Coordinate version of the retained base process interface. |
| `u : Fin n → ℝ≥0 → Ω → ℝ` | source | Drift coordinate family. |
| `v : Fin n → Fin m → ℝ≥0 → Ω → ℝ` | source | Diffusion matrix: state coordinate first, noise coordinate second. |
| `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)` | ruled (decision ST4, docs/STOCHASTIC_PLAN.md:16) | Integrator parameter; Brownian assumptions are supplied separately. |
| `P : Measure Ω` | ruled (decision ST4, docs/STOCHASTIC_PLAN.md:16) | Retained parameterized equation predicate. |
| `i : Fin n` in the five fields | source | Every state coordinate. |
| `j : Fin m` in `mem_itoClassW` and the sum | source | Every diffusion coordinate and every term of the stochastic sum. |
| `mem_itoClassW` | source | For every horizon T ≥ 0, the diffusion entry belongs to W(0,T). |
| Expanded W: joint measurability of v | source | Condition (i) of Definition 3.1.4. |
| Expanded W: adaptedness of v | source | Condition (ii)′ b). |
| Expanded W: a.e. finite squared time integral of v | source | Condition (iii)′, at each fixed horizon. |
| Horizon binder `T : ℝ≥0` in `mem_itoClassW` | source | All finite horizons; T=0 adds no energy condition. |
| `measurable_drift` | ruled (decision ST3, docs/STOCHASTIC_PLAN.md:15) | The owner explicitly requires joint measurability of u. |
| `adapted_drift` | source | Drift measurable with respect to the same filtration at every time. |
| `ae_lintegral_drift_lt_top` | source | A single full-measure set on which every finite-horizon coordinate drift norm integral is finite. |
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

- **Body: PASS.** Each coordinate has W diffusion entries, measurable adapted
  drift, locally finite absolute drift integral, and the correct integrated
  finite sum.
- **Carrier/type: PASS.** `EuclideanSpace ℝ (Fin n)` and
  `EuclideanSpace ℝ (Fin m)` are finite-dimensional Euclidean spaces. Matrix
  indexing from zero is a representation convention and does not change n×m.
- **Representative independence: PASS on the source domain.** At fixed time,
  replacing the selected integral in any of the finitely many summands by
  an a.e.-equal representative leaves the equation unchanged. Coefficients
  themselves are raw functions with explicit measurability requirements.
- **Characterization: PASS with the disclosed scalar ST3–ST4 interpretation.**
  Expanding the matrix product of integrators in the source gives exactly the
  finite sum; conversely the coordinate equations give that matrix equation.
  No extra cross-coordinate condition on X is needed to state this relation.
  B's independent coordinates and filtration compatibility are external
  hypotheses as the note says, not consequences of this predicate.
- **Arbitrary choice/junk: PASS on the intended Brownian domain.** Apply the
  scalar argument below to each v_ij and B_j. Each drift field prevents its
  Bochner fallback. Finiteness of n,m permits intersection of the coordinate
  full-measure sets without changing their probability.

With n=m=1, evaluation at the sole index turns the sum into the scalar
formula and gives precisely the scalar definition. With m=0 the sum is
empty and the relation is an absolutely continuous drift equation; with
n=0 the state space has one element and all coordinate equations are empty.
These are consistent finite-dimensional endpoint conventions, not a proof of
any positive-dimensional claim. In positive dimensions, zero X,u,v on an
m-dimensional Wiener space witnesses satisfiability. Spiked fixed-time
modifications can satisfy the base relation just as in the scalar case;
the note discloses the lack of X-regularity and requires it separately for
Itô's formula. No uniform exceptional set in time is inferred here.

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
The coordinate statement faithfully implements the matrix equation with the
same disclosed and ruled scalar-process conventions.
