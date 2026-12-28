# Fidelity comparison: Ito-Formula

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

Theorem 4.1.2, pp. 44–45, with Definition 4.1.1 and the remark on p. 48:
for any one-dimensional Itô process X = X₀ + ∫u ds + ∫v dB,
v belongs to W_H locally, u is adapted and pathwise locally absolutely
integrable. For each C² function g on [0,∞)×ℝ, g(t,X_t) is an Itô process
with drift g_t + u g_x + (v²/2)g_xx and diffusion v g_x. The remark allows
C¹ in time and C² in space. There are no global boundedness assumptions on
g or its derivatives; boundedness in the proof is a localization step.
All times are covered; X and the stochastic integral use continuous versions.
The theorem introduces no free constants or choices of coefficients.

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

The source, note and target agree subject to the explicit owner decisions
ST3–ST4. The extra drift measurability and X-regularity conditions are recorded
rulings, not silently attributed to Definition 4.1.1.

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
| `X : ℝ≥0 → Ω → ℝ` | source | The Itô process in Theorem 4.1.2. |
| `u : ℝ≥0 → Ω → ℝ` | source | Its drift. |
| `v : ℝ≥0 → Ω → ℝ` | source | Its diffusion coefficient. |
| `hBm` | standing | Joint measurability of the source continuous Brownian version. |
| `hBc` | standing | Almost surely continuous Brownian paths, pp. 13–15. |
| `hX : IsItoProcess X u v B ℱ P` | source | Definition 4.1.1, with the project conventions expanded below. |
| `hXm` | ruled (owner decision ST4, docs/STOCHASTIC_PLAN.md section 0) | Joint measurability of X is explicit. |
| `hXa` | ruled (owner decision ST4, docs/STOCHASTIC_PLAN.md section 0) | X is adapted to the same filtration. |
| `hXc` | ruled (owner decision ST4, docs/STOCHASTIC_PLAN.md section 0) | One conull set on which X has continuous paths. |
| `g : ℝ → ℝ → ℝ` | source | The function of time and state; extending its carrier to negative times is immaterial. |
| `hg : ContDiffOn ℝ 2 (uncurry g) (Ici 0 ×ˢ univ)` | source | Exactly the C² half-plane hypothesis of Theorem 4.1.2. |
| `hX`.`mem_itoClassW : ∀ T, v ∈ itoClassW ℱ P 0 T` | source | Local W membership in Definition 4.1.1. |
| `hX`.`mem_itoClassW`: joint measurability of v | source | Definition 3.3.2 inherits condition (i) of Definition 3.1.4. |
| `hX`.`mem_itoClassW`: adaptedness of v | source | Condition (ii) in the source filtration. |
| `hX`.`mem_itoClassW`: a.s. finite square energy at every T | source | Condition (iii) prime, equation (4.1.4). |
| `hX`.`measurable_drift` | ruled (owner decision ST3, docs/STOCHASTIC_PLAN.md section 0) | Joint measurability of the drift was explicitly accepted on 17 December 2026. |
| `hX`.`adapted_drift` | source | Drift adaptedness in Definition 4.1.1. |
| `hX`.`ae_lintegral_drift_lt_top` | source | One conull set for all nonnegative horizons; equation (4.1.5). |
| `hX`.`ae_eq : ∀ t, X t =ᵐ[P] X₀ + ∫u + Ito(v)` | ruled (owner decision ST4, docs/STOCHASTIC_PLAN.md section 0) | The owner retains IsItoProcess and adds continuity/adaptedness separately to the formula. Its intervalwise equality convention is disclosed in the notes. |
| Internal horizons `T,t : ℝ≥0` and sample `ω : Ω` in these fields | source | All finite horizons, with the indicated order of almost-sure quantifiers. |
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

The target is `Challenges/AnalysisBase/Stochastic/ItoFormula.lean:44`.
Its conclusion is the full integral formula (4.1.9), including the output
integrands' W membership, adaptedness and pathwise integrability through
`IsItoProcess`. It is not just a Taylor remainder or a bounded special case.
The three drift summands and the diffusion coefficient have exactly the
source's signs, factors and evaluation point (t,X_t). The initial value is
g(0,X₀), not zero. No square integrability of X₀ or deterministic bound on
X, u, v or g has been added. All horizons, including zero, are retained.
The additional refinements in the source's p. 48 remark (C¹,² and an open
state set) are expressly excluded in Fidelity; they are not the stated
Theorem 4.1.2 being claimed here.

The output bundle's fields are the same fields expanded for hX in the table,
now with Y=g(t,X_t), drift A=g_t+g_x u+g_xx v²/2 and diffusion C=g_x v.
They are conclusions, not circular input assumptions. Local boundedness of
the derivatives along a continuous X path proves A locally L¹ and C locally
L². Their joint measurability and adaptedness follow from those of X,u,v.

### Derivatives, constants, and proof sketch

`derivWithin` is used for the time derivative on `Ici 0`, including its
one-sided value at zero. This set has the required nonisolated half-line
geometry; a C²-on-half-plane function has the indicated unique within
derivative. At every fixed nonnegative t, its spatial slice is C² on all of
ℝ, so both spatial `deriv` expressions are genuine derivatives. Arbitrary
values at t<0 cannot affect any coefficient. No fderiv/deriv zero fallback
is being exploited; division is only by 2.

For an independent proof sketch, stop/localize where X and the accumulated
absolute drift and square diffusion energy are bounded, apply the standard
Taylor expansion to elementary adapted approximations, use the Brownian
second-order correction and vanishing mixed terms, then remove localization.
The limits yield (4.1.9). Coefficient regularity follows from compactness of
each continuous path on a finite horizon. The only intermediate bounds may
depend on g, the horizon and the localized path; no such constants appear in
the conclusion. The displayed coefficients are fixed by g,X,u,v.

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
`:108`, `:121`, `:135`, and
`lean/AnalysisBase/Spec/Stochastic/ItoIntegralW.lean:52` and `:62`.

- **Bodies: PASS on the stated domain.** `timeVolume` is restricted Lebesgue
  measure on nonnegative time. `ElementaryGen.process` is e·1_[a,b), and
  its integral is e(B_b−B_a). `itoClassW` asks for joint measurability,
  adaptedness and pathwise finite square energy. `itoIntegralW` chooses a
  probability limit of elementary integrals with square-energy error tending
  to zero in probability, exactly the construction (3.3.1).
- **Carriers/types: PASS.** Processes are real valued on ℝ≥0×Ω. The W integral
  is a representative Ω→ℝ; unlike the V integral it need not belong to L²(P).
  The probability/filtration hypotheses needed by the construction are hB.
- **Independence of representatives: PASS almost surely.** Bounded elementary
  coefficients and Gaussian increments are in L²(P), so the elementary
  `MemLp` branches are active. Zero product-L² distance gives zero integral
  distance by the isometry. On W, interleave two approximating sequences;
  the elementary probability estimate bounds the difference by
  δ/ε² + P{square energy exceeds δ}. First let the approximation index tend
  to infinity, then δ decrease to zero. Limits therefore agree almost surely.
- **Characterization: PASS on W.** Jointly measurable adapted processes with
  finite pathwise square energy admit bounded elementary approximations
  (truncate, smooth from the past in time, then discretize). The probability
  estimate makes their integrals Cauchy in probability and identifies the
  unique almost-sure limit. This gives existence, not merely consistency of
  an arbitrarily selected value. Every integrand used here satisfies these
  measurability conditions, so the lower integral cannot conceal a
  nonmeasurable square-error pathology.
- **Arbitrary choices and junk values: PASS for these statements.** The
  `Classical.choose` in `itoIntegralW` selects a representative, not a
  canonically continuous process. All claims involving it are almost sure
  at the stated interval, and so are choice independent. The `else 0` branch
  is excluded by the preceding existence argument on W. Outside W no
  characterization is claimed. Null-set changes to representatives do not
  affect any asserted equality.

These are mathematical checks of the definitions and their domain, not claims
that the supporting challenge theorems have already been proved in Lean.

### Itô-process predicate

Inspected every field of
`lean/AnalysisBase/Spec/Stochastic/ItoProcess.lean:53`.
**Body: PASS with the recorded rulings.** It contains the local W condition,
adapted drift, true pathwise absolute integrability, and the integral identity.
**Carrier: PASS:** real processes, with coefficients retained as parameters.
**Representative independence: PASS for fixed-time identities;** no claim of
pathwise indistinguishability is built into this predicate.
**Characterization: PASS as the expressly disclosed project convention, not
as a definition of continuous adapted versions by itself.** It imposes joint
measurability of the drift (owner decision ST3) but does not impose continuity
or adaptedness of X (ST4). **Choice dependence: PASS at the a.s. level:**
changing the selected integral representative does not change `ae_eq`.

`docs/STOCHASTIC_PLAN.md:7` records the owner's decisions ST2–ST4. In
particular ST3 resolves the older pending wording of
`docs/SPEC_CHANGES.md:1389`. That older entry alone would not have justified
an additional drift hypothesis. For the square-energy condition, the
apparently different orders ∀T a.s. and a.s. ∀T are equivalent: intersect the
conull sets for integer T and use monotonicity of the nonnegative integral.
The drift field already has a.s. ∀t explicitly. Measurability plus finite
lower norm integral makes the real drift integral integrable off a null set;
its Bochner zero fallback is not used there.

### Vacuity, readability, weak targets, and traps

On canonical Wiener space, X=B, u=0, v=1 and g(t,x)=x²/2 meet all the
hypotheses and give a nontrivial instance. X=0,u=v=0 is another instance.
These are mathematical witnesses; a challenge existence declaration is not
being mistaken for an implemented Lean witness. The adaptation condition
matters: X_t=B₁ for all t would satisfy the bare project process predicate
with zero coefficients, but g(t,x)=tx would demand a nonadapted drift.
ST4 explicitly prevents this case.

The conclusion's fixed-time a.s. convention is disclosed. Y has continuous
paths from hXc and hg, so it admits the source's continuous interpretation;
the chosen raw W-integral need not itself have simultaneously continuous
representatives. All hypotheses have standard stochastic-calculus meanings.
No compact-support density, scalar-dual identification, infinite-dimensional
target or L¹ weak compactness claim is involved.

## Mechanical checks and audit boundary

The current export was verified current with the read-only export-current
check. I ran `tools/coherence.py`'s `disguised_theorems` evaluator, used by
`mfg.py coherence`, on these notes and their current exported declaration
closures: **no warnings for this note**. All project-defined fields in the
closure were inspected; there is no argument-free Prop serving as an assumed
theorem. The evaluator was called directly to avoid regenerating records or
building. No other system's comparison was read.

The additional upstream-note advisory of `mfg.py coherence --upstream`
applies here to `ContDiffOn`, `MeasureTheory.Adapted`, `MeasureTheory.Filtration`, `deriv`, `derivWithin`.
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
