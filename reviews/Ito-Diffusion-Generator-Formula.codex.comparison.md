# Codex fidelity comparison

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/foundations/Oksendal2003.pdf`, bibliography key
`MR2001996`, sixth edition, sixth corrected printing. I read Definition 7.1.1
(pp. 116-117), Definition 7.3.1 and Lemma 7.3.2 (p. 124), Theorem 7.3.3
and Examples 7.3.4-7.3.5 (pp. 126-127) first, and inspected the rendered
p. 124. This section was written before opening either audited note or its
Lean files. Definitions 4.1.1 and 4.2 (pp. 44, 48) and Theorem 5.2.1
(pp. 70-71) supply the standing stochastic-integral conventions.

The standing setting is a probability space with an m-dimensional Brownian
motion, its admissible filtration, and an n-dimensional continuous adapted
process. A time-homogeneous Ito diffusion solves dX=b(X)dt+sigma(X)dB from
each deterministic initial point x. The deterministic coefficients are globally
Lipschitz; their linear growth follows. Expectations E^x are with respect to
the law of the diffusion started at x; they may equivalently be computed on
the original Brownian probability space using that solution.

Lemma 7.3.2 quantifies over every Ito process Y_t=x+integral_0^t u ds
+integral_0^t v dB, every f in C_c^2(R^n), and every nonnegative Brownian
filtration stopping time tau with E[tau]<infinity. Its extra hypothesis is a
uniform bound on u(t,omega) and v(t,omega) at all (t,omega) for which
Y_t(omega) belongs to the support of f. The Ito-process convention already
requires adapted measurable coefficients and pathwise finite integrals of
abs(u) and abs(v)^2 on every finite interval. The conclusion is the stopped
expectation identity with the drift and one-half covariance Hessian term.
No coefficient bound may depend on t or omega on that support.

Theorem 7.3.3 quantifies over every globally Lipschitz Ito diffusion, each
f in C_c^2(R^n), and every x. It asserts both membership in D_A and
A f(x)=b(x) dot grad f(x)+(1/2) sum_(i,j)(sigma sigma^T)_(i,j)(x)
d_(i,j)f(x). The limit is a finite right limit at time zero. No ellipticity,
nonzero diffusion coefficient, or boundedness of b and sigma globally is
assumed. Examples 7.3.4-7.3.5 specialize to X_t=x+B_t (generator one-half
Laplacian) and X_t=(t_0+t,x_0+B_t) (generator d_t+(1/2)d_xx), for all
initial points and f in C_c^2. The generator value depends on x, f and the
coefficients, not on the Brownian realization.

## Comparison and verdict

Verdict: PASS

All seven targets have the intended mathematical content. The stopped-process
lemma includes the support-local coefficient bound from Lemma 7.3.2; the main
theorem asserts an actual small-time generator limit, rather than only naming
the differential expression. Both Brownian examples assert the SDE as well as
the generator formula. The generator uniqueness target is the elementary
uniqueness implicit in Definition 7.3.1. No source result has been replaced by
a weaker algebraic identity.

Read after the source reconstruction: the requested note,
`Challenges/AnalysisBase/Stochastic/Generator.lean:38` through its seven
targets, and the relevant specifications. These are stated challenge targets,
not implemented proofs; this audit makes no build or sorry-free claim.
The definitions and all project bundle fields used below were read from
`lean/AnalysisBase/Spec/Stochastic/Generator.lean:44`,
`lean/AnalysisBase/Spec/Stochastic/ItoDiffusion.lean:55`,
`lean/AnalysisBase/Spec/Stochastic/ItoProcessMultidim.lean:53`,
`lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotionMultidim.lean:42`,
`lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean:39`,
`lean/AnalysisBase/Spec/Stochastic/ItoIntegralW.lean:52` and
`lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:64`.

The bibliography entry `bibliography/mfgv10_nn.bib:11622` resolves MR2001996.
The cited numbers, formulas and printed pages agree with the source. The
book's R^n in Example 7.3.5 is correctly read as R^2; this is already recorded
as row 6 of `paper_registry/misprints/Oksendal2003.md`, and the note explicitly
states that reading. No additional source misprint was found.

## Binder and hypothesis table

Abbreviations identify exact declarations in
`Challenges/AnalysisBase/Stochastic/Generator.lean`:
U = `HasGeneratorAt.unique` (line 38);
L = `integral_comp_stoppedValue_eq_of_isItoProcessMultidim` (line 48);
T = `hasGeneratorAt_of_isItoDiffusion` (line 71);
BD = `isItoDiffusion_add_brownian` (line 83);
BG = `hasGeneratorAt_add_brownian` (line 93);
GD = `isItoDiffusion_graph_brownian` (line 104);
GG = `hasGeneratorAt_graph_brownian` (line 115).
A row marked with several abbreviations covers that binder at each of those
occurrences, not an omitted hypothesis. Nested bundle fields and the local
quantifiers inside hypotheses are enumerated below the explicit binders.

| Binder or hypothesis | Classification |
|---|---|
| U, L, T, BD, BG, GD, GG: `Ω : Type*` | standing |
| U, L, T, BD, BG, GD, GG: `mΩ : MeasurableSpace Ω` | typing |
| U: `E : Type*`, state carrier | ruled (plan.md section 14, measure theory; uniqueness proof below) |
| U: `X : ℝ≥0 → Ω → E` | ruled (plan.md section 14, measure theory; uniqueness proof below) |
| U: `P : Measure Ω` | ruled (plan.md section 14, general measures; uniqueness proof below) |
| U: `f : E → ℝ` | source |
| U: `x : E` | source |
| U: `a : ℝ` | source |
| U: `a' : ℝ` | source |
| U: `h : HasGeneratorAt X P f x a` | source |
| U: `h' : HasGeneratorAt X P f x a'` | source |
| L, T: `n : ℕ`, state dimension | source |
| L, T: `m : ℕ`, Brownian dimension | source |
| BD, BG: `n : ℕ`, common state/noise dimension | source |
| L, T, BD, BG, GD, GG: `B`, Euclidean Brownian process of the displayed dimension | source |
| L, T, BD, BG, GD, GG: `ℱ : Filtration ℝ≥0 mΩ` | ruled (plan.md section 14, probability on general filtrations; proof below) |
| L, T, BD, BG, GD, GG: `P : Measure Ω`, probability follows from Brownian bundle | standing |
| L: `Y : ℝ≥0 → Ω → ℝⁿ` | source |
| L: `u : Fin n → ℝ≥0 → Ω → ℝ` | source |
| L: `v : Fin n → Fin m → ℝ≥0 → Ω → ℝ` | source |
| L, BD, BG, GD, GG: `hB : IsFilteredPreBrownianMotion B ℱ P` | standing |
| L, BD, BG, GD, GG: `hBm`, joint measurability of B | standing |
| L, BD, BG, GD, GG: `hBc`, a.e. continuous B paths | standing |
| L: `hY : IsItoProcessMultidim Y u v B ℱ P` | source |
| L: `hYm`, joint measurability of Y | standing |
| L: `hYa : Adapted ℱ Y` | standing |
| L: `hYc`, a.e. continuous Y paths | standing |
| L: `x : ℝⁿ` | source |
| L: `hY0`, Y_0=x a.s. | source |
| L, T, BG: `f : ℝⁿ → ℝ` | source |
| GG: `f : ℝ² → ℝ` | source |
| L, T, BG, GG: `hf : ContDiff ℝ 2 f` | source |
| L, T, BG, GG: `hfc : HasCompactSupport f` | source |
| L: `hb`, uniform bound on u and v where Y belongs to `tsupport f` | source |
| L: `τ : Ω → WithTop ℝ≥0` | source |
| L: `hτ : IsStoppingTime ℱ τ` | source |
| L: `hτi`, lower integral of tau strictly below infinity | source |
| T: `b : ℝⁿ → ℝⁿ` | source |
| T: `σ : ℝⁿ → Fin n → Fin m → ℝ` | source |
| T: `x : ℝⁿ` | source |
| T: `X : ℝ≥0 → Ω → ℝⁿ` | source |
| T: `hX : IsItoDiffusion X b σ 0 x B ℱ P` | source |
| BD, BG: `x : ℝⁿ` | source |
| GD, GG: `t₀ : ℝ` | source |
| GD, GG: `x₀ : ℝ` | source |
| `h.eventually_integrable` and `h'.eventually_integrable` (also every generator conclusion) | standing |
| `h.tendsto` and `h'.tendsto` (also every generator conclusion) | source |
| Each `IsFilteredPreBrownianMotion.toIsPreBrownianMotion` inherited bundle | standing |
| Each inherited `IsPreBrownianMotion.isPreBrownianReal_coord` | standing |
| Each inherited `IsPreBrownianMotion.iIndepFun_coord` | standing |
| Each `IsFilteredPreBrownianMotion.adapted` | standing |
| Each `IsFilteredPreBrownianMotion.indep_sub` | standing |
| Upstream `IsPreBrownianReal.hasLaw`, each coordinate's finite-dimensional Brownian laws | standing |
| `hY.mem_itoClassW` | standing |
| `hY.measurable_drift` | standing |
| `hY.adapted_drift` | standing |
| `hY.ae_lintegral_drift_lt_top` | standing |
| `hY.ae_eq`, the coordinate Ito equation | source |
| `itoClassW` membership: joint measurability | standing |
| `itoClassW` membership: adaptation | standing |
| `itoClassW` membership: a.s. finite pathwise square integral | standing |
| `hX.exists_lipschitz` (also the BD/GD conclusion bundle) | standing |
| `hX.brownian` (also the BD/GD conclusion bundle) | standing |
| `hX.measurable_brownian` (also the BD/GD conclusion bundle) | standing |
| `hX.ae_continuous_brownian` (also the BD/GD conclusion bundle) | standing |
| `hX.measurable` (also the BD/GD conclusion bundle) | standing |
| `hX.adapted` (also the BD/GD conclusion bundle) | standing |
| `hX.ae_continuousOn` (also the BD/GD conclusion bundle) | standing |
| `hX.lintegral_sq_lt_top` (also the BD/GD conclusion bundle) | standing |
| `hX.ae_eq` (also the BD/GD conclusion bundle) | source |
| `hb`: existential bound `C : ℝ` | source |
| `hb`: every time `t : ℝ≥0` | source |
| `hb`: every sample `ω : Ω` | source |
| `hb`: condition `Y t ω ∈ tsupport f` | source |
| `hb`: each drift coordinate `i : Fin n` and its bound | source |
| `hb`: each diffusion coordinate `i : Fin n`, `l : Fin m` and its bound | source |
| `exists_lipschitz`: existential constant `D : ℝ` | standing |
| `exists_lipschitz`: every state `y : ℝⁿ` | standing |
| `exists_lipschitz`: every state `z : ℝⁿ` | standing |
| `exists_lipschitz`: the combined Euclidean/Frobenius Lipschitz inequality | standing |
| Brownian-law field: every coordinate `i` and finite set of times `I` | standing |
| `indep_sub`: times `s : ℝ≥0` and `t : ℝ≥0` | standing |
| `indep_sub`: hypothesis `s ≤ t` | standing |
| `mem_itoClassW`: each state coordinate `i` | standing |
| `mem_itoClassW`: each noise coordinate `j` | standing |
| `mem_itoClassW`: every horizon `T : ℝ≥0` | standing |
| `measurable_drift` and `adapted_drift`: each coordinate `i` | standing |
| `ae_lintegral_drift_lt_top`: each `i`, a.e. `ω`, every `t : ℝ≥0` | standing |
| `lintegral_sq_lt_top`: every finite horizon `T : ℝ≥0` | standing |
| Ito-equation fields: every time `t : ℝ≥0` | source |
| Diffusion Ito-equation field: `t ≥ 0` | typing |
| Ito-equation fields: every state coordinate `i : Fin n` | source |
| Generator fields: `t : ℝ≥0` under the punctured right-neighbourhood filter | source |
| All a.e. and integration binders `ω : Ω` | standing |
| Time integration binders `s` or `r : ℝ≥0`, on the displayed interval | source |
| Finite covariance/Hessian sum indices `i`, `j`, `l` | source |
| Point `y : ℝⁿ` in the derivative being differentiated again | typing |
| Graph formula's real slice variables `t` and `y` | source |

For completeness, the stochastic-integral definition reaches the project's
`ElementaryGen` bundle. Its parameters are the same filtration and finite
time interval already listed; its fields introduce no assumption on a
target beyond the standard simple-integrand construction:

| Binder or hypothesis | Classification |
|---|---|
| `ElementaryGen.a : ℝ≥0`, interval start | standing |
| `ElementaryGen.b : ℝ≥0`, interval end | standing |
| `ElementaryGen.e : Ω → ℝ`, coefficient | standing |
| `ElementaryGen.le_a : S ≤ a` | standing |
| `ElementaryGen.a_le_b : a ≤ b` | standing |
| `ElementaryGen.b_le : b ≤ T` | standing |
| `ElementaryGen.measurable_e` | standing |
| `ElementaryGen.bounded_e` | standing |
| `bounded_e`: one real bound and every sample point | standing |
| Approximation sequence `φ : ℕ → (ElementaryGen ℱ S T →₀ ℝ)` | standing |
| Proposed stochastic-integral limit `Z : Ω → ℝ` inside `itoIntegralW` | standing |
| Convergence-in-probability tolerance `ε : ℝ`, hypothesis `0 < ε` | standing |
| Sequence index `k : ℕ` in both convergence conditions | typing |

These are the elementary-integrand construction of Section 3.1 and its
convergence-in-probability extension in Section 3.3, not assumed versions of
the generator theorem. No `excess` binder or hidden desired conclusion occurs.

## Source against note, and note against Lean

The formula note preserves all three substantive hypotheses of Lemma 7.3.2:
C^2 with compact support, finite expected stopping time, and uniform bounds
on both coefficients on the support. `hb` is not a global bound on u,v and
is not an integrability hypothesis accidentally substituted for the source
bound. In standard mathematical usage support is closed support, which is
`tsupport`; derivatives vanish on its complement. Componentwise bounds are
equivalent to the source's finite-dimensional norm bounds. The single C is
uniform in time and sample point, although it can depend on Y,u,v,f.

The two real integrals in L have the same ordering as the source: expectation
of the integral over the random interval. `timeVolume 0 (τ ω).untopA` is
Lebesgue measure on [0,tau(omega)], not counting measure on nonnegative time.
The endpoint choice does not affect a Lebesgue integral. `stoppedValue Y τ`
is evaluation at the stopping time when it is finite.

T supplies the actual `HasGeneratorAt` predicate at
`diffusionOperator b σ f x`. It thereby includes both integrability of
f(X_t) for small positive times and convergence of the difference quotient.
The conclusion holds for every x and every solution started at x; applying
it to the family of solutions supplies the source's full D_A assertion.
The bundle does not assume the generator formula. Its L2 time-moment field
is exactly (5.2.5), part of the solution convention recalled by Definition
7.1.1, and follows for Lipschitz coefficients and deterministic x.

BD/BG have zero drift and the identity diffusion matrix; BG uses Mathlib's
Euclidean Laplacian, which is the sum of the second partial derivatives for
C^2 f. GD/GG have the two state coordinates and one Brownian coordinate in
the source order. The graph starts at (t₀,x₀), with drift (1,0) and noise
(0,1). GG differentiates the first-coordinate slice once and the second-
coordinate slice twice; its factor 1/2 is on the second derivative only.
There is no sign, transpose, dimension, or elapsed-time mismatch.

A later source-convention check read pp. 8-11 and 15: the book assumes
complete probability spaces, calls attention to joint measurability, and
adopts continuous Brownian versions. The formal hypotheses choose jointly
measurable representatives and retain a.e. continuous paths. These are the
regular representatives used by the source's stochastic integrals. Changing
a process on an exceptional set of paths changes none of the expectations
or stopped evaluations a.s.; this is not a new moment or coefficient
restriction. The formula note explicitly discloses joint measurability.
On an incomplete space the same proof is read in its completion and yields
the stated a.e./integral identities for the given representatives.

## Proof sketches for the allowed generalizations

For U, let q(t) be the displayed real difference quotient. The filter
`𝓝[>] (0 : ℝ≥0)` is nontrivial. A real-valued function along a nontrivial
filter has at most one limit since R is Hausdorff. Hence a=a'. This argument
uses neither a topology on E nor a probability normalization of P. The
measure/state generalization is useful for the common generator predicate
and is permitted by `plan.md` section 14. It does not impose a new condition
on the source's diffusion domain.

For L on a larger Brownian filtration, the vector independence condition
makes each Brownian coordinate a martingale for that filtration and gives
zero mutual quadratic covariation for distinct coordinates. Ito's formula
therefore has exactly the source's drift K and stochastic integrands
H_l=sum_i v_il d_i f(Y). Since f and its first two derivatives are bounded
and supported in a common compact set, the support-local bound makes K
and all H_l uniformly bounded. The stopped stochastic integrals are L2:
E integral_0^tau H_l^2 ds is at most a fixed constant times E[tau]. Their
expectations vanish. The ordinary drift integral is absolutely integrable,
bounded by a constant times tau. Taking expectations gives L. This uses
only adaptation and Brownian independence for the given filtration; being
its natural filtration is unnecessary. The same argument can be obtained
by stopping at tau meet N and passing to the limit. No assumption of
right-continuity of the filtration is required for this bounded continuous
martingale argument.

For T, substitute u=b(X), v=sigma(X). On compact support the Lipschitz
coefficients are bounded. The differential expression Lf is continuous,
bounded and compactly supported. The deterministic-time case of L gives
q(t)=E[(1/t) integral_0^t Lf(X_s) ds]. Continuity of X at zero and X_0=x a.s.
give convergence of the averages to Lf(x); the uniform bound on Lf permits
dominated convergence. This proves the claimed finite generator limit in
the enlarged filtration as well. Constant-coefficient integration gives BD
and GD, and their substitutions in T give BG and GG. This supplies the
proof sketch required by `plan.md` section 14 for the general-filtration
rows and shows the identified use: the diffusion statements use one shared
Brownian-filtration interface. The entries in `docs/SPEC_CHANGES.md:1462`
and `docs/SPEC_CHANGES.md:1486` are design records, explicitly not approvals.

## Definitions, choices, witnesses and failure modes

For the generator predicate: **body PASS** (right difference quotient with
integrability); **carrier/type PASS** (real scalar limit); **representatives
PASS** (fixed-time a.e. equality preserves integrals); **characterization
PASS** (both expectation existence and limit are required); **choice PASS**
(explicit value argument, no selected limit). For `diffusionOperator`:
**body PASS** (drift plus half covariance-Hessian contraction); **carrier/type
PASS** (finite Euclidean coordinates and real test function); **representatives
PASS** (actual functions and canonical basis); **characterization PASS** on
the target's C^2 functions; **choice PASS**, since every derivative used in
these targets is a genuine derivative, not its zero fallback.

The subsidiary stochastic definitions also have their intended meaning:
**body and characterization PASS** for `IsItoProcessMultidim` and
`IsItoDiffusion`, because their fields are the coordinate integral equations,
adaptation, regularity and the source's integrability conditions, rather
than an assumed Ito or generator formula. **Carrier/type PASS**: all output
spaces are finite Euclidean spaces; the source's Frobenius norm is represented
by the square root of the sum of squares. **Representatives PASS**: fixed-
time a.e. equations together with the continuous versions give the ordinary
continuous stochastic process interpretation. **Choice PASS**: `itoIntegralW`
does use a chosen probability limit and has a zero fallback, but membership
of `itoClassW` plus the Brownian hypotheses is exactly the source's existence
and uniqueness-in-probability regime. Limits are unique a.s. For diffusion
coefficients, adaptation, measurability and continuous paths on compact time
intervals imply this pathwise square-integrability regime; Lipschitz growth
and the moment bound also give the usual L2 construction. No conclusion
depends on values of a chosen version on a null set. The elementary-generator
Lp fallbacks are excluded by bounded coefficients, finite time intervals and
the Brownian second moments under a probability measure.

The probability property is not missing when m=0. The project's Brownian
bundle contains `iIndepFun_coord`; Mathlib's
`ProbabilityTheory.iIndepFun.isProbabilityMeasure` derives P(univ)=1 even for
an empty coordinate family (the empty finite intersection is univ). Thus
zero noise dimension cannot admit the zero measure and break the f(x) term.
Zero state dimension similarly reduces to the deterministic one-point case.
These harmless zero-dimensional endpoints do not alter any claimed formula.

There are concrete mathematical witnesses: ordinary Wiener space with its
natural filtration, B its coordinate Brownian motion, X=x+B, and any smooth
compactly supported bump. Its graph gives the two-dimensional example; the
zero-coefficient constant process gives the deterministic case. With tau=0
or a deterministic finite tau and u=v=0, L is the identity E[f(x)]=f(x).
Thus the hypotheses are satisfiable and do not require the conclusion in a
bundle. The Brownian examples are genuine behavioural targets; they are
still unproved challenge statements here, not claimed Lean witnesses.

All f(X_t) and f(Y_tau) expectations are of bounded measurable (or a.e.
measurable) functions under probability measures. The time-integrated drift
has integrable absolute value bounded by C tau. The lower integral in `hτi`
is a genuine extended nonnegative expectation, so tau=infinity on a set of
positive probability is excluded. `untopA` and `stoppedValue` can use arbitrary
values only on the remaining null set. The time-zero division in
`HasGeneratorAt` is outside its punctured filter. The derivatives and the
Laplacian are controlled by C^2, so no junk derivative proves the claim.

The existential Lipschitz constant D depends only on b and sigma. The
support-local bound C may depend on u,v,Y and f but is uniform in time and
sample point. Neither appears as a spurious free constant in a conclusion.
The generator value is fixed by b,sigma,f,x, or by the given Brownian/graph
formula; it does not depend on the probability-space representation or an
arbitrary chosen stochastic-integral version. Uniqueness has no witness;
the Brownian SDE conclusions use the explicitly displayed processes, not an
unspecified witness with hidden dependencies.

The statements are readable as ordinary stochastic-calculus claims. Compact
support is on the whole Euclidean space, so the restricted-measure support
trap is absent. Scalar duality and weak L1 compactness are not used; the
vector processes have finite-dimensional Euclidean targets and the test
functions are real-valued. No hidden ellipticity assumption, excluded time
endpoint, or weakened replacement of Theorem 7.3.3 was found.

`mfg.py coherence` reported `coherence: 1839 notes, 0 problems`, with only the
global notice that 441 upstream declarations lack notes. No parameterless-
Prop warning was printed for these declarations. Manual inspection of the
project definitions in their closure found no fixed unproved theorem hidden
as a zero-argument Prop.

Validation: `mfg.py audit-form` was run on this comparison and accepted it.
