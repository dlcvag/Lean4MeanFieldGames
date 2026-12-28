# Fidelity audit: Itô diffusion hitting distribution

## Source premises reconstructed before reading the note or Lean

The source is Øksendal, *Stochastic Differential Equations*, sixth edition,
MR2001996, `literature/books/foundations/Oksendal2003.pdf`. I read Definition
7.1.1 and conventions on pp. 116–117, Example 7.2.2 on p. 119, and the
hitting-distribution discussion (7.2.6)–(7.2.9) on pp. 122–123 before opening
the target note, Lean modules, or challenge.

The standing object is a time-homogeneous diffusion in finite-dimensional
Euclidean space, driven by m-dimensional Brownian motion on a probability
space, solving dX=b(X)dt+σ(X)dB from each deterministic starting point x.
Both coefficients are globally Lipschitz, with one finite bound valid for
all spatial points; neither coefficient depends on time. Paths are continuous
and the process is adapted. E^x is expectation for the solution starting at x.
The completed natural filtration is used; for Borel exit sets the source invokes
right continuity and completeness. The source defines τ_H=inf{t>0:X_t∉H},
with infimum of the empty set equal to infinity.

For every open U, τ_U is a stopping time. More generally the same holds for
every Borel H with the completed right-continuous filtration. Given any such
H, stopping time α, and bounded continuous real g, the shifted variable
η=g(X_{τ_H})1_{τ_H<∞} satisfies (θ_α η)1_{α<∞}=
g(X_{τ_H^α})1_{τ_H^α<∞}, where τ_H^α=inf{t>α:X_t∉H}.
For Borel G compactly contained in H, a starting point x∈G, and
τ_H<∞ almost surely under Q^x, the exit-after-τ_G time equals τ_H.
The first exit position lies on ∂G. Every bounded Borel real f then satisfies
E^x f(X_{τ_H})=E^x[E^{X_{τ_G}}f(X_{τ_H})]
=∫_{∂G} E^y f(X_{τ_H}) Q^x(X_{τ_G}∈dy).
The measure in this integral depends on the diffusion, G, and x; it is not an
arbitrary boundary probability measure. The outer almost-sure finiteness is
at the chosen starting point, not at every possible starting point. Continuity
of g is used to establish the shift formula; bounded measurability suffices
for the final mean-value formula. This reconstruction precedes the comparison.

## Verdict and comparison

Verdict: FAIL

The stopping-time, pathwise exit, and mean-value assertions have the intended
mathematical content, but Statement item 7 and its Lean docstring claim an
exit location for paths which never exit. The Lean target instead evaluates
the path at an arbitrary finite time using `WithTop.untopA`. The Statement
does not define that totalization, and it imposes no finite-exit condition.
This is the unstated-junk-value problem prohibited in `plan.md` section 7,
"The Statement is read as mathematics." The failure is a fidelity failure in
this advertised auxiliary assertion, not a counterexample to the totalized
Lean measurability theorem or to the final mean-value identity.

### Counterexample

Take a one-point probability space, E=ℝ, X_t=t, H=ℝ, and a=0. Every X_t is
measurable, the sole sample path is continuous, H is Borel, and the measure is
finite. Nevertheless τ_H=∞ everywhere. There is no place of exit, and X_∞
is not defined by the path `[0,∞) → ℝ`; its limit is not a real number either.
The expression at `Challenges/AnalysisBase/Stochastic/HittingDistribution.lean:103`
is instead X_c=c, where c is the arbitrary finite value `WithTop.untopA ∞`.
It is measurable, but it does not characterize an exit location. These are
precisely the hypotheses of Statement 6 and 7, so this is not an excluded edge
case. The source's functional in (7.2.6) expressly includes `1_{τ_H<∞}`,
while (7.2.8) assumes almost-sure finite exit.

The Fidelity paragraph about exceptional boundary starting points does mention
an arbitrary-time fallback, but only after stating 7 without that convention.
The linked `First-Exit-Time` note also defines just the extended time, not an
extension of X to infinity. A repair is to state explicitly the totalized
variable in item 7 and its docstring, or formulate the actual exit-location
claim only on the finite-exit event. I changed neither the note nor the target.

### Source against note and note against Lean

The source citations, printed pages 119 and 122–123, resolve to MR2001996.
I checked the full passages, including the displayed integral over ∂G, and
visually checked printed p. 123. The finite-exit premise belongs at the chosen
initial x. The note correctly preserves it, and correctly establishes rather
than assumes almost-sure finiteness at harmonic-measure-almost every boundary
starting point. In particular it does not assume finiteness for every y.

All nine listed declarations are presently targets in
`Challenges/AnalysisBase/Stochastic/HittingDistribution.lean`; its JSON lists
all nine and names `AnalysisBase.Stochastic.HittingDistribution` as the intended
solution module. No corresponding production module is present here. The note
labels the targets queued/stated. This audit therefore makes no claim that any
of the nine proofs has been checked.

Statements 1–9 match the signature order as follows: path shift at line 70;
exit-after-exit at line 80; boundary membership at line 87; open stopping time
at line 47; Borel stopping time at line 58; exit-time measurability at line 94;
totalized-position measurability at line 103; boundary-law finiteness at line
115; and the frontier integral at line 137. The only material note-to-Lean
mismatch found is the interpretation of item 7 above. The integral is against
the pushforward of P restricted to the frontier, not against surface measure.

The open-set theorem explicitly requires all paths to start in U and to be
continuous. This is a declared restricted case, acceptable under `plan.md`
section 7's stepping-stone ruling; the Borel theorem still covers the source's
completed-filtration situation. The source's incorrect rational-time identity
is not an assumption or conclusion of the Lean theorem; misprint-list row 5
records it. Right continuity of an arbitrary filtration is expressly required,
not asserted as a consequence of merely adding null sets.

### Binder inventory

Use O for the open-set theorem, B for the Borel stopping-time theorem, S for
the shift, C for exit-after-exit, F for frontier membership, M for exit-time
measurability, Z for totalized-position measurability, A for boundary-law
finiteness, and V for the final mean-value theorem. A row lists every occurrence
of the same binder in these statements; distinct hypotheses have separate rows.
Classification concerns the premise's origin, not whether its present conclusion
has passed the audit.

| Binder or hypothesis | Classification | Occurrences and explanation |
|---|---|---|
| `Ω : Type*` | typing | O, B, M, Z, A, V: the sample-space carrier. |
| `Ω' : Type*` | typing | A, V: carrier for a second realization of the diffusion law. |
| `mΩ : MeasurableSpace Ω` | typing | O, B, M, Z, A, V: sample events. |
| `mΩ' : MeasurableSpace Ω'` | typing | A, V: events of the second realization. |
| `E : Type*` | ruled (plan.md section 14, reusable measure-theoretic settings) | O, B, S, C, F, M, Z: the abstract state space; proof sketches below. |
| `[TopologicalSpace E]` | typing | O, B, C, F, M, Z: continuity, closure and frontier. |
| `[PolishSpace E]` | ruled (plan.md section 14, reusable measure-theoretic settings) | O, B, M, Z: Polish path coding and measurable projection. |
| `[MeasurableSpace E]` | typing | O, B, M, Z: measurable maps and sets. |
| `[BorelSpace E]` | typing | O, B, M, Z: the measurable sets are the Borel sets of the topology. |
| `ℱ : Filtration ℝ≥0 mΩ` | standing | O, B, A, V: nonanticipating information; for diffusions Brownian compatibility is expanded below. |
| `[ℱ.IsRightContinuous]` | standing | B: exactly the right-continuity invoked on source p. 119. |
| `P : Measure Ω` | standing | B, M, Z, A, V: the law; A and V force probability through their Brownian field. |
| `[IsFiniteMeasure P]` | ruled (plan.md section 14, general measures) | B, M, Z: the universally measurable projection argument uses only finite measure. |
| `hℱ : ∀ N, P N = 0 → MeasurableSet[ℱ 0] N` | standing | B: the completed-filtration convention. |
| `N` in `hℱ` | standing | Every null event, including its subsets. |
| `P N = 0` in `hℱ` | standing | The nullness condition. |
| `X : ℝ≥0 → Ω → E` | source | O, B, M, Z: the process. |
| `hX : Adapted ℱ X` | standing | O, B: adaptation. |
| `hXc : ∀ ω, Continuous ...` | ruled (plan.md section 7, restricted statements) | O: the all-path version is explicitly stated and disclosed. |
| `hXc : ∀ᵐ ω, Continuous ...` | standing | B, M, Z: continuous sample paths up to null sets. |
| `U : Set E` | source | O: the open exit set. |
| `hU : IsOpen U` | source | O: openness in Example 7.2.2. |
| `hX0 : ∀ ω, X 0 ω ∈ U` | ruled (plan.md section 7, restricted statements) | O: the disclosed start-inside case; misprint-list row 5 explains the issue at time zero. |
| `H : Set E` | source | B, S, C, M, Z: the outer exit set. |
| `hH : MeasurableSet H` | source | B, M, Z: arbitrary Borel exit sets. |
| `g : E → ℝ` | ruled (plan.md section 14, reusable abstract setting) | S: arbitrary g is sufficient for the pointwise shift identity, as proved below. |
| `w : ℝ≥0 → E` | source | S, C, F: one sample path. |
| `a : ℝ≥0` | source | S, C, F, M, Z: a finite starting or exit time. |
| `G : Set E` | source | C, F: the inner exit set. |
| `hGH : closure G ⊆ H` | source | C: the inclusion part of source G compactly contained in H. |
| `hw : Continuous w` | standing | C, F: sample-path continuity. |
| `ha : firstExitTime G 0 w = a` | source | C, F: the exit time is the finite a. |
| `h0 : w 0 ∈ G` | source | F: the source's starting point is in G. |
| `hX : ∀ t, Measurable (X t)` | standing | M, Z: each coordinate of a stochastic process is measurable. |
| `n : ℕ` | source | A, V: finite state dimension, including its harmless zero-dimensional case. |
| `m : ℕ` | source | A, V: finite noise dimension. |
| `b` | source | A, V: the autonomous drift. |
| `σ` | source | A, V: the autonomous diffusion matrix. |
| `B` | standing | A, V: Brownian driver of X. |
| `x : EuclideanSpace ℝ (Fin n)` | source | A, V: deterministic initial point. |
| `X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)` | source | A, V: the diffusion starting at x. |
| `hX : IsItoDiffusion X b σ 0 x B ℱ P` | standing | A, V: Definition 7.1.1, expanded below. |
| `B'` | typing | A, V: driver for the independent representation of the family of laws. |
| `ℱ'` | typing | A, V: its compatible filtration. |
| `P'` | typing | A, V: its law, also forced to be a probability measure. |
| `Y` | source | A, V: realization of the source's diffusion starting from each y. |
| `hY : ∀ y, IsItoDiffusion (Y y) ...` | standing | A, V: the same coefficients and initial point y; no arbitrary kernel is substituted. |
| `y` in `hY` | source | A, V: every possible new starting point. |
| `G : Set (EuclideanSpace ℝ (Fin n))` | source | A, V: inner Borel set. |
| `H : Set (EuclideanSpace ℝ (Fin n))` | source | A, V: outer Borel set. |
| `hG : MeasurableSet G` | source | A, V: Borel G. |
| `hH : MeasurableSet H` | source | A, V: Borel H. |
| `hGH : closure G ⊆ H` | source | A, V: the inclusion part of compact containment; compactness is unnecessary in the proof below. |
| `hx : x ∈ G` | source | V: the source's inside starting point. |
| `hτ : ∀ᵐ ω, firstExitTime H 0 ... ≠ ⊤` | source | A, V: almost-sure outer finite exit at x only. |
| `f : EuclideanSpace ℝ (Fin n) → ℝ` | source | V: real observable. |
| `hf : Measurable f` | source | V: Borel observable. |
| `hfb : ∃ M, ∀ y, abs (f y) ≤ M` | source | V: boundedness. |
| `M` in `hfb` | source | V: one bound chosen for f, independent of y. |
| `y` in `hfb` | source | V: all state points. |
| Bound `ω` in a.e. statements/integrals | typing | Samples from the first process space. |
| Bound `ω'` in a.e. statements/integrals | typing | Samples from the second process space. |
| Bound `t` inside paths | typing | A nonnegative time coordinate. |
| Bound `r` inside the shifted path | typing | The nonnegative elapsed time after the shift. |
| `v` in S's indicator-defined functional | typing | A dummy path, not an added random variable or assumption. |
| `y` in A's a.e. conclusion and V's outer integral | source | The boundary starting point distributed according to the actual harmonic measure. |

### Expanded diffusion and stochastic-integral bundles

The following rows apply separately to every `hX` and every `hY y` occurrence
(or every `hX y` in the harmonic-extension statements). They expand the project
bundles rather than treating `IsItoDiffusion` as an opaque premise. All diffusion
instances here have starting time `s = 0`. Upstream structures are identified
where useful; they are not additional premises secretly assumed by this audit.

| Binder or hypothesis | Classification | Meaning and check |
|---|---|---|
| `IsItoDiffusion` parameter `s = 0` | standing | The source convention is a diffusion started at time zero. |
| `exists_lipschitz` | source | The single bound in (7.1.5). |
| Witness `D : ℝ` in `exists_lipschitz` | source | Chosen for the coefficients, before all spatial pairs; no dependence on the pair. |
| `y` inside `exists_lipschitz` | source | Every spatial point. |
| `z` inside `exists_lipschitz` | source | Every second spatial point. |
| `brownian` | standing | Brownian noise for the filtration. |
| `brownian.toIsPreBrownianMotion` | ruled (docs/STOCHASTIC_PLAN.md, ST1, owner's decision of 17 December 2026) | The inherited coordinate presentation of the Brownian law. |
| `isPreBrownianReal_coord` | ruled (docs/STOCHASTIC_PLAN.md, ST1, owner's decision of 17 December 2026) | Each centered coordinate has the real Brownian finite-dimensional laws. |
| Coordinate `i` in `isPreBrownianReal_coord` | typing | Finite Euclidean coordinate indexing. |
| `iIndepFun_coord` | ruled (docs/STOCHASTIC_PLAN.md, ST1, owner's decision of 17 December 2026) | Independence of all coordinate processes. |
| `brownian.adapted` | standing | The noise up to time t is known at time t. |
| `brownian.indep_sub` | standing | Future vector increments are independent of past information. |
| `s` in `brownian.indep_sub` | standing | Every earlier time. |
| `t` in `brownian.indep_sub` | standing | Every later time. |
| `s ≤ t` in `brownian.indep_sub` | standing | The time order in independent increments. |
| `measurable_brownian` | standing | The source's jointly measurable continuous Brownian version. |
| `ae_continuous_brownian` | standing | Continuous Brownian paths off one null set. |
| `measurable` | standing | Joint measurability of the SDE solution. |
| `adapted` | source | (5.2.4), inherited through Definition 7.1.1. |
| `ae_continuousOn` | source | Continuous solution paths, with the half-line starting at zero here. |
| `lintegral_sq_lt_top` | source | (5.2.5), on every finite horizon. |
| `T` in `lintegral_sq_lt_top` | source | An arbitrary finite nonnegative horizon. |
| `ae_eq` | source | The integral SDE, coordinate by coordinate. |
| `t` in `ae_eq` | source | Every time after the initial time. |
| `t ≥ s` in `ae_eq` | source | The equation's time interval. |
| `i` in `ae_eq` | typing | Coordinate form of the vector identity. |
| `j` in the finite stochastic-integral sum | typing | Coordinate form of multiplication by the diffusion matrix. |
| `itoClassW`: joint measurability conjunct | source | Section 3.3, the measurable integrands. |
| `itoClassW`: adaptedness conjunct | source | Section 3.3, nonanticipating integrands. |
| `itoClassW`: a.s. finite square-time integral conjunct | source | Section 3.3's local square-integrability condition. |
| `ElementaryGen` parameter `ℱ` | standing | The same nonanticipating filtration. |
| `ElementaryGen` parameter `S` | source | Left endpoint of the elementary-integral interval. |
| `ElementaryGen` parameter `T` | source | Right endpoint of that interval. |
| `ElementaryGen.a` | source | The elementary step's left endpoint. |
| `ElementaryGen.b` | source | The elementary step's right endpoint. |
| `ElementaryGen.e` | source | Its random coefficient, (3.1.9). |
| `ElementaryGen.le_a` | source | `S ≤ a`. |
| `ElementaryGen.a_le_b` | source | `a ≤ b`. |
| `ElementaryGen.b_le` | source | `b ≤ T`. |
| `ElementaryGen.measurable_e` | source | The coefficient is measurable at its left endpoint. |
| `ElementaryGen.bounded_e` | source | Bounded elementary approximants, Section 3.1's construction. |
| Bound `C` in `bounded_e` | source | One bound for the fixed elementary coefficient. |
| `ω` in `bounded_e` | source | The coefficient bound holds for every sample. |
| Approximation sequence `φ : ℕ → (ElementaryGen ℱ S T →₀ ℝ)` in `itoIntegralW` | source | Section 3.3's elementary approximation. |
| Limit variable `X : Ω → ℝ` in `itoIntegralW` | source | The limit in probability defining the stochastic integral. |
| `ε > 0` in the approximation condition | typing | The definition of convergence in probability. |

The project's fields are in `lean/AnalysisBase/Spec/Stochastic/ItoDiffusion.lean:55`,
`lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotionMultidim.lean:42`,
`lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean:39`, and
`lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:85`.
The inherited real Brownian `hasLaw` field quantifies all finite time sets;
`iIndepFun_coord` also forces `P` to be a probability measure, even when the
noise dimension is zero. This last point follows from
`Mathlib/Probability/Independence/Basic.lean:789`,
`iIndepFun.isProbabilityMeasure`: the empty independence intersection has
measure one. Thus omission of an explicit `[IsProbabilityMeasure P]` is not
a normalization loophole.

The `itoClassW` rows describe the integral's defining domain, not extra explicit
hypotheses of the target theorems. They follow for `σ(X)` on each bounded
interval: Lipschitz coefficients have linear growth, and (5.2.5) gives finite
expected square-time norm. Measurability and adaptedness pass to the coefficient
composition. The drift is time-integrable by the same growth estimate and
Cauchy–Schwarz. Therefore neither the stochastic integral's zero fallback nor
the Bochner integral's nonintegrable zero is being used to create spurious
solutions. The existence and uniqueness of the W-integral are mathematical
facts of the source construction; these statements are not a kernel replay of
their implementations.

## Mathematical checks and permitted generality

The generalized path results are justified independently of the intended
implementation. Translation t=a+r sends the positive exit-time set of the
shifted path to the exit-time set after a, so the infima translate; the two
indicators remove the infinite case. For finite τ_G>0, the path before τ_G
is in G, and continuity puts its endpoint in closure G, hence H; for τ_G=0
the exit-after-exit identity is an identity. If the starting point lies in G,
the endpoint lies in closure G and cannot lie in interior G, which proves
frontier membership. These proofs use no metric, compactness, measurability
of g, or stochastic assumption, so their abstract carriers are justified by
`plan.md` section 14 rather than by an unrecorded claim that the source already
uses arbitrary topological spaces.

For O, start inside the open set and use a closed exhaustion or distances to
the complement on each compact time interval. For B, M, and Z, a continuous
path in a Polish state space is encoded by countably many evaluations; the
event of an exit before t is the projection of a Borel set of codes and times.
It is analytic and universally measurable, hence a.e. measurable for each
finite measure. Right continuity and inclusion of all null sets turn the
pre-t events into the ≤t stopping-time events. Evaluation at the finite exit
time is measurable in the same completion; evaluation at infinity in Z can
be patched by any **specified fixed finite time**. This last extension is a
valid theorem, but is exactly what item 7 fails to state. These arguments
justify the Polish/finite-measure setting; they do not prove an assertion
about a nonexistent exit position.

For A and V, τ_G≤τ_H<∞ a.s. The shift identity and closure inclusion show
that leaving H from the path shifted at τ_G happens after the remaining
outer exit time. The strong Markov path-law identity says that the shifted
path law is the mixture of the laws started at X_{τ_G}. Apply it first to the
finite-exit event to obtain A, and then to the bounded exit observable to
obtain V. Continuous paths and x∈G put the harmonic measure on frontier G.
Compactness of closure G is not used in any of these steps. The arguments
also explain why no joint measurability hypothesis on the selected family
Y in the starting point is needed: uniqueness in law determines the Borel
path-law kernel, and the universally measurable exit functional is integrated
against it. This is a concrete proof of the larger setting, not an assumption
of the desired conclusion.

### Definitions: separate checks

* **Body — PASS for `firstExitTime`.** The infimum of the embedded set of
  strictly later times outside H is exactly the source's infimum.
* **Carrier/type — PASS for the exit time.** `WithTop ℝ≥0` includes infinity
  and the infimum of the empty set is top. Time zero and immediate exit are
  retained; `t>a` is not replaced by `t≥a`.
* **Representative independence — PASS for the meaningful random variables.**
  Equal paths give equal exit times. Modification on a single P-null set of
  whole paths changes neither exit laws nor expectations. Timewise-a.e.
  equality alone is not being silently used without continuous versions.
* **Characterization — FAIL for Z as an exit-location assertion.** Z represents
  a totalized evaluation, not an actual exit location when τ=∞, as the
  counterexample shows. The time itself and the finite-time boundary result
  correctly characterize the source objects.
* **Arbitrary choice — FAIL in item 7's advertised interpretation; harmless in
  the final mean-value formula.** `untopA` chooses a finite time at infinity.
  In S it is masked by the indicator. In V it is never used off a null set
  for the starting process, and A removes the problematic boundary starting
  points for harmonic-measure-almost every y. In Z no such mask or
  finite-exit assumption is present.

For the `IsItoDiffusion` bundle, body, finite-dimensional carrier,
a.e.-representative independence, characterization under its full fields,
and choice independence all pass in these statements. The finite-horizon
square-integrability and Brownian conditions rule out the totalized
stochastic-integral fallback, as explained with the expanded field table.
The harmonic measure is the actual pushforward probability law, with
support in the frontier where asserted; it has no arbitrary measure witness.

### Vacuity, constants, readability, weak targets, and traps

The hypotheses are satisfiable. For example take a genuine Brownian driver,
n=m=1, b=1, σ=0, X_t^y=y+t, G=(-1,1), H=(-2,2), x=0, and a nonzero bounded
Borel observable. The relevant exit times are 1 and 2, the harmonic measure
is the unit mass at 1, and both sides of V equal f(2). This is a mathematical
witness; I do not claim a compiled Lean witness. The general topology results
also have elementary continuous-path examples. Zero-dimensional instances
which cannot meet a finite-exit premise are excluded by that premise, rather
than making the entire statement empty.

There is no existential conclusion constant. D and M belong respectively to
the fixed coefficient and observable hypotheses. All measures, functions,
exit points, and equality values are fixed by the input process/laws; the
only arbitrary value is the explicitly identified untopA fallback. The main
result contains the full boundary integral, not just a pathwise lemma.
Statements 3, 6, 7, and 8 are explained auxiliary consequences, not numbered
source results. Adding them does not replace (7.2.8) or (7.2.9).

The targets remain in standard mathematical language: adaptedness, Borel
sets, continuous paths, null-set completion, and finite exit. No density
claim conflates compact support with support inside an open set. There is no
L-infinity duality identification, L1 weak compactness step, or infinite-
dimensional vector integration without completeness. All expectations here
are real-valued. Boundedness plus completed measurability ensures the
expectations in V are genuine integrals; the failure above is about the
meaning of the sampled time, not an unnoticed nonintegrable Bochner zero.

`mfg.py coherence` reported `1839 notes, 0 problems`, with only its aggregate
notice that 441 upstream declarations lack notes. It printed no zero-argument
Prop warning for these statements. I inspected the closure described above;
no argument-free Prop is assumed and no conclusion is hidden as an opaque
bundle field.

## Validation

No other system's comparison or seeded-audit fixture was read. Only this
comparison and the separately assigned harmonic-extension comparison were
written. `mfg.py audit-form` was run on both comparisons; this is a form check,
not compilation or a proof check.
