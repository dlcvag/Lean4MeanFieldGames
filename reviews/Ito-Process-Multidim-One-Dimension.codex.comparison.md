# Fidelity comparison: Ito-Process-Multidim-One-Dimension

## Source premises (recorded first)

Source premises reconstructed before opening the note body, Lean or challenge: Øksendal, literature/books/foundations/Oksendal2003.pdf, Definition 4.1.1, p. 44, and section 4.2, pp. 48–49, (4.2.1)–(4.2.3). Fix a probability space, Brownian motion and a compatible filtration H. Scalar Ito processes have X_t=X_0+∫₀ᵗu ds+∫₀ᵗv dB. Drift is adapted with locally absolutely integrable paths almost surely; diffusion lies in W_H, jointly measurable and adapted with locally square-integrable paths almost surely. All t≥0 are covered. The vector definition imposes those conditions on each drift and matrix entry and sums the stochastic integrals over noise coordinates. For n=m=1 that sum has one term and both definitions agree. This equivalence is a consequence of the definitions, not a separately printed theorem. An L²-in-expectation construction is more restrictive than the source's local W_H formulation and must be explicitly disclosed.

## Verdict and comparison

Verdict: PASS

This is the explicitly declared project consistency lemma, not a purported theorem printed in Øksendal. It compares the two project predicates with n=m=1. The source's single equation is recovered from the vector system by reducing a singleton sum. The Statement names the linked project definitions, and the Fidelity section expressly discloses that B is unrestricted. It therefore does not assert that every arbitrary driving function is Brownian or that its selected integral has the source's stochastic interpretation.

Checked `Challenges/AnalysisBase/Stochastic/ItoProcessMultidimOne.lean:29`, `lean/AnalysisBase/Spec/Stochastic/ItoProcess.lean:53`, `lean/AnalysisBase/Spec/Stochastic/ItoProcessMultidim.lean:53`, and their shared `ItoIntegralW` dependency. The Lean conclusion is the full iff for the same X, u, v, B, ℱ and P, with the unique coordinates `u 0`, `v 0 0`, `X t ω 0`, and `B t ω 0`. No quantifier switches, new drift/diffusion witnesses, or loss of one direction occur.

The initial source-premises warning about possible L² restrictions was checked: the actual structures use `itoClassW`, with a.s. pathwise square integrability, not finite expected square integral. The lower integrals and countable horizons give the source's local condition. Joint measurability of drift is explicitly authorized by ST3 in `docs/STOCHASTIC_PLAN.md`; `docs/SPEC_CHANGES.md`, entry of 19 December 2026 on this point, confirms the ruling. ST4 retains the existing modification-level predicate and places continuous-path/adaptedness/measurability assumptions on X in the Itô-formula theorems instead. This iff does not upgrade a modification to an indistinguishable continuous version.

## Binder and hypothesis inventory

There are no outer proof hypotheses. Rows below also expand every field of the two predicates in the conclusion and the project-defined elementary bundles used by their integral. Source classification for an internal field describes its mathematical role in the source; it does not assert that the field is an outer assumption of the iff.

| Binder or hypothesis | Classification |
|---|---|
| `Ω : Type*`, universe level | typing |
| `mΩ : MeasurableSpace Ω` | standing |
| `X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)` | source |
| `u : Fin 1 → ℝ≥0 → Ω → ℝ` | source |
| `v : Fin 1 → Fin 1 → ℝ≥0 → Ω → ℝ` | source |
| `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)`, unrestricted | ruled (plan.md section 7, project consistency lemma; proof below) |
| `ℱ : Filtration ℝ≥0 mΩ` | standing |
| Filtration's sigma algebras, monotonicity and containment in `mΩ` | standing |
| `P : Measure Ω`, unrestricted | ruled (plan.md section 14, measure-theoretic generalization; proof below) |
| Fixed dimensions n=m=1 and the unique `Fin 1` index 0 | source |
| Multidimensional `mem_itoClassW : ∀ i j T, v i j ∈ itoClassW ℱ P 0 T` | source |
| Scalar `mem_itoClassW : ∀ T, v ∈ itoClassW ℱ P 0 T` | source |
| Multidimensional `measurable_drift : ∀ i, Measurable (uncurry (u i))` | ruled (owner’s recorded decision in docs/STOCHASTIC_PLAN.md, ST3; docs/SPEC_CHANGES.md, 19 December 2026 confirmation) |
| Scalar `measurable_drift : Measurable (uncurry u)` | ruled (owner’s recorded decision in docs/STOCHASTIC_PLAN.md, ST3) |
| Multidimensional `adapted_drift : ∀ i, Adapted ℱ (u i)` | source |
| Scalar `adapted_drift : Adapted ℱ u` | source |
| Multidimensional `ae_lintegral_drift_lt_top : ∀ i, ∀ᵐ ω, ∀ t, ∫⁻ s, norm(u_i) < ∞` | source |
| Scalar `ae_lintegral_drift_lt_top : ∀ᵐ ω, ∀ t, ∫⁻ s, norm(u) < ∞` | source |
| Multidimensional `ae_eq : ∀ i t, X_i(t) =ᵐ[P] X_i(0)+drift+Σ_j integral_j` | ruled (owner’s recorded decision in docs/STOCHASTIC_PLAN.md, ST4, retained modification-level predicate) |
| Scalar `ae_eq : ∀ t, X(t) =ᵐ[P] X(0)+drift+integral` | ruled (owner’s recorded decision in docs/STOCHASTIC_PLAN.md, ST4) |
| `itoClassW` process f, interval endpoints S,T and joint measurability | source |
| `itoClassW` adaptedness, at every time | source |
| `itoClassW` a.e. finite lower integral of `ofReal (f²)` | source |
| `itoIntegralW` candidate limit `Y : Ω → ℝ` | source |
| `itoIntegralW` approximating sequence `φ : ℕ → (ElementaryGen ℱ S T →₀ ℝ)` | source |
| For every real ε>0, probability of squared approximation error integral at least ε tends to zero | source |
| `TendstoInMeasure P (elementaryIntegral ... (φ n)) atTop Y` | source |
| `ElementaryGen.a : ℝ≥0` | source |
| `ElementaryGen.b : ℝ≥0` | source |
| `ElementaryGen.e : Ω → ℝ` | source |
| `ElementaryGen.le_a : S ≤ a` | source |
| `ElementaryGen.a_le_b : a ≤ b` | source |
| `ElementaryGen.b_le : b ≤ T` | source |
| `ElementaryGen.measurable_e : Measurable[ℱ a] e` | source |
| `ElementaryGen.bounded_e : ∃ C, ∀ ω, abs (e ω) ≤ C` | source |
| Finite scalar coefficients for `elementaryIntegral`'s linear combination | typing |
| `ElementaryGen.integral`'s `MemLp (e*(B_b-B_a)) 2 P` branch test | typing |

## Definition checks, with the scope of each verdict

Body: PASS for the consistency statement. Both structures have the same five conditions. The only difference is quantification over i,j and a sum over j. `itoClassW` requires joint measurability, adaptedness, and a genuinely finite nonnegative lower integral a.s. for each horizon. The drift condition places all t inside the a.e. quantifier. For diffusion, a countable intersection over integer horizons and monotonicity of the lower integral place all t inside a single full-measure set; including T=0 is harmless.

Carrier/type: PASS. A real vector on `Fin 1` is isomorphic to R, and a 1×1 family of real processes is one real process. The target does not rely on arbitrary normed vector spaces, completeness not supplied by the types, or an accidental zero-dimensional carrier.

Representative independence: PASS for the asserted equivalence. Drift and diffusion are actual jointly measurable/adapted functions, not quotient elements whose representatives are silently presumed adapted. The process equation is a.e. at each fixed time on both sides. The underlying W-integral is a chosen random function; in the Brownian source setting the usual uniqueness of limits in probability gives a.e. independence from approximation choices. For arbitrary B that uniqueness is not established by this target and is not needed: the two sides call the *same* definition with exactly the same arguments.

Characterization: PASS as an equivalence of the two expressly named project predicates, with the recorded ST3/ST4 conventions. It is not a new unconditional characterization of the source's continuous adapted processes. For example, take X_t(ω)=1_{t=ω} on Ω=(0,1) with Lebesgue probability, u=v=0 and a genuine Brownian driver on a product space. Each fixed-time X_t is a.e. zero, but sample paths have a spike. Such a modification satisfies the a.e.-per-time equation after choosing the zero stochastic integral class, yet is not indistinguishable from the continuous zero process. The same issue exists on both sides, is disclosed in the linked `Ito-Process` note, and is why ST4 keeps continuous versions as separate hypotheses. This example tests the scope; it is not a counterexample to the iff.

Arbitrary choice/junk: PASS for this target, with an explicit limitation. `itoIntegralW` uses `h.choose` if an approximating sequence and probability limit exist, and zero otherwise. `ElementaryGen.integral` uses zero if the coefficient-increment product fails to be L²; arbitrary B and P can activate these conventions. No Brownian hypothesis is available here to rule them out. Nevertheless the sole stochastic-integral term on each side has the same B coordinate, filtration, measure, endpoints and diffusion. Even an arbitrary chosen value or fallback is identical on both sides. The iff never asserts that this value is the source's integral for non-Brownian B. In the source Brownian setting the bounded generator integrals are genuinely L², and the W approximation/uniqueness theory gives their standard interpretation.

For the ordinary drift integral, joint measurability gives measurable sections and the lower absolute-integral bound gives pathwise integrability off a common null set. Thus the source interpretation of this term does not use a nonintegrable Bochner zero. Time measure is ordinary restricted Lebesgue measure. Non-s-finite product-measure conventions in other elementary embeddings are not used to turn this iff into an assertion of stochastic convergence.

## Independent proof and dependencies of witnesses

Given a multidimensional structure, evaluate its fields at i=0 and j=0. Its drift fields are the required scalar fields. For each t, the equation's sum over `Fin 1` reduces to the term for j=0, exactly `itoIntegralW (fun s ω => B s ω 0) ℱ P 0 t (v 0 0)`. This constructs the scalar structure.

Conversely, from the scalar structure, every i,j in `Fin 1` equals zero, so transport each field to these indices. The same singleton-sum identity proves the vector coordinate equation. These arguments work for any P and any B; no measure finiteness, Gaussian property or assertion about the selected integral's value is needed. This is the proof sketch authorizing the stated generality under plan.md section 14. There are no new constants or existential coefficient witnesses. The converted structure depends only on the input structure; u and v are fixed, not replaced by different processes.

For non-vacuity, in the source probability setting choose zero drift and diffusion and X=0. The zero elementary approximation converges to zero, and probability-limit uniqueness makes the chosen integral zero a.e.; both structures are inhabited. With deterministic drift u=1, v=0 and X_t=t, both structures give a nonconstant example. These are mathematical witnesses, not claimed compiled Lean constructions in this checkout.

## Readability, target strength and known traps

The theorem says that a scalar system written with singleton coordinates is the scalar system written in R. Its purpose and limitation are explicit. It is not substituted for Itô's formula, W-integral existence or continuity of a selected version. There is no derivative, compact-support assertion, L∞ duality claim, weak L¹ compactness argument or division by zero. The only choice-sensitive operation has been checked directly on both sides.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It reported two global problems: the built book edition and built status edition are out of date. It also reported 430 upstream declarations without notes. It printed no statement-specific warning, in particular no argument-free `Prop` warning for this target. Those book problems were not repaired, because this audit may change only its comparisons. Direct inspection of the definitions found no fixed proposition smuggled in as a hypothesis.

The named target declarations are currently in the indicated challenge, with `sorry`; no corresponding solution module exists under `lean/AnalysisBase/Stochastic` in this checkout. This is a fidelity verdict on the statements, not certification of implemented proofs. No build, audit recording, approval, or Git write was performed. No other comparison or seeded-test expectation was read.

The source was checked in the local registered PDF; `MR2001996` resolves to the sixth edition, 2003, in `bibliography/mfgv10_nn.bib`. Source premises above were written before opening the note body, challenge or specification. `mfg.py audit-form` was run on all four requested comparisons and accepted each form (PASS).
