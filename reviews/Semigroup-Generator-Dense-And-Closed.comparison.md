# Fidelity comparison: Semigroup-Generator-Dense-And-Closed

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before implementation inspection

Source checked under `literature/books/foundations/`: Evans2010.pdf, §7.4.1, pp. 434–437, Theorem 2.

For every real Banach X and strongly continuous contraction semigroup S(t), t≥0, S(0)=I, S(t+s)=S(t)S(s), ||S(t)||≤1. Its generator domain consists exactly of u for which (S(h)u-u)/h has a limit as h→0+, and Au is that limit. D(A) is dense in X and the graph is closed in X×X. No global boundedness of A is assumed.

Verdict: PASS

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe levels on the carrier types | typing | Universe polymorphism adds no mathematical hypothesis. |
| X : Type* | standing | Ambient space, universally quantified. |
| [NormedAddCommGroup X] | standing | Normed additive vector-space structure. |
| [NormedSpace ℝ X] | standing | Real/complex scalar structure and, where stated, Hilbert inner product. |
| [CompleteSpace X] | standing | Completeness in the source’s Banach/Hilbert convention. |
| S : ℝ → X →L[ℝ] X | source | Bounded linear operators at nonnegative times; arbitrary negative-time values are typing extension only. |
| hS : IsContractionSemigroup S | source | Explicit source data or assumption. |
| hS.toIsC0Semigroup | source | Inherited bundle of the following three source properties. |
| hS.map_zero : S 0 = id | source | Explicit source data or assumption. |
| hS.map_add : ∀ t s, 0≤t → 0≤s → S(t+s)=S(t)∘S(s) | source | Explicit source data or assumption. |
| t : ℝ in map_add | source | Explicit source data or assumption. |
| s : ℝ in map_add | source | Explicit source data or assumption. |
| 0≤t and 0≤s in map_add | source | Explicit source data or assumption. |
| hS.strong_continuous : ∀ u, ContinuousOn (t↦S(t)u) [0,∞) | source | Explicit source data or assumption. |
| u : X in strong_continuous | source | Explicit source data or assumption. |
| hS.norm_le_one : ∀ t≥0, ‖S t‖≤1 | source | Explicit source data or assumption. |
| t : ℝ and 0≤t in norm_le_one | source | Explicit source data or assumption. |
| Generator domain.carrier: ∃ v, right difference quotient tends to v | source | Exact source domain, an existential definition, not an extra premise. |
| Generator domain.zero_mem' | typing | Proved submodule law, not an assumption. |
| Generator domain.add_mem' | typing | Proved submodule law, not an assumption. |
| Generator domain.smul_mem' | typing | Proved submodule law, not an assumption. |
| Generator toFun.toFun: chosen v on the domain | source | Unique right derivative; uniqueness removes dependence on the choice. |
| Generator toFun.map_add' | typing | Proved linearity, not a hidden hypothesis. |
| Generator toFun.map_smul' | typing | Proved linearity, not a hidden hypothesis. |
| u : X, v : X and t : ℝ in the generator definition | source | For each u, existence of v is tested via all sufficiently small positive t. |

## Comparison and adversarial checks

Source → note: the real Banach space and full strongly continuous contraction-semigroup hypotheses agree with Evans pp.434–436. Both density and graph closedness are retained. Typing S on all ℝ adds no negative-time group law; all source laws and the limit are restricted to nonnegative/positive times.

Note → Lean: implementation `TimeSpaces/SemigroupGenerator.lean:124` asserts exactly `Dense ↑domain ∧ IsClosed`. There is no challenge, as stated in the request; this is a fidelity check of the implementation, not an independent challenge match. The stale generated “no statement” status does not mean the declaration is absent from the file.

Project definitions, inspected in `Spec/TimeSpaces/Semigroup.lean:36–111`: body PASS, the four inherited/own fields are precisely identity, semigroup composition, strong continuity and contraction, with no assumed density or closedness. Carrier/type PASS, bounded linear families and a partially defined linear generator. Representative independence PASS, there is no a.e. quotient and negative times never affect the generator. Characterization PASS, domain membership is exactly existence of the right derivative; upstream LinearPMap.IsClosed means closed graph, equivalent to Evans’s sequential criterion in a metric space. Choice independence PASS: `u.2.choose` selects the limit along the non-bottom filter nhdsWithin(Ioi 0); Hausdorff uniqueness makes every possible selection equal. It cannot choose a value at a point outside the domain. t⁻¹ is only used in a right punctured limit, not evaluated at zero to define the generator.

Own proof check: averaged orbits t⁻¹∫₀ᵗS(s)u ds lie in D(A) and tend to u; continuity and Banach completeness make these genuine Bochner integrals. For graph convergence (u_n,Au_n)→(u,v), pass to the limit in S(t)u_n−u_n=∫₀ᵗS(s)Au_n ds using the contraction bound; divide by t>0 and let t↓0 to identify Au=v. There is no finite-dimensionality or global boundedness hypothesis on A. S(t)=I is a non-vacuous example with D(A)=X and A=0. No existential constant is claimed; approximants depend on S and u. The four known density/duality/weak-L¹ traps are absent.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It printed no statement-specific warning for this item, including no zero-argument Prop warning. The command exited 1 because the built book edition is out of date. Its five task-status warnings concerned FGU/GPSM notes, not this statement; its aggregate upstream-note notice was 388 declarations. This is not a clean global coherence result. No build or kernel replay was performed for this fidelity audit, and no compiled-proof status is claimed here. No other auditor’s comparison or seeded-test fixture was read.

