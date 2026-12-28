# Fidelity comparison — Interval-Sobolev-Space

Auditor: codex (OpenAI), 2026-12-03. No other comparison was read.

## Source premises recorded before opening Lean

Source checked in the main checkout at `literature/books/foundations/Brezis2011.pdf`; this worktree has no `literature/` directory. The bibliography key was checked against `bibliography/mfgv10_nn.bib`.

Brezis §8.2, printed pp. 202–204: I=(a,b) is an open interval, possibly unbounded; real scalars and Lebesgue measure are standing conventions. For every exponent 1≤p≤∞ and every u∈Lᵖ(I), membership in W^{1,p} means existence of g∈Lᵖ(I) such that ∫uφ′=−∫gφ for every φ∈C¹_c(I). The derivative is unique almost everywhere, not pointwise. The norm is ‖u‖p+‖g‖p. H¹ uses instead the square-root sum-of-squares norm and the sum of the two L² inner products.

## Binder and hypothesis inventory

Repeated names below refer to each occurrence in the listed declarations; bound variables in defining predicates and conclusions are included. Proof-local variables are not additional statement assumptions.

| Binder or hypothesis | Classification |
|---|---|
| I : Opens ℝ (every general-domain declaration) — ruling: docs/SPEC_CHANGES.md, 2 December 2026, interval Sobolev carrier; pending_decisions.md, R4; plan.md section 14 | ruled |
| Opens.carrier : Set ℝ | typing |
| Opens.is_open' : IsOpen carrier | source |
| real scalars, Lebesgue measure restricted to I | standing |
| p : ℝ≥0∞ (exponent parameter) | source |
| [Fact (1 ≤ p)] and its field Fact.out | source |
| test variable φ : ℝ → ℝ (or C1Test.toFun) | source |
| C1Test.contDiff / test premise ContDiff ℝ 1 φ | source |
| C1Test.hasCompactSupport / test premise HasCompactSupport φ | source |
| C1Test.tsupport_subset / test premise tsupport φ ⊆ I | source |
| jet value coordinate x.fst : Lp ℝ p (volume.restrict I) | source |
| jet derivative coordinate x.snd : Lp ℝ p (volume.restrict I) | source |
| graph membership: weak identity for every admitted test φ | source |
| Submodule.carrier: set defined by the weak identities | source |
| Submodule.zero_mem': zero satisfies the identities | typing |
| Submodule.add_mem': closure under addition | typing |
| Submodule.smul_mem': closure under real scalar multiplication | typing |
| subtype val: underlying jet; property: membership in its submodule | typing |
| HasWeakDeriv arguments u : ℝ → ℝ | source |
| HasWeakDeriv arguments g : ℝ → ℝ | source |
| HasWeakDeriv first conjunct LocallyIntegrableOn u I volume | standing |
| HasWeakDeriv second conjunct LocallyIntegrableOn g I volume | standing |
| HasWeakDeriv universal test identity (third conjunct) | source |
| testPairing ψ : ℝ → ℝ | source |
| testPairing hψ_cont : Continuous ψ | source |
| testPairing hψ_supp : HasCompactSupport ψ | source |
| testPairing input Lᵖ class | source |
| integrableOn_mul h : HasWeakDeriv I u g | source |
| integrableOn_mul hφ : ContDiff ℝ 1 φ | source |
| integrableOn_mul hφ_supp : HasCompactSupport φ | source |
| integrableOn_mul hφ_sub : tsupport φ ⊆ I | source |
| hasWeakDeriv_congr u₁ : ℝ → ℝ | source |
| hasWeakDeriv_congr u₂ : ℝ → ℝ | source |
| hasWeakDeriv_congr g₁ : ℝ → ℝ | source |
| hasWeakDeriv_congr g₂ : ℝ → ℝ | source |
| hu : u₁ = u₂ almost everywhere on I | source |
| hg : g₁ = g₂ almost everywhere on I | source |
| hasWeakDeriv_Ioo_iff a : ℝ | source |
| hasWeakDeriv_Ioo_iff b : ℝ | source |
| hab : a ≤ b (including the harmless empty interval) — ruling: plan.md section 14 | ruled |
| hp : 1 ≤ p | source |
| hu : MemLp u p on (a,b) | source |
| hg : MemLp g p on (a,b) | source |
| HasWeakDeriv.unique u : ℝ → ℝ | source |
| HasWeakDeriv.unique g₁ : ℝ → ℝ | source |
| HasWeakDeriv.unique g₂ : ℝ → ℝ | source |
| h₁ : HasWeakDeriv I u g₁ | source |
| h₂ : HasWeakDeriv I u g₂ | source |
| norm_eq / hasWeakDeriv u : W1p I p | source |
| mem_weakDerivGraph_iff u : Ambient I p | source |
| ofWeakDeriv and its projection identities u : ℝ → ℝ | source |
| ofWeakDeriv and its projection identities g : ℝ → ℝ | source |
| hu : MemLp u p on I (each constructor/projection identity) | source |
| hg : MemLp g p on I (each constructor/projection identity) | source |
| h : HasWeakDeriv I u g (each constructor/projection identity) | source |
| value_injective universally quantified u : W1p I p | source |
| value_injective universally quantified v : W1p I p | source |
| value_injective equality value u = value v | source |
| C1Test.mk arguments: toFun, contDiff, hasCompactSupport, tsupport_subset (each field listed above) | typing |
| C1Test.toFun and instCoeFunC1Test input φ : C1Test I | typing |

## Source against note, and the open-set setting

Brezis starts with an open interval; the note explicitly states an open subset of ℝ. This is a real generalization, not a claim that every open set is an interval. The recorded carrier change in `docs/SPEC_CHANGES.md` (2 December 2026) implements R4 using `Opens ℝ`; section 14 also permits open Euclidean domains. The sentence “as in Brezis” should be read as referring to openness, not to connectedness.

Independent justification of this generalization: compactly supported tests on an open subset of ℝ extend by zero to global C¹ functions. On every compact subset, Lᵖ functions with p≥1 are integrable by Hölder; test products therefore are integrable even on unbounded I. Vanishing against all smooth compact tests gives equality almost everywhere locally, hence on I by a countable cover. Each test identity is a continuous linear condition on the Lᵖ product, so their common kernel is closed. Restricted Lebesgue measure is σ-finite, and finite-p Lᵖ is separable; for 1<p<∞ it is reflexive. Closed-subspace, product, and Hilbert arguments thus require no connectedness. This retains concrete one-dimensional geometry and serves the same Sobolev carriers used by the dual results. The empty open set gives the legitimate zero space and does not render the nonempty cases vacuous.

## Definitions and traps

Body: PASS. The weak identity has the correct minus sign, and both coordinates really are Lᵖ classes. Carrier/type: PASS. `WithLp 1` gives the sum norm, not the usual maximum norm of an unwrapped product. Representative independence: PASS. Integrals, Lᵖ norms and weak identities are unchanged by equality almost everywhere on I. Characterization: PASS. The identity tests exactly C¹_c(I); openness gives uniqueness of the derivative class, so the jet model identifies with the source's subspace of Lᵖ. Arbitrary-choice dependence: PASS. No fallback derivative is selected; the second coordinate is constrained by all tests. Lᵖ coercions may select representatives, but all assertions are invariant under that selection.

The test-support condition is `tsupport φ ⊆ I` in addition to compact support in ℝ; compactness for a restricted measure is not being substituted for C¹_c(I). Test derivatives exist everywhere by `ContDiff ℝ 1`. Hölder with bounded compactly supported tests prevents default-zero integrals. The zero jet on (0,1), p=2 is a witness; a nonzero compactly supported smooth bump with its ordinary derivative gives a nonzero example. No division or arbitrary supremum is used. These are readable standard Sobolev objects, not claims conditional on a disguised desired conclusion. No vector-valued duality or L¹ weak sequential compactness is asserted.

## Note against Lean and individual declarations

Read `AnalysisBase/Spec/Sobolev/Interval.lean` and `AnalysisBase/Sobolev/IntervalBanach.lean`. `C1Test`, its constructor, coercion and projection preserve all four test fields. `testPairing` uses the genuine conjugate-exponent Lᵖ pairing. `Ambient`, `weakDerivGraph` and `W1p` form precisely the common-kernel sum-norm graph. `value` and `weakDeriv` are continuous linear coordinate projections; `norm_eq` is the sum formula. `mem_weakDerivGraph_iff` supplies the equivalence to the explicitly locally integrable `HasWeakDeriv`; `hasWeakDeriv` specializes it to graph elements. `HasWeakDeriv.integrableOn_mul` states both integrabilities, and `hasWeakDeriv_congr` gives representative invariance. `HasWeakDeriv.unique` gives a.e. equality, not pointwise equality, and `value_injective` consequently identifies the graph with a function space.

`ofWeakDeriv`, `value_ofWeakDeriv` and `weakDeriv_ofWeakDeriv` record exactly the supplied Lᵖ classes, without choosing a new derivative. `hasWeakDeriv_Ioo_iff` changes set integrals to interval integrals using a≤b and the measure-zero endpoints. At a=b both identities and both local-integrability conditions hold on the empty interval, so this disclosed support lemma extension is true. Ambient/IntervalJet admit p<1 at the raw type level, but the Sobolev graph and its normed API require p≥1; the note claims no normed-space theorem at p<1.

For the bare-function predicate local integrability is the conventional distributional prerequisite; it is automatic on the Lᵖ inputs used to characterize W^{1,p}. Thus it adds no restriction to Brezis's Sobolev space. Every theorem is either the advertised characterization or a direct API consequence. No witness or constant is required to be uniform beyond its displayed input data.

## Mechanical checks and limits

`python3 tools/mfg.py coherence` was attempted without `--write`. It failed before producing warnings: `PermissionError` opening `~/WorkLocal/lean4mfg/memory.lock`. I did not bypass the shared lock or claim a successful coherence run. I inspected the warning rule in `tools/coherence.py` (`disguised_theorems`) and the relevant local definitions directly: no argument-free project `Prop` used as an assumed hidden theorem was found. This is a manual check, not an exhaustive exported-closure warning report. No compilation, audit recording, approval, or git write was performed.

Verdict: PASS

All twenty-two requested declarations describe the source Sobolev space and its representative-safe graph API, with the recorded open-set extension. No challenge was supplied or required for this definition audit.
