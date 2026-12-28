# Fidelity comparison — Interval-Sobolev-Zero-Dual

Auditor: codex (OpenAI), 2026-12-03. No other comparison was read.

## Source premises recorded before opening Lean

Source checked in the main checkout at `literature/books/foundations/Brezis2011.pdf`; this worktree has no `literature/` directory. The bibliography key was checked against `bibliography/mfgv10_nn.bib`.

Brezis §8.2, printed pp. 202–204: I=(a,b) is an open interval, possibly unbounded; real scalars and Lebesgue measure are standing conventions. For every exponent 1≤p≤∞ and every u∈Lᵖ(I), membership in W^{1,p} means existence of g∈Lᵖ(I) such that ∫uφ′=−∫gφ for every φ∈C¹_c(I). The derivative is unique almost everywhere, not pointwise. The norm is ‖u‖p+‖g‖p. H¹ uses instead the square-root sum-of-squares norm and the sum of the two L² inner products. Section 8.3, pp. 217,219–220: for 1≤p<∞, W_0^{1,p} is the closure of C¹_c(I). For every F in its continuous dual, Proposition 8.14 produces f₀,f₁∈Lᵖ′(I) with F(u)=∫f₀u+∫f₁u′ for every u and ‖F‖=max(‖f₀‖,‖f₁‖). Densities may depend on F,I,p and are not unique (Remark 19). Any fixed pair gives one unique functional, by Hölder; this converse also makes sense at p=∞ if a carrier is separately defined.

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
| hp_top : p ≠ ⊤ in representation only | source |
| F : StrongDual ℝ of the indicated Sobolev subspace (representation) | source |
| existential f₀ : Lp ℝ (conjExponent p) on I | source |
| existential f₁ : Lp ℝ (conjExponent p) on I | source |
| v in the representation, universally quantified after f₀,f₁ | source |
| converse given f₀ : Lp ℝ (conjExponent p) on I | source |
| converse given f₁ : Lp ℝ (conjExponent p) on I | source |
| converse ∃! F : StrongDual of the subspace | source |
| v in the defining identity of this F | source |
| arbitrary F in the converse norm bound | source |
| hypothesis: for every v, F v equals the two specified integrals | source |
| v quantified inside that hypothesis | source |
| q=conjExponent p (including q=∞ when p=1) | standing |
| integration variable x : ℝ | typing |
| converse p=∞ extension — ruling: plan.md section 14 | ruled |
| zero-space test-jet existential φ | source |
| test-jet value a.e. equality | source |
| test-jet derivative a.e. equality | source |
| zero carrier: closure of linear span of these jets | source |
| p=∞ closure carrier (not Brezis zero-trace space) — ruling: plan.md section 14 | ruled |

## Source against note, and the open-set setting

Brezis starts with an open interval; the note explicitly states an open subset of ℝ. This is a real generalization, not a claim that every open set is an interval. The recorded carrier change in `docs/SPEC_CHANGES.md` (2 December 2026) implements R4 using `Opens ℝ`; section 14 also permits open Euclidean domains. The sentence “as in Brezis” should be read as referring to openness, not to connectedness.

Independent justification of this generalization: compactly supported tests on an open subset of ℝ extend by zero to global C¹ functions. On every compact subset, Lᵖ functions with p≥1 are integrable by Hölder; test products therefore are integrable even on unbounded I. Vanishing against all smooth compact tests gives equality almost everywhere locally, hence on I by a countable cover. Each test identity is a continuous linear condition on the Lᵖ product, so their common kernel is closed. Restricted Lebesgue measure is σ-finite, and finite-p Lᵖ is separable; for 1<p<∞ it is reflexive. Closed-subspace, product, and Hilbert arguments thus require no connectedness. This retains concrete one-dimensional geometry and serves the same Sobolev carriers used by the dual results. The empty open set gives the legitimate zero space and does not render the nonempty cases vacuous.

## Definitions and traps

Body: PASS. The weak identity has the correct minus sign, and both coordinates really are Lᵖ classes. Carrier/type: PASS. `WithLp 1` gives the sum norm, not the usual maximum norm of an unwrapped product. Representative independence: PASS. Integrals, Lᵖ norms and weak identities are unchanged by equality almost everywhere on I. Characterization: PASS. The identity tests exactly C¹_c(I); openness gives uniqueness of the derivative class, so the jet model identifies with the source's subspace of Lᵖ. Arbitrary-choice dependence: PASS. No fallback derivative is selected; the second coordinate is constrained by all tests. Lᵖ coercions may select representatives, but all assertions are invariant under that selection.

The test-support condition is `tsupport φ ⊆ I` in addition to compact support in ℝ; compactness for a restricted measure is not being substituted for C¹_c(I). Test derivatives exist everywhere by `ContDiff ℝ 1`. Hölder with bounded compactly supported tests prevents default-zero integrals. The zero jet on (0,1), p=2 is a witness; a nonzero compactly supported smooth bump with its ordinary derivative gives a nonzero example. No division or arbitrary supremum is used. These are readable standard Sobolev objects, not claims conditional on a disguised desired conclusion. No vector-valued duality or L¹ weak sequential compactness is asserted.

## Source against note, note against Lean, and proof sketch

Read both named public theorems in `IntervalDual.lean` and their carrier definitions. The representation has the order ∀F ∃f₀ f₁ ∀v: the densities may depend on I,p,F but not v. Both product integrabilities are explicitly concluded. The exact norm is the maximum of the two density norms because the primal uses the sum norm. The converse fixes the densities first and asserts existence and uniqueness of the functional defined by that formula; a second universally quantified implication supplies its norm bound. It does not assert uniqueness of densities, which would contradict Brezis's Remark 19.

For completeness of the comparison, the source's converse and the exact norm in the full-space variant follow directly from its displayed proof: extend F to the Lᵖ sum-product by real Hahn–Banach with unchanged norm, split into coordinate functionals and apply σ-finite scalar Lᵖ duality. The dual norm of the sum-product is max. For the converse, Hölder gives |F(v)|≤‖f₀‖‖v.fst‖+‖f₁‖‖v.snd‖≤max(‖f₀‖,‖f₁‖)‖v‖, and pointwise agreement on all v gives equality of continuous linear maps. The same proof of the converse works at p=∞, q=1 without assuming that every functional on L∞ has a density. This is a legitimate endpoint extension under section 14. No density representation at p=∞ is claimed.

The bare integral identities in the converse are safe: the Lᵖ and Lᵖ′ types already guarantee integrability by Hölder. No chosen representative, derivative fallback or conditional junk norm is used. F=0 with f₀=f₁=0 witnesses nonvacuity; a compactly supported nonzero density in the value coordinate gives a nonzero functional on a suitable bump jet. The exact norm identity asserts existence of a norm-minimizing representing pair, not that every pair has this norm. The source range p=1 is fully retained. These are the desired dual representations and converses, not weaker generic extension lemmas.

The p=∞ zero-space object in the converse is expressly the test-jet closure supplied by the linked definition note. It is a Banach subspace for any p≥1 by closure, and the Hölder converse holds on any such subspace. The argument does not silently identify it with all boundary-vanishing W^{1,∞} functions.

## Mechanical checks and limits

`python3 tools/mfg.py coherence` was attempted without `--write`. It failed before producing warnings: `PermissionError` opening `~/WorkLocal/lean4mfg/memory.lock`. I did not bypass the shared lock or claim a successful coherence run. I inspected the warning rule in `tools/coherence.py` (`disguised_theorems`) and the relevant local definitions directly: no argument-free project `Prop` used as an assumed hidden theorem was found. This is a manual check, not an exhaustive exported-closure warning report. No compilation, audit recording, approval, or git write was performed.

Verdict: PASS

Both the norm-preserving representation and the unique-functional converse match the source/note, including integrability, quantifier order and endpoint restrictions.
