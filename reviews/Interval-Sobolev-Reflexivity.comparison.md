# Fidelity comparison — Interval-Sobolev-Reflexivity

Auditor: codex (OpenAI), 2026-12-03. No other comparison was read.

## Source premises recorded before opening Lean

Source checked in the main checkout at `literature/books/foundations/Brezis2011.pdf`; this worktree has no `literature/` directory. The bibliography key was checked against `bibliography/mfgv10_nn.bib`.

Brezis §8.2, printed pp. 202–204: I=(a,b) is an open interval, possibly unbounded; real scalars and Lebesgue measure are standing conventions. For every exponent 1≤p≤∞ and every u∈Lᵖ(I), membership in W^{1,p} means existence of g∈Lᵖ(I) such that ∫uφ′=−∫gφ for every φ∈C¹_c(I). The derivative is unique almost everywhere, not pointwise. The norm is ‖u‖p+‖g‖p. H¹ uses instead the square-root sum-of-squares norm and the sum of the two L² inner products. Proposition 8.1 asserts reflexivity for every 1<p<∞, using the closed graph in the reflexive product. Neither endpoint is included.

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
| hp : 1 < p | source |
| hp_top : p ≠ ⊤ | source |
| bidual element Φ in Function.Surjective | source |
| preimage u : W1p I p existentially quantified by surjectivity | source |

## Source against note, and the open-set setting

Brezis starts with an open interval; the note explicitly states an open subset of ℝ. This is a real generalization, not a claim that every open set is an interval. The recorded carrier change in `docs/SPEC_CHANGES.md` (2 December 2026) implements R4 using `Opens ℝ`; section 14 also permits open Euclidean domains. The sentence “as in Brezis” should be read as referring to openness, not to connectedness.

Independent justification of this generalization: compactly supported tests on an open subset of ℝ extend by zero to global C¹ functions. On every compact subset, Lᵖ functions with p≥1 are integrable by Hölder; test products therefore are integrable even on unbounded I. Vanishing against all smooth compact tests gives equality almost everywhere locally, hence on I by a countable cover. Each test identity is a continuous linear condition on the Lᵖ product, so their common kernel is closed. Restricted Lebesgue measure is σ-finite, and finite-p Lᵖ is separable; for 1<p<∞ it is reflexive. Closed-subspace, product, and Hilbert arguments thus require no connectedness. This retains concrete one-dimensional geometry and serves the same Sobolev carriers used by the dual results. The empty open set gives the legitimate zero space and does not render the nonempty cases vacuous.

## Definitions and traps

Body: PASS. The weak identity has the correct minus sign, and both coordinates really are Lᵖ classes. Carrier/type: PASS. `WithLp 1` gives the sum norm, not the usual maximum norm of an unwrapped product. Representative independence: PASS. Integrals, Lᵖ norms and weak identities are unchanged by equality almost everywhere on I. Characterization: PASS. The identity tests exactly C¹_c(I); openness gives uniqueness of the derivative class, so the jet model identifies with the source's subspace of Lᵖ. Arbitrary-choice dependence: PASS. No fallback derivative is selected; the second coordinate is constrained by all tests. Lᵖ coercions may select representatives, but all assertions are invariant under that selection.

The test-support condition is `tsupport φ ⊆ I` in addition to compact support in ℝ; compactness for a restricted measure is not being substituted for C¹_c(I). Test derivatives exist everywhere by `ContDiff ℝ 1`. Hölder with bounded compactly supported tests prevents default-zero integrals. The zero jet on (0,1), p=2 is a witness; a nonzero compactly supported smooth bump with its ordinary derivative gives a nonzero example. No division or arbitrary supremum is used. These are readable standard Sobolev objects, not claims conditional on a disguised desired conclusion. No vector-valued duality or L¹ weak sequential compactness is asserted.

## Note against Lean, proof sketch, and conclusion dependence

`reflexive` requires 1<p and p≠∞. Fact(1≤p) is a typeclass packaging of an already implied bound, not an additional restriction. The conclusion is surjectivity of the canonical evaluation map, exactly reflexivity. The product of the two Lᵖ spaces is reflexive, an equivalent product norm preserves this, and the closed graph is reflexive. Each preimage depends on the bidual element and I,p. The endpoints cannot be appended in general: on (0,1) the spaces W^{1,1} and W^{1,∞} are topologically isomorphic to ℝ×L¹ and ℝ×L∞ by u↦(u(0),u′), using integration for the inverse; they are not reflexive. Nothing claims that merely L¹-bounded sequences have weakly convergent subsequences.

Read the named declaration(s) in `IntervalBanach.lean`, including the shared graph definitions. No challenge is specified. These are the full structural assertions for the stated exponent range, not merely estimates or conditional reformulations.

## Mechanical checks and limits

`python3 tools/mfg.py coherence` was attempted without `--write`. It failed before producing warnings: `PermissionError` opening `~/WorkLocal/lean4mfg/memory.lock`. I did not bypass the shared lock or claim a successful coherence run. I inspected the warning rule in `tools/coherence.py` (`disguised_theorems`) and the relevant local definitions directly: no argument-free project `Prop` used as an assumed hidden theorem was found. This is a manual check, not an exhaustive exported-closure warning report. No compilation, audit recording, approval, or git write was performed.

Verdict: PASS

The source assertion, the note and the Lean conclusion agree, with the recorded open-set generalization and the correct exponent range.
