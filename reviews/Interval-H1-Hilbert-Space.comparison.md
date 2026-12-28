# Fidelity comparison — Interval-H1-Hilbert-Space

Auditor: codex (OpenAI), 2026-12-03. No other comparison was read.

## Source premises recorded before opening Lean

Source checked in the main checkout at `literature/books/foundations/Brezis2011.pdf`; this worktree has no `literature/` directory. The bibliography key was checked against `bibliography/mfgv10_nn.bib`.

Brezis §8.2, printed pp. 202–204: I=(a,b) is an open interval, possibly unbounded; real scalars and Lebesgue measure are standing conventions. For every exponent 1≤p≤∞ and every u∈Lᵖ(I), membership in W^{1,p} means existence of g∈Lᵖ(I) such that ∫uφ′=−∫gφ for every φ∈C¹_c(I). The derivative is unique almost everywhere, not pointwise. The norm is ‖u‖p+‖g‖p. H¹ uses instead the square-root sum-of-squares norm and the sum of the two L² inner products. Proposition 8.1 asserts that H¹(I) is a separable Hilbert space, for each such I. No norm equality between the sum norm and the Hilbert norm is asserted.

## Binder and hypothesis inventory

Repeated names below refer to each occurrence in the listed declarations; bound variables in defining predicates and conclusions are included. Proof-local variables are not additional statement assumptions.

| Binder or hypothesis | Classification |
|---|---|
| I : Opens ℝ (every general-domain declaration) — ruling: docs/SPEC_CHANGES.md, 2 December 2026, interval Sobolev carrier; pending_decisions.md, R4; plan.md section 14 | ruled |
| Opens.carrier : Set ℝ | typing |
| Opens.is_open' : IsOpen carrier | source |
| real scalars, Lebesgue measure restricted to I | standing |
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
| fixed p=2 in H1Ambient, h1Graph and H1 | source |
| H1.norm_eq u : H1 I | source |
| H1.inner_eq u : H1 I | source |
| H1.inner_eq v : H1 I | source |
| H1.value_equivW1p u : H1 I | source |
| H1.weakDeriv_equivW1p u : H1 I | source |
| H1.value / H1.weakDeriv input u : H1 I | source |
| H1.equivW1p.toFun u : H1 I | typing |
| H1.equivW1p.invFun v : W1p I 2 | typing |
| H1.equivW1p.left_inv | typing |
| H1.equivW1p.right_inv | typing |
| H1.equivW1p.map_add' (two universally quantified elements) | typing |
| H1.equivW1p.map_smul' (real scalar and element) | typing |
| H1.equivW1p.continuous_toFun | typing |
| H1.equivW1p.continuous_invFun | typing |

## Source against note, and the open-set setting

Brezis starts with an open interval; the note explicitly states an open subset of ℝ. This is a real generalization, not a claim that every open set is an interval. The recorded carrier change in `docs/SPEC_CHANGES.md` (2 December 2026) implements R4 using `Opens ℝ`; section 14 also permits open Euclidean domains. The sentence “as in Brezis” should be read as referring to openness, not to connectedness.

Independent justification of this generalization: compactly supported tests on an open subset of ℝ extend by zero to global C¹ functions. On every compact subset, Lᵖ functions with p≥1 are integrable by Hölder; test products therefore are integrable even on unbounded I. Vanishing against all smooth compact tests gives equality almost everywhere locally, hence on I by a countable cover. Each test identity is a continuous linear condition on the Lᵖ product, so their common kernel is closed. Restricted Lebesgue measure is σ-finite, and finite-p Lᵖ is separable; for 1<p<∞ it is reflexive. Closed-subspace, product, and Hilbert arguments thus require no connectedness. This retains concrete one-dimensional geometry and serves the same Sobolev carriers used by the dual results. The empty open set gives the legitimate zero space and does not render the nonempty cases vacuous.

## Note against Lean and separate definition checks

All fourteen named declarations were read in `IntervalBanach.lean`. `H1Ambient` uses `WithLp 2`, and `h1Graph` is the comap of the p=2 weak graph along the identity-on-coordinates change of product norm. `H1` is that submodule, `H1.value` and `H1.weakDeriv` are its continuous coordinate projections, and `H1.equivW1p` is an explicit two-sided continuous linear equivalence. Its two projection identities preserve the L² classes. `H1.norm_eq` is exactly the square-root sum of squares; `H1.inner_eq` asserts integrability as well as the integral equality. `h1Graph_isClosed`, `h1_complete` and `h1_separableSpace` assert the three advertised structural properties.

Body: PASS for H1Ambient, h1Graph, H1, both projections and the equivalence. Carrier/type: PASS, the inner-product product is used instead of declaring the sum norm Hilbert. Representative independence: PASS, coordinate classes and integrals of products do not change a.e. Characterization: PASS, the comap only changes the norm; it imposes precisely the same distributional derivative relation. Arbitrary choice: PASS, the equivalence and inverse are explicit coordinate maps and choose no derivative. Its linearity, inverse and continuity fields prove structure rather than hide extra hypotheses.

The equivalence is topological linear, not an isometry: for two nonzero coordinates the sum norm differs from the square-root sum-of-squares norm. Closedness transfers through the continuous coordinate equivalence, completeness follows from the closed Hilbert subspace, and separability follows from the second countability of L². Cauchy–Schwarz makes both products integrable and their sum integrable. Zero and nonzero bump jets on (0,1) show nonvacuity. Test-support, derivative and integral safeguards are those specified in the table. No division, spurious L∞ duality, arbitrary choice of representative value, or weak replacement of the Hilbert assertion appears. There are no conclusion constants; all identities hold for every displayed u,v.

## Mechanical checks and limits

`python3 tools/mfg.py coherence` was attempted without `--write`. It failed before producing warnings: `PermissionError` opening `~/WorkLocal/lean4mfg/memory.lock`. I did not bypass the shared lock or claim a successful coherence run. I inspected the warning rule in `tools/coherence.py` (`disguised_theorems`) and the relevant local definitions directly: no argument-free project `Prop` used as an assumed hidden theorem was found. This is a manual check, not an exhaustive exported-closure warning report. No compilation, audit recording, approval, or git write was performed.

Verdict: PASS

The genuine Hilbert norm, inner product, complete separable graph, and continuous equivalence to the sum-norm space agree with Brezis and the note.
