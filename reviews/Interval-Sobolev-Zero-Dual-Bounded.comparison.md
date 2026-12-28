# Fidelity comparison — Interval-Sobolev-Zero-Dual-Bounded

Auditor: codex (OpenAI), 2026-12-03. No other comparison was read.

## Source premises recorded before opening Lean

Source checked in the main checkout at `literature/books/foundations/Brezis2011.pdf`; this worktree has no `literature/` directory. The bibliography key was checked against `bibliography/mfgv10_nn.bib`.

Brezis §8.2, printed pp. 202–204: I=(a,b) is an open interval, possibly unbounded; real scalars and Lebesgue measure are standing conventions. For every exponent 1≤p≤∞ and every u∈Lᵖ(I), membership in W^{1,p} means existence of g∈Lᵖ(I) such that ∫uφ′=−∫gφ for every φ∈C¹_c(I). The derivative is unique almost everywhere, not pointwise. The norm is ‖u‖p+‖g‖p. H¹ uses instead the square-root sum-of-squares norm and the sum of the two L² inner products. Proposition 8.14, pp. 219–220: take 1≤p<∞ and F in the dual of W_0^{1,p}. On a bounded interval one may choose f₀=0, obtaining F(u)=∫f₁u′. The proof explicitly changes to the equivalent gradient norm ‖u′‖p (Proposition 8.13). Thus the sharp density norm in this clause is the gradient-dual norm; it cannot automatically be equated to the dual norm for the original sum norm. The witness depends on F and the interval and exponent, and need not be unique.

## Binder and hypothesis inventory

Repeated names below refer to each occurrence in the listed declarations; bound variables in defining predicates and conclusions are included. Proof-local variables are not additional statement assumptions.

| Binder or hypothesis | Classification |
|---|---|
| a : ℝ | source |
| b : ℝ | source |
| hab : a < b | source |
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
| I = Opens.mk (Set.Ioo a b) isOpen_Ioo | typing |
| Opens carrier field: (a,b) | source |
| Opens openness proof field | source |
| hp_top : p ≠ ⊤ | source |
| F : StrongDual ℝ (intervalSobolevZero (a,b) p) | source |
| existential f₁ : Lp ℝ (conjExponent p) on (a,b) | source |
| v in the integral representation | source |
| M : ℝ in the set of admissible bounds | source |
| 0 ≤ M | source |
| v universally quantified in the gradient bound | source |
| test-jet existential φ | source |
| test-jet value equality almost everywhere | source |
| test-jet derivative equality almost everywhere | source |
| zero-space closure of the test-jet span | source |
| integration variable x : ℝ | typing |

## Definitions and traps

Body: PASS. The weak identity has the correct minus sign, and both coordinates really are Lᵖ classes. Carrier/type: PASS. `WithLp 1` gives the sum norm, not the usual maximum norm of an unwrapped product. Representative independence: PASS. Integrals, Lᵖ norms and weak identities are unchanged by equality almost everywhere on I. Characterization: PASS. The identity tests exactly C¹_c(I); openness gives uniqueness of the derivative class, so the jet model identifies with the source's subspace of Lᵖ. Arbitrary-choice dependence: PASS. No fallback derivative is selected; the second coordinate is constrained by all tests. Lᵖ coercions may select representatives, but all assertions are invariant under that selection.

The test-support condition is `tsupport φ ⊆ I` in addition to compact support in ℝ; compactness for a restricted measure is not being substituted for C¹_c(I). Test derivatives exist everywhere by `ContDiff ℝ 1`. Hölder with bounded compactly supported tests prevents default-zero integrals. The zero jet on (0,1), p=2 is a witness; a nonzero compactly supported smooth bump with its ordinary derivative gives a nonzero example. No division or arbitrary supremum is used. These are readable standard Sobolev objects, not claims conditional on a disguised desired conclusion. No vector-valued duality or L¹ weak sequential compactness is asserted.

## Source against note and note against Lean

Read the full statement and proof of `intervalSobolevZero_strongDual_representation_bounded` in `IntervalDual.lean`. Both the note and Lean impose a<b and 1≤p<∞, quantify the density before every test element, explicitly assert integrability, and express the exact norm by `IsLeast` of the nonnegative constants M controlling |F(v)| by M‖v.snd‖. In particular they do not accidentally equate this density norm with the sum-norm dual norm of F. Brezis's proof on p. 220 explicitly changes to the gradient norm, resolving the potentially ambiguous final clause in his statement.

Independent proof: Poincaré gives ‖v‖sum≤C(a,b,p)‖v′‖p on W₀, so differentiation is injective and its inverse on its range is bounded. Transfer F to that range, extend with the same norm to Lᵖ, and use scalar Lᵖ duality. The representing density has exactly the norm of the transferred functional. Its bound on every v proves membership in the set of admissible M; every other admissible M bounds that same operator norm, proving leastness. Thus `IsLeast` genuinely establishes both existence of a bound and optimality, not a value of `sSup` on an empty/unbounded set.

The density may depend on a,b,p,F but is selected once for all v and M. There is no claimed universal bound independent of F or interval length. Adding constants to f₁ annihilates derivatives of zero-trace functions, so uniqueness of the density must not be asserted, and is not. Hölder rules out junk integrals. At p=1 the conjugate is infinity and the argument still works on this finite measure interval; p=∞ is excluded in accordance with the source and the non-density nature of general L∞ functionals. Zero data witness consistency. This is the full bounded-interval clause, with the norm convention made more explicit.

## Mechanical checks and limits

`python3 tools/mfg.py coherence` was attempted without `--write`. It failed before producing warnings: `PermissionError` opening `~/WorkLocal/lean4mfg/memory.lock`. I did not bypass the shared lock or claim a successful coherence run. I inspected the warning rule in `tools/coherence.py` (`disguised_theorems`) and the relevant local definitions directly: no argument-free project `Prop` used as an assumed hidden theorem was found. This is a manual check, not an exhaustive exported-closure warning report. No compilation, audit recording, approval, or git write was performed.

Verdict: PASS

The gradient-only representation and sharp gradient bound agree with the source proof and with the note. The sum-norm/gradient-norm trap is avoided.
