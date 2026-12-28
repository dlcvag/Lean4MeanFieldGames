# Fidelity audit: `Sobolev-Restriction-Open-Subset`

- **Note:** `vault/AnalysisBase/Sobolev/Sobolev-Restriction-Open-Subset.md`
- **Lean declaration:** `AnalysisBase.Sobolev.wkp_restrictL` (`lean/AnalysisBase/Interface/Sobolev/Interpolation.lean:62-66`, abbreviating `TauCeti.Wkp.restrictL` in `TauCeti/TauCeti/Analysis/Sobolev/Wkp/Restriction.lean:141-151`, TauCeti revision `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`)
- **Challenge:** none (interface definition note)
- **Source:** Lawrence C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Chapter 5, §5.2.2–§5.2.3, Theorem 1(iii) (pp. 258–261), `literature/books/foundations/Evans2010.pdf`; together with the owner's ruling of 25 November 2026 in `docs/SPEC_CHANGES.md` ("owner ruling on the setting of the TauCeti Sobolev spaces").
- **Fingerprint:** `b4a28a6aca5186bd9577f941d6147c0eec64b5880eca3229cfbfe651f5eb197d`

Verdict: PASS

## Premises from the source (reconstructed before reading Lean)

In Evans (2010), *Partial Differential Equations*, 2nd ed., Chapter 5 (§5.2.2–§5.2.3, pp. 258–261):
- **Standing setting (§5.2.2, pp. 258–259):** Fix an open set $U \subseteq \mathbb{R}^n$, an exponent $1 \le p \le \infty$, and a nonnegative integer $k \in \mathbb{N}$. The Sobolev space $W^{k, p}(U)$ consists of locally summable functions $u : U \to \mathbb{R}$ (identified a.e.) whose weak derivatives $D^\alpha u$ exist and lie in $L^p(U)$ for all multi-indices $\alpha$ with order $\le k$, equipped with the $W^{k, p}(U)$ Banach-space norm.
- **Theorem 1(iii) (*Properties of weak derivatives*, §5.2.3, p. 261):** If $u \in W^{k, p}(U)$ and $V$ is an open subset of $U$, then $u \in W^{k, p}(V)$ (with restricted weak derivatives $D^\alpha(u|_V) = (D^\alpha u)|_V$ a.e. on $V$, giving a contractive linear restriction map $W^{k, p}(U) \to W^{k, p}(V)$).
- **Owner ruling (`docs/SPEC_CHANGES.md`, 25 November 2026):** Sobolev spaces and statements reached through the TauCeti interface are permitted to be set on any finite-dimensional real inner product space $E$ with any additive Haar measure $\mu$ (which is isomorphic to $\mathbb{R}^n$ with a positive multiple of Lebesgue measure).

## Binder and hypothesis table

Every binder and typeclass parameter of `AnalysisBase.Sobolev.wkp_restrictL` (`lean/AnalysisBase/Interface/Sobolev/Interpolation.lean:62-66`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | ruled (docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on the setting of the TauCeti Sobolev spaces) | Ambient real vector space generalizing $\mathbb{R}^n$ (including $\dim E = 0$). |
| `[MeasurableSpace E]` | ruled (docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on the setting of the TauCeti Sobolev spaces) | Measurable structure on `E`. |
| `[NormedAddCommGroup E]` | ruled (docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on the setting of the TauCeti Sobolev spaces) | Normed additive group structure on `E`. |
| `[InnerProductSpace ℝ E]` | ruled (docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on the setting of the TauCeti Sobolev spaces) | Euclidean inner product on `E`. |
| `[FiniteDimensional ℝ E]` | ruled (docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on the setting of the TauCeti Sobolev spaces) | Finite dimensionality of `E`. |
| `[BorelSpace E]` | ruled (docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on the setting of the TauCeti Sobolev spaces) | Compatibility between topology and measurable structure on `E`. |
| `{mu : MeasureTheory.Measure E}` | ruled (docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on the setting of the TauCeti Sobolev spaces) | Ambient measure on `E`. |
| `[mu.IsAddHaarMeasure]` | ruled (docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on the setting of the TauCeti Sobolev spaces) | Additive Haar measure (positive scalar multiple of Lebesgue measure on `E`). |
| `{Omega : TopologicalSpace.Opens E}` | source | Ambient open domain (written $U$ in Evans §5.2.3, Theorem 1(iii), p. 261). |
| `{U : TopologicalSpace.Opens E}` | source | Open subdomain (written $V$ in Evans §5.2.3, Theorem 1(iii), p. 261). |
| `{p : ENNReal}` | source | Integrability exponent $p \in [1, \infty]$ (Evans §5.2.2, p. 258). |
| `[Fact (1 ≤ p)]` | source | Requirement $1 \le p \le \infty$ (Evans §5.2.2, p. 258). |
| `(hU : U ≤ Omega)` | source | Open subset inclusion $U \subseteq \Omega$ (Evans §5.2.3, Theorem 1(iii), p. 261). |
| `(k : ℕ)` | source | Nonnegative integer Sobolev order $k \in \mathbb{N}$ (Evans §5.2.2, p. 258). |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `AnalysisBase.Sobolev.wkp_restrictL` is a direct `abbrev` for `TauCeti.Wkp.restrictL hU k` (`lean/AnalysisBase/Interface/Sobolev/Interpolation.lean:62-66`), matching `lake-manifest.json`'s pinned TauCeti commit `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`.
   - Upstream `TauCeti.Wkp.restrictL` (`TauCeti/TauCeti/Analysis/Sobolev/Wkp/Restriction.lean:141-151`) is constructed via `LinearMap.mkContinuous` with operator norm bound `1`, mapping each `u : Wkp mu Omega p k` to the element of `Wkp mu U p k` whose `L^p` value (`value_restrictL`, line 155) and iterated weak derivatives (`iteratedGradient_restrictL`, line 175; `lowerOrder_restrictL`, line 186) are restricted via Mathlib's `Lp.LpToLpOfMeasureLeSMul`. Edge cases (`k = 0`, `p = ∞`, `U = ∅`, `dim E = 0`) behave cleanly.
2. **Carrier / type — PASS:**
   - Has type `Wkp mu Omega p k →L[ℝ] Wkp mu U p k`, the continuous $\mathbb{R}$-linear operator space between the Banach spaces of `Sobolev-Spaces-Open-Sets`.
3. **Well-defined independently of representatives — PASS:**
   - Elements of `Wkp mu Omega p k` and `Wkp mu U p k` are tuples of `L^p` equivalence classes (functions identified a.e. on `Omega` and `U`), and `value_restrictL` acts directly on `L^p` classes via `Lp.LpToLpOfMeasureLeSMul`, independent of pointwise representatives.
4. **Characterizes what the source means — PASS:**
   - Uniquely characterizes the restriction map implicit in Evans §5.2.3, Theorem 1(iii) (p. 261): by `TauCeti.Wkp.ext` (`TauCeti/TauCeti/Analysis/Sobolev/Wkp/Basic.lean:402`), an element of `Wkp mu U p k` is uniquely determined by its `L^p` value component, and `restrictL` satisfies `value_restrictL_ae`, `iteratedGradient_restrictL_ae`, `lowerOrder_restrictL`, `norm_restrictL_le`, `norm_restrictL_le_one`, `restrictL_self`, and `restrictL_restrictL`. Every theorem named in `## Behaviour` exists upstream with the exact stated meaning.
5. **Dependence on arbitrary choice and junk values — PASS:**
   - Although `TauCeti.Wkp.restrictAux` (`Restriction.lean:100-104`) calls `Classical.choose` at order `k + 1` to extract a witness from `exists_restrict_succ`, the witness is **unique** by `TauCeti.Wkp.ext` (`value k u = value k v → u = v`) together with `value_restrictAux` (`Restriction.lean:114-120`). Hence `wkp_restrictL` does not depend on any arbitrary choice. No junk values arise: every `p ≥ 1` (including `p = ∞`), `k : ℕ`, and open `U ≤ Omega` is genuine.

## Note prose and mechanical `mfg.py coherence` check

- **Source against note and note against Lean:** Exact match across `## Statement`, `## Behaviour`, `## Fidelity`, `lean/AnalysisBase/Interface/Sobolev/Interpolation.lean:62-66`, and `TauCeti/TauCeti/Analysis/Sobolev/Wkp/Restriction.lean:141-234`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports zero warnings or errors for `Sobolev-Restriction-Open-Subset`, and there is no zero-argument `Prop` in its closure.
