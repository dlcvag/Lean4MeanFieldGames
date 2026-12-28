Verdict: PASS

# Audit Comparison: FGU-Strong-Solution

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Strong-Solution.md`
- **Lean declaration:** `StationaryMFGChallenge.Solutions.Strong.IsStrongSolution` (in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`)
- **Challenge:** none (definition)
- **Fingerprint:** `6e85129e3973dd2a579241513289c49608a6ba7503d48c3ddbe212c99c3d4f0b`
- **Source:** Ferreira, Gomes, and Ucer (2025), *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`), Definition `def:strong` (lines 261–276).

## Source Reconstruction

In `FGU-monotone_revised.tex`, Definition `def:strong` (lines 261–276) defines a strong solution $(m, u) \in L^1(\mathbb{T}^d) \times W^{1,1}(\mathbb{T}^d)$ with $m \ge 0$ and $m D_p H(x, Du, m) \in L^1(\mathbb{T}^d; \mathbb{R}^d)$ as satisfying both (1) the HJB condition `(def:hjb-strong)` and (2) the transport equation `(def:transport-strong)`.

## Definition Verdicts

1. **Body:** `IsStrongSolution_HJB V H Du m u ∧ IsStrongSolution_Transport J Du m` — exact conjunction of the HJB and transport conditions. **PASS.**
2. **Carrier / type:** `Prop` parameterized by `{d : ℕ}`, `V`, `H`, `J`, `Du`, `m`, `u`, adopted verbatim from the Palomar Registry challenge (`StationaryMFG-Palomar`, commit `580ce02`, recorded in `docs/SPEC_CHANGES.md`). **PASS.**
3. **Well-definedness independent of representatives:** Both conjuncts depend only on almost-everywhere classes on `UnitCube d`. **PASS.**
4. **Characterization vs. mere consistency:** Characterizes the two PDE conditions `(def:hjb-strong)` and `(def:transport-strong)` of `def:strong`. As explicitly disclosed in both Statement and Fidelity (and logged in `docs/SPEC_CHANGES.md` for the verbatim Palomar challenge adoption), `IsStrongSolution` alone omits the candidate regularity conditions ($m \in L^1$, $m \ge 0$, $Du$ being the weak gradient of $u$), which every theorem supplies separately via `SolutionRegularity`. Together, `SolutionRegularity ∧ IsStrongSolution` characterize `def:strong`. **PASS.**
5. **Arbitrary choice / junk values:** Inherits `Hext` (canonical under `HypothesisMonotone`) and the transport integral (non-vacuous once paired with `SolutionRegularity`, which gives $m \in L^{\bar{\beta}} \subset L^1$, recorded in `FGU-WEAK-INTEGRABILITY`). No `Classical.choose` is introduced here. **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match. Statement and Fidelity accurately describe the definition and transparently flag that regularity is stated separately.
- **Coherence:** No coherence warnings for `FGU-Strong-Solution`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$ in FGU2025 `def:strong`. |
| `(V : Field d)` | source | Potential $V$ in `def:strong` (cube model recorded in `docs/SPEC_CHANGES.md` / `FGU-CUBE-MODEL`). |
| `(H : Point d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(x, p, m)$ in `def:strong`. |
| `(J : Point d → Point d → ℝ → Point d)` | ruled | Supplied flux $J$ (either `JsimpleExt` or a `ContinuousFluxExtension`; recorded in `docs/SPEC_CHANGES.md` / `FGU-FLUX`). |
| `(Du : Gradient d)` | source | Gradient witness $Du$ of $u$ (linked to $u$ via `SolutionRegularity` in theorems). |
| `(m : Field d)` | source | Density $m$ in `def:strong`. |
| `(u : Field d)` | source | Value function $u$ in `def:strong`. |
