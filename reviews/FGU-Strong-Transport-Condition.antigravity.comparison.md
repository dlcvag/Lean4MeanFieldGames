Verdict: PASS

# Audit Comparison: FGU-Strong-Transport-Condition

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Strong-Transport-Condition.md`
- **Lean declaration:** `StationaryMFGChallenge.Solutions.Strong.IsStrongSolution_Transport` (in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`)
- **Challenge:** none (definition)
- **Fingerprint:** `2628317c7f4dcf8f4e74bdd7e1ec5cc8cbaef162ecb96615b9681535fb90cde3`
- **Source:** Ferreira, Gomes, and Ucer (2025), *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`), Definition `def:strong`, eq. `(def:transport-strong)` (lines 261–275).

## Source Reconstruction

In `FGU-monotone_revised.tex`, Definition `def:strong`, item 2, eq. `(def:transport-strong)` (lines 261–275), for $(m, u) \in L^1(\mathbb{T}^d) \times W^{1,1}(\mathbb{T}^d)$ with flux $m D_p H(x, Du, m) \in L^1(\mathbb{T}^d; \mathbb{R}^d)$, the transport condition is
$$
\int_{\mathbb{T}^d} \bigl[(m - 1)\varphi + m D_p H(x, Du, m) \cdot D\varphi\bigr]\,dx = 0 \qquad \forall \varphi \in C^\infty(\mathbb{T}^d).
$$

## Definition Verdicts

1. **Body:** `Integrable (fun x => J x (Du x) (m x)) (cubeMeasure d) ∧ ∀ φ : SmoothPeriodic d, (∫ x, (m x - 1) * φ x + J x (Du x) (m x) ⬝ φ.gradient x ∂cubeMeasure d) = 0` — exact flux integrability and weak transport identity. **PASS.**
2. **Carrier / type:** `Prop` parameterized by `{d : ℕ}`, `J`, `Du`, `m`, adopted verbatim from the Palomar Registry challenge (`StationaryMFG-Palomar`, commit `580ce02`, recorded in `docs/SPEC_CHANGES.md`). **PASS.**
3. **Well-definedness independent of representatives:** Depends only on almost-everywhere classes of `J`, `Du`, and `m` on `UnitCube d`. **PASS.**
4. **Characterization vs. mere consistency:** Characterizes `(def:transport-strong)` and flux integrability whenever $m \in L^1(Q)$ (which every theorem supplies via `SolutionRegularity`, giving $m \in L^{\bar{\beta}} \subset L^1$). As transparently stated in Statement, Fidelity, `docs/SPEC_CHANGES.md`, and `paper_registry/FerreiraGomesUcer2025.toml` (`FGU-WEAK-INTEGRABILITY`), `IsStrongSolution_Transport` alone does not require `Integrable m (cubeMeasure d)` and must be read together with `SolutionRegularity`. **PASS.**
5. **Arbitrary choice / junk values:** Lean's Bochner integral defaults to `0` if the integrand is not integrable (when `m ∉ L^1(Q)`), which is explicitly disclosed in Statement and Fidelity; in every theorem, `SolutionRegularity` ensures `m ∈ L^{\bar{\beta}} ⊂ L^1`, making the integrand genuinely integrable for every bounded smooth periodic `φ`. No `Classical.choose` is used. **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match. Statement and Fidelity match `Spec/Definitions.lean` verbatim and transparently disclose the Palomar challenge convention.
- **Coherence:** No coherence warnings for `FGU-Strong-Transport-Condition`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$ in FGU2025 `def:strong`. |
| `(J : Point d → Point d → ℝ → Point d)` | ruled | Supplied flux $J$ (either `JsimpleExt` or a `ContinuousFluxExtension`; recorded in `docs/SPEC_CHANGES.md` / `FGU-FLUX`). |
| `(Du : Gradient d)` | source | Gradient witness $Du$ of $u$ in `(def:transport-strong)` (cube model recorded in `docs/SPEC_CHANGES.md` / `FGU-CUBE-MODEL`). |
| `(m : Field d)` | source | Density $m$ in `(def:transport-strong)` (integrability supplied by `SolutionRegularity` in theorems, recorded in `docs/SPEC_CHANGES.md` / `FGU-WEAK-INTEGRABILITY`). |
