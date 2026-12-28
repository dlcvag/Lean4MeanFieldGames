Verdict: PASS

# Audit Comparison: FGU-Weak-Solution

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Weak-Solution.md`
- **Lean declaration:** `StationaryMFGChallenge.Solutions.Weak.IsWeakSolution` (in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`)
- **Challenge:** none (definition)
- **Fingerprint:** `794c6eb76b630226720f902a08733c3f66819ef1facce26cdd2b66a095b6f1c7`
- **Source:** Ferreira, Gomes, and Ucer (2025), *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`), Definition `def:weak`, eq. `(def:weak-solution-concept)` (lines 286–296).

## Source Reconstruction

In `FGU-monotone_revised.tex`, Definition `def:weak` (lines 286–296), $(m, u) \in L^1(\mathbb{T}^d) \times W^{1,1}(\mathbb{T}^d)$ with $m \ge 0$ is a weak solution if for every admissible test pair $(\mu, \upsilon)$ ($\mu \in L^\infty$ bounded away from $0$, $\upsilon \in W^{1,\infty}$),
$$
0 \le \int_{\mathbb{T}^d} \Bigl[\bigl(-\upsilon - H(x, D\upsilon, \mu) + V(x)\bigr)(\mu - m) + \mu D_p H(x, D\upsilon, \mu) \cdot (D\upsilon - Du) + (\mu - 1)(\upsilon - u)\Bigr]\,dx.
$$

## Definition Verdicts

1. **Body:** Quantifies over all `(Dυ, μ, υ)` satisfying `IsWeakSolutionTestPair Dυ μ υ`, forms the exact Minty variational integrand `(-υ x - H x (Dυ x) (μ x) + V x) * (μ x - m x) + μ x * (DpH x (Dυ x) (μ x) ⬝ (Dυ x - Du x)) + (μ x - 1) * (υ x - u x)`, and requires both `Integrable integrand (cubeMeasure d)` and `0 ≤ ∫ x, integrand x ∂cubeMeasure d`. **PASS.**
2. **Carrier / type:** `Prop` parameterized by `{d : ℕ}`, `V`, `H`, `DpH`, `Du`, `m`, `u`, adopted verbatim from the Palomar Registry challenge (`StationaryMFG-Palomar`, commit `580ce02`, recorded in `docs/SPEC_CHANGES.md`). **PASS.**
3. **Well-definedness independent of representatives:** Depends only on almost-everywhere classes of `V`, `Du`, `m`, `u` on `UnitCube d`. **PASS.**
4. **Characterization vs. mere consistency:** Faithfully characterizes the Minty variational inequality `(def:weak-solution-concept)` of `def:weak`. As explicitly disclosed in Statement and Fidelity (and logged in `docs/SPEC_CHANGES.md`), `IsWeakSolution` alone omits the candidate regularity conditions ($m \in L^1$, $m \ge 0$, $Du$ being the weak gradient of $u$), which the theorem supplies separately via `SolutionRegularity`. **PASS.**
5. **Arbitrary choice / junk values:** Explicitly requires `Integrable integrand (cubeMeasure d)` for every test pair, completely preventing vacuous satisfaction via Lean's `0` default for non-integrable Bochner integrals. No `Classical.choose` is used. **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match. Statement and Fidelity match `Spec/Definitions.lean` verbatim.
- **Coherence:** No coherence warnings for `FGU-Weak-Solution`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$ in FGU2025 `def:weak`. |
| `(V : Field d)` | source | Potential $V$ in `def:weak` (cube model recorded in `docs/SPEC_CHANGES.md` / `FGU-CUBE-MODEL`). |
| `(H : Point d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(x, p, m)$ in `def:weak`. |
| `(DpH : Point d → Point d → ℝ → Point d)` | source | Momentum gradient $D_p H(x, p, m)$ in `def:weak`. |
| `(Du : Gradient d)` | source | Gradient witness $Du$ of $u$ (linked to $u$ via `SolutionRegularity` in theorems). |
| `(m : Field d)` | source | Density $m$ in `def:weak`. |
| `(u : Field d)` | source | Value function $u$ in `def:weak`. |
