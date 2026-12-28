Verdict: PASS

# Audit Comparison: FGU-Strong-HJB-Condition

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Strong-HJB-Condition.md`
- **Lean declaration:** `StationaryMFGChallenge.Solutions.Strong.IsStrongSolution_HJB` (in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`)
- **Challenge:** none (definition)
- **Fingerprint:** `99cc680e5135c5246b7ea07d7d2ceac54a6882910e5a3d2638f87dd26310649b`
- **Source:** Ferreira, Gomes, and Ucer (2025), *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`), Definition `def:strong`, eq. `(def:hjb-strong)` (lines 263–269).

## Source Reconstruction

In `FGU-monotone_revised.tex`, Definition `def:strong`, item 1, eq. `(def:hjb-strong)` (lines 263–269), the Hamilton–Jacobi condition for a strong solution $(m, u)$ is:
- $u(x) + H(x, Du(x), m(x)) - V(x) \le 0$ a.e. in $\mathbb{T}^d$, i.e., $\widetilde{H}(x, Du(x), m(x)) \le V(x) - u(x)$ in $\mathbb{R} \cup \{+\infty\}$ a.e.;
- $u(x) + H(x, Du(x), m(x)) - V(x) = 0$ a.e. in $\{m > 0\}$, i.e., $\widetilde{H}(x, Du(x), m(x)) = V(x) - u(x)$ a.e. on $\{m > 0\}$.

## Definition Verdicts

1. **Body:** `(∀ᵐ x ∂cubeMeasure d, Hext H x (Du x) (m x) ≤ ((V x - u x : ℝ) : WithTop ℝ)) ∧ (∀ᵐ x ∂cubeMeasure d, 0 < m x → Hext H x (Du x) (m x) = ((V x - u x : ℝ) : WithTop ℝ))` — exact translation of `(def:hjb-strong)` in `WithTop ℝ`. **PASS.**
2. **Carrier / type:** `Prop` parameterized by `{d : ℕ}`, `V`, `H`, `Du`, `m`, `u`, adopted verbatim from the Palomar challenge (recorded in `docs/SPEC_CHANGES.md`). **PASS.**
3. **Well-definedness independent of representatives:** Both conjuncts are stated `∀ᵐ x ∂cubeMeasure d`, so invariant under modifying `V`, `Du`, `m`, `u` on null sets of `UnitCube d`. **PASS.**
4. **Characterization vs. mere consistency:** Exactly characterizes the HJB condition `(def:hjb-strong)` of a strong solution (and rules out `Hext = ⊤` a.e. since `((V x - u x : ℝ) : WithTop ℝ) < ⊤`). The weak-gradient link and $m \ge 0$ a.e. are supplied separately by `SolutionRegularity`. **PASS.**
5. **Arbitrary choice / junk values:** Contains no integral and no `Classical.choose` directly (inherits `Hext` at $m = 0$, which is canonical under `HypothesisMonotone`). **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match. Statement and Fidelity match `Spec/Definitions.lean` verbatim.
- **Coherence:** No coherence warnings for `FGU-Strong-HJB-Condition`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$ in FGU2025 `def:strong`. |
| `(V : Field d)` | source | Potential $V$ in `(def:hjb-strong)` (cube model recorded in `docs/SPEC_CHANGES.md` / `FGU-CUBE-MODEL`). |
| `(H : Point d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(x, p, m)$ in `(def:hjb-strong)`. |
| `(Du : Gradient d)` | source | Gradient witness $Du$ of $u$ in `(def:hjb-strong)`. |
| `(m : Field d)` | source | Density $m$ in `(def:hjb-strong)`. |
| `(u : Field d)` | source | Value function $u$ in `(def:hjb-strong)`. |
