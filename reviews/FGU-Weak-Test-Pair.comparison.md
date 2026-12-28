Verdict: PASS

# Audit Comparison: FGU-Weak-Test-Pair

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Weak-Test-Pair.md`
- **Lean declarations:** `StationaryMFGChallenge.Solutions.Weak.IsWeakSolutionTestPair`, `IsWeakSolutionTestPair.mk` (in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`)
- **Challenge:** none (definition)
- **Fingerprint:** `9db4ef2e574f10d64e1647d6c40c1f9ef5687df966f30af13b2bd7a8b4919589`
- **Source:** Ferreira, Gomes, and Ucer (2025), *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`), Definition `def:weak` (line 303).

## Source Reconstruction

In `FGU-monotone_revised.tex`, Definition `def:weak` (line 303), the admissible test pairs for the weak-solution variational inequality are $(\mu, \upsilon) \in L^\infty(\mathbb{T}^d) \times W^{1,\infty}(\mathbb{T}^d)$ with $\operatorname{ess\,inf} \mu > 0$.

## Definition Verdicts

1. **Body:** `structure IsWeakSolutionTestPair Dυ μ υ : Prop` has three fields: `density_pos_lower_bound : ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ μ x`, `density_memLp : MemLpPer ⊤ μ`, and `sobolev_gradient : HasSobolevGradient ⊤ υ Dυ`. **PASS.**
2. **Carrier / type:** `Prop`-valued structure parameterized by `{d : ℕ}`, `(Dυ : Gradient d)`, `(μ υ : Field d)`, adopted verbatim from the Palomar Registry challenge (`StationaryMFG-Palomar`, commit `580ce02`, recorded in `docs/SPEC_CHANGES.md`). **PASS.**
3. **Well-definedness independent of representatives:** `density_memLp` and `sobolev_gradient` depend only on a.e. classes on `UnitCube d`; `density_pos_lower_bound` requires `∀ x, c ≤ μ x` pointwise everywhere rather than a.e. on `UnitCube d`. As transparently explained in Fidelity, every function with $\operatorname{ess\,inf}_Q \mu > 0$ agrees a.e. on $Q$ with a representative satisfying `∀ x, c ≤ μ x`, so up to a.e. equality on $Q$ the test classes — and hence the `IsWeakSolution` inequalities — are identical, while `μ x > 0` everywhere ensures `H` and `DpH` are only evaluated at positive mass. **PASS.**
4. **Characterization vs. mere consistency:** Faithfully characterizes the admissible test-pair class of `def:weak` up to a.e. equality on $Q$ (and `HasSobolevGradient ⊤` includes `υ ∈ L^∞(Q) ⊂ L^1(Q)`, so weak derivatives are genuine). **PASS.**
5. **Arbitrary choice / junk values:** None; no `Classical.choose` is used. **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match for `IsWeakSolutionTestPair` and `.mk`. Statement and Fidelity match `Spec/Definitions.lean` verbatim.
- **Coherence:** No coherence warnings for `FGU-Weak-Test-Pair`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$ in FGU2025 `def:weak`. |
| `(Dυ : Gradient d)` | source | Weak gradient witness $D\upsilon$ of the test potential $\upsilon$ (cube model recorded in `docs/SPEC_CHANGES.md` / `FGU-CUBE-MODEL`). |
| `(μ : Field d)` | source | Test density $\mu$ in `def:weak`. |
| `(υ : Field d)` | source | Test potential $\upsilon$ in `def:weak`. |
| `density_pos_lower_bound : ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ μ x` | ruled | Pointwise positive lower bound encoding $\operatorname{ess\,inf} \mu > 0$ from `def:weak` (verbatim Palomar challenge in `docs/SPEC_CHANGES.md`; equivalent up to a.e. equality on $Q$). |
| `density_memLp : MemLpPer ⊤ μ` | source | $\mu \in L^\infty(\mathbb{T}^d)$ in `def:weak`. |
| `sobolev_gradient : HasSobolevGradient ⊤ υ Dυ` | source | $\upsilon \in W^{1,\infty}(\mathbb{T}^d)$ with weak gradient $D\upsilon$ in `def:weak`. |
