Verdict: PASS

# Audit Comparison: FGU-Weak-Partial-Derivative

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Weak-Partial-Derivative.md`
- **Lean declaration:** `StationaryMFGChallenge.Periodic.HasWeakDerivPer` (in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`)
- **Challenge:** none (definition)
- **Fingerprint:** `c6df9b14620e9cd280d704d72d155472f8e26bc0e43b342eda3016b82aeedec8`
- **Source:** Ferreira, Gomes, and Ucer (2025), *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`ferreiraSolvingMeanFieldGames2025`), periodic weak partial derivative on $\mathbb{T}^d$.

## Source Reconstruction

In FGU2025, for $f \in L^1(\mathbb{T}^d)$, $g \in L^1(\mathbb{T}^d)$ is the $i$-th weak partial derivative of $f$ if $\int_{\mathbb{T}^d} g \varphi \, dx = -\int_{\mathbb{T}^d} f \partial_i \varphi \, dx$ for all $\varphi \in C^\infty(\mathbb{T}^d)$.

## Definition Verdicts

1. **Body:** `MemLpPer 1 g ∧ ∀ φ : SmoothPeriodic d, (∫ x, g x * φ x ∂cubeMeasure d) = -(∫ x, f x * φ.gradient x i ∂cubeMeasure d)` — exact periodic integration-by-parts identity with $g \in L^1(Q)$. **PASS.**
2. **Carrier / type:** `Prop` parameterized by `{d : ℕ}`, `(i : Fin d)`, `(f g : Field d)`, adopted verbatim from the Palomar Registry challenge (`StationaryMFG-Palomar`, commit `580ce02`, recorded in `docs/SPEC_CHANGES.md`). **PASS.**
3. **Well-definedness independent of representatives:** Depends only on almost-everywhere classes of `f` and `g` on `UnitCube d`. **PASS.**
4. **Characterization vs. mere consistency:** Characterizes the periodic weak partial derivative whenever $f \in L^1(Q)$. As explicitly disclosed in Statement and Fidelity (and logged in `docs/SPEC_CHANGES.md` for the verbatim Palomar challenge adoption), `HasWeakDerivPer` alone does not require $f \in L^1(Q)$, and is only ever used inside `HasSobolevGradient` with $p = \bar{\gamma} > 1$ or $p = \infty$ (which supplies $f \in L^p(Q) \subset L^1(Q)$). **PASS.**
5. **Arbitrary choice / junk values:** Lean's Bochner integral defaults to `0` if `f * φ.gradient · i` is not integrable (when `f ∉ L^1(Q)`), which is explicitly disclosed with a counterexample in Statement and Fidelity; in every theorem use, `HasSobolevGradient` guarantees $f \in L^1(Q)$ so both sides are genuine finite integrals. No `Classical.choose` is used. **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match. Statement and Fidelity match `Spec/Definitions.lean` verbatim and transparently disclose the Palomar challenge convention.
- **Coherence:** No coherence warnings for `FGU-Weak-Partial-Derivative`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$ in FGU2025. |
| `(i : Fin d)` | source | Coordinate direction index $i \in \{0, \ldots, d-1\}$. |
| `(f : Field d)` | source | Function whose weak partial derivative is taken (integrability supplied by `HasSobolevGradient` in theorems; cube model recorded in `docs/SPEC_CHANGES.md` / `FGU-CUBE-MODEL`). |
| `(g : Field d)` | source | Candidate $i$-th weak partial derivative in $L^1(Q)$. |
