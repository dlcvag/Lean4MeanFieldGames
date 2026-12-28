# Fidelity comparison: Bounded-Weak-Gradient-Lipschitz

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean says: if `u ∈ L^1_loc(ℝ^n)` has weak gradient `g ∈ L^1_loc(ℝ^n;ℝ^n)` (in the sense of Evans–Gariepy Definition 4.1, tests in `C^1_c`) with `|g| ≤ L` a.e., then `u` agrees a.e. with an `L`-Lipschitz function. This is the converse half of Evans–Gariepy Theorem 4.5 on `U = ℝ^n`, with the sharp constant `‖Du‖_{L^∞}` that Evans (2010) §5.8.2 Theorem 4, step 1 obtains. The Lean asks less of `u` than the sources (no `L^∞`, no compact support), which is a true generalization. No `excess` hypothesis.

## Source premises (read before the Lean)

- Evans–Gariepy 2015 (`literature/books/foundations/EvansGariepy2015.pdf`), Definition 4.1 (printed p. 143): for `f ∈ L^1_loc(U)`, `g_i ∈ L^1_loc(U)` is the weak partial derivative if `∫_U f φ_{x_i} = −∫_U g_i φ` for all `φ ∈ C^1_c(U)`. Theorem 4.5 (printed p. 155): for `f : U → ℝ`, `f` is locally Lipschitz in `U` iff `f ∈ W^{1,∞}_loc(U)`; step 2 of the proof mollifies, bounds `‖Df^ε‖_{L^∞(B)}` uniformly, and passes to the limit, with functions identified with their a.e. classes.
- Evans 2010 (`literature/books/foundations/Evans2010.pdf`), §5.8.2, Theorem 4 (printed p. 294), step 1 for `U = ℝ^n`: for `u ∈ W^{1,∞}(ℝ^n)` (compact support), `u^ε = η_ε * u`, `‖Du^ε‖_{L^∞} ≤ ‖Du‖_{L^∞}`, so `|u(x) − u(y)| ≤ ‖Du‖_{L^∞}|x − y|`, `|Du|` the Euclidean norm. Remark (p. 295): the local version for any open `U`.
- Quantification: for all `u` with essentially bounded weak gradient; the Lipschitz constant is `‖Du‖_{L^∞}`.

## Note against source

The note states the global `ℝ^n` form with Lipschitz constant `L` for any a.e. bound `|g| ≤ L`, `u, g ∈ L^1_loc`, tests `C^1` with compact support. It is the combination of Evans step 1 (sharp constant) with Evans–Gariepy's local hypotheses. Nothing is lost; hypotheses are weaker than Evans's `u ∈ W^{1,∞}(ℝ^n)` with compact support.

## Lean against note

Identical to the challenge `Challenges.AnalysisBase.Sobolev.LipschitzWeak` (the challenge writes `g x i`, the Lean `(g x).ofLp i`, the same coordinate after elaboration) and to the declaration at `lean/AnalysisBase/Sobolev/LipschitzWeak.lean` line 306.

- `fderiv ℝ φ x (EuclideanSpace.single i 1)` is `∂_i φ(x)` for `φ ∈ C^1`.
- `‖g x‖` is the Euclidean norm on `EuclideanSpace ℝ (Fin n)`, matching `|Du|`.
- `LipschitzWith L v` with `L : ℝ≥0` is `|v(x) − v(y)| ≤ L|x − y|` in the Euclidean metric.

## Proof sketch (generalization to `L^1_loc`)

`u_ε = η_ε * u` is smooth with `∂_i u_ε = η_ε * g_i` (test the weak identity against translates of `η_ε`), so `|∇u_ε| ≤ L` everywhere and `u_ε` is `L`-Lipschitz. `u_ε → u` at every Lebesgue point, hence a.e.; fixing a Lebesgue point `x_0`, `u_ε(x_0)` is bounded, so `(u_ε)` is locally uniformly bounded and equicontinuous. By Arzelà–Ascoli a subsequence converges locally uniformly to an `L`-Lipschitz `v`, and `v = u` a.e. No integrability beyond `L^1_loc` is used. True.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | source | dimension |
| `L : ℝ≥0` | source | bound `‖Du‖_{L^∞} ≤ L` |
| `u : EuclideanSpace ℝ (Fin n) → ℝ` | source | `f` / `u` |
| `g : … → EuclideanSpace ℝ (Fin n)` | source | weak gradient `Df` |
| `hu : LocallyIntegrable u volume` | source | `f ∈ L^1_loc` (Definition 4.1) |
| `hg : LocallyIntegrable g volume` | source | `g_i ∈ L^1_loc` (Definition 4.1) |
| `hbdd : ∀ᵐ x, ‖g x‖ ≤ L` | source | `Df ∈ L^∞` with `‖Du‖_{L^∞} ≤ L` |
| `hweak` (all `i`, all `φ` with `ContDiff ℝ 1 φ`, `HasCompactSupport φ`) | source | Definition 4.1 with `U = ℝ^n`, tests `C^1_c` |

## Vacuity and junk values

`φ` is `C^1`, so `fderiv` is the true derivative. Both integrands in `hweak` are integrable (`L^1_loc` times a bounded compactly supported function), so neither side is a junk 0. Satisfiable: `u` linear with `|∇u| ≤ L`, `g = ∇u`. `n = 0` is trivial.

## Constants and witnesses

The witness `v` depends on `u` (and `L` only through the Lipschitz bound). Lipschitz constant exactly `L`, matching Evans's `‖Du‖_{L^∞}`.
