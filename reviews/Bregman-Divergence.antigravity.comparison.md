Verdict: PASS

## Source reconstruction (`project-lemma`)

`Bregman-Divergence` (`vault/AnalysisBase/Convex/Bregman-Divergence.md`) carries `sources: []` and the tag `project-lemma`. No printed source is cited; it records the standard textbook Bregman divergence (Bregman 1967) on a real normed space $X$: for a potential $\Phi : X \to \mathbb{R}$ and a continuous-dual map $D\Phi : X \to X^*$,
$$D_\Phi(a, b) = \Phi(a) - \Phi(b) - \langle D\Phi(b),\, a - b\rangle.$$

## Definition verdicts (`AnalysisBase.Convex.bregman`)

Checked against `lean/AnalysisBase/Spec/Convex/Bregman.lean:24-26` and `vault/AnalysisBase/Convex/Bregman-Divergence.md`:

1. **Body:** `Φ a - Φ b - DΦ b (a - b)` matches the textbook formula verbatim.
2. **Carrier / type:** `{X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]`, `Φ : X → ℝ`, `DΦ : X → StrongDual ℝ X`, `a b : X`, output in `ℝ`. The general real normed space setting follows `plan.md` section 14 and avoids Hilbert-space inner-product restrictions.
3. **Well-definedness independent of representatives:** Pure pointwise algebraic expression on `X` and `StrongDual ℝ X`; there are no quotients or representative choices.
4. **Characterization vs. mere consistency:** Characterizes the Bregman divergence directly when `DΦ` is supplied as the Fréchet derivative of `Φ` (tied to `Φ` via `∀ x, HasFDerivAt Φ (DΦ x) x` in `[[Bregman-Divergence-Properties]]`).
5. **Arbitrary choice / junk values:** Passes `DΦ : X → StrongDual ℝ X` explicitly as data instead of calling `fderiv`, avoiding the `fderiv = 0` junk value at nondifferentiable points; uses no `Classical.choose`, `sSup`, or division.

## Statement comparison and coherence

- **Match:** Exact match between `vault/AnalysisBase/Convex/Bregman-Divergence.md` (including `## Fidelity` disclosure of explicit `DΦ`) and `lean/AnalysisBase/Spec/Convex/Bregman.lean:24-26`.
- **Non-vacuity witness:** For `X = ℝ` and $\Phi(x) = x^2$ with $D\Phi(b)(h) = 2 b h$, $D_\Phi(a, b) = a^2 - b^2 - 2b(a - b) = (a - b)^2$.
- **Coherence:** `mfg.py coherence` reports no mechanical warnings for `Bregman-Divergence`.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{X : Type*}` | ruled (plan.md section 7) | Ambient vector space in this `project-lemma` (generalized normed setting per `plan.md` section 14). |
| `[NormedAddCommGroup X]` | ruled (plan.md section 7) | Normed additive group structure on `X` (`typing` for normed dual). |
| `[NormedSpace ℝ X]` | ruled (plan.md section 7) | Real vector space structure on `X` matching $X^*$ in the note. |
| `(Φ : X → ℝ)` | ruled (plan.md section 7) | Potential function $\Phi : X \to \mathbb{R}$. |
| `(DΦ : X → StrongDual ℝ X)` | ruled (plan.md section 7) | Continuous linear map $D\Phi : X \to X^*$, supplied explicitly to avoid `fderiv` junk values. |
| `(a b : X)` | ruled (plan.md section 7) | Pair of points `(a, b)` at which $D_\Phi(a, b)$ is evaluated. |
