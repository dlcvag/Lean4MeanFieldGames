Verdict: PASS

# Audit Comparison: Superlinear-Growth

- **Note:** `vault/PDEBase/HamiltonJacobi/Superlinear-Growth.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.Superlinear` (in `lean/PDEBase/Spec/HamiltonJacobi/HopfLax.lean`)
- **Challenge:** none (definition)
- **Fingerprint:** `177b26b4feed7377cbc2a2d66e902f3c5789be793bb8cb3d696562e6064258c9`
- **Source:** Evans (2010), *Partial Differential Equations*, 2nd ed., §3.3.2, condition (19), p. 122.

## Source Reconstruction

In Evans (2010), §3.3.2, condition (19) (p. 122), a Lagrangian $L : \mathbb{R}^n \to \mathbb{R}$ is superlinear (has superlinear growth) if
$$
\lim_{|q| \to \infty} \frac{L(q)}{|q|} = +\infty,
$$
i.e., for every $M \in \mathbb{R}$ there exists $R \in \mathbb{R}$ such that $L(q)/|q| \ge M$ whenever $|q| \ge R$.

## Definition Verdicts

1. **Body:** `Tendsto (fun q => L q / ‖q‖) (comap norm atTop) atTop` — exact filter translation of $\lim_{|q| \to \infty} L(q)/|q| = +\infty$. **PASS.**
2. **Carrier / type:** `{n : ℕ} (L : EuclideanSpace ℝ (Fin n) → ℝ) : Prop` — standard Euclidean space setting (`plan.md section 14`). **PASS.**
3. **Well-definedness independent of representatives:** Operates directly on `L : EuclideanSpace ℝ (Fin n) → ℝ`; no quotient or representative choice is involved. **PASS.**
4. **Characterization vs. mere consistency:** Exactly characterizes superlinear growth as defined in Evans (19) (for all $n \ge 1$; the $n = 0$ degenerate case is transparently noted in Fidelity). **PASS.**
5. **Arbitrary choice / junk values:** None. Because the filter `comap norm atTop` restricts to `‖q‖ ≥ R` for arbitrarily large $R > 0$, division by `‖0‖ = 0` is irrelevant to the limit. **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match. Statement and Fidelity match `PDEBase.Spec.HamiltonJacobi.HopfLax` verbatim.
- **Coherence:** No coherence warnings for `Superlinear-Growth`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Evans §3.3.2 (19). |
| `(L : EuclideanSpace ℝ (Fin n) → ℝ)` | source | Lagrangian $L : \mathbb{R}^n \to \mathbb{R}$ in Evans §3.3.2 (19). |
