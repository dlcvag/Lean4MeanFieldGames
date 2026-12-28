# Audit comparison: `Perron-Static-Supremum`

Verdict: PASS
Rechecked on 7 December 2026; the statement is unchanged.

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.30 (`thm: Perron's method for static equation`, `chapter1-HJ.tex`, lines 1519–1527):

Given spatial dimension $n \in \mathbb{N}$, a static Hamiltonian $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, and constants $C_0 \in \mathbb{R}$, $C_1 \ge 0$, the Perron supremum is defined at each $x \in \mathbb{R}^n$ by
$$
u(x) = \sup \{ v(x) : v \in \mathcal{S}(H, C_0, C_1) \},
$$
where $\mathcal{S}(H, C_0, C_1)$ is the Perron family of static subsolutions (`Perron-Static-Subsolutions`).

## Definition verdicts

1. **Body:** PASS. `perronStaticSupremum H C₀ C₁ x` is `sSup ((fun v => v x) '' perronStaticSubsolutions H C₀ C₁)`, which is the exact pointwise supremum of the static Perron family at `x`.
2. **Carrier or type:** PASS. `EuclideanSpace ℝ (Fin n) → ℝ` (with `x` as the evaluation argument), matching `Perron-Static-Subsolutions`.
3. **Representative-independence:** PASS. No quotients or equivalence-class representatives appear.
4. **Characterization vs. consistency:** PASS. Exact definition of Tran's Perron supremum in Theorem 1.30 (with $C_0, C_1$ parameterized as arguments).
5. **Arbitrary choice / junk values:** PASS. Every `v ∈ perronStaticSubsolutions H C₀ C₁` satisfies `v x ≤ C₀`, so the set of values at `x` is always bounded above. Whenever the family is nonempty (e.g., when $|H(x, 0)| \le C_0$, so the constant $-C_0$ belongs to it), `sSup` is the genuine real supremum in `[-C₀, C₀]`. When the family is empty (e.g., $C_0 < 0$), `sSup` returns Lean's standard junk value `0`, which the note explicitly documents. No `Classical.choose`, derivative, integral, or division appears.

## Fidelity and sanity checks

- **Note vs. Lean:** The note accurately matches `perronStaticSupremum`, its parameters, and its behavior for both nonempty and empty families.
- **Mechanical warnings:** None reported for `Perron-Static-Supremum`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Theorem 1.30. |
| `(H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | source | Static Hamiltonian $H(x, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$. |
| `(C₀ : ℝ)` | source | Amplitude bound $C_0$ in Tran Theorem 1.30. |
| `(C₁ : ℝ≥0)` | source | Lipschitz constant $C_1$ in Tran Theorem 1.30. |
| `(x : EuclideanSpace ℝ (Fin n))` | source | Evaluation point $x \in \mathbb{R}^n$. |
