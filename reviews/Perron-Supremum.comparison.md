# Audit comparison: `Perron-Supremum`

Rechecked on 4 December 2026; the statement is unchanged.

Verdict: PASS

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.34 (`Perron method for Cauchy problem`, `chapter1-HJ.tex`, lines 1701–1714):

Given spatial dimension $n \in \mathbb{N}$, a Hamiltonian $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, an initial datum $u_0 : \mathbb{R}^n \to \mathbb{R}$, and a barrier constant $C_0 > 0$, the Perron supremum is defined pointwise by
$$
u(x, t) = \sup \{ \varphi(x, t) : \varphi \in \mathcal{S}(H, u_0, C_0) \},
$$
where $\mathcal{S}(H, u_0, C_0)$ is the family of continuous viscosity subsolutions on $\mathbb{R}^n \times (0, \infty)$ bounded between $u_0(x) - C_0 t$ and $u_0(x) + C_0 t$. (Although Tran writes $(x, t) \in \mathbb{R}^n \times [0, \infty)$, the admissible functions $\varphi$ are defined on $\mathbb{R}^n \times (0, \infty)$, so the supremum is literally evaluated for $t > 0$, with $u(x, 0) = u_0(x)$ as the continuous extension.)

## Definition verdicts

1. **Body:** PASS. `perronSupremum H u₀ C₀ z` is `sSup {r : ℝ | ∃ v ∈ perronSubsolutions H u₀ C₀, v z = r}`, which is the exact pointwise supremum of the Perron family at `z = (t, x)`.
2. **Carrier or type:** PASS. `ℝ × EuclideanSpace ℝ (Fin d) → ℝ` (with `z` as the point argument) matches the library's `(t, x)` ordering and dual-gradient representation in `PDEBase.Spec.HamiltonJacobi.Viscosity` and `Perron-Subsolutions`.
3. **Representative-independence:** PASS. No quotients or equivalence-class representatives are involved; the supremum depends only on the set of values at `z`.
4. **Characterization vs. consistency:** PASS. For every `z = (t, x)` with `t > 0`, when the Perron family is nonempty, this is the exact Perron supremum of Tran Theorem 1.34.
5. **Arbitrary choice / junk values:** PASS. `sSup` on `ℝ` returns `0` for empty or unbounded-above sets. On `t > 0`, every `v ∈ perronSubsolutions H u₀ C₀` satisfies `v (t, x) ≤ u₀ x + C₀ * t`, so the set of values is always bounded above; whenever `perronSubsolutions H u₀ C₀` is nonempty (e.g., under the hypotheses of Theorem 1.34 where the lower barrier belongs to it), `sSup` is the genuine real supremum. At `t ≤ 0` or when the family is empty, `sSup` yields Lean's standard total-function junk value `0`, which the note explicitly documents and which is outside the domain `(0, ∞) × ℝ^d` where theorems apply. No `Classical.choose`, derivative, integral, or division appears.

## Fidelity and sanity checks

- **Note vs. Lean:** The note accurately describes the Lean definition, its `(t, x)` ordering, the domain `t > 0` where `sSup` is genuine, and the junk-value behavior at `t ≤ 0` or for empty families.
- **Mechanical warnings:** None reported for `Perron-Supremum`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Theorem 1.34. |
| `(H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)` | source | Autonomous Hamiltonian $H(x, p)$ (dual-gradient convention of `Viscosity.lean`). |
| `(u₀ : EuclideanSpace ℝ (Fin d) → ℝ)` | source | Initial datum $u_0$ defining the barriers $u_0(x) \mp C_0 t$. |
| `(C₀ : ℝ)` | source | Barrier slope constant $C_0$ in Tran Theorem 1.34. |
| `(z : ℝ × EuclideanSpace ℝ (Fin d))` | source | Space-time evaluation point $(t, x)$ (totalized from $(0, \infty) \times \mathbb{R}^d$ to $\mathbb{R} \times \mathbb{R}^d$). |
