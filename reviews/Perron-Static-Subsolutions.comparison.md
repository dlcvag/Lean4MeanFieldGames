# Audit comparison: `Perron-Static-Subsolutions`

Verdict: PASS
Rechecked on 7 December 2026; the statement is unchanged.

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.30 (`thm: Perron's method for static equation`, `chapter1-HJ.tex`, lines 1519–1527):

Given spatial dimension $n \in \mathbb{N}$, a static Hamiltonian $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, and constants $C_0 \in \mathbb{R}$, $C_1 \ge 0$ (in Tran: $C_0 = \sup_{x \in \mathbb{R}^n} |H(x, 0)|$ and $C_1 > 0$ from coercivity), the Perron admissible set for the static equation $u + H(x, Du) = 0$ on $\mathbb{R}^n$ is
$$
\{ v : \mathbb{R}^n \to \mathbb{R} \mid -C_0 \le v \le C_0,\ \|Dv\|_{L^\infty(\mathbb{R}^n)} \le C_1,\ \text{and } v \text{ is a viscosity subsolution of } u + H(x, Du) = 0 \}.
$$

## Definition verdicts

1. **Body:** PASS. `perronStaticSubsolutions H C₀ C₁` is `{v | (∀ x, -C₀ ≤ v x ∧ v x ≤ C₀) ∧ LipschitzWith C₁ v ∧ IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) v}`. On $\mathbb{R}^n$, `LipschitzWith C₁ v` is equivalent to continuity together with $\|Dv\|_{L^\infty(\mathbb{R}^n)} \le C_1$, so all three conjuncts match Tran Theorem 1.30 directly.
2. **Carrier or type:** PASS. `Set (EuclideanSpace ℝ (Fin n) → ℝ)` with `{n : ℕ}`, `H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ`, `C₀ : ℝ`, `C₁ : ℝ≥0`.
3. **Representative-independence:** PASS. No quotients or equivalence-class representatives appear.
4. **Characterization vs. consistency:** PASS. Gives an exact if-and-only-if characterization of Tran's admissible family (with $C_0, C_1$ parameterized as arguments, yielding the empty set if $C_0 < 0$).
5. **Arbitrary choice / junk values:** PASS. No `sSup`, `sInf`, `Classical.choose`, integral, division, or unguarded derivative appears (`IsStaticViscositySubsolution` uses `frechetSuperdiff`, defined via `IsLittleO`).

## Fidelity and sanity checks

- **Note vs. Lean:** The note accurately describes all three conditions, the equivalence between `LipschitzWith C₁` and $\|Dv\|_{L^\infty} \le C_1$, the parameterization of $C_0, C_1$, and concrete non-vacuity examples ($H(x, p) = \|p\|^2$, $C_0 = 0$ and $C_0 = 1$).
- **Mechanical warnings:** None reported for `Perron-Static-Subsolutions`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Theorem 1.30. |
| `(H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | source | Static Hamiltonian $H(x, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$. |
| `(C₀ : ℝ)` | source | Amplitude bound $C_0$ in $-C_0 \le v \le C_0$ (parameterized; empty if $C_0 < 0$). |
| `(C₁ : ℝ≥0)` | source | Lipschitz constant $C_1$ in $\|Dv\|_{L^\infty(\mathbb{R}^n)} \le C_1$ (parameterized as `ℝ≥0`). |
