# Audit comparison: `Perron-Subsolutions`

Rechecked on 4 December 2026; the statement is unchanged.

Verdict: PASS

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.34 (`Perron method for Cauchy problem`, `chapter1-HJ.tex`, lines 1695–1714):

Given spatial dimension $n \in \mathbb{N}$, a Hamiltonian $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, an initial datum $u_0 : \mathbb{R}^n \to \mathbb{R}$, and a barrier constant $C_0 > 0$ (chosen so that $|H(x, Du_0(x))| \le C_0$), define the barriers $\varphi_1(x, t) = u_0(x) - C_0 t$ and $\varphi_2(x, t) = u_0(x) + C_0 t$. The Perron family of admissible subsolutions for the Cauchy problem $\partial_t u + H(x, Du) = 0$ on $\mathbb{R}^n \times (0, \infty)$ is the set of functions $\varphi \in C(\mathbb{R}^n \times (0, \infty))$ such that:
1. $\varphi_1(x, t) \le \varphi(x, t) \le \varphi_2(x, t)$ on $\mathbb{R}^n \times (0, \infty)$;
2. $\varphi$ is a viscosity subsolution of $\partial_t \varphi + H(x, D\varphi) = 0$ on $\mathbb{R}^n \times (0, \infty)$.

## Definition verdicts

1. **Body:** PASS. `perronSubsolutions H u₀ C₀` is the set of functions `v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ` satisfying (a) `ContinuousOn v (Set.Ioi 0 ×ˢ Set.univ)`, (b) `u₀ z.2 - C₀ * z.1 ≤ v z ∧ v z ≤ u₀ z.2 + C₀ * z.1` for all `z ∈ Set.Ioi 0 ×ˢ Set.univ`, and (c) `IsViscositySubsolution (Set.Ioi 0) (fun _ x p => H x p) v`. Since `Set.Ioi 0 ×ˢ Set.univ` is open, `IsLocalMax` at `(t₀, x₀)` with `t₀ > 0` depends only on values of `v` in `(0, ∞) × ℝ^d`, so all three conditions depend exclusively on `v` restricted to `(0, ∞) × ℝ^d` and match Tran's admissible family.
2. **Carrier or type:** PASS. `Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ)` uses the library's `(t, x)` ordering and dual-gradient convention `(EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)` from `PDEBase.Spec.HamiltonJacobi.Viscosity`, which is isometrically isomorphic to `ℝ^d`.
3. **Representative-independence:** PASS. No quotient or equivalence-class representatives are involved; membership depends only on the function values on `(0, ∞) × ℝ^d`.
4. **Characterization vs. consistency:** PASS. The three conjuncts give an exact if-and-only-if characterization of Tran's Perron family on `(0, ∞) × ℝ^d` (using globally `C¹` test functions, which is equivalent to smooth test functions on `(0, ∞) × ℝ^d` for continuous `v` and `H`). Parameterizing `C₀ : ℝ` without requiring `0 < C₀` merely makes the family empty when `C₀ < 0`.
5. **Arbitrary choice / junk values:** PASS. No `sSup`, `sInf`, `Classical.choose`, integral, or division appears. The only `fderiv` inside `IsViscositySubsolution` is evaluated on globally `C¹` test functions `φ`, so it is always a genuine Fréchet derivative.

## Fidelity and sanity checks

- **Note vs. Lean:** The note accurately reflects all binders, the `(t, x)` variable ordering, the dual-gradient representation, the unconstrained values on `t ≤ 0`, the `C₀ < 0` empty case, and non-vacuity examples (`H = 0, u₀ = 0, C₀ = 1` contains `v = 0` and `v(t, x) = -t`).
- **Mechanical warnings:** None reported for `Perron-Subsolutions`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Theorem 1.34. |
| `(H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)` | source | Autonomous Hamiltonian $H(x, p)$ (with gradient represented as a continuous linear functional via Riesz duality). |
| `(u₀ : EuclideanSpace ℝ (Fin d) → ℝ)` | source | Initial datum $u_0$ defining the lower and upper barriers $u_0(x) \mp C_0 t$. |
| `(C₀ : ℝ)` | source | Barrier slope constant $C_0$ from Tran Theorem 1.34 (parameterized as a real number). |
