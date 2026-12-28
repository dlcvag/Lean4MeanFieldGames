Verdict: PASS

# Audit Comparison: Cylinder-Sobolev-Test-Density

- **Note:** `vault/AnalysisBase/Sobolev/Cylinder-Sobolev-Test-Density.md`
- **Lean declaration:** `AnalysisBase.Sobolev.cylinder_sobolev_test_density`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderDensity`
- **Fingerprint:** `e2734cd1a5735952905c096d141d617a1b645a0abb3f73249ee259a95cca0da5`
- **Source:** Evans (2010), *Partial Differential Equations*, 2nd ed., Chapter 5, §5.3.3, Theorem 3, p. 266.

## Source Reconstruction

In Evans (2010), §5.3.3, Theorem 3 (p. 266), let $U \subset \mathbb{R}^n$ be a bounded open set with $C^1$ boundary, $k \in \mathbb{N}$, and $1 \le p < \infty$. For every $u \in W^{k,p}(U)$, there exists a sequence $(u_m)_{m=1}^\infty$ in $C^\infty(\bar{U})$ such that $u_m \to u$ in $W^{k,p}(U)$ (i.e., $D^\alpha u_m \to D^\alpha u$ in $L^p(U)$ for all $|\alpha| \le k$). The condition $p < \infty$ is essential: at $p = \infty$, $C^1$ functions are closed in $W^{1,\infty}$, whereas $W^{1,\infty}$ contains non-$C^1$ Lipschitz functions (such as $t \mapsto |t - T/2|$).

## Comparison

1. **Setting and fidelity:** The formal theorem is the first-order ($k=1$) periodic space-time cylinder analogue on $\mathbb{R} \times \mathbb{T}^d$ with cylinder measure $\mu_{d,T}$ (`cylinderMeasure d T`), approximating an element `u : SobolevGraph d T p` by a sequence of globally $C^1$ spatially periodic tests `φ : ℕ → C1PeriodicTest d` with unrestricted time faces, with componentwise `eLpNorm` convergence in value, time derivative, and each spatial derivative. The title, Statement, and Fidelity clearly state that the approximants are periodic $C^1$ tests (rather than $C^\infty$) and that only first-order derivatives are covered, satisfying both the cylinder setting in `plan.md section 14` and the restricted-statement ruling (`decided 22 November 2026 in plan.md section 7`).
2. **Note vs. Lean:** Exact match. The note's Statement and Fidelity accurately describe all binders, the `eLpNorm` convergence of the three coordinate projections (`valueMap`, `timeDerivativeMap`, `spaceDerivativeMap`), and the $T \le 0$ and $d = 0$ edge cases.
3. **Witness dependence:** The approximating sequence `φ : ℕ → C1PeriodicTest d` is existential and depends on `d`, `T`, `p`, and `u`, matching the source.
4. **Vacuity, junk values, and endpoints:**
   - `hp : p ≠ ⊤` is genuine and necessary (density fails at $p = \infty$).
   - `C1PeriodicTest d` bundles global $C^1$ regularity, so `timeDeriv` and `spaceDeriv i` are genuine classical derivatives (no junk values).
   - `SobolevGraph d T p` bundles `Lp` elements, so `eLpNorm` of the differences is well-defined independently of representatives.
5. **Coherence:** No coherence warnings for `Cylinder-Sobolev-Test-Density`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | Spatial torus dimension for the periodic cylinder setting (plan.md section 14). |
| `{T : ℝ}` | ruled | Time horizon for the cylinder measure $\mu_{d,T}$ (plan.md section 14). |
| `{p : ℝ≥0∞}` | source | Integrability exponent $p$ in Evans §5.3.3 Theorem 3. |
| `[Fact (1 ≤ p)]` | source | Lower exponent bound $1 \le p$ in Evans §5.3.3 Theorem 3. |
| `(hp : p ≠ ⊤)` | source | Upper exponent bound $p < \infty$ in Evans §5.3.3 Theorem 3 (density fails at $p = \infty$). |
| `(u : SobolevGraph d T p)` | source | The $W^{1,p}$ cylinder Sobolev element (bundling value, weak time derivative, and weak spatial derivatives in $L^p(\mu_{d,T})$). |
