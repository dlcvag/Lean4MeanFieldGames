Verdict: PASS

# Audit Comparison: Torus-Fourier-Coefficient-Weak-Derivative

- **Note:** `vault/AnalysisBase/Sobolev/Torus-Fourier-Coefficient-Weak-Derivative.md`
- **Lean declaration:** `AnalysisBase.Sobolev.torus_mFourierCoeff_gradient`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.TorusFourier`
- **Fingerprint:** `1e7bf620e9cd2e692af83c8be82cdd7d1b1809b37a13a6a13f2b7b592c830dc6`
- **Source:** Evans (2010), *Partial Differential Equations*, 2nd ed., §5.8.5, proof of Theorem 8, formula (21), p. 298.

## Source Reconstruction

In Evans (2010), §5.8.5, formula (21) (p. 298), for $u \in H^k(\mathbb{R}^n)$ and a multiindex $|\alpha| \le k$, the Fourier transform satisfies $\widehat{D^\alpha u}(\xi) = (i \xi)^\alpha \hat{u}(\xi)$. On the unit torus $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ with Haar probability measure $\mu_d$ and Fourier coefficient convention $\hat{f}(k) = \int_{\mathbb{T}^d} f(x) e^{-2\pi i k \cdot x}\,d\mu_d(x)$, integrating by parts against the smooth periodic real and imaginary parts of $e^{-2\pi i k \cdot x}$ extends the first-order identity to all $u \in W^{1,p}(\mathbb{T}^d)$ for every $1 \le p \le \infty$:
$$
\widehat{\partial_j u}(k) = 2\pi i k_j \widehat{u}(k).
$$

## Comparison

1. **Setting and generalization:** The periodic torus setting and extension from $p = 2$ to all $1 \le p \le \infty$ (including both $p = 1$ and $p = \infty$) are sound and valid under `plan.md section 14`: since $\mu_d$ is a probability measure and $p \ge 1$, both $u$ and $\partial_j u$ belong to $L^1(\mu_d)$, and testing the weak derivative definition against $\cos(-2\pi k \cdot x)$ and $\sin(-2\pi k \cdot x)$ immediately gives the real and imaginary parts of $\widehat{\partial_j u}(k) = 2\pi i k_j \widehat{u}(k)$.
2. **Note vs. Lean:** Exact match. The sign and $2\pi i k_j$ factor match Mathlib's `UnitAddTorus.mFourierCoeff` convention (`e^{-2πi k·x}`).
3. **Vacuity, junk values, and endpoints:**
   - Both $p = 1$ and $p = \infty$ are included (`[Fact (1 ≤ p)]` with no `p ≠ ⊤`).
   - Integrability of `Torus.value u` and `Torus.gradient i u` on the probability space `torusMeasure d` prevents junk Bochner integrals, and `mFourierCoeff` is independent of a.e. representatives.
   - `d = 0` is handled cleanly (empty `Fin 0`).
4. **Coherence:** No coherence warnings for `Torus-Fourier-Coefficient-Weak-Derivative`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | Torus dimension for the periodic setting (plan.md section 14). |
| `{p : ℝ≥0∞}` | ruled | Generalization from $p = 2$ in Evans §5.8.5 to all $1 \le p \le \infty$ on the torus (plan.md section 14; proof sketch above). |
| `[Fact (1 ≤ p)]` | ruled | Lower exponent bound $1 \le p$ ensuring integrability on the finite-measure torus and supplying the `W1p` typeclass witness (plan.md section 14). |
| `(u : Torus.W1p d p)` | source | Input torus Sobolev function $u \in W^{1,p}(\mathbb{T}^d)$ (bundling value and weak partial derivatives in $L^p(\mu_d)$). |
| `(i : Fin d)` | source | Coordinate derivative index $i \in \{0, \ldots, d-1\}$. |
| `(k : Fin d → ℤ)` | source | Integer Fourier frequency $k \in \mathbb{Z}^d$. |
