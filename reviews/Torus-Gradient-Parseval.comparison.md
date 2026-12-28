Verdict: PASS

# Audit Comparison: Torus-Gradient-Parseval

- **Note:** `vault/AnalysisBase/Sobolev/Torus-Gradient-Parseval.md`
- **Lean declaration:** `AnalysisBase.Sobolev.torus_gradient_parseval`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.TorusFourier`
- **Fingerprint:** `688a15d13c027724067793b5d918bf6c75e3640ce10e177140eaca2281b1ee03`
- **Source:** Evans (2010), *Partial Differential Equations*, 2nd ed., §5.8.5, Theorem 8(ii), p. 297.

## Source Reconstruction

In Evans (2010), §5.8.5, Theorem 8(ii) (p. 297), for $u \in H^k(\mathbb{R}^n)$, the Sobolev norm $\|u\|_{H^k(\mathbb{R}^n)}$ is equivalent to $\|(1 + |\xi|^2)^{k/2} \hat{u}\|_{L^2(\mathbb{R}^n)}$ via Plancherel's theorem and $\widehat{D^\alpha u}(\xi) = (i\xi)^\alpha \hat{u}(\xi)$.

On the unit torus $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ with Haar probability measure $\mu_d$ and Fourier coefficient convention $\hat{f}(k) = \int_{\mathbb{T}^d} f(x) e^{-2\pi i k \cdot x}\,d\mu_d(x)$, applying Parseval's identity to each coordinate weak derivative $\partial_i u \in L^2(\mu_d)$ and using $\widehat{\partial_i u}(k) = 2\pi i k_i \hat{u}(k)$ gives the exact first-order energy identity
$$
\sum_{i=0}^{d-1} \|\partial_i u\|_{L^2(\mu_d)}^2 = 4\pi^2 \sum_{k \in \mathbb{Z}^d} \left(\sum_{i=0}^{d-1} k_i^2\right) |\hat{u}(k)|^2
$$
for every $u \in W^{1,2}(\mathbb{T}^d)$.

## Comparison

1. **Setting and fidelity:** Exact match with the periodic first-order Parseval identity on $\mathbb{T}^d$ (`plan.md section 14`). Fidelity accurately explains that this is the exact periodic first-order Parseval identity rather than Evans's two-sided $H^k(\mathbb{R}^n)$ equivalence, and notes the $4\pi^2$ factor from $e^{-2\pi i k \cdot x}$.
2. **Note vs. Lean:** Exact match. Both sides of the identity match the Statement verbatim.
3. **Vacuity, junk values, and edge cases:**
   - Because each `Torus.gradient i u` belongs to $L^2(\mu_d)$, its Fourier coefficients are $\ell^2$-summable, so the right-hand `tsum` is genuinely summable (no junk 0 from a divergent `tsum`).
   - `mFourierCoeff` is independent of a.e. representatives.
   - `d = 0` gives `0 = 0`.
4. **Coherence:** No coherence warnings for `Torus-Gradient-Parseval`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | Torus dimension for the periodic setting (plan.md section 14). |
| `(u : Torus.W1p d 2)` | source | Input torus Sobolev function $u \in W^{1,2}(\mathbb{T}^d)$ (bundling value and weak partial derivatives in $L^2(\mu_d)$). |
