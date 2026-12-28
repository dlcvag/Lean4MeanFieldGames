Verdict: PASS

# Audit Comparison: Torus-H1-Fourier-Characterization

- **Note:** `vault/AnalysisBase/Sobolev/Torus-H1-Fourier-Characterization.md`
- **Lean declaration:** `AnalysisBase.Sobolev.torus_h1_fourier_characterization`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.TorusFourier`
- **Fingerprint:** `5af0c307cafd10464e3c3e63f83d809d6b219fcf753fb94050e120eeb3384f1d`
- **Source:** Evans (2010), *Partial Differential Equations*, 2nd ed., §5.8.5, Theorem 8(i), p. 297.

## Source Reconstruction

In Evans (2010), §5.8.5, Theorem 8(i) (p. 297), for $u \in L^2(\mathbb{R}^n)$ and $k \in \mathbb{N}$, $u \in H^k(\mathbb{R}^n)$ if and only if $(1 + |\xi|^2)^{k/2} \hat{u} \in L^2(\mathbb{R}^n)$.

On the unit torus $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ with Haar probability measure $\mu_d$, for $u \in L^2(\mathbb{T}^d, \mu_d; \mathbb{R})$ (whose Fourier coefficients are already in $\ell^2(\mathbb{Z}^d)$ by Parseval), $u$ is the value projection of an element $v \in W^{1,2}(\mathbb{T}^d)$ if and only if $\sum_{k \in \mathbb{Z}^d} \left(\sum_{i=0}^{d-1} k_i^2\right) |\hat{u}(k)|^2 < \infty$.

## Comparison

1. **Setting and fidelity:** Exact first-order periodic analogue on $\mathbb{T}^d$ (`plan.md section 14`). Fidelity accurately explains that $u \in L^2$ already supplies $\ell^2$-summability of the unweighted coefficients, so only the $|k|^2$ weight is needed, and that the theorem characterizes membership in `Torus.W1p d 2` rather than norm equality.
2. **Note vs. Lean:** Exact match. Both sides of the equivalence match the Statement verbatim.
3. **Vacuity, junk values, and edge cases:**
   - Uses `Summable` explicitly rather than a `tsum` inequality, preventing junk 0 values for divergent series.
   - `u ∈ L^2(μ_d) ⊆ L^1(μ_d)` on the probability space `torusMeasure d`, so `mFourierCoeff` is a genuine integral independent of a.e. representatives.
   - `d = 0` is handled cleanly (weighted sequence is identically 0, hence summable, and the empty gradient tuple yields $v \in W^{1,2}(\mathbb{T}^0)$).
4. **Coherence:** No coherence warnings for `Torus-H1-Fourier-Characterization`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | Torus dimension for the periodic setting (plan.md section 14). |
| `(u : Lp ℝ 2 (torusMeasure d))` | source | Input $L^2$ function on the torus in the first-order periodic analogue of Evans §5.8.5 Theorem 8(i). |
