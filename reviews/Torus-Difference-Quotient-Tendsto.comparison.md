Verdict: PASS
Rechecked on 9 December 2026; the statement is unchanged.

# Audit Comparison: Torus-Difference-Quotient-Tendsto

- **Note:** `vault/AnalysisBase/Sobolev/Torus-Difference-Quotient-Tendsto.md`
- **Lean declaration:** `AnalysisBase.Sobolev.torus_differenceQuotient_tendsto`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.TorusDifferenceQuotients`
- **Fingerprint:** `913d0435aa8a7268727265f8505864900af2d7361caef160bae91e040f20a646`
- **Sources:** Evans (2010), *Partial Differential Equations*, 2nd ed., §5.8.2 Theorem 3(i) (p. 292) and §5.3.2 Theorem 2 (p. 265); Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Theorem 9.2 (p. 265).

## Source Reconstruction

Combining uniform $L^p$ difference-quotient bounds (Evans §5.8.2 Theorem 3(i)) with smooth approximation in $W^{1,p}$ for $1 \le p < \infty$ (Evans §5.3.2 Theorem 2; Brezis Theorem 9.2), for every $u \in W^{1,p}(\mathbb{T}^d)$ with $1 \le p < \infty$ and each coordinate $i$, the difference quotient $(u(\cdot + h e_i) - u)/h$ converges strongly in $L^p(\mathbb{T}^d)$ to $\partial_i u$ as $h \to 0$ ($h \neq 0$).

Both endpoints are handled accurately: $p = 1$ holds and is included, while $p = \infty$ genuinely fails (e.g., for a periodic triangle/sawtooth wave $u \in W^{1,\infty}(\mathbb{T}^1)$ whose weak derivative jumps between $+1$ and $-1$, $\|(u(\cdot + h) - u)/h - u'\|_{L^\infty(\mathbb{T}^1)} \ge 1$ for all $h \neq 0$).

## Comparison

1. **Source vs. Note vs. Lean:** Exact match. The periodic torus setting (`plan.md section 14`) and the provenance from Evans and Brezis are accurately explained in Fidelity.
2. **Vacuity, junk values, and endpoints:**
   - `[Fact (1 ≤ p)]` includes $p = 1$, and `(hp_top : p ≠ ⊤)` is genuinely necessary (false at $p = \infty$).
   - The punctured neighborhood filter `nhdsWithin 0 {0}ᶜ` excludes $h = 0$, avoiding division-by-zero junk.
   - `eLpNorm` of `Lp` representatives is independent of representatives, and `d = 0` is handled cleanly (empty `Fin 0`).
3. **Coherence:** No coherence warnings for `Torus-Difference-Quotient-Tendsto`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | Torus dimension for the periodic setting (plan.md section 14). |
| `{p : ℝ≥0∞}` | source | Integrability exponent $p$ in Evans §5.3.2 Theorem 2 / §5.8.2 Theorem 3(i) and Brezis Theorem 9.2. |
| `[Fact (1 ≤ p)]` | source | Lower exponent bound $1 \le p$ (includes $p = 1$, also supplies the `Lp`/`W1p` typeclass witness). |
| `(hp_top : p ≠ ⊤)` | source | Upper exponent bound $p < \infty$ (genuinely necessary: strong $L^\infty$ convergence fails for non-$C^1$ Lipschitz functions in $W^{1,\infty}(\mathbb{T}^d)$). |
| `(u : Torus.W1p d p)` | source | Input torus Sobolev function $u \in W^{1,p}(\mathbb{T}^d)$ (bundling value and weak partial derivatives in $L^p(\mu_d)$). |
| `(i : Fin d)` | source | Coordinate direction index $i \in \{0, \ldots, d-1\}$. |
