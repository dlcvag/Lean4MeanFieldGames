Verdict: PASS

# Audit Comparison: Interval-C1-Endpoint-Bound

- **Note:** `vault/AnalysisBase/Sobolev/Interval-C1-Endpoint-Bound.md`
- **Lean declaration:** `AnalysisBase.Sobolev.interval_c1_endpoint_bound`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.BoxTrace`
- **Fingerprint:** `0f9bafd0d6fbf53b9b43264414670846f43b2756dbed2337b11939799d43e8f4`
- **Source:** Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Theorem 8.8, estimate (5), p. 212.

## Source Reconstruction

In Brezis (2011), Theorem 8.8, estimate (5) (p. 212), for an open interval $I \subset \mathbb{R}$ (bounded or unbounded) and $1 \le p \le \infty$, $W^{1,p}(I) \subset L^\infty(I)$ with continuous injection $\|u\|_{L^\infty(I)} \le C \|u\|_{W^{1,p}(I)}$ where $C$ depends only on $|I|$ (and is finite when $I$ is unbounded).

For a bounded nondegenerate interval $[a, b]$ ($a < b$), finite $p \in \mathbb{R}$ with $p \ge 1$, and $u \in C^1([a, b])$, the elementary local power-integral endpoint estimate obtained from the fundamental theorem of calculus and Jensen/Hölder is
$$
|u(a)|^p \le 2^{p-1}\left((b-a)^{-1}\int_{[a,b]} |u(t)|^p\,dt + (b-a)^{p-1}\int_{[a,b]} |u'(t)|^p\,dt\right).
$$

## Comparison

1. **Restricted-statement check:** The title ("Endpoint bound for C1 functions on an interval"), Statement, and Fidelity explicitly name the restriction to $C^1$ functions on a bounded nondegenerate closed interval $[a, b]$, finite real $p \ge 1$ (required by the power-integral form $|u(a)|^p$ itself, which has no $p = \infty$ analogue), and left-endpoint evaluation with explicit interval-length constants. The statement is true as written, and Fidelity clearly explains what Brezis Theorem 8.8(5) proves and that this note proves a restricted local $C^1$ power-integral estimate. This satisfies all conditions of the restricted-statement ruling (`decided 22 November 2026 in plan.md section 7`).
2. **Note vs. Lean:** Exact match. Every hypothesis and the explicit inequality match the Lean signature verbatim.
3. **Constants:** All constants (`2 ^ (p - 1)`, `(b - a)⁻¹`, `(b - a) ^ (p - 1)`) are explicit and depend only on `a`, `b`, and `p`, independent of `u`.
4. **Vacuity, junk values, and edge cases:**
   - `hab : a < b` ensures `b - a > 0`, avoiding division by zero in `(b - a)⁻¹`.
   - `hp : 1 ≤ p` includes the $p = 1$ endpoint (`2^0 = 1`, `(b - a)^0 = 1`).
   - `hu : ContDiffOn ℝ 1 u (Set.Icc a b)` ensures `u` is continuous on `[a, b]` and `deriv u` agrees with `derivWithin u (Set.Icc a b)` on `(a, b)` (a.e. on `[a, b]`), so both Lebesgue integrals are genuine finite integrals (no junk values from `deriv` at endpoints or non-integrability).
5. **Coherence:** No coherence warnings for `Interval-C1-Endpoint-Bound`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{a b : ℝ}` | ruled | Endpoints of the bounded closed interval $[a, b]$ for the restricted local estimate (decided 22 November 2026 in plan.md section 7). |
| `{p : ℝ}` | ruled | Finite real exponent required by the power-integral formula `abs (u a) ^ p` (decided 22 November 2026 in plan.md section 7). |
| `(hab : a < b)` | ruled | Nondegeneracy of the bounded interval $[a, b]$, ensuring $b - a > 0$ (decided 22 November 2026 in plan.md section 7). |
| `(hp : 1 ≤ p)` | source | Lower exponent bound $1 \le p$ from Brezis Theorem 8.8 (includes $p = 1$). |
| `{u : ℝ → ℝ}` | source | Real-valued function on the interval. |
| `(hu : ContDiffOn ℝ 1 u (Set.Icc a b))` | ruled | Restriction to $C^1$ functions on $[a, b]$ as a stepping-stone local estimate (decided 22 November 2026 in plan.md section 7). |
