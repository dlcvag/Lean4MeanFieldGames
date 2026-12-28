Verdict: PASS

# Audit Comparison: Interval-C1-Poincare

Revised on 4 December 2026: the $p = \infty$ endpoint has now been added and proved separately in `Interval-C1-Poincare-Top` (`interval_c1_poincare_top`, logged in `docs/SPEC_CHANGES.md`, 29 November 2026), resolving the previous objection on `hp_top : p ≠ ⊤`.

- **Note:** `vault/AnalysisBase/Sobolev/Interval-C1-Poincare.md`
- **Lean declaration:** `AnalysisBase.Sobolev.interval_c1_poincare`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.BoxPoincare`
- **Fingerprint:** `1f1f71defab976f6e8c93ae42305848405b30d685db31d941094986541dc8883`
- **Source:** Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Chapter 8, §8.3, Proposition 8.13, p. 218.

## Source Reconstruction

In Brezis (2011), §8.3, Proposition 8.13 (p. 218), on a bounded open interval $I = (a, b)$ and $1 \le p < \infty$, the norm $\|u'\|_{L^p(I)}$ is equivalent to $\|u\|_{W^{1,p}(I)}$ on $W^{1,p}_0(I)$, proved via the fundamental theorem of calculus $|u(x)| = |\int_a^x u'(t)\,dt| \le \int_a^b |u'(t)|\,dt$. For $C^1$ functions on $[a, b]$ ($a \le b$) vanishing at the left endpoint $u(a) = 0$, the exact inequality
$$
\|u\|_{L^p([a,b])} \le (b - a) \|u'\|_{L^p([a,b])}
$$
holds for all $1 \le p \le \infty$; here $1 \le p < \infty$ is proved in `interval_c1_poincare` and $p = \infty$ is proved separately in `Interval-C1-Poincare-Top` (`interval_c1_poincare_top`) with the same constant $b - a$.

## Comparison

1. **Endpoint `hp_top : p ≠ ⊤`:** Now splits the result into two statements, with $p = \infty$ proved separately in `Interval-C1-Poincare-Top` (`docs/SPEC_CHANGES.md`, 29 November 2026) and linked in the note's Fidelity section, so no exponent is omitted.
2. **Constants and witnesses:** No existential constants; the explicit constant `b - a` depends only on the interval length, independent of `u` and `p`.
3. **Other aspects:** The $C^1$ restriction is transparently named in the title, Statement, and Fidelity (matching the 22 November 2026 restricted-statement ruling in `plan.md` section 7). Non-vacuous (e.g., $a = 0, b = 1, u(x) = x$); `deriv u` is guarded by `ContDiffAt ℝ 1 u x` on `Icc a b`; `a = b` gives `0 ≤ 0` cleanly.
4. **Coherence:** No coherence warnings for `Interval-C1-Poincare`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{a b : ℝ}` | `source` | Endpoints of the bounded interval in Brezis Proposition 8.13. |
| `(hle : a ≤ b)` | `source` | Ordering of endpoints (allows $a = b$, generalizing $a < b$ in Brezis; trivial $0 \le 0$ when $a = b$). |
| `{p : ℝ≥0∞}` | `source` | Integrability exponent $p$ in Brezis Proposition 8.13. |
| `(hp : 1 ≤ p)` | `source` | Lower exponent bound $1 \le p$ in Brezis Proposition 8.13. |
| `(hp_top : p ≠ ⊤)` | `ruled` | `plan.md` section 14 ("Endpoints") and `docs/SPEC_CHANGES.md` (29 November 2026): splits the result into two statements, with $p = \infty$ proved separately in `Interval-C1-Poincare-Top` with the same constant $b - a$. |
| `{u : ℝ → ℝ}` | `source` | Real-valued function on the interval. |
| `(hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)` | `ruled` | Restriction to functions $C^1$ on a neighborhood of $[a, b]$ as a stepping-stone estimate (decided 22 November 2026 in `plan.md` section 7). |
| `(hua : u a = 0)` | `source` | Left-endpoint vanishing hypothesis used in Brezis's proof of Proposition 8.13. |
