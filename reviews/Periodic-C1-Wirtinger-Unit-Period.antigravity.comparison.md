Verdict: PASS

## Source & Premises Reconstruction

The note `vault/AnalysisBase/Sobolev/Periodic-C1-Wirtinger-Unit-Period.md` is tagged `project-lemma` with `sources: []` (per `plan.md`, section 7). Its statement defines the scope:
- Let $f : \mathbb{R} \to \mathbb{R}$ be of class $C^1$ and $1$-periodic, $f(x + 1) = f(x)$ for all $x \in \mathbb{R}$, with $\int_0^1 f(a)\,da = 0$.
- Then
  $$4\pi^2 \int_0^1 f(a)^2\,da \le \int_0^1 f'(a)^2\,da.$$

## Comparison: Vault Note vs. Lean Declaration

In `Challenges/AnalysisBase/Sobolev/PeriodicC1Wirtinger.lean`:
- `wirtinger_unit_period {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f 1) (hmean : ∫ a in (0 : ℝ)..1, f a = 0) : 4 * Real.pi ^ 2 * ∫ a in (0 : ℝ)..1, (f a) ^ 2 ≤ ∫ a in (0 : ℝ)..1, (deriv f a) ^ 2`

Every binder, hypothesis, and conclusion matches the vault statement literally.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{f : ℝ → ℝ}` | ruled (plan.md, section 7, project lemma) | Real function $f$ stated in the note. |
| `(hf : ContDiff ℝ 1 f)` | ruled (plan.md, section 7, project lemma) | Global $C^1$ regularity stated in the note. |
| `(hper : Function.Periodic f 1)` | ruled (plan.md, section 7, project lemma) | $1$-periodicity stated in the note. |
| `(hmean : ∫ a in (0 : ℝ)..1, f a = 0)` | ruled (plan.md, section 7, project lemma) | Zero-mean condition on $[0, 1]$ stated in the note. |

## Vacuity, Junk Values, and Proof Sketch

- **Junk values:** Global `hf : ContDiff ℝ 1 f` ensures `deriv f a` is a genuine derivative everywhere (never differentiability junk `0`), and `f`, `f ^ 2`, and `(deriv f) ^ 2` are continuous on `[0, 1]`, so all three interval integrals are genuine (never non-integrability `0` junk).
- **Non-vacuity:** Non-vacuous; e.g., $f(x) = \sin(2\pi x)$ is $C^1$, $1$-periodic, and mean-zero on $[0, 1]$, attaining sharp equality $4\pi^2 \cdot \frac{1}{2} = \frac{1}{2} (2\pi)^2$.
- **Proof sketch:** Consider complex Fourier coefficients $c_n(f) = \int_0^1 e^{-2\pi i n a} f(a)\,da$ and $c_n(f')$ on `[0, 1]`. By `hmean`, $c_0(f) = 0$. Integration by parts (`fourierCoeffOn_of_hasDerivAt`), using $f(1) = f(0)$ from `hper`, gives $c_n(f') = 2\pi i n\,c_n(f)$, so $4\pi^2 \lVert c_n(f) \rVert^2 \le \lVert c_n(f') \rVert^2$ for every $n \in \mathbb{Z}$ (equality for $n = 0$ since $c_0(f) = 0$, and $1 \le n^2$ for $n \ne 0$). Parseval's identity (`hasSum_sq_fourierCoeffOn`) relates $\sum_{n \in \mathbb{Z}} \lVert c_n \rVert^2$ to the $L^2(0, 1)$ integrals of $f$ and $f'$, yielding the inequality.
- **Mechanical warnings:** `mfg.py coherence` reports no warnings for `Periodic-C1-Wirtinger-Unit-Period`.
