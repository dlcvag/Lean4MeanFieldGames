# Fidelity comparison: `Young-Periodic`

Verdict: PASS

## Step 2: Source premises and quantifiers (reconstructed before reading note or Lean)

In standard harmonic and periodic analysis on $\mathbb{R}^d$ and $\mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d$ (combining periodization of a kernel on $\mathbb{R}^d$ in the Wiener amalgam space $W(L^q, \ell^1)(\mathbb{R}^d)$ with Young's convolution inequality on $\mathbb{T}^d$, as in Brezis (2011), Theorem 4.15):
- **Setting:** $d \in \mathbb{N}$, $Q = (0, 1]^d \subset \mathbb{R}^d$, $F$ is a real Banach space, and $1 \le p, q, r \le \infty$ with $1 + \frac{1}{r} = \frac{1}{p} + \frac{1}{q}$.
- **Premises:** $k : \mathbb{R}^d \to \mathbb{R}$ is measurable with $\sum_{n \in \mathbb{Z}^d} \|k\|_{L^q(Q + n)} < \infty$, and $f : \mathbb{R}^d \to F$ is $\mathbb{Z}^d$-periodic with $f \in L^p(Q; F)$.
- **Conclusion:**
  1. For almost every $x \in \mathbb{R}^d$, $y \mapsto k(y) f(x - y)$ is integrable on $\mathbb{R}^d$.
  2. The convolution $(k * f)(x) = \int_{\mathbb{R}^d} k(y) f(x - y) \, dy$ is $\mathbb{Z}^d$-periodic.
  3. $k * f \in L^r(Q; F)$ and
     $$\|k * f\|_{L^r(Q)} \le \left(\sum_{n \in \mathbb{Z}^d} \|k\|_{L^q(Q + n)}\right) \|f\|_{L^p(Q)}.$$

## Comparison: Source vs. Note vs. Lean

- **Source vs. Note:** The note states: "Let $Q = (0, 1]^d$. Let $1 \le p, q, r \le \infty$ with $1 + \frac1r = \frac1p + \frac1q$, where $\frac1\infty = 0$. Let $k : \mathbb{R}^d \to \mathbb{R}$ be measurable with $\sum_{n \in \mathbb{Z}^d} \Vert k \Vert_{L^q(Q + n)} < \infty$, and let $f : \mathbb{R}^d \to F$ be $\mathbb{Z}^d$-periodic with $f \in L^p(Q; F)$, where $F$ is a real Banach space. Then for almost every $x$, the function $y \mapsto k(y) f(x - y)$ is integrable on $\mathbb{R}^d$. The convolution $k * f$ is periodic, lies in $L^r(Q; F)$, and $\Vert k * f \Vert_{L^r(Q)} \le \bigl( \sum_{n \in \mathbb{Z}^d} \Vert k \Vert_{L^q(Q + n)} \bigr) \Vert f \Vert_{L^p(Q)}$."
- **Note vs. Lean (`AnalysisBase.Domains.young_periodic`):**
  The Lean theorem states:
  ```lean
  theorem young_periodic {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : 1 + r⁻¹ = p⁻¹ + q⁻¹)
      {k : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → F}
      (hk : AEStronglyMeasurable k volume)
      (hkq : ∑' n : Fin d → ℤ, eLpNorm k q (volume.restrict
        ((fun x => x + WithLp.toLp 2 (fun i => (n i : ℝ))) '' cell[d])) ≠ ⊤)
      (hper : ∀ (n : Fin d → ℤ) x, f (x + WithLp.toLp 2 (fun i => (n i : ℝ))) = f x)
      (hf : MemLp f p (volume.restrict cell[d])) :
      (∀ᵐ x, ConvolutionExistsAt k f x (ContinuousLinearMap.lsmul ℝ ℝ) volume) ∧
        (∀ (n : Fin d → ℤ) x,
          (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) (x + WithLp.toLp 2 (fun i => (n i : ℝ))) =
            (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x) ∧
        MemLp (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) r (volume.restrict cell[d]) ∧
        eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) r (volume.restrict cell[d]) ≤
          (∑' n : Fin d → ℤ, eLpNorm k q (volume.restrict
            ((fun x => x + WithLp.toLp 2 (fun i => (n i : ℝ))) '' cell[d]))) *
            eLpNorm f p (volume.restrict cell[d])
  ```
  - Note that `1 + r⁻¹ = p⁻¹ + q⁻¹` together with `1 ≤ p` and `1 ≤ q` implies `1 ≤ r` (since `1 + r⁻¹ = p⁻¹ + q⁻¹ ≤ 1 + 1 = 2`, so `r⁻¹ ≤ 1`, hence `1 ≤ r`).
  - Challenge and library signatures match identically.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension $d \in \mathbb{N}$ |
| `{F : Type*}` | `typing` | Carrier type of the target Banach space $F$ |
| `[NormedAddCommGroup F]` | `standing` | Normed additive group structure on $F$ |
| `[NormedSpace ℝ F]` | `standing` | Real normed vector space structure on $F$ |
| `[CompleteSpace F]` | `source` | Completeness of $F$ (Banach space hypothesis) |
| `{p q r : ℝ≥0∞}` | `source` | Exponents $p, q, r \in [1, \infty]$ |
| `(hp : 1 ≤ p)` | `source` | Condition $1 \le p$ |
| `(hq : 1 ≤ q)` | `source` | Condition $1 \le q$ |
| `(hpqr : 1 + r⁻¹ = p⁻¹ + q⁻¹)` | `source` | Young exponent relation $1 + \frac{1}{r} = \frac{1}{p} + \frac{1}{q}$ |
| `{k : EuclideanSpace ℝ (Fin d) → ℝ}` | `source` | Kernel $k : \mathbb{R}^d \to \mathbb{R}$ |
| `{f : EuclideanSpace ℝ (Fin d) → F}` | `source` | Periodic function $f : \mathbb{R}^d \to F$ |
| `(hk : AEStronglyMeasurable k volume)` | `source` | Measurability of $k$ on $\mathbb{R}^d$ |
| `(hkq : ∑' n : Fin d → ℤ, eLpNorm k q ... ≠ ⊤)` | `source` | Finiteness of $\sum_{n \in \mathbb{Z}^d} \|k\|_{L^q(Q + n)}$ |
| `(hper : ∀ (n : Fin d → ℤ) x, f (x + WithLp.toLp 2 (fun i => (n i : ℝ))) = f x)` | `source` | $\mathbb{Z}^d$-periodicity of $f$ |
| `(hf : MemLp f p (volume.restrict (setOf fun x => ∀ i, x.ofLp i ∈ Set.Ioc 0 1)))` | `source` | $f \in L^p(Q; F)$ |

## Witness Dependency and Definition Closure Check

- **Theorem witness dependency:** The conclusion consists of almost-everywhere convolution existence, universal periodicity, `MemLp` membership, and an `eLpNorm` inequality, with no existential parameters.
- **Definitions in closure:** Uses only Mathlib's `AEStronglyMeasurable`, `eLpNorm`, `MemLp`, `ConvolutionExistsAt`, `convolution`, and `ContinuousLinearMap.lsmul`. No project-defined definitions appear in the statement.
- **Vacuity / junk values:**
  - Because `∀ᵐ x, ConvolutionExistsAt k f x (ContinuousLinearMap.lsmul ℝ ℝ) volume` is explicitly proved as the first conjunct of the conclusion, the convolution `k ⋆ f` is genuinely integrable almost everywhere and does not rely on Bochner-integral `0` junk values.
  - Because `tsum` (`∑'`) is over `ℝ≥0∞`, `∑' n, eLpNorm k q ... ≠ ⊤` is the exact summability condition in `[0, \infty]$ without `tsum` non-summability `0` junk.

## Mechanical Checks (`mfg.py coherence`)

No mechanical warnings from `mfg.py coherence` apply to this note.
