# Fidelity comparison: `Young-Periodic-L1`

Verdict: PASS

## Step 2: Source premises and quantifiers (reconstructed before reading note or Lean)

In standard harmonic and periodic analysis on $\mathbb{R}^d$ and $\mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d$ (the $q = 1, r = p$ case of periodized Young's convolution inequality, cf. Brezis (2011), Theorem 4.15):
- **Setting:** $d \in \mathbb{N}$, $Q = (0, 1]^d \subset \mathbb{R}^d$, $F$ is a real Banach space, and $1 \le p \le \infty$.
- **Premises:** $k \in L^1(\mathbb{R}^d; \mathbb{R})$, and $f : \mathbb{R}^d \to F$ is $\mathbb{Z}^d$-periodic with $f \in L^p(Q; F)$.
- **Conclusion:**
  1. For almost every $x \in \mathbb{R}^d$, $y \mapsto k(y) f(x - y)$ is integrable on $\mathbb{R}^d$.
  2. $k * f \in L^p(Q; F)$ and
     $$\|k * f\|_{L^p(Q)} \le \|k\|_{L^1(\mathbb{R}^d)} \, \|f\|_{L^p(Q)}.$$

## Comparison: Source vs. Note vs. Lean

- **Source vs. Note:** The note states: "Let $Q = (0, 1]^d$. Let $1 \le p \le \infty$, let $k \in L^1(\mathbb{R}^d)$ be real-valued, and let $f : \mathbb{R}^d \to F$ be $\mathbb{Z}^d$-periodic with $f \in L^p(Q; F)$, where $F$ is a real Banach space. Then the integral defining $k * f$ converges for almost every $x$, and $k * f \in L^p(Q; F)$ with $\Vert k * f \Vert_{L^p(Q)} \le \Vert k \Vert_{L^1(\mathbb{R}^d)} \Vert f \Vert_{L^p(Q)}$."
- **Note vs. Lean (`AnalysisBase.Domains.young_periodic_L1`):**
  The Lean theorem states:
  ```lean
  theorem young_periodic_L1 {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] {p : ℝ≥0∞} (hp : 1 ≤ p)
      {k : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → F}
      (hk : MemLp k 1 volume)
      (hper : ∀ (n : Fin d → ℤ) x, f (x + WithLp.toLp 2 (fun i => (n i : ℝ))) = f x)
      (hf : MemLp f p (volume.restrict cell[d])) :
      (∀ᵐ x, ConvolutionExistsAt k f x (ContinuousLinearMap.lsmul ℝ ℝ) volume) ∧
        MemLp (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) p (volume.restrict cell[d]) ∧
        eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) p (volume.restrict cell[d]) ≤
          eLpNorm k 1 volume * eLpNorm f p (volume.restrict cell[d])
  ```
  - Challenge and library signatures match identically.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension $d \in \mathbb{N}$ |
| `{F : Type*}` | `typing` | Carrier type of the target Banach space $F$ |
| `[NormedAddCommGroup F]` | `standing` | Normed additive group structure on $F$ |
| `[NormedSpace ℝ F]` | `standing` | Real normed vector space structure on $F$ |
| `[CompleteSpace F]` | `source` | Completeness of $F$ (Banach space hypothesis) |
| `{p : ℝ≥0∞}` | `source` | Exponent $p \in [1, \infty]$ |
| `(hp : 1 ≤ p)` | `source` | Condition $1 \le p$ |
| `{k : EuclideanSpace ℝ (Fin d) → ℝ}` | `source` | Kernel $k : \mathbb{R}^d \to \mathbb{R}$ |
| `{f : EuclideanSpace ℝ (Fin d) → F}` | `source` | Periodic function $f : \mathbb{R}^d \to F$ |
| `(hk : MemLp k 1 volume)` | `source` | $k \in L^1(\mathbb{R}^d)$ |
| `(hper : ∀ (n : Fin d → ℤ) x, f (x + WithLp.toLp 2 (fun i => (n i : ℝ))) = f x)` | `source` | $\mathbb{Z}^d$-periodicity of $f$ |
| `(hf : MemLp f p (volume.restrict (setOf fun x => ∀ i, x.ofLp i ∈ Set.Ioc 0 1)))` | `source` | $f \in L^p(Q; F)$ |

## Witness Dependency and Definition Closure Check

- **Theorem witness dependency:** The conclusion consists of almost-everywhere convolution existence, `MemLp` membership, and an `eLpNorm` inequality, with no existential parameters.
- **Definitions in closure:** Uses only Mathlib's `MemLp`, `eLpNorm`, `ConvolutionExistsAt`, `convolution`, and `ContinuousLinearMap.lsmul`. No project-defined definitions appear in the statement.
- **Vacuity / junk values:** Because `∀ᵐ x, ConvolutionExistsAt k f x (ContinuousLinearMap.lsmul ℝ ℝ) volume` is proved in the first conjunct, the convolution integral is genuinely integrable almost everywhere and does not rely on Bochner-integral `0` junk values.

## Mechanical Checks (`mfg.py coherence`)

No mechanical warnings from `mfg.py coherence` apply to this note.
