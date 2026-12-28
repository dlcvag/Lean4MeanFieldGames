Verdict: PASS

## Source premises and quantifiers

Source: L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (`evansgariepy2015`), `literature/books/foundations/EvansGariepy2015.pdf`, Section 6.1.3, Definition 6.1 (printed p. 262) and Theorem 6.4 with Remarks (i)–(ii) (printed pp. 263–265):
- **Definition 6.1:** A map $f : \mathbb{R}^n \to \mathbb{R}^m$ is approximately differentiable at $x \in \mathbb{R}^n$ if there exists linear $L : \mathbb{R}^n \to \mathbb{R}^m$ with
  $$\operatorname{ap\,lim}_{y \to x} \frac{\lvert f(y) - f(x) - L(y - x)\rvert}{\lvert y - x\rvert} = 0$$
  (unique by Theorem 6.3, denoted $\operatorname{ap}\, Df(x)$).
- **Theorem 6.4:** Assume $f \in BV_{\mathrm{loc}}(\mathbb{R}^n)$. Then $f$ is approximately differentiable $\mathcal{L}^n$-a.e.
- **Remark (i):** $\operatorname{ap}\, Df = Df$ $\mathcal{L}^n$-a.e., where $Df$ is the density of $[Df]_{\mathrm{ac}}$ (Section 5.1, pp. 196–197).
- **Remark (ii):** Since $W^{1,p}_{\mathrm{loc}}(\mathbb{R}^n) \subset BV_{\mathrm{loc}}(\mathbb{R}^n)$ for $1 \le p \le \infty$, each Sobolev function is approximately differentiable $\mathcal{L}^n$-a.e. with approximate derivative equal to its weak derivative $\mathcal{L}^n$-a.e.

## Statement and note comparison

Checked against `vault/AnalysisBase/BoundedVariation/BV-Approximate-Differentiability.md` and `Challenges/AnalysisBase/BoundedVariation/BVDifferentiability.lean:95-134`:

- **Definition of approximate differentiability and sign:** `ApproxDifferentiableAt` / `HasApproxFDerivAt` use the density condition in closed balls `Metric.closedBall x r` with `L(y - x)` (`y - x` matches Definition 6.1 and Theorem 6.4; unrelated Definition 6.2 misprint row 6 does not apply). Real-valued `f : E d → ℝ` is embedded into `E 1` via `y ↦ EuclideanSpace.single 0 (f y)`, and vector `g x` / `h x` into the linear map `(innerSL ℝ (g x)).smulRight (EuclideanSpace.single 0 1)`.
- **Theorem 6.4 (`bv_ae_approxDifferentiableAt`):** Exact match (`∀ V, IsOpen V → IsCompact (closure V) → MemBV V f` equals $BV_{\mathrm{loc}}(\mathbb{R}^d)$ via `bvLoc_iff_memBV`).
- **Remark (i) (`bv_ae_hasApproxFDerivAt_density`):** Takes the derivative and Lebesgue decomposition data `(μ, σ, N, g)` from Section 5.1 (proved to exist for every `f ∈ BV_loc` by `bvLoc_structure` and `bvLoc_lebesgue_decomposition`, uniquely determining `g = Df` a.e.) and concludes `HasApproxFDerivAt` with derivative from `g x` (which by uniqueness is $\operatorname{ap}\, Df(x)$).
- **Remark (ii) (`bv_ae_hasApproxFDerivAt_of_weakGradient`):** Assumes `LocallyIntegrable f volume`, `LocallyIntegrable h volume`, and the $L^1_{\mathrm{loc}}$ weak gradient identity `hweak` — which holds for all $W^{1,p}_{\mathrm{loc}}(\mathbb{R}^d)$ ($1 \le p \le \infty$) and gives `ap Df = h` a.e.
- **Constants and witnesses:** None of the three theorems contain existential witnesses or hidden constants.
- **Non-vacuity and coherence:** Verified with $f = 0$, $\mu = 0$, $N = \emptyset$, $g = 0$ and any $C^1$ function with $h = \nabla f$. No mechanical coherence warnings.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | standing | Ambient Euclidean dimension (`EvansGariepy2015`, Section 6.1, p. 257). |
| `{f : E d → ℝ}` | source | Function $f : \mathbb{R}^d \to \mathbb{R}$ in Theorem 6.4 and Remarks (i)–(ii) (pp. 263–264). |
| `(hf : ∀ V, IsOpen V → IsCompact (closure V) → MemBV V f)` | source | $f \in BV_{\mathrm{loc}}(\mathbb{R}^d)$ in `bv_ae_approxDifferentiableAt` and `bv_ae_hasApproxFDerivAt_density`. |
| `{μ : Measure (E d)}`, `{σ g : E d → E d}`, `{N : Set (E d)}` | source | Variation measure $\mu = \lVert Df\rVert$, polar density $\sigma$, singular carrier $N$, and $Df$ density $g$ of Section 5.1 (pp. 194–197). |
| `(hμK ...)`, `(hσm ...)`, `(hσ ...)`, `(hrep ...)` | source | Structure theorem conditions (Theorem 5.1) for `(μ, σ)` in `bv_ae_hasApproxFDerivAt_density`. |
| `(hN ...)`, `(hN0 ...)`, `(hac ...)`, `(hg ...)`, `(hdec ...)` | source | Lebesgue decomposition conditions (Section 5.1, pp. 196–197) identifying `g = Df` in `bv_ae_hasApproxFDerivAt_density`. |
| `{h : E d → E d}` | source | Weak gradient $h \in L^1_{\mathrm{loc}}(\mathbb{R}^d; \mathbb{R}^d)$ in Remark (ii) (`bv_ae_hasApproxFDerivAt_of_weakGradient`, p. 264). |
| `(hf : LocallyIntegrable f volume)`, `(hh : LocallyIntegrable h volume)` | source | Local integrability of `f` and its weak gradient `h` in Remark (ii). |
| `(hweak : ∀ φ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∫ x, f x * div φ x = -∫ x, inner ℝ (φ x) (h x))` | source | Integration-by-parts characterization of weak gradient $h = Df$ in Remark (ii) (p. 264). |
