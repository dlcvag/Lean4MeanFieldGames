Verdict: PASS

## Source & Premises Reconstruction

The source is L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions* (Revised Edition, 2015), Chapter 6, Section 6.1.1, NOTATION (p. 257) and Theorem 6.1 ("Differentiability for BV functions", p. 258):
- Standing premises (Section 6.1.1, p. 257, referring to Section 5.1): $f \in BV_{\mathrm{loc}}(\mathbb{R}^n)$; the derivative measure $[Df] = [Df]_{\mathrm{ac}} + [Df]_{\mathrm{s}} = \mathcal{L}^n \llcorner Df + [Df]_{\mathrm{s}}$ decomposes into an absolutely continuous part with density $Df \in L^1_{\mathrm{loc}}(\mathbb{R}^n; \mathbb{R}^n)$ and a singular part $[Df]_{\mathrm{s}}$ carried by a Lebesgue-null Borel set $N$. By the Structure Theorem of Section 5.1, $[Df] = \sigma \|Df\|$, where $\|Df\|$ is a Radon measure and $\|\sigma\| = 1$ $\|Df\|$-a.e.
- Conclusion of printed Theorem 6.1: for $\mathcal{L}^n$-a.e. $x \in \mathbb{R}^n$,
  $$\left(\fint_{B(x, r)} \lvert f(y) - f(x) - Df(x) \cdot (y - x) \rvert^{1^*} \, dy\right)^{1/1^*} = o(r) \quad \text{as } r \to 0,$$
  where $1^* = n/(n-1)$ is the Sobolev conjugate exponent.
- Endpoint $n = 1$: Evans & Gariepy do not discuss $n = 1$, where $1^* = n/(n-1)$ is infinite. This note is tagged `project-lemma` and states the endpoint $1^* = \infty$ by replacing the $L^{1^*}$ ball average with the essential supremum (`eLpNorm ... ⊤`) over $B(x, r) = (x - r, x + r)$ with respect to Lebesgue measure.

## Comparison: Vault Note vs. Lean Declaration

In `Challenges/AnalysisBase/BoundedVariation/BVDifferentiabilityLine.lean` (backed by `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`):
- `bv_ae_linfty_differentiable_dim_one {f : E 1 → ℝ} (hf : ∀ V : Set (E 1), IsOpen V → IsCompact (closure V) → MemBV V f) {μ : Measure (E 1)} {σ g : E 1 → E 1} {N : Set (E 1)} (hμK : ∀ K : Set (E 1), IsCompact K → μ K < ⊤) (hσm : AEStronglyMeasurable σ μ) (hσ : ∀ᵐ x ∂μ, ‖σ x‖ = 1) (hrep : ∀ φ : E 1 → E 1, ContDiff ℝ 1 φ → HasCompactSupport φ → (∫ x, f x * div φ x) = -∫ x, inner ℝ (φ x) (σ x) ∂μ) (hN : MeasurableSet N) (hN0 : volume N = 0) (hac : μ.restrict Nᶜ ≪ volume) (hg : LocallyIntegrable g volume) (hdec : ∀ K : Set (E 1), IsCompact K → ∀ A : Set (E 1), MeasurableSet A → A ⊆ K → (∫ x in A ∩ Nᶜ, σ x ∂μ) = ∫ x in A, g x) : ∀ᵐ x : E 1, Tendsto (fun r : ℝ => ENNReal.ofReal r⁻¹ * eLpNorm (fun y => f y - f x - inner ℝ (g x) (y - x)) ⊤ (volume.restrict (ball x r))) (𝓝[>] 0) (𝓝 0)`

This matches every detail of `vault/AnalysisBase/BoundedVariation/BV-Differentiability-Dimension-One.md`: `E 1` is `EuclideanSpace ℝ (Fin 1)`, `MemBV V f` means `Integrable f (volume.restrict V) ∧ variation V f < ⊤`, `(μ, σ, N, g)` packages the BV Structure Theorem and Lebesgue decomposition data for `[Df]`, and the conclusion expresses $r^{-1} \operatorname{ess\,sup}_{y \in B(x, r)} \lvert f(y) - f(x) - g(x)(y - x)\rvert \to 0$ as $r \to 0^+$ in $[0, \infty]$ (`ℝ≥0∞`), including finiteness for small $r$.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{f : E 1 → ℝ}` | source | Real-valued function $f$ on $\mathbb{R}^1$ in Evans & Gariepy Theorem 6.1 at $n = 1$. |
| `(hf : ∀ V : Set (E 1), IsOpen V → IsCompact (closure V) → MemBV V f)` | source | Local bounded variation $f \in BV_{\mathrm{loc}}(\mathbb{R}^1)$ (Evans & Gariepy Theorem 6.1). |
| `{μ : Measure (E 1)}` | standing | Total variation Radon measure $\lVert Df \rVert$ in the Section 5.1 / 6.1.1 representation $[Df] = \sigma \mu$. |
| `{σ g : E 1 → E 1}` | standing | Polar vector $\sigma$ and Lebesgue-density $g = Df$ of $[Df]_{\mathrm{ac}}$ in the Section 6.1.1 notation. |
| `{N : Set (E 1)}` | standing | Lebesgue-null measurable carrier $N$ of the singular part $[Df]_{\mathrm{s}}$ (Section 6.1.1). |
| `(hμK : ∀ K : Set (E 1), IsCompact K → μ K < ⊤)` | standing | Local finiteness of the Radon variation measure $\mu$ on compact sets (Section 5.1 / 6.1.1). |
| `(hσm : AEStronglyMeasurable σ μ)` | standing | $\mu$-measurability of the polar direction $\sigma$ from the Structure Theorem (Section 5.1). |
| `(hσ : ∀ᵐ x ∂μ, ‖σ x‖ = 1)` | standing | Unit-norm property $\lVert \sigma \rVert = 1$ $\mu$-a.e. from the Structure Theorem (Section 5.1). |
| `(hrep : ∀ φ : E 1 → E 1, ... → (∫ x, f x * div φ x) = -∫ x, inner ℝ (φ x) (σ x) ∂μ)` | standing | Integration-by-parts defining $[Df] = \sigma \mu$ against compactly supported $C^1$ fields (Section 5.1). |
| `(hN : MeasurableSet N)` | standing | Borel/measurable set $N$ carrying $[Df]_{\mathrm{s}}$ in the Lebesgue decomposition (Section 6.1.1). |
| `(hN0 : volume N = 0)` | standing | Singular carrier condition $\mathcal{L}^1(N) = 0$ (Section 6.1.1). |
| `(hac : μ.restrict Nᶜ ≪ volume)` | standing | Absolute continuity of $\mu \llcorner N^c$ with respect to $\mathcal{L}^1$ (Section 6.1.1). |
| `(hg : LocallyIntegrable g volume)` | standing | Local integrability $Df \in L^1_{\mathrm{loc}}(\mathbb{R}^1)$ of the absolutely continuous density (Section 6.1.1, p. 257). |
| `(hdec : ∀ K, IsCompact K → ∀ A, MeasurableSet A → A ⊆ K → (∫ x in A ∩ Nᶜ, σ x ∂μ) = ∫ x in A, g x)` | standing | Identification of $g$ as the density of $[Df]_{\mathrm{ac}} = (\sigma \mu)\llcorner N^c$ on bounded sets (Section 6.1.1, p. 257). |

## Vacuity, Junk Values, and Proof Sketch

- **Junk values:**
  - `hf` includes `Integrable f (volume.restrict V)` on precompact open sets `V`, so `f` is locally integrable (hence a.e. strongly measurable) and `eLpNorm ... ⊤ (volume.restrict (ball x r))` is genuine rather than trivial `0` from non-measurability, and evaluates in `ℝ≥0∞` so finiteness for small $r$ is genuinely proved.
  - `(𝓝[>] 0)` enforces $r > 0$, avoiding `0⁻¹ = 0` or `ENNReal.ofReal` on negative `r⁻¹`.
  - Compact support of `φ` and `hμK`, `hf` make both integrals in `hrep` well-defined Bochner integrals (never junk `0` from non-integrability); similarly `hdec` integrates over compactly contained measurable `A ⊆ K` where `μ K < ⊤`, `‖σ‖ = 1` $\mu$-a.e., and `LocallyIntegrable g volume`.
- **Non-vacuity:** Non-vacuous; met by $f = 0$ ($\mu = 0, N = \emptyset, g = 0$), by $f(t) = \lvert t \rvert$ ($\mu = \mathcal{L}^1$, $\sigma = g = \operatorname{sign}$, $N = \emptyset$), and by the `bvLoc_structure` and `bvLoc_lebesgue_decomposition` data of any $f \in BV_{\mathrm{loc}}(\mathbb{R}^1)$.
- **Proof sketch:** Fix a point $x \in \mathbb{R}^1$ satisfying the Lebesgue point conditions $\fint_{B(x, r)} \lvert f(y) - f(x) \rvert\,dy \to 0$, $\fint_{B(x, r)} \lvert g(y) - g(x) \rvert\,dy \to 0$, and $r^{-1} \mu(B(x, r) \cap N) \to 0$ (which hold $\mathcal{L}^1$-a.e., and on $B(x, r)$ also give $\frac{1}{r} \fint_{B(x, r)} \lvert f(y) - f(x) - g(x)(y - x) \rvert\,dy \to 0$ as in Step 4 of Evans & Gariepy Theorem 6.1). Set $u(y) = f(y) - f(x) - g(x)(y - x)$ on $B = B(x, r)$. For any two continuous probability densities $\eta, \chi \in C_c(B)$, the difference $\Phi$ of their cumulative distribution functions belongs to $C^1_c(B)$ with $\lvert \Phi \rvert \le 1$ and $\Phi' = \eta - \chi$, so testing $u$ gives $\lvert \int u\eta - \int u\chi \rvert \le V_B(u)$. Choosing $\chi$ supported in $B(x, r/2)$ with $\chi \le 4 / \mathcal{L}^1(B)$ and taking $\eta$ as an approximate identity around a Lebesgue point $y \in B$ yields $\lvert u(y) \rvert \le V_B(u) + \frac{2}{r} \int_B \lvert u \rvert$ for a.e. $y \in B$. Finally, $V_B(u) \le \int_B \lvert g(z) - g(x)\rvert\,dz + \mu(B \cap N) = o(r)$ and $\frac{1}{r}\int_B \lvert u \rvert = o(r)$, giving $r^{-1} \operatorname{ess\,sup}_{B(x, r)} \lvert u \rvert \to 0$.
- **Mechanical warnings:** `mfg.py coherence` reports no warnings for `BV-Differentiability-Dimension-One`.
