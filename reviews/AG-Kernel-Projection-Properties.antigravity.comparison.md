Verdict: PASS

Rechecked on 21 December 2026; the statement is unchanged (moved unchanged to Challenges.Papers.AshrafyanGomes2026.Supplementary).

# Fidelity audit: `AG-Kernel-Projection-Properties`

**Note:** `vault/Papers/AshrafyanGomes2026/AG-Kernel-Projection-Properties.md`
**Challenge:** `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean` (`Challenges.Papers.AshrafyanGomes2026.Supplementary`)
**Declaration:** `CrowdCollision.kernelProj_isProjection`
**Source:** Ashrafyan and Gomes (2026, `ashrafyanQuantifyingMinimizingCollision2026`), `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Section 2 (Notation, lines 362–395), Proposition 4.2 (`prop:dense_kernel_geometry`, lines 844–859), and Proposition 4.4 (`prop:dense_coercivity`, eq. (4.13) `eq:dense_kernel_projection`, line 961).
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

From `main_lipschitz_final.tex`:

- **Section 2 (lines 362–395):** By standing convention, $\Omega \subset \mathbb{R}^2$ is a bounded simply connected domain with Lipschitz boundary (a domain is open and connected). $W^{1,1}(\Omega)$ is the standard Sobolev space and $W^{1,1}_0(\Omega)$ is the subspace of functions with zero trace.
- **Section 4.4 (eq. (4.10)–(4.11), Proposition 4.2, lines 836–859):**
  $$\mathcal{K}_0 := \{q \in W^{1,1}_0(\Omega) : TD^2 q = 0\}.$$
  On a bounded connected Lipschitz domain $\Omega \subset \mathbb{R}^2$, $\mathcal{K}_0 = \{0\}$ unless $\Omega = B_R(c)$ is an open disk of radius $R > 0$, in which case $\mathcal{K}_0 = \operatorname{span}\{q_0\}$ with $q_0(x, y) = \frac{1}{2}((x - c_1)^2 + (y - c_2)^2 - R^2)$.
- **Proposition 4.4 (`prop:dense_coercivity`, lines 944–962):** Let $\Omega \subset \mathbb{R}^2$ be a bounded connected Lipschitz domain. Define
  $$P_0 u := \begin{cases} \dfrac{\int_\Omega u q_0\,dx\,dy}{\int_\Omega q_0^2\,dx\,dy}\,q_0, & \text{if } \Omega \text{ is a disk}, \\ 0, & \text{otherwise}. \end{cases}$$
  First assertion (line 961): "Then $P_0 : W^{1,1}(\Omega) \to \mathcal{K}_0$ is a continuous linear projection." (Here "continuous" means bounded with respect to the $W^{1,1}(\Omega)$ norm, with a constant $C > 0$ depending only on $\Omega$; "linear projection onto $\mathcal{K}_0$" means linear on its domain, taking values in $\mathcal{K}_0$, and fixing every element of $\mathcal{K}_0$.)

## Lean signature reviewed

In `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean:566-575`:

```lean
theorem kernelProj_isProjection {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (hL : HasLipschitzBoundary Ω) :
    (∀ u v, IntegrableOn u Ω → IntegrableOn v Ω → ∀ a b : ℝ,
      kernelProj Ω (fun p => a * u p + b * v p) =
        fun p => a * kernelProj Ω u p + b * kernelProj Ω v p) ∧
    (∀ u, kernelProj Ω u ∈ zeroTraceKernel Ω) ∧
    (∀ q ∈ zeroTraceKernel Ω, kernelProj Ω q =ᵐ[volume.restrict Ω] q) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ u, IntegrableOn u Ω → ∀ g₁ g₂, IntegrableOn g₁ Ω → IntegrableOn g₂ Ω →
      HasWeakGrad Ω (kernelProj Ω u) g₁ g₂ →
        ∫ p in Ω, (|kernelProj Ω u p| + √(g₁ p ^ 2 + g₂ p ^ 2)) ≤ C * ∫ p in Ω, |u p|
```

With the definitions from `MainTheorems.lean` (now `Supplementary.lean`):
- `kernelProj Ω u p`: `diskProj c R u p` when `∃ cR, 0 < cR.2 ∧ Ω = euclDisk cR.1 cR.2`, else `0` (lines 293–296).
- `diskProj c R u p = (∫ x in euclDisk c R, u x * diskGenerator c R x) / (∫ x in euclDisk c R, diskGenerator c R x ^ 2) * diskGenerator c R p` (lines 202–204).
- `zeroTraceKernel Ω = {q | MemW110 Ω q ∧ TD2VanishesOn Ω q}` (lines 148–149).
- `HasWeakGrad Ω u g₁ g₂`: standard weak-gradient pairing against `IsTestFn Ω` (lines 118–121).

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Set (ℝ × ℝ)}` | source | Planar set $\Omega \subset \mathbb{R}^2$ in Proposition 4.4 (line 946). |
| `(hΩ : IsOpen Ω)` | source | $\Omega$ is a domain, i.e. open (Proposition 4.4, line 946). |
| `(hb : Bornology.IsBounded Ω)` | source | $\Omega$ is bounded (Proposition 4.4, line 946). |
| `(hc : IsConnected Ω)` | source | $\Omega$ is connected (Proposition 4.4, line 946). |
| `(hL : HasLipschitzBoundary Ω)` | source | $\Omega$ has Lipschitz boundary (Proposition 4.4, line 946). |

## Conclusion, edge cases, and junk values

- **Conjunct 1 (linearity):** For all `u, v` with `IntegrableOn` on `Ω` and all `a, b : ℝ`, `kernelProj Ω (a u + b v) = a * kernelProj Ω u + b * kernelProj Ω v` pointwise on `ℝ × ℝ`. Since `W^{1,1}(Ω) ⊆ L^1(Ω)`, this implies linearity on `W^{1,1}(Ω)`. Off disks both sides are `0`; on a disk `q₀` is bounded on `euclDisk c R`, so `u * q₀` and `v * q₀` are integrable and linearity of the Bochner integral yields the exact equality.
- **Conjunct 2 (maps into `𝒦₀`):** For every `u : ℝ × ℝ → ℝ`, `kernelProj Ω u ∈ zeroTraceKernel Ω`. Off disks `0 ∈ zeroTraceKernel Ω`; on a disk `diskProj c R u` is a scalar multiple of `q₀`, which belongs to `zeroTraceKernel (euclDisk c R)` (regardless of whether `u` is integrable, since `0 * q₀ = 0` is also in `𝒦₀`).
- **Conjunct 3 (fixes `𝒦₀`):** For every `q ∈ zeroTraceKernel Ω`, `kernelProj Ω q =ᵐ[volume.restrict Ω] q`. Off disks, Proposition 4.2 gives `q =ᵐ[volume.restrict Ω] 0 = kernelProj Ω q`. On a disk `euclDisk c R`, Proposition 4.2 gives `q =ᵐ[volume.restrict Ω] t • q₀` for some `t : ℝ`, and `kernelProj Ω (t • q₀) = t • q₀ =ᵐ[volume.restrict Ω] q`. Using a.e. equality matches the fact that elements of `zeroTraceKernel Ω` are defined up to null sets and `kernelProj` sees `q` only through its integral.
- **Conjunct 4 (continuity):** Gives `C > 0` such that for every `u ∈ L^1(Ω)` and every integrable weak gradient `(g₁, g₂)` of `kernelProj Ω u`, `∫_Ω (|P₀ u| + √(g₁² + g₂²)) ≤ C ∫_Ω |u|`. Since `∫_Ω |u| ≤ ‖u‖_{W^{1,1}(Ω)}`, this is strictly stronger than `W^{1,1}(Ω) → W^{1,1}(Ω)` continuity and directly implies the paper's claim. Note also that `P₀ u` is a polynomial (scalar multiple of `q₀` or `0`), so it admits a unique a.e. integrable weak gradient on `Ω`.
- **Constant and witness dependence:** `C` is quantified after `Ω` (and its hypotheses) and before `u, g₁, g₂`, so `C` depends only on `Ω`, matching Proposition 4.4.
- **No junk values or arbitrary choices:** In `kernelProj`, if `Ω = euclDisk c R` with `R > 0`, the center `c` and positive radius `R` are uniquely determined by the open Euclidean disk `Ω`, so `Classical.choose` has no ambiguity. For `R > 0`, `∫_{B_R(c)} q₀^2 > 0`, so the denominator of `diskProj` is strictly positive and never hits Lean's division by `0`. On `IntegrableOn u Ω` (and boundedness of `q₀`), `u * q₀` is integrable, so the numerator Bochner integral is genuine.
- **Non-vacuity:** Satisfied by both `Ω = euclDisk (0, 0) 1` (disk case, `P₀ ≠ 0`) and `Ω = unitSquare` (non-disk case, `P₀ = 0`).
- **Coherence:** `mfg.py coherence` reports `1859 notes, 0 problems`.

## Fidelity section check

The note's `## Fidelity` section accurately documents the stronger `L^1` domain for linearity and boundedness, the total mapping into `𝒦₀`, the `L^1 → W^{1,1}` norm bound with Euclidean `|g|`, the a.e. equality on `𝒦₀`, and the exact Proposition 4.4 hypotheses.

## Verdict

PASS. `CrowdCollision.kernelProj_isProjection` faithfully formalizes the first assertion of Proposition 4.4 (`prop:dense_coercivity`, line 961) in Ashrafyan and Gomes (2026).
