Verdict: PASS

# Audit comparison: `AG-Disk-Saddle-Attained`

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Disk-Saddle-Attained.md`
- **Lean declarations:** `CrowdCollision.diskSaddle_min_attained`, `CrowdCollision.kernelProj_diskFamily`
- **Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean:765-776`)
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, Section 6.4 (`main_lipschitz_final.tex`, lines 2598–2605 and 2608–2618)
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Premises from the source (written before checking the Lean)

In Section 6.4 (`sec:disk_saddle`), the paper fixes $\kappa > 0$ and $R > 0$, takes the open disk $\Omega = \{(x,y) \in \mathbb{R}^2 : x^2 + y^2 < R^2\}$, and prescribes the boundary lifting $\psi_b(x,y) = \kappa x y$. With the competitor family $\psi_t(x,y) = \kappa xy + t xy(R^2 - x^2 - y^2)$ (and $t_c = 3\kappa/(4R^2)$), lines 2598–2605 state that
$$\min_{\psi \in \mathcal{B}} \mathcal{J}[\psi] = \inf_{\psi \in \mathcal{A}} J[\psi] \le \frac{53}{36}\kappa R^2,$$
citing the relaxation identity (which uses Assumptions A2–A3 for existence of a minimizer in $\mathcal{B}$). Lines 2608–2618 note that for the kernel generator $q_0(x,y) = (x^2 + y^2 - R^2)/2$, since $q_0$ is radial and $\psi_t$ is odd in $x$, we have $\int_\Omega \psi_t q_0 = 0$ and hence $P_0 \psi_t = 0$.

## Lean statements

```lean
theorem diskSaddle_min_attained {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    DenseAssumptions (disk R) (fun p => κ * p.1 * p.2) ∧
    ∃ ψ ∈ classB (disk R) (fun p => κ * p.1 * p.2),
      (∀ χ ∈ classB (disk R) (fun p => κ * p.1 * p.2),
        energyB (disk R) ψ ≤ energyB (disk R) χ) ∧
      energyB (disk R) ψ ≤ ENNReal.ofReal (53 / 36 * κ * R ^ 2)

theorem kernelProj_diskFamily (κ t : ℝ) {R : ℝ} (hR : 0 < R) :
    kernelProj (disk R) (diskFamily κ R t) = 0
```

## Proof sketch for generalization

In `kernelProj_diskFamily`, the paper works with $\kappa > 0$, while the Lean quantifies over arbitrary $\kappa \in \mathbb{R}$. For every $\kappa, t \in \mathbb{R}$ and $R > 0$:
- `diskFamily κ R t (x, y) = κ * x * y + t * x * y * (R^2 - x^2 - y^2)` is odd under the reflection $(x, y) \mapsto (-x, y)$, which preserves `disk R` and Lebesgue measure.
- The kernel generator $q_0(x, y) = (x^2 + y^2 - R^2)/2$ is radial, hence even under $(x, y) \mapsto (-x, y)$, so $\psi_t q_0$ is integrable and odd in $x$ on the bounded disk `disk R`, giving $\int_{\mathrm{disk}\,R} \psi_t q_0 = 0$.
- The generator selected by `kernelProj` is a scalar multiple of $q_0$ a.e. on `disk R` (since both span the one-dimensional kernel $\mathcal{K}_0$ on a connected bounded Lipschitz domain), so the projection coefficient vanishes identically and `kernelProj (disk R) (diskFamily κ R t) = 0`.
Hence the generalization to all $\kappa \in \mathbb{R}$ is true.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `diskSaddle_min_attained`: `{κ R : ℝ}` | source | Section 6.4 saddle amplitude $\kappa$ and disk radius $R$ |
| `diskSaddle_min_attained`: `(hκ : 0 < κ)` | source | Section 6.4 assumes $\kappa > 0$ |
| `diskSaddle_min_attained`: `(hR : 0 < R)` | source | Section 6.4 assumes $R > 0$ |
| `diskSaddle_min_attained`: conclusion | source | Verifies `DenseAssumptions (disk R) (κxy)` (A2–A3, needed for existence of the minimizer via Theorem 5.4), existence of a minimizer $\psi \in \mathcal{B}$ with $\mathcal{J}[\psi] \le \mathcal{J}[\chi]$ for all $\chi \in \mathcal{B}$, and $\mathcal{J}[\psi] \le \frac{53}{36}\kappa R^2$ |
| `kernelProj_diskFamily`: `(κ : ℝ)` | ruled (plan.md section 14) | Generalizes $\kappa > 0$ of Section 6.4 to all $\kappa \in \mathbb{R}$; verified true by the oddness-in-$x$ proof sketch above |
| `kernelProj_diskFamily`: `(t : ℝ)` | source | Competitor parameter $t \in \mathbb{R}$ in $\psi_t$ (Section 6.4) |
| `kernelProj_diskFamily`: `{R : ℝ}` | source | Disk radius $R$ |
| `kernelProj_diskFamily`: `(hR : 0 < R)` | source | Section 6.4 assumes $R > 0$ |
| `kernelProj_diskFamily`: conclusion | source | Exact formalization of $P_0 \psi_t = 0$ (line 2617) |

## Vacuity, junk values, and readability

- **Vacuity:** `diskSaddle_min_attained` explicitly proves `DenseAssumptions (disk R) (fun p => κ * p.1 * p.2)` rather than assuming it, and produces a witness $\psi \in \mathcal{B}$. `kernelProj_diskFamily` holds for the actual projection `kernelProj` on the nonempty disk `disk R` ($R > 0$), where the kernel is 1-dimensional and spanned by $q_0 \ne 0$.
- **Junk values:** No degenerate division or unverified `Classical.choose` dependence: the generator chosen in `kernelProj` is unique up to nonzero scalar multiple a.e. on `disk R`, so vanishing of the projection coefficient is invariant under that choice.
- **Note vs Lean:** Note item 1–2 match `diskSaddle_min_attained` and item 3 matches `kernelProj_diskFamily`. The note clearly flags that the paper cites Theorem 5.6 instead of Theorem 5.4 and leaves A2–A3 implicit on the disk.
- **Readability / conventions:** Clear and idiomatic match to `Challenges.Papers.AshrafyanGomes2026.Supplementary`.
