Verdict: PASS

# Audit comparison: `AG-Relaxed-Energy-Lebesgue`

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Relaxed-Energy-Lebesgue.md`
- **Lean declaration:** `CrowdCollision.energyB_lebesgue`
- **Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean:625-632`)
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, Section 5.1 (`main_lipschitz_final.tex`, lines 1146–1156)
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Premises from the source (written before checking the Lean)

In Section 5.1 (lines 1146–1156), under standing assumptions A2 (bounded connected Lipschitz domain $\Omega \subset \mathbb{R}^2$), for a stream function $\psi \in \mathcal{X}_T(\Omega)$ (so $\psi \in W^{1,1}(\Omega)$ and $TD^2\psi \in \mathcal{M}(\Omega; \mathbb{R}^2)$), if
$$TD^2\psi = g_\psi\,\mathcal{L}^2 + \mu_\psi^s$$
is the Lebesgue decomposition of $TD^2\psi$ with $g_\psi \in L^1(\Omega; \mathbb{R}^2)$ and $\mu_\psi^s \perp \mathcal{L}^2$, then
$$\mathcal{J}[\psi] = \frac{1}{\pi}\int_\Omega |g_\psi|\,dx\,dy + \frac{1}{\pi}|\mu_\psi^s|(\Omega).$$

## Lean statement

```lean
theorem energyB_lebesgue {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ : ℝ × ℝ → ℝ} (hψ : MemW11 Ω ψ)
    {μ μs : VectorMeasure (ℝ × ℝ) Plane} {g₁ g₂ : ℝ × ℝ → ℝ} (hμ : RepresentsTD2 Ω ψ μ)
    (hg₁ : IntegrableOn g₁ Ω) (hg₂ : IntegrableOn g₂ Ω)
    (hdec : μ = (volume.restrict Ω).withDensityᵥ (fun p => toPlane (g₁ p, g₂ p)) + μs)
    (hs : μs.variation ⟂ₘ volume) :
    energyB Ω ψ = ENNReal.ofReal π⁻¹ *
      (ENNReal.ofReal (∫ p in Ω, √(g₁ p ^ 2 + g₂ p ^ 2)) + μs.variation Set.univ)
```

## Proof sketch for generalization

The source imposes A2 (bounded connected Lipschitz domain), while the Lean assumes only `IsOpen Ω`. For any open $\Omega \subseteq \mathbb{R}^2$:
- By `representsTD2_iff` (`AG-Energy-Reading`), `hΩ`, `hψ`, and `hμ` imply `TD2Variation Ω ψ = μ.variation Set.univ`.
- By `hs : μs.variation ⟂ₘ volume`, there is a measurable set $T$ with `μs.variation T = 0` and `volume Tᶜ = 0`.
- Write $\nu = (\mathrm{volume.restrict}\,\Omega).\mathrm{withDensity}_v (g_1, g_2)$. For any measurable $E \subseteq T^c$, $\nu(E) = 0$ so $\mu(E) = \mu_s(E)$; for any measurable $E \subseteq T$, $\mu_s(E) = 0$ so $\mu(E) = \nu(E)$. Hence `μ.variation = ν.variation + μs.variation` as measures on $\mathbb{R}^2$.
- Since $g_1, g_2 \in L^1(\Omega)$ and `Plane` carries the Euclidean norm, `ν.variation Set.univ = ENNReal.ofReal (∫ p in Ω, √(g₁ p ^ 2 + g₂ p ^ 2))`.
- Since `RepresentsTD2` includes `μ.variation Ωᶜ = 0`, we also have `μs.variation Ωᶜ = 0`, so `μs.variation Set.univ = μs.variation Ω`.
- Multiplying by `ENNReal.ofReal π⁻¹` gives the exact formula for `energyB Ω ψ`. Neither boundedness, connectedness, nor Lipschitz boundary enters the proof, so the generalization is true.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Set (ℝ × ℝ)}` | standing | Planar domain $\Omega \subset \mathbb{R}^2$ (generalized from A2) |
| `(hΩ : IsOpen Ω)` | ruled (plan.md section 14) | Weakens A2 (bounded connected Lipschitz domain) to an arbitrary open set; verified true by the proof sketch above |
| `{ψ : ℝ × ℝ → ℝ}` | source | Stream function $\psi$ |
| `(hψ : MemW11 Ω ψ)` | source | $\psi \in W^{1,1}(\Omega)$ (from $\mathcal{X}_T(\Omega)$; used by the Riesz reading `representsTD2_iff`) |
| `{μ μs : VectorMeasure (ℝ × ℝ) Plane}` | source | Vector measure representing $TD^2\psi$ and its singular part $\mu_\psi^s$ on $\mathbb{R}^2$ with Euclidean norm (`AG-Plane`, `AG-TD2-Measure`) |
| `{g₁ g₂ : ℝ × ℝ → ℝ}` | source | Components of the density $g_\psi = (g_1, g_2)$ |
| `(hμ : RepresentsTD2 Ω ψ μ)` | source | $\mu$ is a finite vector measure representing $TD^2\psi$ on $\Omega$ with $|\mu|(\Omega^c) = 0$ |
| `(hg₁ : IntegrableOn g₁ Ω)` | source | $g_1 \in L^1(\Omega)$ |
| `(hg₂ : IntegrableOn g₂ Ω)` | source | $g_2 \in L^1(\Omega)$ |
| `(hdec : μ = (volume.restrict Ω).withDensityᵥ (fun p => toPlane (g₁ p, g₂ p)) + μs)` | source | The splitting $TD^2\psi = g_\psi \mathcal{L}^2\llcorner\Omega + \mu_\psi^s$ (line 1148) |
| `(hs : μs.variation ⟂ₘ volume)` | source | Mutual singularity $\mu_\psi^s \perp \mathcal{L}^2$ |
| Conclusion | source | $\mathcal{J}[\psi] = \pi^{-1} \int_\Omega \sqrt{g_1^2 + g_2^2} + \pi^{-1} |\mu^s|(\mathbb{R}^2)$, where $|\mu^s|(\mathbb{R}^2) = |\mu^s|(\Omega)$ because $|\mu|(\Omega^c) = 0$ |

## Vacuity, junk values, and readability

- **Vacuity:** Not vacuous; applies to every $\psi \in \mathcal{X}_T(\Omega)$ whose representing measure admits a Lebesgue decomposition.
- **Junk values:** Both `g₁` and `g₂` are integrable on `Ω`, so `√(g₁^2 + g₂^2)` is integrable on `Ω` (bounded by `|g₁| + |g₂|`), and the integral is nonnegative. `μ.variation Ωᶜ = 0` ensures `μs.variation Set.univ = μs.variation Ω` without relying on junk mass outside `Ω`.
- **Note vs Lean:** Note matches the Lean statement exactly and explains why the decomposition is a hypothesis and why `Set.univ` matches `Ω`.
- **Readability / conventions:** Clear, idiomatic statement matching `Challenges.Papers.AshrafyanGomes2026.Supplementary`.
