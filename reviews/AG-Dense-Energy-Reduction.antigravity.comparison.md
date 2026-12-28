Verdict: PASS

# Audit comparison: `AG-Dense-Energy-Reduction`

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Dense-Energy-Reduction.md`
- **Lean declarations:** `CrowdCollision.tendsto_influx_div_perpGrad`, `CrowdCollision.influxDensity_perpGrad`, `CrowdCollision.totalCollision_perpGrad`, `CrowdCollision.denseEnergy_eq_symGrad`
- **Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean:423-467`)
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, Section 3 (lines 486–503), Section 4.2 (`main_lipschitz_final.tex`, lines 641–717), and the authors' revision of 21 December 2026 (lines 645–648, logged in `docs/SPEC_CHANGES.md`)
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Premises from the source (written before checking the Lean)

In Section 3 (lines 486–503), for a crowd density $m$ and velocity field $v$, the local collision intensity is $\mathcal{C}(x) = m(x)\lim_{r\to 0} F_r(x)/(\pi r^2) = \frac{m(x)^2}{\pi}\int_0^{2\pi}(e(\theta)^\top Dv(x) e(\theta))^- d\theta$, and $\mathcal{C}_\Omega = \int_\Omega \mathcal{C}(x)\,dx$. In Section 4.2 (lines 641–717), taking a bounded domain $\Omega$ and $\psi \in C^2(\overline{\Omega})$ with dense velocity $v = D^\perp\psi = (\psi_y, -\psi_x)$, the paper computes:
- $D(D^\perp\psi) = \begin{pmatrix} \psi_{xy} & \psi_{yy} \\ -\psi_{xx} & -\psi_{xy} \end{pmatrix}$ and its symmetric part $A[\psi] = \frac{1}{2}(Dv + Dv^\top)$;
- $\int_0^{2\pi}(e(\theta)^\top A[\psi](x) e(\theta))^- d\theta = \sqrt{4\psi_{xy}^2 + (\psi_{xx}-\psi_{yy})^2} = |TD^2\psi(x)|$;
- for $m \equiv 1$, the total collision functional $\mathcal{C}_\Omega$ reduces to $J[\psi] = \frac{1}{\pi}\int_\Omega |TD^2\psi|\,dx\,dy$;
- equivalently, $J[\psi] = \frac{\sqrt{2}}{\pi}\int_\Omega |E(D^\perp\psi)|\,dx\,dy$, where $E(D^\perp\psi) = \frac{1}{2}(Dv + Dv^\top)$ and $|\cdot|$ is the Frobenius norm.

In the authors' revision of 21 December 2026 (lines 645–648, logged in `docs/SPEC_CHANGES.md`), the paper notes that for $m \equiv 1$ and $v = D^\perp\psi$ with $\psi \in C^2(\Omega)$, the influx limit of Lemma 3.1 holds at every $x \in \Omega$ without Assumption A1.

## Lean statements

```lean
theorem influxDensity_perpGrad {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ Ω) {x : ℝ × ℝ} (hx : x ∈ Ω) :
    (let v : ℝ × ℝ → ℝ × ℝ := fun p => (dy ψ p, -dx ψ p)
      let Dv : Matrix (Fin 2) (Fin 2) ℝ :=
        !![dx (fun p => (v p).1) x, dy (fun p => (v p).1) x;
          dx (fun p => (v p).2) x, dy (fun p => (v p).2) x]
      (1 / 2 : ℝ) • (Dv + Dvᵀ) = symVelGrad (dx (dx ψ) x) (dx (dy ψ) x) (dy (dy ψ) x)) ∧
    influxDensity (fun p => (dy ψ p, -dx ψ p)) x = euclNorm (TD2 ψ x)

theorem totalCollision_perpGrad {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ψ : ℝ × ℝ → ℝ} (hψ : ∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 ψ U)
    {m : ℝ × ℝ → ℝ} (hm : ∀ x ∈ Ω, m x = 1) :
    IntegrableOn
        (fun x => m x * (m x / π * influxDensity (fun p => (dy ψ p, -dx ψ p)) x)) Ω ∧
      ∫ x in Ω, m x * (m x / π * influxDensity (fun p => (dy ψ p, -dx ψ p)) x) =
        denseEnergy Ω ψ

theorem denseEnergy_eq_symGrad {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ψ : ℝ × ℝ → ℝ} (hψ : ∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 ψ U) :
    let Dv : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x =>
      !![dx (dy ψ) x, dy (dy ψ) x; dx (fun p => -dx ψ p) x, dy (fun p => -dx ψ p) x]
    IntegrableOn (intensity ψ) Ω ∧
      denseEnergy Ω ψ =
        ∫ x in Ω, √2 / π * √(∑ i, ∑ j, ((1 / 2 : ℝ) • (Dv x + (Dv x)ᵀ)) i j ^ 2)

theorem tendsto_influx_div_perpGrad {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ Ω) {m : ℝ × ℝ → ℝ} (hm : ∀ x ∈ Ω, m x = 1) {x : ℝ × ℝ}
    (hx : x ∈ Ω) :
    Tendsto (fun r => influx m (fun p => (dy ψ p, -dx ψ p)) x r / (π * r ^ 2)) (𝓝[>] 0)
      (𝓝 (m x / π * influxDensity (fun p => (dy ψ p, -dx ψ p)) x))
```

## Proof sketches for rulings and generalizations

1. **`tendsto_influx_div_perpGrad`** (`ruled (docs/SPEC_CHANGES.md, 21 Dec 2026)`): Since $\Omega$ is open and $x \in \Omega$, for sufficiently small $r > 0$ the closed disk of radius $r$ around $x$ lies in $\Omega$, where $m = 1$ and $v = D^\perp\psi$ is $C^1$. Differentiability of $v$ at $x$ gives $v(x + r e(\theta)) - v(x) = r Dv(x) e(\theta) + o(r)$ uniformly in $\theta \in [0, 2\pi]$. Using $e(\theta)^\top v(x)$ cancellation in the influx integral (or $m \equiv 1$ constancy) and the 1-Lipschitz bound $|a^- - b^-| \le |a - b|$ on the negative part, $F_r(x) = \int_0^{2\pi} (-(v(x + r e(\theta)) - v(x)) \cdot e(\theta))^+ r\,d\theta = r^2 \int_0^{2\pi} (e(\theta)^\top Dv(x) e(\theta))^- d\theta + o(r^2)$. Dividing by $\pi r^2$ gives the stated limit as $r \downarrow 0$ with $m(x) = 1$, needing no Assumption A1 beyond $\psi \in C^2(\Omega)$.
2. **Pointwise identities (`influxDensity_perpGrad`)** (`ruled (plan.md section 14)`): Since $\psi \in C^2(\Omega)$ and $x \in \Omega$, $\psi$ is $C^2$ on a neighborhood of $x$, so $\psi_x$ and $\psi_y$ are differentiable at $x$ and Schwarz's theorem gives $\psi_{yx}(x) = \psi_{xy}(x)$. Thus $\frac{1}{2}(Dv(x) + Dv(x)^\top) = A[\psi](x)$, and $e^\top Dv(x) e = e^\top A[\psi](x) e$ gives the angular integral equal to $|TD^2\psi(x)|$ without needing boundedness or $C^2(\overline{\Omega})$.
3. **Integrated identities (`totalCollision_perpGrad`, `denseEnergy_eq_symGrad`)** (`ruled (docs/SPEC_CHANGES.md, 21 Dec 2026)`): Following the owner's 21 December 2026 decision logged in `docs/SPEC_CHANGES.md`, both theorems take `Bornology.IsBounded Ω` and $\psi \in C^2(U)$ for an open $U \supseteq \overline{\Omega}$. Then $\overline{\Omega}$ is compact, the second partial derivatives of $\psi$ are continuous on $U$, hence bounded on $\Omega$, so both integrands are bounded and continuous on the bounded open set $\Omega$ and therefore integrable. The equalities between Bochner integrals then hold as genuine finite real-number equalities without any `integral_undef` fallback to `0`.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `influxDensity_perpGrad`: `{Ω : Set (ℝ × ℝ)}` | standing | Planar domain $\Omega \subset \mathbb{R}^2$ |
| `influxDensity_perpGrad`: `(hΩ : IsOpen Ω)` | ruled (plan.md section 14) | Pointwise identity needs only an open domain around $x$; verified true by proof sketch 2 above |
| `influxDensity_perpGrad`: `{ψ : ℝ × ℝ → ℝ}`, `(hψ : ContDiffOn ℝ 2 ψ Ω)` | ruled (plan.md section 14) | Pointwise identity weakens $C^2(\overline{\Omega})$ to $C^2(\Omega)$; verified true by Schwarz's theorem in proof sketch 2 |
| `influxDensity_perpGrad`: `{x : ℝ × ℝ}`, `(hx : x ∈ Ω)` | source | Evaluation point $x \in \Omega$ |
| `influxDensity_perpGrad`: conclusion | source | Symmetric part of $D(D^\perp\psi)(x)$ equals $A[\psi](x)$, and `influxDensity` equals Euclidean norm of $TD^2\psi(x)$ (lines 641–685) |
| `totalCollision_perpGrad`: `{Ω : Set (ℝ × ℝ)}`, `(hΩ : IsOpen Ω)`, `(hb : Bornology.IsBounded Ω)` | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | Bounded open domain per Section 4.2 and owner's 21 Dec 2026 ruling (`docs/SPEC_CHANGES.md`) |
| `totalCollision_perpGrad`: `{ψ : ℝ × ℝ → ℝ}`, `(hψ : ∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 ψ U)` | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | Reading of $\psi \in C^2(\overline{\Omega})$ (line 641), matching `smooth_optimality` and owner's 21 Dec 2026 ruling |
| `totalCollision_perpGrad`: `{m : ℝ × ℝ → ℝ}`, `(hm : ∀ x ∈ Ω, m x = 1)` | source | Dense regime $m \equiv 1$ on $\Omega$ |
| `totalCollision_perpGrad`: conclusion | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | `IntegrableOn` plus $\mathcal{C}_\Omega = J[\psi]$ (lines 501, 687), eliminating the `integral_undef = 0` junk value per owner's 21 Dec 2026 ruling |
| `denseEnergy_eq_symGrad`: `{Ω : Set (ℝ × ℝ)}`, `(hΩ : IsOpen Ω)`, `(hb : Bornology.IsBounded Ω)` | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | Bounded open domain per Section 4.2 and owner's 21 Dec 2026 ruling |
| `denseEnergy_eq_symGrad`: `{ψ : ℝ × ℝ → ℝ}`, `(hψ : ∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 ψ U)` | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | Reading of $\psi \in C^2(\overline{\Omega})$ (line 641) per owner's 21 Dec 2026 ruling |
| `denseEnergy_eq_symGrad`: conclusion | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | `IntegrableOn (intensity ψ) Ω` plus $J[\psi] = (\sqrt{2}/\pi) \int_\Omega \mathrm{norm}_F(E(D^\perp\psi))$ (line 713), ensuring finite Bochner integrals |
| `tendsto_influx_div_perpGrad`: `{Ω : Set (ℝ × ℝ)}`, `(hΩ : IsOpen Ω)` | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | Open domain for the 21 Dec 2026 author-revision addition (lines 645–648) |
| `tendsto_influx_div_perpGrad`: `{ψ : ℝ × ℝ → ℝ}`, `(hψ : ContDiffOn ℝ 2 ψ Ω)` | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | $\psi \in C^2(\Omega)$ as in the 21 Dec 2026 author revision |
| `tendsto_influx_div_perpGrad`: `{m : ℝ × ℝ → ℝ}`, `(hm : ∀ x ∈ Ω, m x = 1)` | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | Dense regime $m \equiv 1$ on $\Omega$ as in the 21 Dec 2026 author revision |
| `tendsto_influx_div_perpGrad`: `{x : ℝ × ℝ}`, `(hx : x ∈ Ω)` | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | Interior point $x \in \Omega$ |
| `tendsto_influx_div_perpGrad`: conclusion | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | $F_r(x)/(\pi r^2) \to \frac{m(x)}{\pi}\int_0^{2\pi}(e(\theta)^\top Dv(x) e(\theta))^- d\theta$ as $r \downarrow 0$ without Assumption A1 (proof sketch 1 above) |

## Vacuity, junk values, and readability

- **Vacuity:** Not vacuous. `totalCollision_perpGrad` and `denseEnergy_eq_symGrad` apply to every bounded open $\Omega$ and every $\psi \in C^2(\overline{\Omega})$, and `influxDensity_perpGrad` and `tendsto_influx_div_perpGrad` apply to every interior point of any open $\Omega$ with $\psi \in C^2(\Omega)$.
- **Junk values:** Both integrated identities now explicitly prove `IntegrableOn` for their integrands under `IsBounded Ω` and `C²` on an open neighborhood of `closure Ω`, eliminating the earlier `ψ = 1/x` infinite-energy `0 = 0` Bochner fallback. On `tendsto_influx_div_perpGrad`, `r > 0` in `𝓝[>] 0` avoids division by zero, and the circle of radius `r` around `x` stays inside `Ω` for sufficiently small `r`.
- **Note vs Lean:** All four declarations match the note's items 0–4 and the 21 December 2026 entries in `docs/SPEC_CHANGES.md`.
- **Readability / conventions:** Clear, accurate, and matches `Challenges.Papers.AshrafyanGomes2026.Supplementary`.
